import RobustTables.Proof.Ahead.Rematch

/-! # An oracle that is computed from cells of its own -/
noncomputable section
namespace RobustTables.Ahead
open Common Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (Reads lazy_congr)
namespace Expanding
variable {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- The table holds each cell that the code reads, and the code returns `a`. -/
def Settled : Prog Z V α → Tab V → α → Prop
  | .ret b, _, a => b = a
  | .draw .., _, _ => False
  | .ask c k, T, a => ∃ v, T c = some v ∧ Settled (k v) T a
theorem Settled.run {q : Prog Z V α} {T : Tab V} {a : α} (h : Settled q T a) : lawWith (ro ν) q T = .pure (a, T) := by
  induction q with
  | ret b => cases h; rfl
  | draw l k ih => exact h.elim
  | ask c k ih => obtain ⟨v, e, h⟩ := h; rw [lawWith, ro_some _ e, PMF.pure_bind]; exact ih v h
theorem Settled.mono {q : Prog Z V α} {T T' : Tab V} {a : α} (h : Settled q T a) (m : ∀ c v, T c = some v → T' c = some v) : Settled q T' a := by
  induction q with
  | ret b => exact h
  | draw l k ih => exact h.elim
  | ask c k ih => obtain ⟨v, e, h⟩ := h; exact ⟨v, m c v e, ih v h⟩
/-- A drawn cell keeps its value. -/
theorem keeps_drawn {q : Prog Z V α} {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q T).support) {z y} (hz : T z = some y) : r.2 z = some y := by
  induction q generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; exact hz
  | draw l k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b hr hz
  | ask x k ih =>
    obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih w.1 hr ?_
    rw [(mem_ro ν hw).1]
    by_cases c : z = x
    · subst c; rw [update_self, (mem_ro ν hw).2 y hz]
    · rw [update_of_ne c, hz]
theorem reads_off {A : Z → Prop} {q : Prog Z V α} (h : Reads A q) {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q T).support) {z} (hz : ¬ A z) :
    r.2 z = T z := by
  induction q generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | draw l k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) hr
  | ask x k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [ih y.1 (h.2 _) hr, (mem_ro ν hy).1, update_of_ne fun c : z = x => hz (c ▸ h.1)]
theorem settled_of_run {q : Prog Z V α} (h : NoDraw q) {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q T).support) : Settled q r.2 r.1 := by
  induction q generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | draw l k ih => exact h.elim
  | ask x k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨y.1, keeps_drawn hr (by rw [(mem_ro ν hy).1, update_self]), ih y.1 (h _) hr⟩

variable {Z' : Type} {V' : Z' → Type} {ν' : (z : Z') → PMF (V' z)} {e : (z : Z) → Prog Z' V' (V z)} {D : Z → Z' → Prop}
theorem from_tables (apart : ∀ z z' c, D z c → D z' c → z = z') (reads : ∀ z, Reads (D z) (e z)) (plain : ∀ z, NoDraw (e z))
    (law : ∀ z, lazy ν' (e z) (fun _ => none) = ν z) (q : Prog Z V α) (T : Tab V) (T' : Tab V')
    (h : ∀ z, (T z = none ∧ ∀ c, D z c → T' c = none) ∨ ∃ v, T z = some v ∧ Settled (e z) T' v) : lazy ν' (q.via e) T' = lazy ν q T := by
  induction q generalizing T T' with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T T' h)
  | ask z k ih =>
    refine (Blur.lazy_seq (e z) (fun v => (k v).via e) T').trans ?_
    rcases h z with ⟨a, b⟩ | ⟨v, a, b⟩
    · have l : (lawWith (ro ν') (e z) T').map Prod.fst = ν z := by rw [← Blur.lazy_ro, lazy_congr (reads z) (T' := fun _ => none) b, law]
      rw [lazy_ask_none _ a, ← l, PMF.bind_map]
      refine ext_mean fun φ => ?_
      rw [mean_bind, mean_bind]
      refine mean_congr _ fun r hr => ?_
      rw [comp_apply, ih r.1 (update T z (some r.1)) r.2 fun y => ?_]
      by_cases c : y = z
      · subst c; exact .inr ⟨r.1, update_self .., settled_of_run (plain y) hr⟩
      · rw [update_of_ne c]
        exact (h y).imp (fun x => ⟨x.1, fun w hw => (reads_off (reads z) hr fun d => c (apart _ _ w hw d)).trans (x.2 w hw)⟩)
          fun ⟨v, x, x'⟩ => ⟨v, x, x'.mono fun _ _ => keeps_drawn hr⟩
    · rw [b.run, PMF.pure_bind, lazy_ask_some _ a]; exact ih v T T' h
end Expanding

theorem expand : Expand := fun _ _ _ _ _ _ _ _ _ q apart reads plain law =>
  Expanding.from_tables apart reads plain law q _ _ fun _ => .inl ⟨rfl, fun _ _ => rfl⟩

end RobustTables.Ahead
