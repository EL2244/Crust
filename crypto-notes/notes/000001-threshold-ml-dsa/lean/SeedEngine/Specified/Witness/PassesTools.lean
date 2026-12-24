import SeedEngine.Keyed.Statement.Prf
import Common.Tools.OracleTable
import Common.Tools.Calls
/-! # From a random oracle to fixed functions

An event that never occurs under a fixed function with no marked value occurs under a random oracle only if a marked value is drawn. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical
open Keyed (answering)
open scoped ENNReal
variable {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ))

theorem keeps_inr (z : Z) (T : Tab V) (u : σ) : lawWith h (keeps (V := R) ν (.inr z) T) u = (ro ν z T).map (·, u) := by
  cases e : T z with
  | some v => rw [ro_some _ e, PMF.pure_map]; simp only [keeps, e]; rfl
  | none => rw [ro_none _ e, PMF.map_comp]; simp only [keeps, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

theorem keeps_support (p : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) (u : σ) : ∀ r ∈ (lawWith h (p.serve (keeps ν) T) u).support,
    (∀ z v, T z = some v → r.1.2 z = some v) ∧ ∀ g : (z : Z) → V z, (∀ z v, r.1.2 z = some v → g z = v) →
      (r.1.1, r.2) ∈ (lawWith h (p.via (answering g)) u).support := by
  induction p using Prog.induction_do generalizing T u with
  | hp a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨fun _ _ => id, fun _ _ => mem_lawWith_pure.2 rfl⟩
  | hs _ l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(ih b T u r hr).1, fun g hg => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b T u r hr).2 g hg⟩⟩
  | hc c k ih =>
    intro r hr
    rw [serve_seq, serve_call] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a, b⟩ := ih _ _ _ r hr
    rcases c with c | z
    · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨a, fun g hg => by rw [via_bind, via_call]; exact mem_lawWith_seq.2 ⟨x, hx, b g hg⟩⟩
    · rw [keeps_inr, PMF.mem_support_map_iff] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨e, k'⟩ := mem_ro _ hx
      refine ⟨fun z' v hv => a z' v ?_, fun g hg => ?_⟩
      · show x.2 z' = _
        by_cases c : z' = z
        · subst c; rw [e, update_self, k' v hv]
        · rw [e, update_of_ne c, hv]
      · have : g z = x.1 := hg z _ (a z _ (by show x.2 z = _; rw [e, update_self]))
        rw [via_bind, via_call]
        show _ ∈ (lawWith h ((k (g z)).via (answering g)) u).support
        rw [this]
        exact b g hg

/-- The event has at most the chance that one of `n` calls draws a marked value. -/
theorem fails_le (p : Prog (Q ⊕ Z) (Two R V) α) (u : σ) (bad : α → Prop) (W : (z : Z) → V z → Prop) (o : Z → Bool) {ε : ℝ≥0∞}
    (hε : ∀ z, mean (ν z) (fun v => ind (W z v)) ≤ (o z).toNat * ε) {n : ℕ} (hn : p.Calls (Sum.elim (fun _ => false) o) n) (pos : 1 ≤ n)
    (good : ∀ g : (z : Z) → V z, (∀ z, ¬ W z (g z)) → ∀ r ∈ (lawWith h (p.via (answering g)) u).support, ¬ bad r.1) :
    mean (lawWith h (aside ν p) u) (fun r => ind (bad r.1)) ≤ n * ε := by
  by_cases all : ∃ z, ∀ v, W z v
  · obtain ⟨z, hz⟩ := all
    refine (mean_ind_le_one _ _).trans ((le_mean _ fun v _ => (ind_pos (hz v)).ge).trans ((hε z).trans ?_))
    exact mul_le_mul_left (Nat.cast_le.2 ((Bool.toNat_le _).trans pos)) _
  push Not at all
  choose g₀ h₀ using all
  rw [aside, mean_lawWith_map]
  refine le_trans (b := mean (lawWith h (p.serve (keeps ν) fun _ => none) u) fun r => ind (∃ z v, r.1.2 z = some v ∧ W z v))
    (mean_ind_mono _ fun r hr k => by_contra fun c => ?_) ?_
  · refine good (fun z => (r.1.2 z).getD (g₀ z)) (fun z => ?_) _ ((keeps_support ν h p _ u r hr).2 _ fun z v e => by rw [e]; rfl) k
    cases e : r.1.2 z with
    | none => exact h₀ z
    | some v => exact fun w => c ⟨z, v, e, w⟩
  rw [mean_lawWith_serve]
  refine (mean_lawWith_le_calls (Ψ := fun s : Tab V × σ => ind (∃ z v, s.1 z = some v ∧ W z v)) (Inv := fun _ _ => True)
    (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun x s _ _ _ => ?_) hn.law (Prog.Calls.none p 0).law trivial).trans
    (by rw [ind_neg (by simp), zero_add])
  rcases x with c | z
  · simp only [under, keeps, mean_map, mean_lawWith_map, mean_const, le_self_add]
  · rw [under, keeps_inr, mean_map, mean_map]
    cases e : s.1 z with
    | some v => rw [ro_some _ e, mean_pure]; exact le_self_add
    | none =>
      rw [ro_none _ e, mean_map]
      refine le_trans (mean_mono _ (g' := fun v => ind (W z v) + ind (∃ z v, s.1 z = some v ∧ W z v)) fun v _ =>
        le_trans (ind_mono fun ⟨z', v', a, b⟩ => ?_) (ind_or_le _ _)) ?_
      · rw [mean_add_const, add_comm]
        exact add_le_add_right (hε z) _
      · by_cases c : z' = z
        · subst c
          obtain rfl : v = v' := by simpa using a
          exact .inl b
        · exact .inr ⟨z', v', by simpa [update_of_ne c] using a, b⟩

/-- A random oracle as a private oracle over a host that is never called. -/
theorem random_aside (q : Prog Z V α) (u : σ) (φ : α → ℝ≥0∞) :
    mean ((Env.random ν).law q) φ = mean (lawWith h (aside ν (q.via fun z => call (R := Two R V) (.inr z))) u) fun r => φ r.1 := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via, Env.mean_law]
  refine (mean_pure _ _).trans ?_
  rw [← lawWith_abs (h := ro ν) (fun T => (T, u)) (fun z T => ?_) q, mean_map]
  · rfl
  · rw [lawWith_call, under, keeps_inr, PMF.map_comp]; rfl

/-- Calls that leave the host as it is are answers of a function. -/
theorem still_via {Q' : Type} {R' : Q' → Type} {k : (c : Q') → Prog Q R (R' c)} {a : (c : Q') → R' c} {o : Q' → Bool} {u : σ}
    (e : ∀ c, o c = false → lawWith h (k c) u = .pure (a c, u)) {p : Prog Q' R' α} (hp : p.Calls o 0) :
    lawWith h (p.via k) u = (fixed a p).map (·, u) := by
  induction p with
  | ret x => exact (PMF.pure_map (·, u) x).symm
  | draw l f ih =>
    show l.bind _ = (l.bind _).map _
    rw [PMF.map_bind]
    exact congrArg _ (funext fun b => ih b (hp b))
  | ask c f ih =>
    have hc : o c = false := by have := hp.1; cases h : o c <;> simp_all
    refine (lawWith_seq _ (k c) _ _).trans ?_
    rw [e c hc, PMF.pure_bind]
    exact ih _ (by simpa [hc] using hp.2 _)

theorem fixed_map {β : Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := by
  induction p with
  | ret x => exact (PMF.pure_map f x).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _

theorem fixed_leaves {P : α → Prop} (g : (z : Z) → V z) {p : Prog Z V α} (hp : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret x => intro a ha; rwa [(PMF.mem_support_pure_iff _ _).1 ha]
  | draw l k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (hp b) a hb
  | ask z k ih => exact ih _ (hp _)

end SeedEngine.Specified.Witness
