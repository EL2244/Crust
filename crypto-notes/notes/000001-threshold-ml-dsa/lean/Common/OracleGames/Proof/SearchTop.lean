import Common.OracleGames.Statement.Search
import Common.OracleGames.Proof.SearchBase
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The bound on Search for programs with n calls -/
noncomputable section
namespace Common.Search
open Classical Function
open scoped ENNReal
variable {W X Z α : Type} {Y : X → Type} {V : Z → Type} (ν : (c : Z ⊕ X) → PMF (Both V Y c))

theorem noDraw_others {p : Prog Z V α} (h : NoDraw p) : NoDraw (others (Y := Y) p) := by
  induction p with
  | ret a => trivial
  | draw q k _ => exact h.elim
  | ask z k ih => exact fun v => ih v (h v)
theorem leaves_others {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : Leaves P (others (Y := Y) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
/-- Reading other oracles draws no value of the oracle itself. -/
theorem others_keeps (p : Prog Z V α) : ∀ (T : Tab (Both V Y)), ∀ r ∈ (lazyT ν (others p) T).support, ∀ x,
    r.2 (.inr x) = T (.inr x) := by
  induction p with
  | ret a =>
    intro T r hr x
    have : r = (a, T) := by simpa using (show r ∈ (PMF.pure (a, T)).support from hr)
    rw [this]
  | draw q k ih =>
    intro T r hr x
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 (show r ∈ (q.bind fun b => lazyT ν (others (k b)) T).support from hr)
    exact ih b T r hb x
  | ask z k ih =>
    intro T r hr x
    change r ∈ (lazyT ν (.ask (.inl z) fun v => others (k v)) T).support at hr
    cases h : T (.inl z) with
    | some v => rw [lazyT_ask_some _ h] at hr; exact ih v T r hr x
    | none =>
      rw [lazyT_ask_none _ h, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr
      rw [ih v _ r hv x, upd_ne (by simp)]
variable (rare : (x : X) → Prog Z V (Set (Y x)))
/-- The table fixes the rare set of each drawn point, and the point's value lies outside it. -/
def Good (T : Tab (Both V Y)) : Prop := ∀ x y, T (.inr x) = some y →
  ∃ A, y ∉ A ∧ ∀ T', Ext T T' → lazyT ν (others (rare x)) T' = .pure (A, T')
variable {ν rare} in
theorem Good.ext {T T' : Tab (Both V Y)} (h : Good ν rare T) (e : Ext T T') {x y} (hx : T (.inr x) = some y) :
    ∃ A, y ∉ A ∧ ∀ T'', Ext T' T'' → lazyT ν (others (rare x)) T'' = .pure (A, T'') :=
  (h x y hx).imp fun _ hA => ⟨hA.1, fun T'' e' => hA.2 T'' (e.trans e')⟩
/-- The last test. -/
def test (l : List ((x : X) × Y x)) : Prog (Z ⊕ X) (Both V Y) Bool :=
  l.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> others (rare y.1)
theorem test_good {T : Tab (Both V Y)} (h : Good ν rare T) (l : List ((x : X) × Y x))
    (hl : ∀ a ∈ l, T (.inr a.1) = some a.2) : lazy ν (test rare l) T = .pure false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨A, hA, e⟩ := h a.1 a.2 (hl a (by simp))
    rw [test, List.anyM, lazy_bind, lazyT_map, e T (Ext.refl T), PMF.pure_map, PMF.pure_bind, decide_eq_false hA]
    exact ih fun b hb => hl b (by simp [hb])
theorem core (ε : ℝ≥0∞) (hn : ∀ x, NoDraw (rare x))
    (hr : ∀ x, Leaves (fun A => (ν (.inr x)).toOuterMeasure A ≤ ε) (rare x))
    (p : Prog (Call Z X) (Call.Reply V Y) Unit) : ∀ m : ℕ, Law.Calls (fun c => !c matches .other _) p m →
    ∀ l T, Good ν rare T → (∀ a ∈ l, T (.inr a.1) = some a.2) →
    lazy ν ((p.serve answer l).bind fun r => test rare r.2) T true ≤ m * ε := by
  have main (x : X) (K : Y x → Prog (Z ⊕ X) (Both V Y) Bool) (m : ℕ) (T : Tab (Both V Y)) (hT : Good ν rare T)
      (hK : ∀ y T', Good ν rare T' → Ext T T' → T' (.inr x) = some y → lazy ν (K y) T' true ≤ m * ε) :
      lazy ν (.ask (.inr x) K) T true ≤ (m + 1 : ℕ) * ε := by
    rw [Nat.cast_succ, add_mul, one_mul]
    cases h : T (.inr x) with
    | some y => rw [lazy_ask_some _ h]; exact le_add_right (hK y T hT (Ext.refl T) h)
    | none =>
      rw [← extraT (others (rare x)), PMF.bind_apply]
      refine mean_le_of_support _ _ _ fun r hr' => ?_
      have keep := others_keeps ν (rare x) T r hr'
      have h' : r.2 (.inr x) = none := (keep x).trans h
      rw [lazy_ask_none _ h', PMF.bind_apply, add_comm]
      refine (mean_le_add (ν (.inr x)) _ (fun y => if y ∈ r.1 then 1 else 0) _ fun y _ => ?_).trans
        (add_le_add_left ((mean_ite _ (· ∈ r.1)).trans_le (leaves_of_path (leaves_others (hr x)) r hr')) _)
      split_ifs with hy
      · exact le_add_right (PMF.coe_le_one ..)
      · have e1 := ext_update h' y
        have e := (grows _ _ r hr').trans e1
        rw [zero_add]
        refine hK y _ (fun a b hab => ?_) e (upd_self ..)
        by_cases ea : a = x
        · subst ea
          rw [upd_self] at hab; cases hab
          exact ⟨r.1, hy, fun T' e' => again (noDraw_others (hn a)) hr' (e1.trans e')⟩
        · rw [upd_ne (by simpa using ea), keep] at hab
          exact hT.ext e hab
  induction p with
  | ret u =>
    intro m _ l T hT hl
    change lazy ν (test rare l) T true ≤ _
    simp [test_good ν rare hT l hl]
  | draw q k ih =>
    intro m hm l T hT hl
    change (q.bind _) true ≤ _
    rw [PMF.bind_apply]
    exact mean_le_of_support _ _ _ fun b hb => ih b m (hm b hb) l T hT hl
  | ask c k ih =>
    intro m hm l T hT hl
    cases c with
    | other z =>
      change lazy ν (.ask (.inl z) _) T true ≤ _
      cases h : T (.inl z) with
      | some v => rw [lazy_ask_some _ h]; exact ih v m (hm.2 v) l T hT hl
      | none =>
        rw [lazy_ask_none _ h, PMF.bind_apply]
        refine mean_le_of_support _ _ _ fun v _ => ih v m (hm.2 v) l _ (fun a b hab => ?_) fun a ha => ext_update h v _ _ (hl a ha)
        rw [upd_ne (by simp)] at hab
        exact hT.ext (ext_update h v) hab
    | ask x =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hm.1; simp at this; omega⟩
      exact main x _ m T hT fun y T' hT' e _ => ih y m (hm.2 y) l T' hT' fun a ha => e _ _ (hl a ha)
    | look x =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hm.1; simp at this; omega⟩
      exact main x _ m T hT fun y T' hT' e hy => ih y m (hm.2 y) (⟨x, y⟩ :: l) T' hT'
        (List.forall_mem_cons.2 ⟨hy, fun a ha => e _ _ (hl a ha)⟩)
theorem counted : Counted := by
  intro W X Z Y V Γ ε P n hΓ hP
  change (Γ.ω.bind _) true ≤ _
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (core _ (Γ.rare w) (ε w) (fun x => (hΓ w x).1) (fun x => (hΓ w x).2) (P w) n (hP w) [] _
    (fun _ _ h => by cases h) (by simp)) _
end Common.Search
