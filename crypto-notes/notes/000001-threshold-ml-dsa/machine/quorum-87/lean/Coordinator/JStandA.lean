import Honest.BEnd
import Honest.FAlgA
import Model.PH.ShutA
/-! Algebra for the outcome: products on shares, tests, and offsets. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical E2E.PB E2E.PB.Alg Sig.Assemble
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem u_congr {o o' : Sec} (st : Nat → FP) (a : Nat) (h : ∀ m, m < 4488 → o.p (base a + m) = o'.p (base a + m)) :
    uShare o st a = uShare o' st a := by
  unfold uShare
  refine congr (congrArg HAdd.hAdd (unslot_congr fun k hk => ?_)) (Sig.sumTo_congr fun i hi => ?_)
  · rw [Nat.add_assoc]; exact h _ (by omega)
  · rw [show polyP o.p (base a) i = polyP o'.p (base a) i from ofCoeffs_congr fun j hj => by rw [Nat.add_assoc]; exact h _ (by omega)]
attribute [local irreducible] uShare
theorem u_lc (o o' b : Sec) (α : FP) (h : ∀ n, o'.p n = o.p n + b.p n * α) (st a t) :
    (uShare o' st a).coeff t = (uShare o st a).coeff t + (uShare b st a).coeff t * α := by
  rw [u_congr (o' := lc o b α 0) st a fun _ _ => h _, uShare_lc, cf_lc]
theorem u_horner (c : Nat → Sec) (x y st a t m) :
    (uShare (horner c x y m) st a).coeff t = MM.lsum (List.range m) fun r => (uShare (c r) st a).coeff t * x ^ r := by
  induction m with
  | zero =>
    have := u_lc .zero .zero .zero 1 (fun n => by simp only [Sec.zero]; grind) st a t
    show (uShare .zero st a).coeff t = 0
    grind
  | succ m ih => rw [lsum_range_succ, ← ih]; exact u_lc _ _ _ _ (fun _ => rfl) ..
theorem u_fit {f : Nat} {H : List Place} {o : Place → Sec} {a : Sec} (ho : FitS f H o a) (st x t) :
    Fit ptP f H (fun j => (uShare (o j) st x).coeff t) ((uShare a st x).coeff t) := by
  obtain ⟨u, c1, c2⟩ := FitS.coeffs ho
  refine ⟨_, IsPoly.of_coeffs (f + 1) fun r => (uShare (u r) st x).coeff t, fun j hj => ?_, ?_⟩
  · simp only []; rw [c1 j hj]; exact u_horner ..
  · rw [c2]; exact (u_horner u 0 0 ..).symm
theorem tests_congr {A : Mat} {k k' : Key} (e : k.pk = k'.pk) {wt κ c} {z z' : Nat → Fq} (h : ∀ n, n < 1792 → z n = z' n)
    (t : Hon.Tests A k wt κ c z) : Hon.Tests A k' wt κ c z' := by
  have e1 : ∀ l, l < 7 → zOf (polyQ z 0) (fun _ => 0) κ l = zOf (polyQ z' 0) (fun _ => 0) κ l := fun l hl => funext fun j => by
    unfold zOf
    rw [show polyQ z 0 l = polyQ z' 0 l from ofCoeffs_congr fun j hj => h _ (by omega)]
  have e2 : ∀ i, i < 8 → (ofInts fun j => k.t1 i j) = ofInts fun j => k'.t1 i j := fun i hi => by
    rw [← (Orc.pk_facts k).2.2 i hi, e, (Orc.pk_facts k').2.2 i hi]
  unfold Hon.Tests at t ⊢
  generalize zOf (polyQ z 0) (fun _ => 0) κ = u at *
  generalize zOf (polyQ z' 0) (fun _ => 0) κ = u' at *
  have a : ∀ i, i < 8 → approx A (fun i => ofInts fun j => k.t1 i j) (toq c) u i = approx A (fun i => ofInts fun j => k'.t1 i j) (toq c) u' i := fun i hi => by
    unfold approx matVec
    dsimp only
    rw [e2 i hi, Sig.sumTo_congr fun l hl => by rw [e1 l hl]]
  have g : ∀ w i, i < 8 → hOf A (fun i => ofInts fun j => k.t1 i j) (toq c) u w i = hOf A (fun i => ofInts fun j => k'.t1 i j) (toq c) u' w i :=
    fun w i hi => funext fun j => by unfold hOf; rw [a i hi]
  refine ⟨fun l hl => e1 l hl ▸ t.1 l hl, by rw [← Hon.asm_weight (g _)]; exact t.2.1, fun i hi j hj => ?_⟩
  have := t.2.2 i hi j hj
  unfold useHints at this ⊢
  rwa [← g _ i hi, ← a i hi]
theorem find_idx {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (y : β) {p : α → Bool} (hp : ∀ a, p a = true ↔ f a = y) {κ : α} :
    ∀ l : List α, l[(l.map f).idxOf y]? = some κ → l.find? p = some κ
  | [], h => by cases h
  | a :: l, h => by
    rw [List.map_cons, List.idxOf_cons] at h
    by_cases e : f a = y
    · rw [beq_iff_eq.2 e] at h
      rw [List.find?_cons_of_pos ((hp a).2 e)]; exact h
    · rw [beq_false_of_ne e] at h
      rw [List.find?_cons_of_neg fun z => e ((hp a).1 z)]; exact find_idx f y hp l h
theorem flat_at {α : Type} (z : α) {u : α × α} : ∀ (l : List (α × α)) (g : Nat), l[g / 2]? = some u →
    (flatP l).getD g z = if g % 2 = 0 then u.1 else u.2
  | _ :: _, 0, h | _ :: _, 1, h => by cases h; rfl
  | p :: l, g + 2, h => by
    rw [show (g + 2) / 2 = g / 2 + 1 by omega] at h
    rw [Nat.add_mod_right]
    exact flat_at z l g h
theorem mapM_eq {α β : Type} (f : α → Option β) : ∀ l : List α, l.mapM f = (l.map f).mapM id
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapM_eq f l]; rfl
theorem zip_tab {α : Type} (n : Nat) (f : Nat → α) : (tab n f).zipIdx = (List.range n).map fun j => (f j, j) :=
  List.ext_getElem (by simp [tab]) fun i h1 h2 => by simp [tab]
end Threshold.Moulin.Out
