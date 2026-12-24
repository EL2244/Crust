import Gyre.Async.Proof.Model.HidingKing
import Gyre.Async.Proof.Model.HidingPack
import Gyre.Async.Proof.Model.HidingShare
import Gyre.Async.Statement.Model.Kings

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def padsOf (c : Ctx K A P) (s : Sid P A) (st : Step) (key : ℕ → ℕ → A) (v i l : ℕ) : A :=
  c.strm s 1 i l (key i l) (.part st v)

theorem pads_split (p : ℕ → ℕ → A) (h : ℕ) : ∀ G : List ℕ,
    ((G.filter fun l => decide (l ≠ h)).map fun l =>
        if h = min h l then p (min h l) (max h l) else - p (min h l) (max h l)).sum =
      ((G.filter fun l => h < l).map fun l => p h l).sum - ((G.filter fun l => l < h).map fun l => p l h).sum
  | [] => by simp
  | l :: G => by
    have ih := pads_split p h G
    rcases lt_trichotomy h l with hl | rfl | hl
    · simp only [List.filter_cons, decide_eq_true_eq, Nat.ne_of_gt hl, ne_eq, not_false_eq_true, if_true, hl,
        not_lt.2 hl.le, if_false, List.map_cons, List.sum_cons, min_eq_left hl.le, max_eq_right hl.le]
      rw [ih]
      abel
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, lt_self_iff_false, Bool.false_eq_true,
        if_false]
      exact ih
    · have hne : h ≠ l := Nat.ne_of_gt hl
      simp only [List.filter_cons, decide_eq_true_eq, ne_eq, Nat.ne_of_lt hl, not_false_eq_true, if_true,
        not_lt.2 hl.le, hl, if_false, List.map_cons, List.sum_cons, min_eq_right hl.le, max_eq_left hl.le, hne]
      rw [ih]
      abel

theorem partVals_eq (c : Ctx K A P) (s : Sid P A) (st : Step) (ds : List ℕ) (k h : ℕ) (X : ℕ → List A)
    (key : ℕ → ℕ → A) :
    c.partVals Faults.none s st ds k h (X h) key = (kingVals ds (X h).length k).map fun v =>
      part (groupOf s.f ds k) (fun h' => c.I.w (groupOf s.f ds k) h' 0 • (X h').getD v 0) (padsOf c s st key v) h := by
  refine List.map_congr_left fun v _ => ?_
  have e := pads_split (padsOf c s st key v) h (groupOf s.f ds k)
  simp only [padsOf] at e
  simp only [Faults.none, Bool.false_eq_true, if_false, padPairs, groupIn, Ctx.padAt, padUse, Bool.false_or,
    decide_eq_true_eq, List.map_map, Function.comp_def, part, padsOf]
  rw [e, add_sub_assoc]

theorem chkPoint_eq (c : Ctx K A P) (s : Sid P A) (η : Shape) (st : Step) (dg : Digest P A) (xs : ℕ → List A)
    (x : ℕ → Wire → A) (j : ℕ) :
    c.chkPoint s η st j dg (xs j) (x j) =
      check s.f (fun j => weighted (c.digestW dg) (xs j)) (fun i j => x j (c.circ.nu s η st i)) j := by
  simp only [Ctx.chkPoint, check, sum_range']
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm 1 i, nsmul_eq_mul, Nat.cast_pow]

theorem check_hidden_in {V : Type} [AddCommGroup V] [Module K V] (I : Nodes K) {C : List ℕ} (hC : Positions I.N C) {f : ℕ}
    (hf : C.length = f) (hN : 2 * f ≤ I.N) (M : Submodule K V) (δ : ℕ → V) (hM : ∀ j, δ j ∈ M)
    (hδ : IsPoly K (2 * f) δ) (hδ0 : δ 0 = 0) (hδC : ∀ c ∈ C, δ c = 0) :
    ∃ ζ : ℕ → ℕ → V, (∀ i j, ζ i j ∈ M) ∧ (∀ i, IsPoly K f (ζ i)) ∧ (∀ i, ∀ c ∈ C, ζ i c = 0) ∧
      ∀ (p : ℕ → V) (ν : ℕ → ℕ → V) (j : ℕ), check f (p + δ) (ν + ζ) j = check f p ν j := by
  obtain ⟨ζ, h1, h2, h3⟩ := check_hidden I hC hf (fun j => (⟨δ j, hM j⟩ : M)) (isPoly_inside I M hN hδ hM)
    (Subtype.ext hδ0) fun c hc => Subtype.ext (hδC c hc)
  refine ⟨fun i j => ζ i j, fun i j => (ζ i j).2, fun i => (h1 i).map M.subtype,
    fun i c hc => congrArg Subtype.val (h2 i c hc), fun p ν j => ?_⟩
  have e : δ j + ∑ i ∈ Finset.range f, (j ^ (i + 1)) • (ζ (i + 1) j : V) = 0 := by
    simpa [check] using congrArg Subtype.val (h3 0 0 j)
  simp only [check, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  rw [add_add_add_comm, e, add_zero]

end Gyre.Async.Hiding
