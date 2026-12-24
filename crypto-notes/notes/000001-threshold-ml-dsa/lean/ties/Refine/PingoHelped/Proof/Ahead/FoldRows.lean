import Refine.PingoHelped.Proof.Ahead.FoldBasis
import Refine.PingoHelped.Proof.Ahead.FoldCheck
/-! # Helpers ahead: rows, the first part and the folded claim -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead field ControlFlow
open Folding (Triple)
open Refine.Pingo.Cl (V push_is small_is signed_is neg_is grow)

theorem places_spec : fold.PLACES ⦃ r => r.val = 436 ⦄ ∧ fold.BITS ⦃ r => r.val = 421 ⦄ := by
  have : params.DIM.val = 257 := by simp [params.DIM]
  have : params.KAPPA.val = 128 := by simp [params.KAPPA]
  have : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  have := @usize_big
  have b : fold.BITS ⦃ r => r.val = 421 ⦄ := by
    unfold fold.BITS
    step as ⟨a, _⟩; step as ⟨b, _⟩; step as ⟨c, _⟩; step as ⟨d, _⟩; omega
  refine ⟨?_, b⟩
  unfold fold.PLACES
  step with b as ⟨a, _⟩; step as ⟨c, _⟩; step as ⟨d, _⟩; omega

theorem place_spec' (r c : Usize) (hr : r.val < 29) (hc : c.val < 16) : fold.place r c ⦃ o => ∀ V : ℕ → F,
    cell V (16 * r.val + c.val) = o.elim 0 (V ·.val) ∧ ∀ a ∈ o, a.val < 436 ⦄ := by
  have : params.DIM.val = 257 := by simp [params.DIM]
  have : fold.ROWS_OF_A.val = 17 := by simp [fold.ROWS_OF_A]
  have := wide16; have := @usize_big
  unfold fold.place cell
  step as ⟨i, hi⟩
  rw [wide16] at hi
  step as ⟨a, ha⟩
  split <;> rename_i c1 <;> simp only [UScalar.lt_equiv] at c1
  · split <;> rename_i c2 <;> simp only [UScalar.lt_equiv] at c2
    · exact (spec_ok _).2 fun V => ⟨by rw [if_pos (by omega)]; simp [ha, hi], by simp; omega⟩
    · exact (spec_ok _).2 fun V => ⟨by rw [if_neg (by omega), if_neg (by omega)]; rfl, by simp⟩
  have m : fold.WIDE * fold.ROWS_OF_A ⦃ x => x.val = 272 ⦄ := by step as ⟨x, hx⟩; simp_all
  step with m as ⟨i1, h1⟩
  step as ⟨i2, h2, _⟩
  step as ⟨i3, h3⟩
  step with places_spec.1 as ⟨i4, h4⟩
  split <;> rename_i c2 <;> simp only [UScalar.lt_equiv] at c2
  · step with m as ⟨i5, h5⟩
    step as ⟨i6, h6, _⟩
    step as ⟨i7, h7⟩
    exact fun V => ⟨by rw [if_neg (by omega), if_pos (by omega)]; exact congrArg _ (by omega), by simp; omega⟩
  · exact (spec_ok _).2 fun V => ⟨by rw [if_neg (by omega), if_neg (by omega)]; rfl, by simp⟩

theorem rows_spec {v w : V} {X} {ζ : F} (hv : Upto v.val 437 X) (hw : Upto w.val 47 fun i => (basis i).eval ζ) :
    fold.rows (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref w) ⦃ r => Holds r.val ((range 29).map (rowAt X ζ)) ⦄ := by
  have n : fold.ROWS.val = 29 := by simp [fold.ROWS]
  have uv : Upto (alloc.vec.Vec.deref v).val 437 X := by rwa [deref_val]
  have uw : Upto (alloc.vec.Vec.deref w).val 47 fun i => (basis i).eval ζ := by rwa [deref_val]
  unfold fold.rows fold.rows_loop0
  refine index_loop _ (fun k (x : V) => Holds x.val ([] ++ (range k).map (rowAt X ζ))) _ _ _ _ (by simp) (by simp [Holds, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro r it it' x hr e hx
    rw [n] at hr
    simp only [fold.rows_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun s => Is s (rowAt X ζ r.val)) ?_ fun s hs => ?_
    · unfold fold.rows_loop0_loop0
      refine index_loop _ (fun k s => Is s (∑ i ∈ Finset.range k, (basis i).eval ζ * cell X (16 * r.val + i))) _ _ _ _ (by simp) zero_is ?_ ?_
      · intro c jt jt' s hc e hs
        rw [wide16] at hc
        simp only [fold.rows_loop0_loop0.body, e, bind_tc_ok]
        step with place_spec' r c hr hc as ⟨o, ho⟩
        obtain ⟨h1, h2⟩ := ho X
        rcases o with _ | a
        · exact (spec_ok _).2 ⟨_, rfl, hs.congr (by rw [Finset.sum_range_succ, h1]; simp)⟩
        have := h2 a rfl
        step with uw.slice c (by omega) as ⟨f, hf⟩
        step with uv.slice a (by omega) as ⟨f1, hf1⟩
        step with mul_is hf hf1 as ⟨f2, hf2⟩
        step with add_is hs hf2 as ⟨s1, hs1⟩
        exact ⟨_, rfl, hs1.congr (by rw [Finset.sum_range_succ, h1]; rfl)⟩
      · intro jt jt' s e hs
        simp only [fold.rows_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [wide16] at hs⟩
    step with push_is hx (by simp; omega) hs as ⟨y, hy⟩
    exact ⟨_, rfl, grow _ (rowAt X ζ) _ ▸ hy⟩
  · intro it it' x e hx
    simp only [fold.rows_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ hx⟩

theorem values_any {b} (hb : IsBasis b) {c t} (hc : IsClaim c t) (m : Slice Fe) {μ} (hm : Holds m.val μ) (hl : 30 ≤ μ.length) :
    fold.Basis.values b c m ⦃ y => Holds y.val (firstPart t μ) ⦄ := by
  obtain ⟨-, -, ux, uy, -⟩ := spans_of hc
  have := wide16; have := points30
  have n : fold.ROWS.val = 29 := by simp [fold.ROWS]
  unfold fold.Basis.values fold.Basis.values_loop0
  set G := fun k => ∑ r ∈ Finset.range 29, rowAt t.X (sentPoint k) r * rowAt t.Y (sentPoint k) r - μ[k]!
  refine index_loop _ (fun k (x : V) => Holds x.val ([] ++ (range k).map G)) _ _ _ _ (by simp) (by simp [Holds, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro j it it' x hj e hx
    simp only [fold.Basis.values_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha, _⟩
    step with sent_spec j a (by omega) (by omega) as ⟨m1, hm1⟩
    simp only [lift, bind_tc_ok]
    step with small_is _ _ ((cast64 m1).trans hm1) as ⟨f, hf⟩
    step with powers_spec hf as ⟨v, hv⟩
    step with at_point hb hv as ⟨w, hw⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, bind_tc_ok]
    step with rows_spec ux hw as ⟨p, hp⟩
    step with rows_spec uy hw as ⟨q, hq⟩
    have up := (holds_upto hp).2
    have uq := (holds_upto hq).2
    refine spec_bind (Pₘ := fun s => Is s (∑ r ∈ Finset.range 29, rowAt t.X (sentPoint j.val) r * rowAt t.Y (sentPoint j.val) r)) ?_ fun s hs => ?_
    · unfold fold.Basis.values_loop0_loop0
      refine index_loop _ (fun k s => Is s (∑ r ∈ Finset.range k, rowAt t.X (sentPoint j.val) r * rowAt t.Y (sentPoint j.val) r)) _ _ _ _ (by simp) zero_is ?_ ?_
      · intro r jt jt' s hr e hs
        simp only [fold.Basis.values_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
        step with up.read r (by omega) as ⟨g, hg⟩
        step with uq.read r (by omega) as ⟨g1, hg1⟩
        step with mul_is hg hg1 as ⟨g2, hg2⟩
        step with add_is hs hg2 as ⟨s1, hs1⟩
        exact ⟨_, rfl, hs1.congr (Finset.sum_range_succ _ _).symm⟩
      · intro jt jt' s e hs
        simp only [fold.Basis.values_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, n ▸ hs⟩
    step with hm.upto.slice j (by omega) as ⟨f1, hf1⟩
    step with sub_is hs hf1 as ⟨f2, hf2⟩
    step as ⟨f3, hf3⟩
    step with push_is hx (by simp; omega) (hf3 ▸ hf2) as ⟨y, hy⟩
    exact ⟨_, rfl, grow _ G _ ▸ hy⟩
  · intro it it' x e hx
    simp only [fold.Basis.values_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [points30] at hx⟩

theorem folded_spec {c t} (hc : IsClaim c t) {w : V} {ζ : F} (hw : Upto w.val 47 fun i => (basis i).eval ζ) :
    fold.Basis.folded c (alloc.vec.Vec.deref w) ⦃ r => Spans r ⟨foldedX t ζ, foldedY t ζ, 0⟩ 30 ⦄ := by
  obtain ⟨-, -, ux, uy, -⟩ := spans_of hc
  unfold fold.Basis.folded
  step with rows_spec ux hw as ⟨p, hp⟩
  step with rows_spec uy hw as ⟨q, hq⟩
  step with places_spec.1 as ⟨i, hi⟩
  step with ux.read i (by omega) as ⟨f, hf⟩
  step with push_is hp (by simp) hf as ⟨p1, hp1⟩
  step with push_is hq (by simp) zero_is as ⟨q1, hq1⟩
  have e (G : ℕ → F) (R : ℕ → F) (a : F) (h : ∀ i < 29, G i = R i) (h' : G 29 = a) : (range 29).map R ++ [a] = (range 30).map G := by
    rw [List.range_succ (n := 29), List.map_append, List.map_congr_left fun i hi => h i (List.mem_range.1 hi), ← h']; rfl
  rw [e (foldedX t ζ) _ _ (fun i hi => if_pos hi) (by simp [foldedX, hi])] at hp1
  rw [e (foldedY t ζ) _ _ (fun i hi => if_pos hi) (by simp [foldedY])] at hq1
  exact ⟨(holds_upto hp1).1, (holds_upto hq1).1, (holds_upto hp1).2, (holds_upto hq1).2, zero_is, fun i hi =>
    ⟨by simp only [foldedX]; rw [if_neg (by omega), if_neg (by omega)], if_neg (by omega)⟩⟩

end Refine.PingoHelped.Ahead
