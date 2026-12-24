import Refine.Nunatak.Proof.RelationsSignerMath
/-! # The dealer's part of a signer's proof -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Shares)
open _root_.Nunatak.Engine.Adder (signerRel₁ signerRel₂ firstHalves firstCoeffs alphaBeta oneOf)
open Classical

variable {rels : ℕ → List (List Bit × Bit)} {F R words : ℕ}
/-- Writes on a pair of planes, as the loops that carry them apart. -/
theorem InWord.setF' {P₀ : nunatak.adder.Part} {A B : Planes} {w : ℕ} {dF dL : ℕ → Prop}
    (h : InWord rels F R words P₀ w dF dL ⟨A, B⟩) (hw : w < words) (p : Usize) (u : U64) (hp : p.val < F)
    (hu : ∀ t < 64, bit u.val t = tgtF rels (64 * w + t) p.val) (wu : Usize) (ew : wu.val = w) :
    adder.Planes.set A p wu u ⦃ Q => InWord rels F R words P₀ w (fun s => dF s ∨ s = p.val) dL ⟨Q, B⟩ ⦄ :=
  h.setF hw p u hp hu wu ew
theorem InWord.setL' {P₀ : nunatak.adder.Part} {A B : Planes} {w : ℕ} {dF dL : ℕ → Prop}
    (h : InWord rels F R words P₀ w dF dL ⟨A, B⟩) (hw : w < words) (p : Usize) (u : U64) (hp : p.val < R)
    (hu : ∀ t < 64, bit u.val t = tgtL rels (64 * w + t) p.val) (wu : Usize) (ew : wu.val = w) :
    adder.Planes.set B p wu u ⦃ Q => InWord rels F R words P₀ w dF (fun j => dL j ∨ j = p.val) ⟨A, Q⟩ ⦄ :=
  h.setL hw p u hp hu wu ew

variable {side : Side} {s : Shares} {L : ℕ → Local (shape side).n} {ε : Fin 2}
abbrev sRels (side : Side) (ε : Fin 2) (L : ℕ → Local (shape side).n) : ℕ → List (List Bit × Bit) :=
  fun c => signerRel₁ (shape side) ε (L c)
theorem products_signer (side : Side) (proof : adder.Proof) (hp : proof ≠ .Dealer) :
    products side proof = signerProducts (shape side) := by
  cases proof
  · exact absurd rfl hp
  all_goals rfl
theorem sRels_products (c : ℕ) : (sRels side ε L c).map (·.1.length) = signerProducts (shape side) :=
  signerRel₁_products (shape_bounds side).2.2.2 ε (L c)
theorem sF (side : Side) : (signerProducts (shape side)).sum = 7 + 2 * ((shape side).b - 4) + 3 * ((shape side).n - (shape side).b) :=
  signerProducts_sum (by have := shape_bounds side; omega) (by have := shape_bounds side; omega)
theorem sR (side : Side) : (signerProducts (shape side)).length = (shape side).n - 3 := by
  have := shape_bounds side; rw [signerProducts_length]; omega
theorem sTgtF {c j t : ℕ} {x : List Bit × Bit} (e : (sRels side ε L c)[j]? = some x) (ht : t < x.1.length) :
    tgtF (sRels side ε L) c (slotOf (signerProducts (shape side)) j t) = x.1[t] := by
  unfold tgtF; rw [← sRels_products (ε := ε) (L := L) c]; exact factorsOf_at _ e ht
theorem sTgtL {c j : ℕ} {x : List Bit × Bit} (e : (sRels side ε L c)[j]? = some x) :
    tgtL (sRels side ε L) c j = x.2 := constsOf_at _ e

theorem firstHalves_mono {n : ℕ} (L : Local n) (s : ℕ) (h1 : 1 ≤ s) (h2 : s < 8) :
    (firstHalves L 3)[s - 1]? = some (monoOf L s) := by
  interval_cases s <;> rfl
/-- The monomials of the first digit. -/
theorem monomials_spec {P₀ P : nunatak.adder.Part} {w : ℕ} (hw' : w < words) (wu : Usize) (ew : wu.val = w)
    (hS : HoldsLocal side words L s)
    (h : InWord (sRels side ε L) (signerProducts (shape side)).sum (signerProducts (shape side)).length words P₀ w
      (fun _ => False) (fun _ => False) P) :
    adder.signer_dealer_loop0_loop0 ⟨1#usize, 8#usize⟩ s.a.words s.a.data s.product s.mask s.masked P wu ⦃ Q =>
      InWord (sRels side ε L) (signerProducts (shape side)).sum (signerProducts (shape side)).length words P₀ w
        (· < 7) (fun _ => False) Q ⦄ := by
  have bd := shape_bounds side
  unfold adder.signer_dealer_loop0_loop0
  refine index_loop _ (fun k (Q : nunatak.adder.Part) => 1 ≤ k ∧ InWord (sRels side ε L) (signerProducts (shape side)).sum
    (signerProducts (shape side)).length words P₀ w (· < k - 1) (fun _ => False) Q) _ _ _ P (by simp)
    ⟨le_rfl, h.mono (fun _ => by simp) fun _ => Iff.rfl⟩ ?_ ?_
  · rintro i it it' Q hi e ⟨i1, hQ⟩
    have hi' : i.val < 8 := hi
    simp only [adder.signer_dealer_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    have ss : ({ a := { words := s.a.words, data := s.a.data }, product := s.product, mask := s.mask, masked := s.masked } : Shares) = s := rfl
    rw [ss]
    step with monomial_spec hS i wu (ew ▸ hw') as ⟨y, ey⟩
    step with hQ.setF hw' k y (by rw [sF side, ek]; omega) (fun t ht => by
      rw [ey t ht, ← ew, ek]
      have := sTgtF (side := side) (ε := ε) (L := L) (c := 64 * wu.val + t) (j := 0) (t := i.val - 1)
        (signerRel₁_first bd.2.2.2 ε _) (by simp [firstHalves_three]; omega)
      rw [slot_first] at this
      rw [this]
      exact (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (firstHalves_mono _ _ i1 hi'))).symm) wu ew as ⟨Q1, q1⟩
    refine ⟨_, rfl, ?_⟩
    first
      | exact ⟨by omega, q1.mono (fun x => by rw [ek]; omega) fun _ => Iff.rfl⟩
      | exact q1.mono (fun x => by rw [ek]; omega) fun _ => Iff.rfl
  · intro it it' Q e hQ
    simp only [adder.signer_dealer_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hQ.2.mono (fun x => by simp) fun _ => Iff.rfl⟩

/-- The bits that a signer's halves hold at word w. -/
theorem HoldsLocal.bits (hS : HoldsLocal side words L s) {w t : ℕ} (hw : w < words) (ht : t < 64) :
    (∀ i < (shape side).n, bit (wd s.a i w).val t = (L (64 * w + t)).a i) ∧
    ∀ i, 3 ≤ i → i < (shape side).b → bit (wd s.mask i w).val t = maskAt (L (64 * w + t)).half i ∧
      bit (wd s.masked i w).val t = prodAt (L (64 * w + t)).half i := by
  obtain ⟨-, -, -, -, h⟩ := hS
  obtain ⟨a, -, b⟩ := h (64 * w + t) (by omega)
  simp only [at_pair _ _ _ ht] at a b
  exact ⟨a, b⟩
theorem sStep {c q : ℕ} (hq : q < (shape side).b - 4) :
    tgtF (sRels side ε L) c (7 + 2 * q) = (L c).a (3 + q) ∧ tgtF (sRels side ε L) c (7 + 2 * q + 1) = maskAt (L c).half (3 + q) ∧
      tgtL (sRels side ε L) c (1 + q) = prodAt (L c).half (3 + q) + maskAt (L c).half (3 + q + 1) := by
  have e := signerRel₁_step (shape_bounds side).2.2.2 ε (L c) hq
  have a := sTgtF (side := side) (ε := ε) (L := L) (c := c) (t := 0) e (by simp)
  have b := sTgtF (side := side) (ε := ε) (L := L) (c := c) (t := 1) e (by simp)
  rw [slot_step hq] at a b
  exact ⟨a, b, sTgtL e⟩
theorem sTop {c q : ℕ} (hq : q < (shape side).n - (shape side).b) :
    tgtF (sRels side ε L) c (7 + 2 * ((shape side).b - 4) + 3 * q) = (L c).a ((shape side).b - 1) ∧
    tgtF (sRels side ε L) c (7 + 2 * ((shape side).b - 4) + 3 * q + 1) = maskAt (L c).half ((shape side).b - 1) ∧
    tgtF (sRels side ε L) c (7 + 2 * ((shape side).b - 4) + 3 * q + 2) = prodAt (L c).half ((shape side).b - 1) ∧
      tgtL (sRels side ε L) c (1 + ((shape side).b - 4) + q) = (L c).a ((shape side).b + q) := by
  have bd := shape_bounds side
  have e := signerRel₁_top bd.2.2.2 ε (L c) hq
  have a := sTgtF (side := side) (ε := ε) (L := L) (c := c) (t := 0) e (by simp)
  have b := sTgtF (side := side) (ε := ε) (L := L) (c := c) (t := 1) e (by simp)
  have d := sTgtF (side := side) (ε := ε) (L := L) (c := c) (t := 2) e (by simp)
  rw [slot_top (by omega) hq] at a b d
  exact ⟨a, b, d, sTgtL e⟩

/-- The binary steps at word w. -/
theorem signer_steps_spec {P₀ : nunatak.adder.Part} {A B : Planes} {w : ℕ} (hw' : w < words) (wu : Usize) (ew : wu.val = w)
    (hS : HoldsLocal side words L s)
    (h : InWord (sRels side ε L) (signerProducts (shape side)).sum (signerProducts (shape side)).length words P₀ w
      (· < 7) (· < 1) ⟨A, B⟩) (k : Usize) (ek : k.val = (shape side).b - 3) :
    adder.signer_dealer_loop0_loop1 ⟨1#usize, k⟩ s.a.words s.a.data s.mask s.masked A B wu ⦃ x y =>
      InWord (sRels side ε L) (signerProducts (shape side)).sum (signerProducts (shape side)).length words P₀ w
        (· < 7 + 2 * ((shape side).b - 4)) (· < (shape side).b - 3) ⟨x, y⟩ ⦄ := by
  have bd := shape_bounds side
  have f := sF side
  have r := sR side
  unfold adder.signer_dealer_loop0_loop1
  refine index_loop _ (fun j (Q : Planes × Planes) => 1 ≤ j ∧ InWord (sRels side ε L) (signerProducts (shape side)).sum
    (signerProducts (shape side)).length words P₀ w (· < 7 + 2 * (j - 1)) (· < j) ⟨Q.1, Q.2⟩) _ _ _ (A, B) (by simp; omega)
    ⟨le_rfl, h⟩ ?_ ?_
  · rintro j it it' ⟨X, Y⟩ hj e ⟨j1, hQ⟩
    have hj' : j.val < (shape side).b - 3 := ek ▸ hj
    have g (t : ℕ) := sStep (side := side) (ε := ε) (L := L) (c := 64 * w + t) (q := j.val - 1) (by omega)
    simp only [adder.signer_dealer_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with planes_get_spec (P := s.a) hS.1 i1 wu (by omega) (ew ▸ hw') as ⟨y1, f1⟩
    step with hQ.setF' hw' i4 y1 (by omega) (fun t ht => by
      rw [f1, ew, (hS.bits hw' ht).1 _ (by omega), show i4.val = 7 + 2 * (j.val - 1) by omega, (g t).1]
      congr 1; omega) wu ew as ⟨X1, q1⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step with planes_get_spec hS.2.2.1 i1 wu (by omega) (ew ▸ hw') as ⟨y2, f2⟩
    step with q1.setF' hw' i8 y2 (by omega) (fun t ht => by
      rw [f2, ew, ((hS.bits hw' ht).2 _ (by omega) (by omega)).1, show i8.val = 7 + 2 * (j.val - 1) + 1 by omega, (g t).2.1]
      congr 1; omega) wu ew as ⟨X2, q2⟩
    step with planes_get_spec hS.2.2.2.1 i1 wu (by omega) (ew ▸ hw') as ⟨y3, f3⟩
    step as ⟨i11, e11⟩
    step with planes_get_spec hS.2.2.1 i11 wu (by omega) (ew ▸ hw') as ⟨y4, f4⟩
    step as ⟨y5, f5⟩
    step with q2.setL' hw' j y5 (by omega) (fun t ht => by
      rw [f5, bit_xor, f3, f4, ew, ((hS.bits hw' ht).2 _ (by omega) (by omega)).2,
        ((hS.bits hw' ht).2 _ (by omega) (by omega)).1, show j.val = 1 + (j.val - 1) by omega, (g t).2.2]
      congr 2 <;> omega) wu ew as ⟨Y1, q3⟩
    refine ⟨(X2, Y1), rfl, ?_⟩
    first
      | exact ⟨by omega, q3.mono (fun x => by omega) fun x => by omega⟩
      | exact q3.mono (fun x => by omega) fun x => by omega
  · rintro it it' ⟨X, Y⟩ e hQ
    simp only [adder.signer_dealer_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hQ.2.mono (fun x => by omega) fun x => by omega⟩

/-- The top places at word w. -/
theorem signer_top_spec {P₀ : nunatak.adder.Part} {A B : Planes} {w : ℕ} (hw' : w < words) (wu : Usize) (ew : wu.val = w)
    (hS : HoldsLocal side words L s)
    (h : InWord (sRels side ε L) (signerProducts (shape side)).sum (signerProducts (shape side)).length words P₀ w
      (· < 7 + 2 * ((shape side).b - 4)) (· < (shape side).b - 3) ⟨A, B⟩) (k bu base : Usize)
    (ek : k.val = (shape side).n - (shape side).b) (eb : bu.val = (shape side).b) (ebase : base.val = 7 + 2 * ((shape side).b - 4)) :
    adder.signer_dealer_loop0_loop2 ⟨0#usize, k⟩ side s.a.words s.a.data s.mask s.masked bu A B wu base ⦃ x y =>
      InWord (sRels side ε L) (signerProducts (shape side)).sum (signerProducts (shape side)).length words P₀ w
        (· < (signerProducts (shape side)).sum) (· < (signerProducts (shape side)).length) ⟨x, y⟩ ⦄ := by
  have bd := shape_bounds side
  have f := sF side
  have r := sR side
  unfold adder.signer_dealer_loop0_loop2
  refine index_loop _ (fun j (Q : Planes × Planes) => InWord (sRels side ε L) (signerProducts (shape side)).sum
    (signerProducts (shape side)).length words P₀ w (· < 7 + 2 * ((shape side).b - 4) + 3 * j) (· < (shape side).b - 3 + j)
    ⟨Q.1, Q.2⟩) _ _ _ (A, B) (by simp) h ?_ ?_
  · rintro j it it' ⟨X, Y⟩ hj e hQ
    have hj' : j.val < (shape side).n - (shape side).b := ek ▸ hj
    have g (t : ℕ) := sTop (side := side) (ε := ε) (L := L) (c := 64 * w + t) hj'
    simp only [adder.signer_dealer_loop0_loop2.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with planes_get_spec (P := s.a) hS.1 i3 wu (by omega) (ew ▸ hw') as ⟨y1, f1⟩
    step with hQ.setF' hw' i2 y1 (by omega) (fun t ht => by
      rw [f1, ew, (hS.bits hw' ht).1 _ (by omega), show i2.val = 7 + 2 * ((shape side).b - 4) + 3 * j.val by omega, (g t).1]
      congr 1; omega) wu ew as ⟨X1, q1⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step with planes_get_spec hS.2.2.1 i8 wu (by omega) (ew ▸ hw') as ⟨y2, f2⟩
    step with q1.setF' hw' i7 y2 (by omega) (fun t ht => by
      rw [f2, ew, ((hS.bits hw' ht).2 _ (by omega) (by omega)).1,
        show i7.val = 7 + 2 * ((shape side).b - 4) + 3 * j.val + 1 by omega, (g t).2.1]
      congr 1; omega) wu ew as ⟨X2, q2⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    step with planes_get_spec hS.2.2.2.1 i13 wu (by omega) (ew ▸ hw') as ⟨y3, f3⟩
    step with q2.setF' hw' i12 y3 (by omega) (fun t ht => by
      rw [f3, ew, ((hS.bits hw' ht).2 _ (by omega) (by omega)).2,
        show i12.val = 7 + 2 * ((shape side).b - 4) + 3 * j.val + 2 by omega, (g t).2.2.1]
      congr 1; omega) wu ew as ⟨X3, q3⟩
    step with steps_shape as ⟨i15, e15⟩
    step as ⟨i16, e16⟩
    step as ⟨i17, e17⟩
    step with planes_get_spec (P := s.a) hS.1 i17 wu (by omega) (ew ▸ hw') as ⟨y4, f4⟩
    step with q3.setL' hw' i16 y4 (by omega) (fun t ht => by
      rw [f4, ew, (hS.bits hw' ht).1 _ (by omega), show i16.val = 1 + ((shape side).b - 4) + j.val by omega, (g t).2.2.2]
      congr 1; omega) wu ew as ⟨Y1, q4⟩
    exact ⟨(X3, Y1), rfl, q4.mono (fun x => by omega) fun x => by omega⟩
  · rintro it it' ⟨X, Y⟩ e hQ
    simp only [adder.signer_dealer_loop0_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hQ.mono (fun x => by omega) fun x => by omega⟩

theorem signer_dealer_spec (side : Side) (words : ℕ) (s : Shares) (L : ℕ → Local (shape side).n) (ε : Fin 2)
    (hw : words < 2 ^ 20) (hS : HoldsLocal side words L s) :
    adder.signer_dealer side s ⦃ P => IsPart P words fun c => signerRel₁ (shape side) ε (L c) ⦄ := by
  have bd := shape_bounds side
  have ew := hS.1.1
  have r := sR side
  unfold adder.signer_dealer
  step with precision_shape as ⟨bu, ebu⟩
  step with Part.new_spec side .First s.a.words (ew ▸ hw) as ⟨P, p1, p2, z1, z2⟩
  rw [products_signer side .First (by simp), ew] at p1 p2
  unfold adder.signer_dealer_loop0
  refine index_loop _ (fun k (Q : nunatak.adder.Part) => Done (sRels side ε L) (signerProducts (shape side)).sum
    (signerProducts (shape side)).length words k Q) _ _ _ P (by simp) (Done.start p1 p2 z1 z2) ?_ ?_
  · intro wu it it' Q hwu e hQ
    have hw' : wu.val < words := ew ▸ hwu
    simp only [adder.signer_dealer_loop0.body, e, bind_tc_ok]
    step with monomials_spec (P₀ := Q) hw' wu rfl hS (hQ.inWord hw') as ⟨Q1, q1⟩
    step with planes_get_spec hS.2.2.1 3#usize wu (by simp; omega) hw' as ⟨y, ey⟩
    step with q1.setL hw' 0#usize y (by simp; omega) (fun t ht => by
      rw [ey]
      exact ((hS.bits hw' ht).2 3 le_rfl (by omega)).1.trans
        (sTgtL (side := side) (ε := ε) (L := L) (signerRel₁_first bd.2.2.2 ε _)).symm) wu rfl as ⟨Y, q2⟩
    step with steps_shape as ⟨k, ek⟩
    step with signer_steps_spec hw' wu rfl hS (q2.mono (fun _ => Iff.rfl) fun x => by simp) k ek as ⟨X1, Y1, q3⟩
    step with steps_shape as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨base, ebase⟩
    step with top_shape as ⟨i5, e5⟩
    step with signer_top_spec hw' wu rfl hS q3 i5 bu base e5 ebu (by omega) as ⟨X2, Y2, q4⟩
    refine ⟨_, rfl, InWord.done hQ hw' (q4.all (fun c x hx => ?_) (fun c j hj => ?_))⟩
    · exact factorsOf_beyond _ (by rw [sRels_products]; exact hx)
    · exact constsOf_beyond _ (by rw [← List.length_map (·.1.length), sRels_products]; exact hj)
  · intro it it' Q e hQ
    simp only [adder.signer_dealer_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, (ew ▸ hQ).isPart ?_ ?_⟩
    · rw [factorsOf_length, sRels_products]
    · rw [← List.length_map (·.1.length), sRels_products]

end Refine.Nunatak
