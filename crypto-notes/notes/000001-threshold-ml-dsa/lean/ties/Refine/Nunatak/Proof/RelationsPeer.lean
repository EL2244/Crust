import Refine.Nunatak.Proof.RelationsSigner
/-! # The other signer's part of a signer's proof -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Shares)
open _root_.Nunatak.Engine.Adder (signerRel₂ firstCoeffs alphaBeta oneOf)
open Classical

variable {side : Side} {words : ℕ} {first : Bool} {r opened received : Planes} {R : ℕ → ℕ}
/-- The relations of a signer's proof at each coordinate, as the other signer holds them. -/
abbrev pRels (side : Side) (first : Bool) (R : ℕ → ℕ) (opened received : Planes) : ℕ → List (List Bit × Bit) :=
  fun c => signerRel₂ (shape side) (signerOf first) (bit (R c)) (byPlace opened c) (byPlace received c)
/-- The relation inside word w for these relations. -/
abbrev PeerIn (side : Side) (first : Bool) (R : ℕ → ℕ) (opened received : Planes) (words : ℕ) :=
  InWord (pRels side first R opened received) (signerProducts (shape side)).sum (signerProducts (shape side)).length words
theorem pRels_products (c : ℕ) : (pRels side first R opened received c).map (·.1.length) = signerProducts (shape side) :=
  signerRel₂_products (shape_bounds side).2.2.2 _ _ _ _
theorem pTgtF {c j t : ℕ} {x : List Bit × Bit} (e : (pRels side first R opened received c)[j]? = some x) (ht : t < x.1.length) :
    tgtF (pRels side first R opened received) c (slotOf (signerProducts (shape side)) j t) = x.1[t] := by
  unfold tgtF
  rw [← pRels_products (first := first) (R := R) (opened := opened) (received := received) c]
  exact factorsOf_at _ e ht
theorem coefOf_congr {u v : ℕ → Bit} (h : ∀ j < 3, u j = v j) (s k : ℕ) : coefOf u s k = coefOf v s k := by
  unfold coefOf spells
  refine Finset.sum_congr rfl fun rho _ => congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_)
  rw [h j (Finset.mem_range.1 hj)]
theorem firstCoeffs_coef (u : ℕ → Bit) (s : ℕ) (h1 : 1 ≤ s) (h2 : s < 8) : (firstCoeffs u 3)[s - 1]? = some (coefOf u s 8) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := coef_table u
  rw [firstCoeffs_three]
  interval_cases s <;> simp only [a1, a2, a3, a4, a5, a6, a7] <;> rfl
theorem peer_first {c s : ℕ} (h1 : 1 ≤ s) (h2 : s < 8) :
    tgtF (pRels side first R opened received) c (s - 1) = coefOf (bit (R c)) s 8 := by
  have := pTgtF (side := side) (first := first) (R := R) (opened := opened) (received := received) (c := c) (j := 0) (t := s - 1)
    (signerRel₂_first (shape_bounds side).2.2.2 _ _ _ _) (by simp [firstCoeffs_three]; omega)
  rw [slot_first] at this
  exact this.trans (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (firstCoeffs_coef _ _ h1 h2)))
theorem peer_const {c : ℕ} : tgtL (pRels side first R opened received) c 0 = byPlace received c 3 :=
  constsOf_at _ (signerRel₂_first (shape_bounds side).2.2.2 _ _ _ _)
theorem peer_step {c q : ℕ} (hq : q < (shape side).b - 4) :
    tgtF (pRels side first R opened received) c (7 + 2 * q) = bit (R c) (3 + q) + byPlace opened c (3 + q) ∧
    tgtF (pRels side first R opened received) c (7 + 2 * q + 1) = bit (R c) (3 + q) ∧
    tgtL (pRels side first R opened received) c (1 + q) = byPlace received c (3 + q + 1) +
      oneOf (signerOf first) * (bit (R c) (3 + q) * byPlace opened c (3 + q)) := by
  have e := signerRel₂_step (shape_bounds side).2.2.2 (signerOf first) (bit (R c)) (byPlace opened c) (byPlace received c) hq
  have a := pTgtF (side := side) (first := first) (R := R) (opened := opened) (received := received) e (t := 0) (by simp)
  have b := pTgtF (side := side) (first := first) (R := R) (opened := opened) (received := received) e (t := 1) (by simp)
  rw [slot_step hq] at a b
  exact ⟨a, b, constsOf_at _ e⟩
theorem peer_top {c q : ℕ} (hq : q < (shape side).n - (shape side).b) :
    let ab := alphaBeta (shape side) (bit (R c)) (byPlace opened c) q
    let l := (shape side).b - 1
    tgtF (pRels side first R opened received) c (7 + 2 * ((shape side).b - 4) + 3 * q) =
      ab.2 * (bit (R c) l + byPlace opened c l) ∧
    tgtF (pRels side first R opened received) c (7 + 2 * ((shape side).b - 4) + 3 * q + 1) = ab.2 * bit (R c) l ∧
    tgtF (pRels side first R opened received) c (7 + 2 * ((shape side).b - 4) + 3 * q + 2) = ab.2 ∧
    tgtL (pRels side first R opened received) c (1 + ((shape side).b - 4) + q) = byPlace received c ((shape side).b + q) +
      oneOf (signerOf first) * (bit (R c) ((shape side).b + q) + ab.1 + ab.2 * bit (R c) l * byPlace opened c l) := by
  have bd := shape_bounds side
  have e := signerRel₂_top bd.2.2.2 (signerOf first) (bit (R c)) (byPlace opened c) (byPlace received c) hq
  have a := pTgtF (side := side) (first := first) (R := R) (opened := opened) (received := received) e (t := 0) (by simp)
  have b := pTgtF (side := side) (first := first) (R := R) (opened := opened) (received := received) e (t := 1) (by simp)
  have d := pTgtF (side := side) (first := first) (R := R) (opened := opened) (received := received) e (t := 2) (by simp)
  rw [slot_top (by omega) hq] at a b d
  exact ⟨a, b, d, constsOf_at _ e⟩
theorem place_bits (P : Planes) (k w : ℕ) {p t : ℕ} (ht : t < 64) (e : p = 3 + k) :
    bit (wd P k w).val t = byPlace P (64 * w + t) p := by
  rw [e, byPlace, if_pos (by omega), Nat.add_sub_cancel_left, at_pair _ _ _ ht]

variable {P₀ : nunatak.adder.Part} (wu : Usize) (hw : wu.val < words) (hR : Sliced r (shape side).n words R)
  (hO : Shaped opened ((shape side).n - 3) words) (hV : Shaped received ((shape side).n - 3) words)
include hw hR
/-- The coefficients of the first digit. -/
theorem coefs_spec {P : nunatak.adder.Part}
    (h : PeerIn side first R opened received words P₀ wu.val (fun _ => False) (fun _ => False) P) :
    adder.signer_peer_word_loop0 ⟨1#usize, 8#usize⟩ r wu P ⦃ Q =>
      PeerIn side first R opened received words P₀ wu.val (· < 7) (fun _ => False) Q ⦄ := by
  have bd := shape_bounds side
  unfold adder.signer_peer_word_loop0
  refine index_loop _ (fun k (Q : nunatak.adder.Part) => 1 ≤ k ∧
    PeerIn side first R opened received words P₀ wu.val (· < k - 1) (fun _ => False) Q) _ _ _ P (by simp)
    ⟨le_rfl, h.mono (fun _ => by simp) fun _ => Iff.rfl⟩ ?_ ?_
  · rintro i it it' Q hi e ⟨i1, hQ⟩
    have hi' : i.val < 8 := hi
    simp only [adder.signer_peer_word_loop0.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    step with coefficient_spec hR.1 (by omega) wu i hw hi' as ⟨y, ey⟩
    step with hQ.setF hw k y (by rw [sF side, ek]; omega) (fun t ht => by
      rw [ey t ht, ek, peer_first i1 hi']
      exact coefOf_congr (fun j hj => hR.wd (by omega) hw ht) _ _) wu rfl as ⟨Q1, q1⟩
    refine ⟨_, rfl, ?_⟩
    first
      | exact ⟨by omega, q1.mono (fun x => by rw [ek]; omega) fun _ => Iff.rfl⟩
      | exact q1.mono (fun x => by rw [ek]; omega) fun _ => Iff.rfl
  · intro it it' Q e hQ
    simp only [adder.signer_peer_word_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hQ.2.mono (fun x => by simp) fun _ => Iff.rfl⟩
include hO hV
variable {mine : U64} (hm : ∀ t < 64, bit mine.val t = oneOf (signerOf first))
include hm
/-- The binary steps. -/
theorem peer_steps_spec {A B : Planes} (steps : Usize) (es : steps.val = (shape side).b - 3)
    (h : PeerIn side first R opened received words P₀ wu.val (· < 7) (· < 1) ⟨A, B⟩) :
    adder.signer_peer_word_loop1 ⟨1#usize, steps⟩ r opened received wu A B mine ⦃ x =>
      PeerIn side first R opened received words P₀ wu.val (· < 7 + 2 * ((shape side).b - 4)) (· < (shape side).b - 3)
        ⟨x.1, x.2⟩ ⦄ := by
  have bd := shape_bounds side
  unfold adder.signer_peer_word_loop1
  refine index_loop _ (fun k (x : Planes × Planes) => 1 ≤ k ∧
    PeerIn side first R opened received words P₀ wu.val (· < 7 + 2 * (k - 1)) (· < k) ⟨x.1, x.2⟩) _ _ _ (A, B)
    (by simp; omega) ⟨le_rfl, h.mono (fun _ => by simp) fun _ => by simp⟩ ?_ ?_
  · rintro j it it' ⟨p, p1⟩ hj e ⟨j1, hQ⟩
    dsimp only at hQ
    have tg (t : ℕ) := peer_step (side := side) (first := first) (R := R) (opened := opened) (received := received)
      (c := 64 * wu.val + t) (q := j.val - 1) (by omega)
    simp only [adder.signer_peer_word_loop1.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step with planes_get_spec hR.1 i wu (by omega) hw as ⟨ri, eri⟩
    step as ⟨i1, ei1⟩
    step with planes_get_spec hO i1 wu (by omega) hw as ⟨ee, eee⟩
    have br (t : ℕ) (ht : t < 64) : bit ri.val t = bit (R (64 * wu.val + t)) (3 + (j.val - 1)) := by
      rw [eri, hR.wd (by omega) hw ht, show i.val = 3 + (j.val - 1) by omega]
    have be (t : ℕ) (ht : t < 64) : bit ee.val t = byPlace opened (64 * wu.val + t) (3 + (j.val - 1)) := by
      rw [eee]; exact place_bits _ _ _ ht (by omega)
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    step as ⟨i4, ei4⟩
    step as ⟨i5, ei5⟩
    step with hQ.setF' hw i4 i5 (by rw [sF side]; omega) (fun t ht => by
      rw [ei5, bit_xor, br t ht, be t ht, show i4.val = 7 + 2 * (j.val - 1) by omega, (tg t).1]) wu rfl as ⟨Q1, q1⟩
    step as ⟨i6, ei6⟩
    step as ⟨i7, ei7⟩
    step as ⟨i8, ei8⟩
    step with q1.setF' hw i8 ri (by rw [sF side]; omega) (fun t ht => by
      rw [br t ht, show i8.val = 7 + 2 * (j.val - 1) + 1 by omega, (tg t).2.1]) wu rfl as ⟨Q2, q2⟩
    step with planes_get_spec hV j wu (by omega) hw as ⟨y, ey⟩
    step as ⟨i10, ei10⟩
    step as ⟨i11, ei11⟩
    step as ⟨i12, ei12⟩
    step with q2.setL' hw j i12 (by rw [sR side]; omega) (fun t ht => by
      have := (tg t).2.2
      rw [show 1 + (j.val - 1) = j.val by omega] at this
      rw [ei12, bit_xor, ei11, bit_and, ei10, bit_and, hm t ht, br t ht, be t ht, ey,
        place_bits received j.val wu.val ht (show 3 + (j.val - 1) + 1 = 3 + j.val by omega), this, mul_assoc]) wu rfl as ⟨Q3, q3⟩
    refine ⟨_, rfl, ?_⟩
    first
      | exact ⟨by omega, q3.mono (fun x => by omega) fun _ => by omega⟩
      | exact q3.mono (fun x => by omega) fun _ => by omega
  · rintro it it' ⟨p, p1⟩ e hQ
    simp only [adder.signer_peer_word_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, hQ.2.mono (fun x => by omega) fun _ => by omega⟩
/-- The top places. -/
theorem peer_tops_spec {A B : Planes} (top b steps base : Usize) (et : top.val = (shape side).n - (shape side).b)
    (eb : b.val = (shape side).b) (es : steps.val = (shape side).b - 3) (ebase : base.val = 7 + 2 * ((shape side).b - 4))
    {rl el beta : U64} (hrl : ∀ t < 64, bit rl.val t = bit (R (64 * wu.val + t)) ((shape side).b - 1))
    (hel : ∀ t < 64, bit el.val t = byPlace opened (64 * wu.val + t) ((shape side).b - 1)) (hb : ∀ t < 64, bit beta.val t = 1)
    (h : PeerIn side first R opened received words P₀ wu.val (· < 7 + 2 * ((shape side).b - 4)) (· < (shape side).b - 3) ⟨A, B⟩) :
    adder.signer_peer_word_loop2 ⟨0#usize, top⟩ r opened received wu A B b steps mine base rl el 0#u64 beta ⦃ x =>
      PeerIn side first R opened received words P₀ wu.val (· < (signerProducts (shape side)).sum)
        (· < (signerProducts (shape side)).length) ⟨x.1, x.2⟩ ⦄ := by
  have bd := shape_bounds side
  unfold adder.signer_peer_word_loop2
  refine index_loop _ (fun k (x : Planes × Planes × U64 × U64) =>
    PeerIn side first R opened received words P₀ wu.val (· < 7 + 2 * ((shape side).b - 4) + 3 * k)
      (· < (shape side).b - 3 + k) ⟨x.1, x.2.1⟩ ∧ ∀ t < 64,
      bit x.2.2.1.val t = (alphaBeta (shape side) (bit (R (64 * wu.val + t))) (byPlace opened (64 * wu.val + t)) k).1 ∧
      bit x.2.2.2.val t = (alphaBeta (shape side) (bit (R (64 * wu.val + t))) (byPlace opened (64 * wu.val + t)) k).2)
    _ _ _ (A, B, 0#u64, beta) (by simp) ⟨h.mono (fun _ => by simp) fun _ => by simp, fun t ht => ⟨bit_zero t, hb t ht⟩⟩ ?_ ?_
  · rintro j it it' ⟨p, p1, al, be⟩ hj e ⟨hQ, hab⟩
    dsimp only at hQ hab
    have tg (t : ℕ) := peer_top (side := side) (first := first) (R := R) (opened := opened) (received := received)
      (c := 64 * wu.val + t) (q := j.val) (by omega)
    dsimp only at tg
    simp only [adder.signer_peer_word_loop2.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    step as ⟨i4, ei4⟩
    step with hQ.setF' hw i2 i4 (by rw [sF side]; omega) (fun t ht => by
      rw [ei4, bit_and, ei3, bit_xor, (hab t ht).2, hrl t ht, hel t ht,
        show i2.val = 7 + 2 * ((shape side).b - 4) + 3 * j.val by omega, (tg t).1]) wu rfl as ⟨Q1, q1⟩
    step as ⟨i5, ei5⟩
    step as ⟨i6, ei6⟩
    step as ⟨i7, ei7⟩
    step as ⟨i8, ei8⟩
    step with q1.setF' hw i7 i8 (by rw [sF side]; omega) (fun t ht => by
      rw [ei8, bit_and, (hab t ht).2, hrl t ht,
        show i7.val = 7 + 2 * ((shape side).b - 4) + 3 * j.val + 1 by omega, (tg t).2.1]) wu rfl as ⟨Q2, q2⟩
    step as ⟨i9, ei9⟩
    step as ⟨i10, ei10⟩
    step as ⟨i11, ei11⟩
    step with q2.setF' hw i11 be (by rw [sF side]; omega) (fun t ht => by
      rw [(hab t ht).2, show i11.val = 7 + 2 * ((shape side).b - 4) + 3 * j.val + 2 by omega, (tg t).2.2.1]) wu rfl as ⟨Q3, q3⟩
    have gr : adder.Planes.get r i wu ⦃ y => ∀ t < 64, bit y.val t = bit (R (64 * wu.val + t)) ((shape side).b + j.val) ⦄ :=
      spec_mono (planes_get_spec hR.1 i wu (by omega) hw) fun y ey t ht => by
        rw [ey, hR.wd (by omega) hw ht, show i.val = (shape side).b + j.val by omega]
    step with gr as ⟨i12, b12⟩
    step as ⟨i13, ei13⟩
    step as ⟨i14, ei14⟩
    step as ⟨i15, ei15⟩
    step as ⟨i16, ei16⟩
    step as ⟨cst, ecst⟩
    step as ⟨i17, ei17⟩
    step as ⟨i18, ei18⟩
    step with planes_get_spec hV i18 wu (by omega) hw as ⟨i19, ei19⟩
    step as ⟨i20, ei20⟩
    step with q3.setL' hw i17 i20 (by rw [sR side]; omega) (fun t ht => by
      rw [ei20, bit_xor, ecst, bit_and, ei16, bit_xor, ei15, bit_and, ei14, bit_and, ei13, bit_xor, hm t ht, b12 t ht,
        (hab t ht).1, (hab t ht).2, hrl t ht, hel t ht, ei19,
        place_bits received i18.val wu.val ht (show (shape side).b + j.val = 3 + i18.val by omega),
        show i17.val = 1 + ((shape side).b - 4) + j.val by omega, (tg t).2.2.2]) wu rfl as ⟨Q4, q4⟩
    step as ⟨i21, ei21⟩
    step with planes_get_spec hO i21 wu (by omega) hw as ⟨i22, ei22⟩
    step with gr as ⟨i23, b23⟩
    step as ⟨tt, ett⟩
    step with gr as ⟨i24, b24⟩
    step as ⟨i25, ei25⟩
    step as ⟨i26, ei26⟩
    step as ⟨i27, ei27⟩
    step as ⟨al1, eal⟩
    step as ⟨i28, ei28⟩
    step as ⟨be1, ebe⟩
    have bt (t : ℕ) (ht : t < 64) : bit tt.val t = byPlace opened (64 * wu.val + t) ((shape side).b + j.val) +
        bit (R (64 * wu.val + t)) ((shape side).b + j.val) := by
      rw [ett, bit_xor, b23 t ht, ei22, place_bits opened i21.val wu.val ht (show (shape side).b + j.val = 3 + i21.val by omega)]
    refine ⟨_, rfl, q4.mono (fun x => by omega) fun _ => by omega, fun t ht => ⟨?_, ?_⟩⟩
    · show bit al1.val t = _
      rw [eal, bit_xor, ei25, bit_and, ei27, bit_and, ei26, bit_not _ ht, bt t ht, b24 t ht, (hab t ht).1, alphaBeta]
      ring
    · show bit be1.val t = _
      rw [ebe, bit_and, ei28, bit_not _ ht, bt t ht, (hab t ht).2, alphaBeta]
      ring
  · rintro it it' ⟨p, p1, al, be⟩ e ⟨hQ, -⟩
    simp only [adder.signer_peer_word_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, hQ.mono (fun x => by rw [sF side]; omega) fun _ => by rw [sR side]; omega⟩
omit hm in
/-- One word of the part. -/
theorem signer_peer_word_spec {P : nunatak.adder.Part}
    (h : PeerIn side first R opened received words P₀ wu.val (fun _ => False) (fun _ => False) P) :
    adder.signer_peer_word side first r opened received wu P ⦃ Q =>
      PeerIn side first R opened received words P₀ wu.val (· < (signerProducts (shape side)).sum)
        (· < (signerProducts (shape side)).length) Q ⦄ := by
  have bd := shape_bounds side
  have ones (t : ℕ) (ht : t < 64) : bit (~~~(0#u64 : U64)).val t = 1 := by
    rw [bit_not _ ht]; exact (congrArg (1 + ·) (bit_zero t)).trans (add_zero 1)
  have mk : (if first then ok (~~~ 0#u64) else ok 0#u64 : Result U64) ⦃ m => ∀ t < 64, bit m.val t = oneOf (signerOf first) ⦄ := by
    cases first
    · exact (spec_ok _).2 fun t _ => bit_zero t
    · exact (spec_ok _).2 ones
  unfold adder.signer_peer_word
  step with precision_shape as ⟨b, eb⟩
  step with steps_shape as ⟨steps, es⟩
  refine spec_bind mk fun mine hm => ?_
  step with coefs_spec wu hw hR h as ⟨P1, p1⟩
  step with planes_get_spec hV 0#usize wu (by simp; omega) hw as ⟨y, ey⟩
  step with p1.setL hw 0#usize y (by rw [sR side]; simp; omega) (fun t ht => by
    rw [ey]; exact (place_bits received 0 wu.val ht rfl).trans peer_const.symm) wu rfl as ⟨B, q1⟩
  refine spec_bind (peer_steps_spec wu hw hR hO hV hm steps es (q1.mono (fun _ => Iff.rfl) fun _ => by simp)) ?_
  rintro ⟨A1, B1⟩ q2
  dsimp only at q2 ⊢
  step as ⟨i1, ei1⟩
  step as ⟨i2, ei2⟩
  step as ⟨base, ebase⟩
  step as ⟨i3, ei3⟩
  step with planes_get_spec hR.1 i3 wu (by omega) hw as ⟨rl, erl⟩
  step as ⟨i4, ei4⟩
  step with planes_get_spec hO i4 wu (by omega) hw as ⟨el, eel⟩
  step as ⟨beta, ebeta⟩
  step with top_shape as ⟨top, et⟩
  refine spec_bind (peer_tops_spec wu hw hR hO hV hm top b steps base et eb es (by omega)
    (fun t ht => by rw [erl, hR.wd (by omega) hw ht, show i3.val = (shape side).b - 1 by omega])
    (fun t ht => by rw [eel]; exact place_bits _ _ _ ht (by omega)) (fun t ht => by rw [ebeta]; exact ones t ht) q2) ?_
  rintro ⟨A2, B2⟩ q3
  exact (spec_ok _).2 q3

omit hw hR hO hV hm
theorem signer_peer_spec (side : Side) (words : ℕ) (first : Bool) (r opened received : Planes) (R : ℕ → ℕ)
    (hw : words < 2 ^ 20) (hR : Sliced r (shape side).n words R) (hO : Shaped opened ((shape side).n - 3) words)
    (hV : Shaped received ((shape side).n - 3) words) :
    adder.signer_peer side first r opened received ⦃ P => IsPart P words fun c =>
      signerRel₂ (shape side) (signerOf first) (bit (R c)) (byPlace opened c) (byPlace received c) ⦄ := by
  have ew := hR.1.1
  unfold adder.signer_peer
  step with Part.new_spec side .First r.words (ew ▸ hw) as ⟨P, p1, p2, z1, z2⟩
  rw [products_signer side .First (by simp), ew] at p1 p2
  have len (c : ℕ) : (pRels side first R opened received c).length = (signerProducts (shape side)).length := by
    rw [← pRels_products (first := first) (R := R) (opened := opened) (received := received) c, List.length_map]
  unfold adder.signer_peer_loop
  refine index_loop _ (fun k (Q : nunatak.adder.Part) => Done (pRels side first R opened received)
    (signerProducts (shape side)).sum (signerProducts (shape side)).length words k Q) _ _ _ P (by simp)
    (Done.start p1 p2 z1 z2) ?_ ?_
  · intro wu it it' Q hwu e hQ
    have hw' : wu.val < words := ew ▸ hwu
    simp only [adder.signer_peer_loop.body, e, bind_tc_ok]
    step with signer_peer_word_spec (P₀ := Q) wu hw' hR hO hV (hQ.inWord hw') as ⟨Q1, q1⟩
    exact ⟨_, rfl, InWord.done hQ hw' (q1.all (fun c x hx => factorsOf_beyond _ (by rw [pRels_products]; exact hx))
      fun c j hj => constsOf_beyond _ (by rw [len]; exact hj))⟩
  · intro it it' Q e hQ
    simp only [adder.signer_peer_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, (ew ▸ hQ).isPart (by rw [factorsOf_length]; exact congrArg List.sum (pRels_products 0)) (len 0)⟩

end Refine.Nunatak
