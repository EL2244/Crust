import Refine.Freshet.Witness.Honest.Ran
import Refine.RangeKeys.Proof.Honest.Combines
import Refine.Mldsa.Proof.Verify
import Fips204.Proof.Derived.Values
/-! # A quiet challenge has a signature -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical
open Refine.Nilas (RealH FullBall)
open Refine.Nilas.Signs (w1Encode_flat take_real)
open Refine.RangeKeys.Honest (seededAt seeded_real seeded_a seed_of)

namespace Quiet
/-- The vector with 1 in element c, and 0 in the others. -/
def one (c : Fin 5) : Vec 5 Fq := Pi.single (finProdFinEquiv (c, (0 : Fin 256))) 1
theorem ringMul_one (a : Fin 256 → Fq) (c j : Fin 5) (k : Fin 256) : ringMul a (one c) j k = if j = c then a k else 0 := by
  simp only [ringMul, one, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
  split <;> simp
theorem app_one (A : Mat) (c : Fin 5) : A.app (one c) = column A c := funext fun i => by
  simp only [Mat.app, ringMul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, column]
theorem rot_one {g : ℕ} (h : g < 512) (c : Fin 5) (i : Fin (5 * 256)) :
    rot (g : ZMod 512) (one c) i = if i.divNat = c then power g i.modNat else 0 := by
  have := i.modNat.isLt
  rw [rot, scale, ringMul_one, ZMod.val_cast_of_lt h, power]
  split_ifs <;> first | rfl | omega | simp
/-- The matrix takes the shift to the sum of its first two columns, each turned. -/
theorem app_shift (A : Mat) {shift : ℕ} (h : shift < 8192) :
    A.app (shiftOf shift) = rot (shift % 512 : ℕ) (column A 0) + rot (shift / 512 : ℕ) (column A 1) := by
  have e : shiftOf shift = rot (shift % 512 : ℕ) (one 0) + rot (shift / 512 : ℕ) (one 1) := funext fun i => by
    rw [Pi.add_apply, rot_one (Nat.mod_lt _ (by norm_num)), rot_one (by omega), shiftOf]
    by_cases c : i.divNat = 0
    · rw [if_pos c, if_pos c, if_neg (by rw [c]; decide), add_zero]
    · rw [if_neg c, if_neg c, zero_add]
  rw [e, app_add, app_rot, app_rot, app_one, app_one]
theorem steer_w1 (O : Oracles) (A : Mat) (v : ℕ) (W : Vec 6 Fq) (n : ℕ) : (steer O A v W n).w1 = highBits
    (W + rot ((steer O A v W n).shift % 512 : ℕ) (column A 0) + rot ((steer O A v W n).shift / 512 : ℕ) (column A 1)) := rfl
/-- Under small noise, the hints give the high bits of the steered commitment. -/
theorem hints_fit {A : Mat} {c : Fin 256 → ℤ} {s y : Pair} {W : Vec 6 Fq} {shift : ℕ} (h : shift < 8192)
    (hn : size (centred (_root_.RangeKeys.Progress.noise A c s y W)) < 261888) :
    let u := A.app (modq (y.1 + scale c s.1) + shiftOf shift) - scale c (scaleUp (high (image A s)))
    let w := highBits (W + rot (shift % 512 : ℕ) (column A 0) + rot (shift / 512 : ℕ) (column A 1))
    ∀ i, useHint (Nilas.hintsFor u w i) (u i) = w i := by
  intro u w i
  have gap : W + rot (shift % 512 : ℕ) (column A 0) + rot (shift / 512 : ℕ) (column A 1) - u =
      _root_.RangeKeys.Progress.noise A c s y W := by
    have := gap_of_response A c y s
    rw [_root_.RangeKeys.Progress.noise, add_sub_assoc (W - _), ← this]
    simp only [u, app_add, app_shift A h]
    abel
  have := congrFun (useHint_makeHint_vec (r := u) (gap ▸ hn)) i
  rw [add_sub_cancel] at this
  simp only [makeHint_form, add_sub_cancel] at this
  rw [Nilas.hintsFor]
  exact (congrArg (useHint · (u i)) (decide_eq_decide.2 Iff.rfl)).trans this
open Fips204 Refine.Mldsa in
/-- What the standard's assembly makes on the standard's challenge is signed. -/
theorem signed_of {pk ct σ : Bytes} {ch : Challenge} {z : Vec 5 Fq} (lp : pk.length = 1952) (hc : ch.ct.take 48 = ct)
    (hb : ch.c = Common.sampleInBall (real.out ct)) (hh : ct = real.h (ch.mu ++ Common.w1Encode ch.entry.w1) 48)
    (h : assemble ml65 real used pk ct (ofVec z) (ofVec fun i => ((ch.entry.w1 i).val : ℤ)) = some σ) : signed pk ch z = some σ := by
  have v := assembleSound ml65 (.inr (.inl rfl)) real used pk ch.mu ct _ _ σ lp (by
    rw [w1Encode_flat _ ch.entry.w1 fun i => congrFun (Derived.toVec_ofVec _) i]; exact hh) h
  have h' := h
  rw [assemble_eq] at h'
  split at h'
  · cases h'
  obtain ⟨A, hA, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨c, hc', -⟩ := Option.bind_eq_some_iff.1 h'
  rw [assemble_on _ _ hA hc'] at h
  rw [ball_out le_rfl hc'] at hb
  simp only [signed, hA, hc, hb, show Vector.ofFn c.get = c from Vector.ofFn_getElem, h, v, Option.bind_eq_bind, Option.bind_some,
    if_true]
theorem signed_at {O : Refine.Nilas.Oracles} (hH : RealH O) {a : Rho × Mat}
    (ha : ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn a.1), a.2 = Fips204.toMat A) (t : Vec 6 Fq)
    {ch : Challenge} (z : Vec 5 Fq) (ect : ch.ct = take 64 (O.h (ch.mu ++ w1Encode ch.entry.w1)))
    (ec : ch.c = sampleInBall (O.h (take 48 (O.h (ch.mu ++ w1Encode ch.entry.w1))))) (hb : FullBall (ch.ct.take 48))
    (fit : let u := a.2.app z - scale ch.c (scaleUp (high t)); let h := Nilas.hintsFor u ch.entry.w1
      (∀ i, useHint (h i) (u i) = ch.entry.w1 i) ∧ size (centred z) < 524288 - 196 ∧ weight h ≤ 55) :
    (signed (PK.of a t).encode ch z).isSome := by
  have e48 : ch.ct.take 48 = take 48 (O.h (ch.mu ++ w1Encode ch.entry.w1)) := by
    rw [ect, take, take, List.take_take]; rfl
  rw [← e48] at ec
  have ea := seeded_a O ha
  have fz : Fips204.flat (Fips204.ofVec z) = z := Fips204.Derived.toVec_ofVec z
  have := Refine.Nilas.assemble_model (O := seededAt O a.1) hH (seeded_real _ _) hb t
    (by obtain ⟨B, e, -⟩ := ha; rw [ea, seed_of, Option.mem_def.1 e]; rfl) (Fips204.ofVec z)
    (Fips204.ofVec fun i => ((ch.entry.w1 i).val : ℤ)) ch.entry.w1 fun i => congrFun (Fips204.Derived.toVec_ofVec _) i
  rw [ea, fz, show (seededAt O a.1).h = O.h from rfl, ← ec] at this
  have hh : O.h = Fips204.real.out := funext fun x => funext (hH x)
  exact Option.isSome_iff_exists.2 ⟨_, signed_of (PK.length_encode _) rfl (hh ▸ ec) (e48.trans (take_real hH _ (by norm_num)))
    (this.trans (if_pos fit))⟩
theorem challenge_parts {O : Oracles} {o : Spec.Opened} {T : Table} {ch : Challenge} (h : o.challenge O T = .ok ch) :
    T.placeOf o.message = .ok ch.place ∧ ch.entry = T.entry ch.place ∧ ch.ct = take 64 (O.h (ch.mu ++ w1Encode ch.entry.w1)) ∧
      ch.c = sampleInBall (O.h (take 48 (O.h (ch.mu ++ w1Encode ch.entry.w1)))) := by
  unfold Opened.challenge at h
  split_ifs at h
  obtain ⟨p, e, h⟩ := Laying.bind_ok h
  cases h
  refine ⟨e, rfl, ?_, ?_⟩ <;> dsimp only
end Quiet
open Quiet
variable [Lock] {O : Oracles} {g : Group} {u : Inputs}

theorem quiet_signs (h : (runOf O g u).Deals) (hr : Real O g) {o : Spec.Opened} {ch : Challenge}
    (hc : o.challenge O (runOf O g u).table = .ok ch) (q : (runOf O g u).ended.Quiet O g ch) :
    (signed ((runOf O g u).table.terms.keyFor ch.place) ch ((runOf O g u).ended.response O g ch)).isSome := by
  obtain ⟨-, -, V, L, -, -, -, -, T, -, -⟩ := facts h
  obtain ⟨hp, ee, ect, ec⟩ := challenge_parts hc
  obtain ⟨hn, hz, hh, hb⟩ := q
  have hv : ch.place < (runOf O g u).sh.views := View.place_lt hp
  have hs : ch.place < (runOf O g u).supply := by_contra fun c => place_used hp ((if_neg c).mp (T.reads _ hv))
  have hκ : ch.place / (runOf O g u).table.terms.span < (runOf O g u).sh.keys :=
    T.table.2.2.2 ▸ (Dealt.count_ok h.ok T.table.2.1.1.2.2.1).2.2.2 _ hv
  have entry : ch.entry = steer O g.a.2 ch.place ((runOf O g u).ended.rounded O g ch.place) u.shifts.val := by
    rw [ee, ((if_pos hs).mp (T.reads _ hv)).1, Ended.rounded,
      show (runOf O g u).ended.spun O g ch.place = _ from ended_spun V L hs]
    rfl
  have key : (runOf O g u).table.terms.keyFor ch.place = (PK.of g.a (image g.a.2
      ((runOf O g u).ended.key O g (ch.place / (runOf O g u).ended.table.terms.span)))).encode := by
    rw [show (runOf O g u).ended.key O g (ch.place / (runOf O g u).ended.table.terms.span) = _ from ended_key V L hκ]
    exact Sharing.flat_cut (fun _ _ => PK.length_encode _) hκ
  rw [key]
  refine signed_at hr.1 hr.2 _ _ ect ec hb ⟨?_, hz, hh⟩
  have lt : ch.entry.shift < 8192 := by rw [entry]; exact (steer_fits (count := u.shifts.val) _ _ _ _ h.shifts).2
  have w1 : ch.entry.w1 = highBits ((runOf O g u).ended.rounded O g ch.place + rot (ch.entry.shift % 512 : ℕ) (column g.a.2 0) +
      rot (ch.entry.shift / 512 : ℕ) (column g.a.2 1)) := by rw [entry]; exact steer_w1 ..
  rw [w1, Ended.response]
  exact hints_fit lt hn

end Refine.Freshet.Prepare.Honest
