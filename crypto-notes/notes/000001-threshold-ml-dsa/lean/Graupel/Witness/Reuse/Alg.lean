import Graupel.Witness.Reuse.Game
import Graupel.Witness.RunWon
open Common.Negacyclic Common.Slots
/-! # Graupel: the division, the signature with the nonce 0, and when a signature counts as a forgery -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N n : ℕ} {st : State E → ℕ → Input → Code E (Output × State E)}
  {C : Finset Party} {g : (z : Oracle) → z.Ans} {pk : PK} {msg : Bytes} {pub : Table} {cmd : Party → ℕ → Command types → Prop}

/-! ## The division -/
/-- The product with a challenge is linear in the challenge. -/
theorem scale_sub_left (c c' : Fin 256 → ℤ) (v : Vec 5 Fq) : scale c v - scale c' v = scale (c - c') v := by
  funext i
  simp only [scale, ringMul, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> push_cast <;> ring
/-- The powers of the roots are orthogonal. -/
theorem roots_sum (k k' : Fin 256) : ∑ e, rt e ^ (k'.val + (512 - k.val)) = if k' = k then 256 else 0 := by
  have full : (1753 : Fq) ^ 512 = 1 := zeta_order ▸ pow_orderOf_eq_one _
  obtain ⟨m, em⟩ : ∃ m, m = k'.val + (512 - k.val) := ⟨_, rfl⟩
  have each (e : Fin 256) : rt e ^ m = 1753 ^ m * (1753 ^ (2 * m)) ^ e.val := by
    rw [rt, ← pow_mul, ← pow_mul, ← pow_add, show (2 * e.val + 1) * m = m + 2 * m * e.val by ring]
  rw [← em, sum_congr rfl fun e _ => each e, ← mul_sum, Fin.sum_univ_eq_sum_range fun e => ((1753 : Fq) ^ (2 * m)) ^ e]
  have lt := k.isLt; have lt' := k'.isLt
  split_ifs with same
  · have : m = 512 := by rw [em, same]; omega
    rw [this, full, mul_comm 2, pow_mul, full]; simp
  · have ne : k'.val ≠ k.val := fun e => same (Fin.ext e)
    have other : (1753 : Fq) ^ (2 * m) ≠ 1 := fun e => by
      have := orderOf_dvd_of_pow_eq_one e
      rw [zeta_order] at this
      omega
    rw [geom_sum_eq other, ← pow_mul, show 2 * m * 256 = 512 * m by ring, pow_mul, full, one_pow, sub_self, zero_div, mul_zero]
/-- The inverse of evaluation at the roots is the inverse NTT, a fixed linear map: 8347681 is the inverse of 256. -/
theorem inverse_eq (a : Fin 256 → Fq) (k : Fin 256) :
    evE.symm a k = 8347681 * ∑ e, a e * rt e ^ (512 - k.val) := by
  obtain ⟨b, rfl⟩ := evE.surjective a
  have inverse : (8347681 : Fq) * 256 = 1 := by decide +kernel
  simp only [Equiv.symm_apply_apply, evE_apply, Slots.ev, sum_mul, mul_assoc, ← pow_add]
  rw [sum_comm]
  simp only [← mul_sum, roots_sum, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [mul_left_comm, inverse, mul_one]
/-- Division by a unit undoes the product with it. -/
theorem divide_scale {d : Fin 256 → ℤ} (hd : UnitQ d) (v : Vec 5 Fq) : divide d (scale d v) = v := by
  funext i
  have row : Slots.elt (scale d v) i.divNat = fun k => ringMul (fun k => (d k : Fq)) v i.divNat k := funext fun k => by
    simp only [Slots.elt, scale, divNat_pair, modNat_pair]
  have values : (fun e => evE (Slots.elt (scale d v) i.divNat) e /
      Slots.ev (rt e) fun k => (d k : Fq)) = evE (Slots.elt v i.divNat) := funext fun e => by
    rw [evE_apply, evE_apply, row, Slots.ev_ringMul (rt_pow e),
      mul_div_cancel_left₀ _ (show Slots.ev (rt e) (fun k => (d k : Fq)) ≠ 0 from hd e)]
  refine (inverse_eq (fun e => evE (Slots.elt (scale d v) i.divNat) e /
    Slots.ev (rt e) fun k => (d k : Fq)) i.modNat).symm.trans ?_
  rw [values, Equiv.symm_apply_apply, Slots.elt, pair_div_mod]
/-- Two responses with one nonce give the vector s, when their challenges differ by a unit. -/
theorem extract_eq {p p' : Rounded × Fin 8192 × Pick} {σ σ' : Sig} {Y s : Vec 5 Fq}
    (h : σ.z = Y + scale p.2.2.2 s + offset p.2.1) (h' : σ'.z = Y + scale p'.2.2.2 s + offset p'.2.1)
    (u : UnitQ (p.2.2.2 - p'.2.2.2)) : extract p p' σ σ' = s := by
  rw [extract, h, h', add_sub_cancel_right, add_sub_cancel_right, add_sub_add_left_eq_sub, scale_sub_left, divide_scale u]

/-- A term u X^k is a unit if u is not 0 modulo q, and 0 is no unit. -/
theorem unitQ_single (k : Fin 256) {u : ℤ} (h : (u : Fq) ≠ 0) : UnitQ (Pi.single k u) := fun e => by
  have root : rt e ≠ 0 := fun z => by
    have := rt_pow e
    rw [z, zero_pow (by decide)] at this
    exact absurd this (by decide +kernel)
  show Slots.ev (rt e) _ ≠ 0
  rw [Slots.ev, sum_eq_single k (fun j _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp), Pi.single_eq_same]
  exact mul_ne_zero h (pow_ne_zero _ root)
/-! ## The signature with the nonce 0 -/
variable (g pk msg) in
/-- The value of signZero, for fixed answers of the oracles. -/
def signedZero (s : Vec 5 Fq) : Sig :=
  let ct := take 48 (g (.H (digestOf g pk msg ++ w1Encode 0)))
  ⟨ct, scale (sampleInBall (g (.H ct))) s, fun _ => false⟩
theorem sure_signZero (s : Vec 5 Fq) : Sure g (signZero pk msg s) (· = signedZero g pk msg s) :=
  have first : Sure g (digest (fun x => call (Oracle.H x)) pk msg) (· = digestOf g pk msg) := rfl
  first.next ((sure_ask _).next ((sure_ask _).next (sure_pure.2 rfl)))
/-- The verifier accepts it, if s is short and A s is close to 2 ^ 13 t1. -/
theorem signedZero_accepted {s : Vec 5 Fq} (h : Opens pk s) :
    Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg (signedZero g pk msg s)) id := by
  have valid : Sure g (verify (fun x => call (Oracle.H x)) pk msg (signedZero g pk msg s)) id := by
    refine sure_verify _ ((size_scale_challenge _ h.1).trans_lt (by decide))
      (congrArg (fun v => take 48 (g (.H (digestOf g pk msg ++ w1Encode v)))) (funext fun i => (Control.high_zero ?_).symm))
    simp only [signedZero]
    rw [app_scale, ← scale_sub]
    exact size_le_iff.1 (size_scale_challenge _ h.2) i
  exact sure_bind.2 (valid.mono fun _ v => sure_pure.2 ⟨v, by simp [signedZero, weight]⟩)
/-- The verifier refuses the signature of a coordinator that gives up. -/
theorem void_rejected : Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg void) Not := by
  have long : ¬ size (centred void.z) < 524288 - 196 := fun u =>
    absurd ((le_sup (f := fun i => (centred void.z i).natAbs) (mem_univ 0)).trans_lt u) (by decide +kernel)
  exact fun u => long u.1.1

/-! ## When a signature counts -/
variable {w : Log (schemeOf F T N st)}
theorem honest_iffOf (h : ShapeOf pub C n cmd w) (k c) : (modelOf F T N st).Honest w k c ↔ c ∉ C := by
  simp [Model.Honest, Log.Party, schemeOf, modelOf, ← h.corrupt]
theorem never_agreedOf (h : ShapeOf pub C n cmd w) (few : #C < T) (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) {key new} :
    ¬ (modelOf F T N st).Agreed w true ⟨key, committee T N⟩ new := fun ⟨aux, enough⟩ => by
  refine (few.trans_le (le_trans enough (card_le_card fun c m => ?_))).false
  rcases (mem_filter.1 m).2 with ⟨i, -, r, s⟩ | bad
  exacts [(no _ _ _ _ _ (h.started _ _ _ s)).elim, not_not.1 ((honest_iffOf h ..).not.1 bad)]
theorem reach_eqOf (h : ShapeOf pub C n cmd w) (few : #C < T) (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) {key k}
    (l : (modelOf F T N st).Reach w true ⟨key, committee T N⟩ k) : k = ⟨key, committee T N⟩ := by
  induction l with
  | first => rfl
  | next _ s ih => exact (never_agreedOf h few no (ih ▸ s)).elim
theorem line_eqOf (h : ShapeOf pub C n cmd w) (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) {b k k'}
    (l : (modelOf F T N st).Line w b k k') : k' = k := by
  cases l with
  | first => rfl
  | next _ _ _ s => obtain ⟨i, -, r, aux, s, -⟩ := s; exact (no _ _ _ _ _ (h.started _ _ _ s)).elim
/-- A valid signature counts as a forgery if no request named its message. -/
theorem sure_winsOf {w : ConfOf F T N st} {m : Bytes} {σ : Sig} (h : ShapeOf pub C n cmd w.log) (few : #C < T)
    (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) (fresh : ∀ i run r, cmd i run (.sign r) → r.msg ≠ m)
    (ok : Sure g (accepts (fun x => call (Oracle.H x)) 55 pub.pk m σ) id) :
    Sure g ((modelOf F T N st).unreleased 4 ⟨⟨pub.pk, committee T N⟩, m, σ⟩ w) id := by
  refine sure_map.2 (sure_map.2 (ok.mono fun _ v => ⟨⟨v, .inl (h.pub ▸ rfl), fun k l => ?_⟩, fun y k l => ?_⟩))
  · rw [reach_eqOf h few no l]
    exact (card_le_card fun c m => not_not.1 ((honest_iffOf h ..).not.1 (mem_filter.1 m).2)).trans_lt few
  · rw [line_eqOf h no l]
    rintro ⟨r, ⟨-, named⟩, enough, -⟩
    refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
    rcases (mem_filter.1 m).2 with ⟨i, -, run, s, -⟩ | bad
    exacts [(fresh i run r (h.started _ _ _ s) named).elim, not_not.1 ((honest_iffOf h ..).not.1 bad)]
end Graupel.Reuse
