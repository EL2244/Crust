import Refine.Graupel.Proof.Pads
import Refine.GraupelFhe.Proof.Ring
/-! # The weighted share, its phases, and hashes of ciphertexts -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
variable (C : Setting)

theorem six_prime {i : ℕ} (hi : i < 6) : (prime i).Prime := by
  have e : ∀ i < 6, prime i = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241].getD i 1 := by decide +kernel
  rw [e i hi]
  interval_cases i <;> simp only [List.getD_cons_succ, List.getD_cons_zero] <;> norm_num
theorem six_dvd {i : ℕ} (hi : i < 6) : prime i ∣ Q := by revert i; decide +kernel

theorem share_inverse_spec (x p : U64) (hp : p.val.Prime) (h3 : 2 < p.val) (h : p.val < 2 ^ 28) (hx : x.val < p.val) :
    sharing.inverse x p ⦃ y => y.val < p.val ∧ (y.val : ZMod p.val) = (x.val : ZMod p.val)⁻¹ ⦄ := by
  have : Fact p.val.Prime := ⟨hp⟩
  unfold sharing.inverse sharing.inverse_loop sharing.BITS
  refine span_loop steps32 _ (fun k (y : U64) => y.val < p.val ∧
    (y.val : ZMod p.val) = (x.val : ZMod p.val) ^ ((p.val - 2) / 2 ^ (28 - k))) _ _ _ _
    ⟨by scalar_tac, by rw [Nat.div_eq_of_lt (by simp; omega)]; simp⟩ ?_ ?_
  · rintro k it it' y - hk en ⟨h1, h2⟩
    have hk' : k.val < 28 := by scalar_tac
    unfold sharing.inverse_loop.body sharing.BITS
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    have b1 : y.val * y.val < 2 ^ 56 := by nlinarith
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have e4 : i4.val = 28 - (k.val + 1) := by scalar_tac
    have e6 : i6.val = (p.val - 2) / 2 ^ (28 - (k.val + 1)) % 2 := by
      rw [hi6, UScalar.val_and, hi5, hi2, e4, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
    have e7 : (p.val - 2) / 2 ^ (28 - (k.val + 1)) = 2 * ((p.val - 2) / 2 ^ (28 - k.val)) + i6.val := by
      rw [e6, show 28 - k.val = 28 - (k.val + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have l1 : i1.val < p.val := hi1 ▸ Nat.mod_lt _ (by omega)
    have c1 : (i1.val : ZMod p.val) = (y.val : ZMod p.val) * y.val := by rw [hi1, hi]; simp
    have fin : ∀ x1 : U64, x1.val < p.val → (x1.val : ZMod p.val) = (x.val : ZMod p.val) ^ i6.val →
        (do let i7 ← i1 * x1; let y1 ← i7 % p; ok (cont (it', y1)) : Result (ControlFlow (_ × U64) U64)) ⦃ r =>
        (∃ s', r = cont (it', s') ∧ s'.val < p.val ∧ (s'.val : ZMod p.val) =
          (x.val : ZMod p.val) ^ ((p.val - 2) / 2 ^ (28 - (k.val + 1)))) ∨ ∃ y : U64, r = done y ∧ y.val < p.val ∧
          (y.val : ZMod p.val) = (x.val : ZMod p.val)⁻¹ ⦄ := fun x1 l2 c2 => by
      have b2 : i1.val * x1.val < 2 ^ 56 := by nlinarith
      step as ⟨i7, hi7⟩
      step as ⟨y1, hy1⟩
      refine .inl ⟨_, rfl, hy1 ▸ Nat.mod_lt _ (by omega), ?_⟩
      rw [hy1, hi7, e7, pow_add, two_mul, pow_add, ← h2, ← c2, ← c1]; simp
    split
    · rename_i e
      simp only [bind_tc_ok]
      exact fin x hx (by rw [e]; simp)
    · rename_i e
      simp only [bind_tc_ok]
      have n1 : i6.val ≠ 1 := fun h => e (UScalar.eq_of_val_eq h)
      have : i6.val = 0 := by omega
      exact fin 1#u64 (by scalar_tac) (by rw [this]; simp)
  · rintro it it' y en ⟨h1, h2⟩
    unfold sharing.inverse_loop.body
    simp only [en, bind_tc_ok]
    step*
    refine ⟨_, rfl, h1, ?_⟩
    rw [h2]
    simp only [show max (0#u32).val (28#u32).val = 28 by decide, Nat.sub_self, pow_zero, Nat.div_one]
    by_cases e : (x.val : ZMod p.val) = 0
    · rw [e, inv_zero, zero_pow (by omega)]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, show p.val - 2 + 1 = p.val - 1 by omega, ZMod.pow_card_sub_one_eq_one e]

theorem share_less_spec (u v : U8) (p : U64) (h3 : 256 < p.val) (h : p.val < 2 ^ 28) :
    sharing.less u v p ⦃ y => y.val < p.val ∧ (y.val : ZMod p.val) = (u.val : ZMod p.val) - v.val ⦄ := by
  unfold sharing.less
  step*
  refine ⟨y_post ▸ Nat.mod_lt _ (by omega), ?_⟩
  have e : i3.val + v.val = p.val + u.val := by scalar_tac
  have := congrArg (Nat.cast : ℕ → ZMod p.val) e
  rw [y_post, ZMod.natCast_mod, eq_sub_iff_add_eq]
  simpa using this

theorem lagrange_weight_spec (points : Slice U8) (a : U8) (p : U64) (S : Finset Party) (j : Party) (hp : p.val.Prime)
    (h3 : 256 < p.val) (h : p.val < 2 ^ 28) (hS : bytes points.val = numbers S) (ha : Names a j) (hj : j ∈ S) :
    sharing.weight points 0#u8 a p ⦃ y => y.val < p.val ∧ (y.val : ZMod p.val) =
      (∏ k ∈ S.erase j, (0 - ((k.val + 1 : ℕ) : ZMod p.val))) *
        (∏ k ∈ S.erase j, (((j.val + 1 : ℕ) : ZMod p.val) - (k.val + 1 : ℕ)))⁻¹ ⦄ := by
  have e := (names_at hS hj).1
  unfold sharing.weight
  have loop : sharing.weight_loop ⟨0#usize, points.len⟩ points 0#u8 a p 1#u64 1#u64 ⦃ y => y.1.val < p.val ∧ y.2.val < p.val ∧
      (y.1.val : ZMod p.val) = ∏ k ∈ S.erase j, (0 - ((k.val + 1 : ℕ) : ZMod p.val)) ∧
      (y.2.val : ZMod p.val) = ∏ k ∈ S.erase j, (((j.val + 1 : ℕ) : ZMod p.val) - (k.val + 1 : ℕ)) ⦄ := by
    unfold sharing.weight_loop
    refine index_loop _ (fun n (y : U64 × U64) => y.1.val < p.val ∧ y.2.val < p.val ∧
      (y.1.val : ZMod p.val) = ∏ k ∈ before S j n, (0 - ((k.val + 1 : ℕ) : ZMod p.val)) ∧
      (y.2.val : ZMod p.val) = ∏ k ∈ before S j n, (((j.val + 1 : ℕ) : ZMod p.val) - (k.val + 1 : ℕ))) _ _ _ _ (by simp)
      ⟨by scalar_tac, by scalar_tac, by simp [before], by simp [before]⟩ ?_ ?_
    · rintro k it it' ⟨x, y⟩ hk en ⟨h1, h2, h4, h5⟩
      obtain ⟨l, hl, hlk⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
      have hn := (names_at hS hl).2
      rw [hlk, getElem!_pos _ _ (by scalar_tac)] at hn
      unfold sharing.weight_loop.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair] at h1 h2 h4 h5 ⊢
      step as ⟨i, hi⟩
      split
      · have hne : l ∈ S.erase j := mem_erase.2 ⟨by rintro rfl; scalar_tac, hl⟩
        step as ⟨i1, hi1⟩
        step with share_less_spec _ _ p h3 h as ⟨i2, l2, c2⟩
        have b1 : x.val * i2.val < 2 ^ 56 := by nlinarith
        step as ⟨i3, hi3⟩
        step as ⟨x1, hx1⟩
        step as ⟨i4, hi4⟩
        step with share_less_spec _ _ p h3 h as ⟨i5, l5, c5⟩
        have b2 : y.val * i5.val < 2 ^ 56 := by nlinarith
        step as ⟨i6, hi6⟩
        step as ⟨y1, hy1⟩
        refine ⟨_, rfl, hx1 ▸ Nat.mod_lt _ (by omega), hy1 ▸ Nat.mod_lt _ (by omega), ?_, ?_⟩
        · rw [← hlk, before_succ hne, prod_insert (by simp [before]), hlk, ← h4, hx1, hi3, ZMod.natCast_mod, Nat.cast_mul,
            c2, hi1, hn, mul_comm]; simp
        · rw [← hlk, before_succ hne, prod_insert (by simp [before]), hlk, ← h5, hy1, hi6, ZMod.natCast_mod, Nat.cast_mul,
            c5, hi4, hn, ha, mul_comm]
      · obtain rfl : l = j := Fin.ext (by scalar_tac)
        step*
        exact ⟨_, rfl, h1, h2, by rw [← hlk, before_own hl, hlk, h4], by rw [← hlk, before_own hl, hlk, h5]⟩
    · rintro it it' ⟨x, y⟩ en h1
      unfold sharing.weight_loop.body
      simp only [en, bind_tc_ok]
      step*
      refine ⟨_, rfl, ?_⟩
      rwa [show points.len.val = #S by scalar_tac, before_all] at h1
  step with loop as ⟨x, y, h1, h2, h4, h5⟩
  step with share_inverse_spec y p hp (by omega) h h2 as ⟨z, l1, c1⟩
  have b1 : x.val * z.val < 2 ^ 56 := by nlinarith
  step as ⟨i2, hi2⟩
  step as ⟨w, hw⟩
  exact ⟨hw ▸ Nat.mod_lt _ (by omega), by rw [hw, hi2, ZMod.natCast_mod, Nat.cast_mul, c1, h4, h5]⟩

theorem coprime_small : ∀ d < 128, 0 < d → Nat.Coprime d Q := by decide +kernel
theorem unit_sub {j k : Party} (h : k ≠ j) : IsUnit (((j.val + 1 : ℕ) : ZQ) - (k.val + 1 : ℕ)) := by
  have u : ∀ a b : Party, a < b → IsUnit (((b.val + 1 : ℕ) : ZQ) - (a.val + 1 : ℕ)) := fun a b (e : a.val < b.val) => by
    rw [← Nat.cast_sub (by omega)]
    exact (ZMod.isUnit_iff_coprime _ _).2 (coprime_small _ (by omega) (by omega))
  rcases lt_or_gt_of_ne h with e | e
  · exact u _ _ e
  · rw [← neg_sub]; exact (u _ _ e).neg

theorem lagrange_mod (S : Finset Party) (j : Party) {i : ℕ} (hi : i < 6) : ((lagrange S j).val : ZMod (prime i)) =
    (∏ k ∈ S.erase j, (0 - ((k.val + 1 : ℕ) : ZMod (prime i)))) *
      (∏ k ∈ S.erase j, (((j.val + 1 : ℕ) : ZMod (prime i)) - (k.val + 1 : ℕ)))⁻¹ := by
  have : Fact (prime i).Prime := ⟨six_prime (by omega)⟩
  let φ := ZMod.castHom (six_dvd hi) (ZMod (prime i))
  rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := six_dvd hi), lagrange, map_prod, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  rw [map_mul, map_sub, map_zero, map_natCast]
  congr 1
  refine eq_inv_of_mul_eq_one_left ?_
  have := congrArg φ (Ring.inverse_mul_cancel _ (unit_sub (ne_of_mem_erase hk)))
  rwa [map_mul, map_sub, map_natCast, map_natCast, map_one] at this

theorem primes_val : ∀ i < 6, graupel_fhe.opening.PRIMES.val[i]!.val = prime i ∧ 256 < prime i ∧ prime i < 2 ^ 28 := by
  unfold graupel_fhe.opening.PRIMES; decide +kernel

theorem lagrange_spec (points : Slice U8) (a : U8) (S : Finset Party) (j : Party) (hS : bytes points.val = numbers S)
    (ha : Names a j) (hj : j ∈ S) : sharing.lagrange points 0#u8 a ⦃ k => Scalar k (lagrange S j) ⦄ := by
  unfold sharing.lagrange sharing.lagrange_loop graupel_fhe.opening.LIMBS
  refine spec_mono (fill_loop _ (fun i (x : U64) => x.val % prime i = (lagrange S j).val % prime i) _ _ _ (by simp) (by simp)
    ?_ ?_) fun r hr i hi => hr.1 i (by simp) (by simpa using hi)
  · rintro i it it' x - hi en - -
    have hi' : i.val < 6 := by scalar_tac
    obtain ⟨e1, e2, e3⟩ := primes_val i hi'
    rw [getElem!_pos _ _ (by scalar_tac)] at e1
    unfold sharing.lagrange_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨p, hp⟩
    have e : p.val = prime i := hp ▸ e1
    step with lagrange_weight_spec points a p S j (e ▸ six_prime (by omega)) (by omega) (by omega) hS ha hj as ⟨w, lw, hw⟩
    step as ⟨x', hx'⟩
    refine ⟨w, ?_, by rw [hx']⟩
    rw [e, ← lagrange_mod S j hi'] at hw
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 hw
  · rintro it it' x en
    unfold sharing.lagrange_loop.body
    simp only [en, bind_tc_ok]
    step*

/-- The weighted share of the party for the signers S. -/
def Setting.HoldsWeighted (x : sharing.Weighted) (S : Finset Party) : Prop :=
  Slots x.slots.val.val (lagrange S C.p.id • C.p.share) ∧ (x.first ↔ IsLeast (S : Set Party) C.p.id)
@[step] theorem weighted_new_spec (share : Slice U32) (signers : Slice U8) (i : U8) (S : Finset Party)
    (hs : Limbs 15360 share.val (coefficient C.p.share)) (hS : bytes signers.val = numbers S) (hi : Names i C.p.id)
    (h : C.p.id ∈ S) : sharing.Weighted.new C.table.ring share signers i ⦃ x => C.HoldsWeighted x S ⦄ := by
  have e := (names_at hS h).1
  have hp := place_lt h
  obtain ⟨l, hl, hl0⟩ := exists_place (S := S) (k := 0) (by omega)
  have hn := (names_at hS hl).2
  rw [hl0, getElem!_pos _ _ (by omega)] at hn
  unfold sharing.Weighted.new
  step as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, Std.lift]
  step with lagrange_spec signers i S _ hS hi h as ⟨a, ha⟩
  step with Ring.scale_spec C.ring _ a 15360 (coefficient C.p.share) _ (by simpa [hv] using hs) ha as ⟨s1, hs1⟩
  step with Ring.from_residues_spec C.ring (alloc.vec.Vec.deref ⟨s1⟩) 15360 _ le_rfl (by rw [vec_deref_val]; exact hs1) as ⟨z, hz⟩
  step as ⟨i0, hi0⟩
  refine ⟨by rwa [ofFirst_mul, ofFirst_coefficient] at hz, ?_⟩
  rw [← place_eq_zero h, decide_eq_true_iff]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain rfl : l = C.p.id := Fin.ext (by scalar_tac)
    exact hl0
  · obtain rfl := place_inj hl h (hl0.trans e.symm)
    scalar_tac

@[step] theorem phase_spec (x : sharing.Weighted) (c : graupel_fhe.opening.Ciphertext) (S : Finset Party) (ct : Ciphertext)
    (hx : C.HoldsWeighted x S) (hc : HoldsHalves x.first c ct) :
    sharing.Weighted.phase x C.table.ring c ⦃ y => Slots y.val.val (phaseShare C.p S ct) ⦄ := by
  unfold sharing.Weighted.phase
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, Std.lift]
  step with Ring.mul_spec C.ring _ _ _ _ (by rw [vec_deref_val]; exact hc.2) (by rw [vec_deref_val]; exact hx.1) as ⟨y, hy⟩
  split
  · rename_i e
    step with Ring.add_spec C.ring y.val.slice c.c0.val.deref _ ct.1 hy
      (by rw [vec_deref_val]; exact hc.1 e) as ⟨z, hz⟩
    rw [phaseShare, if_pos (hx.2.1 e)]
    exact hz
  · rename_i e
    simp only [spec_ok]
    rw [phaseShare, if_neg (mt hx.2.2 e), add_zero]
    exact hy

theorem flatMap_const_length {α β : Type} {g : α → List β} {n : ℕ} (h : ∀ a, (g a).length = n) (l : List α) :
    (l.flatMap g).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
theorem flatMap_const_get {α β : Type} {g : α → List β} {n : ℕ} (h : ∀ a, (g a).length = n) (l : List α) (i k : ℕ) (a : α)
    (ha : l[i]? = some a) (hk : k < n) : (l.flatMap g)[n * i + k]? = (g a)[k]? := by
  induction l generalizing i with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      obtain rfl : b = a := by simpa using ha
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [h]; exact hk)]
    | succ i =>
      rw [List.getElem?_append_right (by rw [h, Nat.mul_succ]; omega), h,
        show n * (i + 1) + k - n = n * i + k by rw [Nat.mul_succ]; omega]
      exact ih i (by simpa using ha)

theorem ringBytes_of_limbs {v : List U32} {y : RQ} (h : Limbs 15360 v (coefficient y)) :
    (∀ x ∈ v, x.val < 2 ^ 28) ∧ pack (2 ^ 28) (nats v) = ringBytes y := by
  have hp : ∀ i : Fin 6, prime i = primes i := by decide +kernel
  have e : nats v = (List.finRange 6).flatMap fun i => (vals (coefficients y)).map (· % primes i) := by
    have l : ∀ i : Fin 6, ((vals (coefficients y)).map (· % primes i)).length = 15360 := fun i => by
      simp only [vals, List.length_map, List.length_ofFn]
    have h1 := h.1
    refine List.ext_getElem (by rw [flatMap_const_length l, nats_length, List.length_finRange]; omega) fun n h2 h3 => ?_
    rw [nats_length] at h2
    have a : n / 15360 < 6 := by omega
    have b : n % 15360 < 60 * 256 := by omega
    have e1 := flatMap_const_get l (List.finRange 6) (n / 15360) (n % 15360) ⟨_, a⟩ (by simp [a]) b
    have e2 := h.2 _ a _ b
    rw [Nat.div_add_mod] at e1 e2
    rw [getElem!_pos v n h2, hp ⟨_, a⟩, coefficient, dif_pos b] at e2
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem h3, e1, List.getElem?_map, vals, List.getElem?_ofFn, dif_pos b]
    simp only [nats, List.getElem_map, e2, Option.map_some]
  refine ⟨fun x hx => ?_, by rw [e, ringBytes]⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have h1 := h.1
  have := h.2 (n / 15360) (by omega) (n % 15360) (by omega)
  rw [Nat.div_add_mod, getElem!_pos v n hn] at this
  obtain ⟨-, e2, e3⟩ := primes_val (n / 15360) (by omega)
  exact this ▸ (Nat.mod_lt _ (by omega)).trans e3

@[step] theorem ciphertext_hash_spec (c : graupel_fhe.opening.Ciphertext) (ct : Ciphertext) (hc : HoldsCiphertext c ct) :
    @engine.ciphertext_hash C.X C.table.ring c ⦃ d => dig d = C.F.hash (.ciphertext ct) ⦄ := by
  unfold engine.ciphertext_hash graupel_fhe.opening.DEGREE graupel_fhe.kernel.ROW hash.ciphertext
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn' : n.val = 15360 := by scalar_tac
  step with Ring.residues_spec C.ring _ n ct.1 (by omega) (by rw [vec_deref_val]; exact hc.1) as ⟨z, hz⟩
  rw [hn'] at hz
  have h0 := ringBytes_of_limbs hz
  step with sharing_write_spec z.val.deref (by rw [Slice.length, vec_deref_val, hz.1]) (by rw [Slice.length, vec_deref_val, hz.1]; decide)
    (by rw [vec_deref_val]; exact h0.1) as ⟨c0, hc0⟩
  step as ⟨m, hm⟩
  have hm' : m.val = 15360 := by scalar_tac
  step with Ring.residues_spec C.ring _ m ct.2 (by omega) (by rw [vec_deref_val]; exact hc.2) as ⟨w, hw⟩
  rw [hm'] at hw
  have h1 := ringBytes_of_limbs hw
  step with sharing_write_spec w.val.deref (by rw [Slice.length, vec_deref_val, hw.1]) (by rw [Slice.length, vec_deref_val, hw.1]; decide)
    (by rw [vec_deref_val]; exact h1.1) as ⟨c1, hc1⟩
  exact C.hashes.ciphertext _ _ ct (by rw [vec_deref_val, hc0, vec_deref_val, h0.2]) (by rw [vec_deref_val, hc1, vec_deref_val, h1.2])

theorem lock_hash_spec (v : Str 64#usize) (y : Std.Array graupel_fhe.opening.Ciphertext 5#usize) (first : Bool) (ct : Fin 5 → Ciphertext)
    (hp : ∀ j : Fin 5, ∀ c ∈ y.val[j.val]?, HoldsHalves first c (ct j)) : @engine.lock_hash C.X C.table.ring v y ⦃ d =>
      dig d = C.F.hash (.lock (dig v) fun j => C.F.hash (.half (ct j).2)) ⦄ := by
  have hy : y.val.length = 5 := by simp
  unfold engine.lock_hash graupel_fhe.lock.LOCK_KEYS
  have loop : @engine.lock_hash_loop C.X ⟨0#usize, 5#usize⟩ C.table.ring y (Array.repeat 5#usize (Array.repeat 64#usize 0#u8)) ⦃ l =>
      ∀ j : Fin 5, dig l.val[j.val]! = C.F.hash (.half (ct j).2) ⦄ := by
    unfold engine.lock_hash_loop
    refine index_loop _ (fun n (l : Std.Array (Str 64#usize) 5#usize) => ∀ j : Fin 5, j.val < n →
      dig l.val[j.val]! = C.F.hash (.half (ct j).2)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro n it it' l hn e hl
      have hn' : n.val < 5 := by scalar_tac
      have ll : l.val.length = 5 := by simp
      simp only [engine.lock_hash_loop.body, e, bind_tc_ok, graupel_fhe.opening.DEGREE, graupel_fhe.kernel.ROW,
        hash.ciphertext_half, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨c, hc⟩
      have hc' := (hp ⟨n.val, hn'⟩ c (by rw [hc]; exact List.getElem?_eq_getElem _)).2
      step as ⟨m, hm⟩
      have hm' : m.val = 15360 := by scalar_tac
      step with Ring.residues_spec C.ring _ m (ct ⟨n.val, hn'⟩).2 (by omega) (by rw [vec_deref_val]; exact hc') as ⟨w, hw⟩
      rw [hm'] at hw
      have h1 := ringBytes_of_limbs hw
      step with sharing_write_spec w.val.deref (by rw [Slice.length, vec_deref_val, hw.1])
        (by rw [Slice.length, vec_deref_val, hw.1]; decide) (by rw [vec_deref_val]; exact h1.1) as ⟨c1, hc1⟩
      step with C.hashes.half c1.val.deref _ (by rw [vec_deref_val, hc1, vec_deref_val, h1.2]) as ⟨d, hd⟩
      step as ⟨l', hl'⟩
      refine ⟨_, rfl, fun j hj => ?_⟩
      by_cases ej : j.val = n.val
      · obtain rfl : j = ⟨n.val, hn'⟩ := Fin.ext ej
        rw [← hd, hl']; simp [ll, hn']
      · rw [← hl j (by omega), hl']; simp [List.getElem?_set, Ne.symm ej]
    · intro it it' l e hl
      simp only [engine.lock_hash_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun j => hl j j.2⟩
  step with loop as ⟨l, hl⟩
  have ll : l.val.length = 5 := by simp
  refine C.hashes.lock v l _ (List.ext_getElem (by simp) fun j h1 h2 => ?_)
  have hj : j < 5 := by simpa using h2
  rw [List.getElem_map, List.getElem_ofFn, ← hl ⟨j, hj⟩, getElem!_pos l.val j (by omega)]

@[step] theorem public_vectors_spec (id : Str 48#usize) :
    @engine.public_vectors C.X id ⦃ v => nats v.val = vals (C.σ.symm (C.O (.streams (fixed 48 id.val)))) ⦄ := by
  unfold engine.public_vectors graupel_fhe.circuit.residues.DERIVED_ROWS graupel_fhe.circuit.residues.SEED_ROWS
    graupel_fhe.circuit.residues.ROTATIONS graupel_fhe.circuit.residues.OUTPUTS graupel_fhe.circuit.residues.STEPS hash.streams
  step as ⟨n, hn⟩
  obtain rfl : n = 48#usize := by scalar_tac
  exact C.oracles.streams id
end Refine.Graupel
