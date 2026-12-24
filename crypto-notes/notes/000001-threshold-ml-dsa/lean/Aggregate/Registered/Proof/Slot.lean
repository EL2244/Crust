import Aggregate.Flat.Proof.Digest.Meaning
import Aggregate.Flat.Proof.Frame
import Aggregate.Flat.Proof.Slot
import Aggregate.Registered.Statement
import Digest.Family.Proof.Decode
open Aggregate.Flat.DigestRing Aggregate.Iop.MessageClaim

/-! # The registered form: what a witness means -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot
open Aggregate.Circuit.Rounds.Circ.Slot.Each Aggregate.Iop.Decode Aggregate.Built Aggregate.Built.Table Aggregate.Flat
open Aggregate.Iop.Fields (K)

theorem sw_eq (m : List Circuit.Octet) : Iop.MessageClaim.sw m = Slot.sw m := by
  funext i
  simp only [Iop.MessageClaim.sw, Iop.MessageClaim.selWords, Slot.sw, Slot.selWords, Flat.chunks_eq]
  rfl

theorem in_slot {E : Type} [Field E] [Algebra K E] (Y : E) {s j : ℕ} (hj : j < s) (m : List Circuit.Octet) :
    (bool8 Y s (Iop.MessageClaim.sw m)).inSlot j = slotCirc m := by
  rw [← with_words, sw_eq]
  show remap eachCirc _ _ = _
  rw [eachCirc, remap_remap, remap_remap]
  congr 1
  · funext p k
    by_cases hp : p ∈ Each.pub <;> simp [hp, bool8, hj]
  · funext r; simp [bool8, hj]

/-- A slot that meets the circuit of the message and the rows of a registered key unpacks to a valid signature. -/
theorem valid {x : Claim} (hx : x.Sized) {T : Pairs} {P : Pub} {j : ℕ} (hp : x.Present T (P.index j)) {z : ℕ → Compact.W}
    (hchk : (slotCirc x.message).check z) (hR : (P.flat (x.listed T)).Ring j z) (hT : P.Tr (x.listed T) j z) :
    ∃ b, Fips204.verifyInternal Fips204.ml65 Fips204.real b (x.key (P.index j)) x.message
      (Flat.unpack (x.key (P.index j)) x.message (digitsOf (blk z))) = some true := by
  have hi := hp.1
  obtain ⟨hk, hA⟩ := hx.2.2.2.2.2.2 (x.key (P.index j)) (by
    rw [Claim.key, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  have hA' := (Option.some_get hA.choose_spec).symm
  generalize hE : (Fips204.expandA Fips204.ml65 Fips204.real hA.choose _).get hA.choose_spec = A at hA'
  have hm := slot_sound _ hx.2.2.2.1 z hchk
  have htr := (tr_eq (S := ⟨x.keys.length, x.key, [], 0, 0⟩) (j := P.index j) (z := z) fun u hu => by
    have e : ntt (red fun v => rowTR ⟨x.keys.length, x.key, [], 0, 0⟩ (P.index j) v) = ntt (red fun v => Iop.Decode.bits (blk z) 252 4 v) := by
      funext i
      rw [← transform_eq fun v => Iop.Decode.bits (blk z) 252 4 v, ← hT i i.2, ← transform_eq fun v => rowTR _ _ v]
      simp only [Claim.listed, if_pos hp, if_pos hi, show ¬ (36 < 30 ∧ i.val < 256) by omega, show ¬ 36 - 30 < 6 by omega, dite_false,
        rowTR, Hash.shake_eq]
    have := congrFun (ntt_injective e) ⟨u, hu⟩
    exact (ZMod.intCast_eq_intCast_iff _ _ 8380417).1 (by push_cast; exact sub_eq_zero.2 this)).2
  have hag := agrees_of (A := fun k m i => A[k][m][i]) (t1 := (pkDecode (x.key (P.index j))).2) (z := z) fun k i => by
    have := hR k i
    have a (m : Fin 5) : (x.listed T).row (P.index j) (5 * k + m) i = A[k][m][i] := by
      have := k.2; have := m.2
      simp only [Claim.listed, if_pos hp, dif_pos (show 5 * k.val + m.val < 30 ∧ i.val < 256 from ⟨by omega, i.2⟩), expand,
        dif_pos hA, hE]
      congr <;> omega
    have t : (x.listed T).row (P.index j) (30 + k) i = -ntt (red fun n => (pkDecode (x.key (P.index j))).2 k n * 2 ^ d) i := by
      simp only [Claim.listed, if_pos hp, show ¬ (30 + k.val < 30 ∧ i.val < 256) by omega, dite_false,
        Nat.add_sub_cancel_left, dif_pos k.2, transform_eq fun u => if h : u < 256 then _ else 0]
      congr 3
      funext n
      simp only [dif_pos n.2]
      rw [mul_comm, ← Std.pkDecode_snd]
      rfl
    simpa only [Pub.flat, a, t, neg_neg] using this
  have hct := hm.ct _ hag
  obtain ⟨c, hsib, -, hmask⟩ := hm.sib
  have hc' : (fun n : Fin 256 => bit (posBit z n) - bit (negBit z n)) = c := by
    funext n
    have := sibFips_ternary Shake.shake256 (ctB z) n
    rw [sibFips_of_cap Shake.isXof hsib] at this
    rw [(hmask n).1, (hmask n).2]
    rcases this with h | h | h <;> rw [h] <;> decide
  have ten (u : Fin 256) : Digest.digit (Table.digits (digit (blk z))) 10 u = hc (blk z) u := digit_digits _ (by omega) u
  rw [Flat.unpack, regroup_digits, signatureOf, reach, dif_pos hA]
  refine Std.accepts hA' hk (Table.digits (digit (blk z))) (fun m n => Z (blk z) m n - 524091) (hB z) c (ctB z) (capOf x.message)
    (fun m u => ?_) (fun k u => by rw [ten, (hc_bits z u).1]) (fun u => ?_) (fun m u => ?_) hm.hint hsib ?_
  · have := m.2
    rw [digit_digits _ (by omega), digit_digits _ (by omega), ← lo_add_hi]
    unfold digit
    rw [if_pos this, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · have h := hc_range (blk z) u
    rw [ten, ← hc']
    dsimp only
    rw [← (hc_bits z u).2.1, ← (hc_bits z u).2.2, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    generalize hc (blk z) u = y at *
    unfold bit
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  · have := Z_range (blk z) m u
    rw [abs_le]; constructor <;> omega
  · rw [← hc', ← htr, ← hm.mu]
    exact hct

/-- A digit is below the sum of its places, and its bits are the planes. -/
theorem digit_bits (c : Cut) (L : ℕ → Compact.W) (g u : ℕ) :
    (0 ≤ c.digit L g u ∧ c.digit L g u ≤ (∑ e ∈ range c.bd, if c.bd * g + e < 108 then 2 ^ e else 0 : ℕ)) ∧
      ∀ k < c.bd, c.bd * g + k < 108 → c.digit L g u / 2 ^ k % 2 = plane L (planeAt (c.bd * g + k)) u := by
  have e : c.digit L g u = (∑ e ∈ range c.bd,
      if c.bd * g + e < 108 ∧ plane L (planeAt (c.bd * g + e)) u = 1 then 2 ^ e else 0 : ℕ) := by
    rw [Cut.digit, Nat.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : c.bd * g + e < 108 <;> rcases DigestRing.plane_bit L (planeAt (c.bd * g + e)) u with a | a <;> simp [h, a]
  rw [e]
  refine ⟨⟨Int.natCast_nonneg _, Nat.cast_le.2 (sum_le_sum fun e _ => by split_ifs <;> simp_all)⟩, fun k hk h => ?_⟩
  have := (testBit_sum (fun e => c.bd * g + e < 108 ∧ plane L (planeAt (c.bd * g + e)) u = 1) c.bd).2 k
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at this
  generalize (∑ e ∈ range c.bd,
    if c.bd * g + e < 108 ∧ plane L (planeAt (c.bd * g + e)) u = 1 then 2 ^ e else 0 : ℕ) = x at this ⊢
  have m := Nat.mod_lt (x / 2 ^ k) two_pos
  rw [show ((x : ℤ) / 2 ^ k % 2) = (x / 2 ^ k % 2 : ℕ) by push_cast; rfl]
  rcases DigestRing.plane_bit L (planeAt (c.bd * g + k)) u with a | a <;> rw [a] at this ⊢
  · have : x / 2 ^ k % 2 ≠ 1 := fun b => by simpa using this.1 b
    omega
  · rw [this.2 ⟨hk, h, rfl⟩]; rfl

theorem sevens_digits (k : Fin 3) (L : ℕ → Compact.W) : inSevens ⟨k, digitsAt k L⟩ = digitsOf L := by
  have : ∀ k : Fin 3, let bd := (cutOf (10 + 2 * k)).bd; 0 < bd ∧ ∀ t < 108, t / bd / 16 < (member k).cols := by decide
  obtain ⟨pos, fit⟩ := this k
  have one (u t : ℕ) (hu : u < 256) : let bd := (cutOf (10 + 2 * k)).bd
      (if h : t < 108 ∧ t / bd / 16 < (member k).cols then digitsAt k L 0 ⟨t / bd / 16, h.2⟩
        (.ofNat _ (16 * u + t / bd % 16)) / 2 ^ (t % bd) % 2 else 0) = if t < 108 then plane L (planeAt t) u else 0 := by
    intro bd
    by_cases h : t < 108
    · rw [dif_pos ⟨h, fit _ h⟩, if_pos h]
      have := (digit_bits (cutOf (10 + 2 * k)) L (t / bd) u).2 _ (Nat.mod_lt t pos) (by rw [Nat.div_add_mod]; exact h)
      rw [Nat.div_add_mod] at this
      show (cutOf (10 + 2 * k)).digit L ((16 * u + t / bd % 16) % 4096 % 16 + 16 * (t / bd / 16))
        ((16 * u + t / bd % 16) % 4096 / 16) / _ % 2 = _
      rw [Nat.mod_eq_of_lt (show 16 * u + t / bd % 16 < 4096 by omega),
        show (16 * u + t / bd % 16) % 16 + 16 * (t / bd / 16) = t / bd by omega,
        show (16 * u + t / bd % 16) / 16 = u by omega, this]
    · rw [dif_neg fun a => h a.1, if_neg h]
  funext a b v
  have hv : v.val < 4096 := v.2
  show inSevens ⟨k, digitsAt k L⟩ a b v = digit7 L v
  rw [digit7_eq]
  unfold inSevens
  rw [Matrix.of_apply, Digest.Poly.of_apply]
  refine @sum_congr ℕ ℤ _ _ _ _ _ rfl fun e _ => ?_
  rw [← one _ _ (show v.val / 16 < 256 by omega)]
  dsimp only
  split_ifs
  · rfl
  · exact (mul_zero _).symm

open Digest.Family in
/-- The relation of the rounds implies that of the member. -/
theorem opens_member {P : Pub} {k : Fin 3} (hc : P.cut = cutOf (10 + 2 * k)) {L : Keys} {z} (h : P.Opens L z)
    {M : ℕ → KeyMatrix flatRing} {D : Value (member k)} (hM : ∀ a, ∀ j < P.s, ∀ t : Fin 4096, L.mat a (P.index j) t = M j (Flat.half a) 0 t)
    (hD : ∀ a g, ∀ v : Fin 4096, P.shown g.val a v = D (Flat.half a) g v) :
    Digest.Family.Opens (member k) M (range P.s) D fun j => digitsAt k (blk (z j)) := by
  have facts : ∀ k : Fin 3, let c := cutOf (10 + 2 * k); let top (g : ℕ) := ∑ e ∈ range c.bd, if c.bd * g + e < 108 then 2 ^ e else 0
      (member k).cols = 2 ^ c.lc ∧ (∀ g < (member k).cols, ∀ r < 16,
        top (r + 16 * g) ≤ ![127, if r = 15 then 7 else 127, 15] k ∧ ![127, if r = 15 then 7 else 127, 15] k ≠ 0) ∧
      ∀ g < (member k).cols, ∀ a : Fin 2, ∀ r < 16, ∑ f ∈ range c.errors,
        (if c.cipher f = g ∧ (c.dropped f).1 = a ∧ f % 16 = r then (c.dropped f).2 * top (f % c.fr) else 0) ≤
          ![(member k).ρ, (member k).ρ'] a := by decide +kernel
  obtain ⟨f1, f2, f3⟩ := facts k
  refine ⟨fun j _ c g u => ?_, fun t g u b hb => ?_⟩
  · obtain ⟨d0, d1⟩ := (digit_bits (cutOf (10 + 2 * k)) (blk (z j)) (u % 16 + 16 * g) (u / 16)).1
    exact ⟨d0, d1.trans (Nat.cast_le.2 (f2 g g.2 _ (Nat.mod_lt _ (by norm_num))).1)⟩
  obtain ⟨a, rfl, rfl⟩ : ∃ a : Fin 2, t = Flat.half a ∧ b = ![(member k).ρ, (member k).ρ'] a := by
    rcases t with t | t <;> obtain rfl := Subsingleton.elim t 0
    · exact ⟨0, rfl, (Option.some.inj hb).symm⟩
    · rw [allowance, if_neg (f2 g g.2 _ (Nat.mod_lt _ (by norm_num))).2] at hb
      exact ⟨1, rfl, (Option.some.inj hb).symm⟩
  have := h g (by rw [hc, ← f1]; exact g.2) a u u.2
  rw [hD, hc] at this
  generalize he : (∑ f ∈ range (cutOf (10 + 2 * k)).errors, _ : ℤ) = err at this
  have e0 : 0 ≤ err := he ▸ sum_nonneg fun f _ => by
    split_ifs
    exacts [mul_nonneg (Int.natCast_nonneg _) (digit_bits _ _ _ _).1.1, le_rfl]
  have e1 : err ≤ (![(member k).ρ, (member k).ρ'] a : ℕ) := by
    refine he ▸ le_trans ?_ (Nat.cast_le.2 (f3 g g.2 a _ (Nat.mod_lt u (by norm_num))))
    rw [Nat.cast_sum]
    refine sum_le_sum fun f _ => ?_
    split_ifs with x y y
    · exact_mod_cast mul_le_mul_of_nonneg_left (digit_bits _ _ _ _).1.2 (Int.natCast_nonneg ((cutOf (10 + 2 * k)).dropped f).2)
    · exact (y x.2).elim
    · exact Int.natCast_nonneg _
    · exact le_rfl
  refine ⟨err.toNat, Int.toNat_le.2 e1, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg e0, Matrix.sum_apply, Digest.Poly.sum_apply]
  refine this.trans (sum_congr rfl fun j hj => ?_)
  rw [Matrix.mul_apply, Fin.sum_univ_one, mul_comm (M j _ _), Digest.Poly.mul_apply, sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [hM a j (mem_range.1 hj), Digest.Poly.sign]
  show _ = _ * ((((cutOf (10 + 2 * k)).digit (blk (z j)) ((u - t : Fin 4096).val % 16 + 16 * g) ((u - t : Fin 4096).val / 16) : ℤ) :
    ZMod p) * _)
  rw [Digest.Poly.sub_val]
  by_cases c : t ≤ u
  · rw [if_pos c, if_pos c, if_pos (show t.val ≤ u.val from c), one_mul, mul_comm (M j _ _ _)]
  · rw [if_neg c, if_neg c, if_neg (show ¬ t.val ≤ u.val from c), add_comm 4096]
    push_cast
    ring

/-- An absent index has no slot. -/
theorem Proof.absent : Absent := fun x T P j z h hT => by
  have e : ntt (red fun v : Fin 256 => if v.val < 128 then (16 : ℤ) else 0) =
      ntt (red fun v : Fin 256 => Iop.Decode.bits (blk z) 252 4 v) := by
    funext i
    rw [← transform_eq fun v => Iop.Decode.bits (blk z) 252 4 v, ← hT i i.2,
      ← transform_eq fun v => if v < 128 then (16 : ℤ) else 0]
    simp [Claim.listed, h]
  have := congrFun (ntt_injective e) 0
  have r := bits_range (blk z) 252 4 0
  have := (ZMod.intCast_eq_intCast_iff _ _ 8380417).1 this
  simp only [Int.ModEq, Fin.val_zero] at this
  norm_num at this r
  omega

/-- The bits of a registered row give its fields back. -/
theorem tree_of_leaf (L : Keys) (n : ℕ) {leaf : ℕ → ℕ → ℕ} (h : ∀ x < 2 ^ 23, ∀ j, leaf x j = ((L.leaf n x).getD j 0).val) :
    L.Tree n leaf := fun x hx => by
  have bit : ∀ k < 8704, (leaf x (k / 64)).testBit (k % 64) = L.bit n x k := fun k hk => by
    rw [h x (by omega), Keys.leaf, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      Fin.val_ofNat, Nat.mod_eq_of_lt (testBit_sum _ 64).1, (testBit_sum _ 64).2, Nat.div_add_mod]
    simp [hx, Nat.mod_lt]
  have sum : ∀ (len v : ℕ), v < 2 ^ len → (∑ a ∈ range len, if v.testBit a then 2 ^ a else 0) = v := fun len v hv =>
    Nat.eq_of_testBit_eq fun i => by
      rw [(testBit_sum (fun a => v.testBit a = true) len).2]
      by_cases hi : i < len
      · simp [hi]
      · simp [hi, Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hi)))]
  refine ⟨fun c hc => ?_, fun a c hc => ?_⟩
  · rw [← ZMod.natCast_zmod_val (∑ z ∈ _, _), ← sum 23 _ ((ZMod.val_lt _).trans (by norm_num))]
    refine congrArg _ (sum_congr rfl fun a ha => ?_)
    have := mem_range.1 ha
    rw [bit _ (by omega), Keys.bit, if_pos (show 23 * c + a < 3404 by omega), show (23 * c + a) / 23 = c by omega, show (23 * c + a) % 23 = a by omega]
  · rw [← ZMod.natCast_zmod_val (∑ z ∈ _, _), ← sum 41 _ ((ZMod.val_lt _).trans (by norm_num))]
    refine congrArg _ (sum_congr rfl fun b hb => ?_)
    have := mem_range.1 hb
    have := a.2
    rw [bit _ (by omega), Keys.bit, if_neg (show ¬ 3404 + 41 * (64 * a.val + c) + b < 3404 by omega)]
    simp only [show (3404 + 41 * (64 * a.val + c) + b - 3404) / 41 = 64 * a.val + c by omega,
      show (3404 + 41 * (64 * a.val + c) + b - 3404) % 41 = b by omega, show (64 * a.val + c) % 64 = c by omega,
      show 3404 + 41 * (64 * a.val + c) + b < 8652 by omega, decide_true, Bool.true_and,
      show (if 64 * a.val + c < 64 then 0 else 1 : Fin 2) = a by fin_cases a <;> simp [hc]]

end Aggregate.Registered
