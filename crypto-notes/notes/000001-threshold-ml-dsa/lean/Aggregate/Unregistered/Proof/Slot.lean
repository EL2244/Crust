import Aggregate.Built.Proof.Digest
import Aggregate.Statement.Module
import Aggregate.Unregistered.Proof.Key.WideAll
import Aggregate.Unregistered.Statement.KeyTable.Ok
open Aggregate.Circuit.Ring

/-! # A slot for an unregistered key unpacks to a signature that the standard's verifier accepts -/

noncomputable section
namespace Aggregate.Unregistered.Slot
open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Iop.Decode Aggregate.Circuit.Unregistered Aggregate.Circuit.Unregistered.KOk
open Aggregate.Circuit.Rounds.Circ.Slot
open Fips204 (real ml65 expandA)
open Fips204.Keccak (State lane keccakF xorBlock pad readByte)
open Aggregate.Built.Hash

theorem pad_bits : ∀ i ∈ range 1600, 272 ≤ i → (((0x1F :: List.replicate 132 0 ++ [0x80] : List (Fin 256)).getD
    (i / 8 - 34) 0).val.testBit (i % 8) && decide (i < 1344)) = decide (i < 277 ∨ i = 1343) := by decide +kernel

theorem first_eq (seed : List Octet) (h : seed.length = 34) :
    bitsOf (xorBlock (Vector.replicate 25 0) (Fips204.part (pad 168 0x1F seed) (168 * 0) 168)) = Sh.first seed := by
  funext x y z
  have hx := x.2; have hy := y.2; have hz := z.2
  have e : pad 168 0x1F seed = seed ++ (0x1F :: List.replicate 132 0 ++ [0x80]) := by simp only [pad, h]; rfl
  rw [bitsOf, xorBlock, xorFrom_bit _ 0 _ _ (by omega), e, Sh.first, Sh.padBit]
  generalize hi : 64 * (5 * y.val + x.val) + z.val = i
  have z0 : (Fips204.Keccak.lane (Vector.replicate 25 0 : State) (x.val + 5 * y.val)).getLsbD z = false := by
    simp [Fips204.Keccak.lane, show x.val + 5 * y.val < 25 by omega]
  rw [z0, show 8 * (x.val + 5 * y.val) + z.val / 8 - 0 = i / 8 by omega, show z.val % 8 = i % 8 by omega, Fips204.part,
    List.drop_zero, List.take_of_length_le (by simp [h])]
  simp only [Nat.zero_le, decide_true, Bool.true_and, Bool.false_xor]
  split_ifs with c
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), h, ← pad_bits i (mem_range.2 (by omega)) (by omega)]
    by_cases d : i < 1344
    · simp [d]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp

theorem iterate_eq (k : ℕ) (A : State) : bitsOf (keccakF^[k] A) = Zerocheck.keccakF^[k] (bitsOf A) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', keccakF_eq, ih]

/-- The two definitions of SHAKE128 agree on seeds of 34 bytes. -/
theorem g_eq (seed : List Octet) (h : seed.length = 34) (ℓ p : ℕ) (hp : p < ℓ) :
    (shake128 (bytesToBits seed) ℓ).getD p 0 = real.G seed p := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < 8
  · have hl : (pad 168 0x1F seed).length / 168 = 1 := by simp [pad, h]
    have e : real.G seed p = readByte (keccakF^[p / 168] (keccakF (xorBlock (Vector.replicate 25 0)
        (Fips204.part (pad 168 0x1F seed) (168 * 0) 168)))) (p % 168) := by
      show Fips204.Keccak.shake128 seed p = _
      rw [Fips204.Keccak.shake128_form, Fips204.Keccak.sponge_form, Fips204.Keccak.absorb, hl]; rfl
    rw [Sh.byte_bit seed h ℓ p j hp hj, Sh.sbit, Shake.ofState_getD, if_pos (by omega), Sh.stAt, ← first_eq seed h,
      ← iterate_eq, e, Function.iterate_succ_apply, bitsOf, readByte, show (8 * p + j) / 1344 = p / 168 by omega]
    simp only [Fin.val_ofNat]
    generalize keccakF^[p / 168] _ = B
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, ← BitVec.getLsbD,
      BitVec.getLsbD_ushiftRight]
    congr 2 <;> omega
  · have big : ∀ b : Fin 256, b.val.testBit j = false := fun b =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.2 (by
        rw [show (256 : ℕ) = 2 ^ 8 from rfl]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [big, big]

theorem loop_spec (seed : List Octet) : ∀ (fuel : ℕ) (a : List ℕ) (n : ℕ) (r : List ℕ × ℕ), rejLoop seed fuel a n = some r →
    a.length ≤ 256 → (List.range (a.length + n)).filterMap (draw seed) = a →
    r.1.length = 256 ∧ (List.range (r.1.length + r.2)).filterMap (draw seed) = r.1
  | 0, a, n, r, h, hl, ha => by
    by_cases c : a.length < 256
    · rw [Lp.loop_zero, if_pos c] at h; cases h
    · rw [Lp.loop_zero, if_neg c] at h; cases h; exact ⟨le_antisymm hl (not_lt.1 c), ha⟩
  | fuel + 1, a, n, r, h, hl, ha => by
    by_cases c : a.length < 256
    · rw [Lp.loop_succ, if_pos c] at h
      cases e : draw seed (a.length + n) with
      | none =>
        rw [e] at h
        exact loop_spec seed fuel a (n + 1) r h hl (by
          rw [← Nat.add_assoc, List.range_succ, List.filterMap_append, ha]; simp [e])
      | some x =>
        rw [e] at h
        refine loop_spec seed fuel (a ++ [x]) n r h (by simp; omega) ?_
        rw [List.length_append, List.length_singleton, Nat.add_right_comm, List.range_succ, List.filterMap_append, ha]
        simp [e]
    · rw [Lp.loop_succ, if_neg c] at h; cases h; exact ⟨le_antisymm hl (not_lt.1 c), ha⟩

theorem draws {seed : List Octet} (h : seed.length = 34) :
    (fun t => Fips204.coeffFromThreeBytes (real.G seed (3 * t)) (real.G seed (3 * t + 1)) (real.G seed (3 * t + 2))) =
      fun t => (draw seed t).map (Nat.cast : ℕ → Fips204.Fq) := funext fun t => by
  simp only [draw, g_eq seed h (3 * (t + 1)) _ (show 3 * t < _ by omega), g_eq seed h (3 * (t + 1)) _
    (show 3 * t + 1 < _ by omega), g_eq seed h (3 * (t + 1)) _ (show 3 * t + 2 < _ by omega),
    coeffFromThreeBytes, Fips204.coeffFromThreeBytes]
  generalize 2 ^ 16 * _ + _ + _ = z
  have : ((z : ℤ) < q) = (z < Fips204.q) := propext (by unfold q Fips204.q; omega)
  simp only [this]
  split_ifs <;> rfl

/-- Within the cut, the standard's sampler ends in 280 turns with the same coefficients. -/
theorem rej_eq {seed : List Octet} (h : seed.length = 34) {f : ℕ → ℕ} {n : ℕ} (hn : n ≤ 24)
    (hr : RejNTTPoly seed ((List.range 256).map f) n) :
    Fips204.rejNTTPoly real ⟨0, 0, 280, 0⟩ seed = some (.ofFn fun u => (f u : Fips204.Fq)) := by
  obtain ⟨fuel, hf⟩ := hr
  obtain ⟨len, this⟩ := loop_spec seed fuel [] 0 _ hf (by simp) rfl
  dsimp only at len this
  rw [len] at this
  refine Fips204.rejNTTPoly_keeps (X := real) seed ⟨0, 0, 256 + n, 0⟩ ⟨0, 0, 280, 0⟩
    ⟨le_rfl, le_rfl, by dsimp only; omega, le_rfl⟩ _ ?_
  simp only [Fips204.rejNTTPoly]
  rw [draws h, ← List.map_filterMap, this, Fips204.first256_eq_some]
  exact ⟨by simp, fun j => by simp [List.getD_eq_getElem?_getD]⟩

theorem agrees_own' {pk : List Octet} {Z0 : ℕ → W}
    (ht : ∀ (k : Fin 6) (u : Fin 256), (t1Coef Z0 k u : ℤ) = (pkDecode pk).2 k u)
    (hr : SixRows (ownRows Z0) (blockL Z0)) :
    Agrees (Z0 ∘ sigWord) (line9 (fun k m u => (aCoef Z0 k m u : ℕ)) (fun m n => Z (blk (Z0 ∘ sigWord)) m n - 524091)
      (fun n => bit (posBit (Z0 ∘ sigWord) n) - bit (negBit (Z0 ∘ sigWord) n)) (pkDecode pk).2) := by
  set z := Z0 ∘ sigWord with hz
  refine agrees (R := fun c => if c < 30 then ownRows Z0 c else if c < 36 then fun u => ownRows Z0 c u % q
    else bits (blk z) 252 4) (fun k u hu => ⟨fun m => ?_, ?_⟩) ⟨?_, fun u _ => ?_⟩
  · have hk := k.2
    have hm := m.2
    try beta_reduce
    rw [if_pos (by omega), ownRows, if_pos (by omega), show (5 * k + m : ℕ) / 5 = k by omega,
      show (5 * k + m : ℕ) % 5 = m by omega]
  · have hk := k.2
    try beta_reduce
    rw [if_neg (by omega), if_pos (by omega), ownRows, if_neg (by omega), Nat.add_sub_cancel_left,
      Iop.Decode.coef, dif_pos hu, ← ht k ⟨u, hu⟩]
  · obtain ⟨w, hw⟩ := hr
    refine ⟨w, fun k hk u hu => ⟨(hw k hk u hu).1, Int.ModEq.trans ?_ (hw k hk u hu).2⟩⟩
    refine Int.ModEq.sub_right _ (Int.ModEq.add (Int.ModEq.sum fun m hm => ?_) ?_)
    · have := mem_range.1 hm
      try beta_reduce
      rw [if_pos (by omega)]
      rfl
    · try beta_reduce
      rw [if_neg (by omega), if_pos (by omega)]
      exact mulX_modEq hu (fun _ _ => Int.mod_modEq _ _) fun _ _ => Int.ModEq.refl _
  · simp

/-- A slot that meets both circuits, the ring rows and its record. -/
theorem valid {pk M : List Octet} {Z0 : ℕ → W} (hpk : pk.length = 1952) (hchk : fullCirc.check Z0)
    (hH : Holds (rowOf pk (real.h (real.h pk 64 ++ M) 64)) Z0) (hr : SixRows (ownRows Z0) (blockL Z0)) :
    ∃ b', Fips204.verifyInternal ml65 real b' pk M
      (signatureOf real pk M (Built.Table.digits (digit (blockL Z0)))) = some true := by
  obtain ⟨hx, ht, hm, hin⟩ := wide_sound pk _ Z0 hpk (Fips204.h_length _ _) hchk hH
  have hag := agrees_own' ht hr
  let A : Vector (Vector Fips204.Rq 5) 6 := .ofFn fun k => .ofFn fun m => .ofFn fun u => (aCoef Z0 k m u : Fips204.Fq)
  have hA : expandA ml65 real ⟨0, 0, 280, 0⟩ (Fips204.pkDecode ml65 pk).1 = some A := by
    refine (Fips204.every_eq_some _ _).2 fun k => (Fips204.every_eq_some _ _).2 fun m => ?_
    obtain ⟨n, hn, h⟩ := hx k k.2 m m.2
    have l : (seedOf (pkDecode pk).1 k m).length = 34 := by
      simp [seedOf, pkDecode, integerToBytes, Circuit.slice, hpk]
    have := rej_eq l hn h
    have e : seedOf (pkDecode pk).1 k m = (Fips204.pkDecode ml65 pk).1 ++ Fips204.integerToBytes m 1 ++
        Fips204.integerToBytes k 1 := by simp [seedOf, Built.Std.pkDecode_fst, integerToBytes, Fips204.integerToBytes]
    simp only [A, Fin.getElem_fin, Vector.getElem_ofFn]
    exact e ▸ this
  have ends : ∃ b, (expandA ml65 real b (Fips204.pkDecode ml65 pk).1).isSome := ⟨_, by rw [hA]; rfl⟩
  have hA' : expandA ml65 real (reach real pk) (Fips204.pkDecode ml65 pk).1 = some A := by
    rw [reach, dif_pos ends]
    obtain ⟨A', e⟩ := Option.isSome_iff_exists.1 ends.choose_spec
    let c := ends.choose
    have e1 := Fips204.expandA_keeps _ c ⟨c.ball, c.bounded, max c.ntt 280, c.tries⟩
      ⟨le_rfl, le_rfl, le_max_left _ _, le_rfl⟩ _ e
    have e2 := Fips204.expandA_keeps _ ⟨0, 0, 280, 0⟩ ⟨c.ball, c.bounded, max c.ntt 280, c.tries⟩
      ⟨Nat.zero_le _, Nat.zero_le _, le_max_right _ _, Nat.zero_le _⟩ _ hA
    rw [e, Option.some.inj (e1.symm.trans e2)]
  have eA : (fun (k : Fin 6) (m : Fin 5) (i : Fin 256) => A[k][m][i]) = fun (k : Fin 6) (m : Fin 5) (u : Fin 256) =>
      ((aCoef Z0 k m u : ℕ) : Ring.F) := by
    funext k m i; simp only [A, Fin.getElem_fin, Vector.getElem_ofFn]
  unfold blockL
  generalize Z0 ∘ sigWord = z at *
  have hct := hm.ct _ hag
  rw [hin] at hct
  obtain ⟨c, hsib, hmask⟩ := hm.sib
  have hc' : (fun n : Fin 256 => bit (posBit z n) - bit (negBit z n)) = c := by
    funext n
    have := sibFips_ternary Shake.shake256 (ctOut z) n
    rw [sibFips_of_cap Shake.isXof hsib] at this
    rw [(hmask n).1, (hmask n).2]
    rcases this with h | h | h <;> rw [h] <;> decide
  have ten (u : Fin 256) : Digest.digit (Built.Table.digits (digit (blk z))) 10 u = hc (blk z) u :=
    Built.Table.digit_digits _ (by omega) u
  refine Built.Std.accepts hA' hpk _ (fun m n => Z (blk z) m n - 524091) (hB z) c (ctOut z) 264
    (fun m u => ?_) (fun k u => by rw [ten, (hc_bits z u).1]) (fun u => ?_) (fun m u => ?_) hm.hint hsib ?_
  · have := m.2
    rw [Built.Table.digit_digits _ (by omega), Built.Table.digit_digits _ (by omega), ← lo_add_hi]
    unfold digit
    rw [if_pos this, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · have h := hc_range (blk z) u
    rw [ten, ← hc']
    dsimp only
    rw [← (hc_bits z u).2.1, ← (hc_bits z u).2.2, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    generalize hc (blk z) u = y at *
    unfold bit
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  · have := Z_range (blk z) m u
    rw [abs_le]; constructor <;> omega
  · rw [eA, ← hc', shake_eq pk, shake_eq (real.h pk 64 ++ M)]
    exact hct

end Aggregate.Unregistered.Slot
