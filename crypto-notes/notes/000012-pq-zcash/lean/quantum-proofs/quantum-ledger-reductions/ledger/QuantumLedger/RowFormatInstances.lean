import QuantumLedger.RealWidthInstance
import QuantumLedger.RowEquations
/-! The formats of the rows at real widths, for any H, any matrix and any hash functions for SLH-DSA at the sizes of the 128f sets. -/
set_option linter.deprecated false
set_option exponentiation.threshold 600
set_option maxRecDepth 4000
noncomputable section
namespace BindingLedger.RealWidths
open Par FlatLedger.Gate BindingLedger.Gate

/-- Bit strings add bitwise. -/
@[reducible] def xorGroup (n : ℕ) : AddCommGroup (BitVec n) where
  add a b := a ^^^ b
  zero := 0#n
  neg a := a
  sub a b := a ^^^ b
  nsmul := @nsmulRec _ ⟨0#n⟩ ⟨(· ^^^ ·)⟩
  zsmul := @zsmulRec _ ⟨0#n⟩ ⟨(· ^^^ ·)⟩ ⟨id⟩ (@nsmulRec _ ⟨0#n⟩ ⟨(· ^^^ ·)⟩)
  add_assoc := BitVec.xor_assoc
  zero_add _ := BitVec.zero_xor
  add_zero _ := BitVec.xor_zero
  neg_add_cancel _ := BitVec.xor_self
  add_comm := BitVec.xor_comm
@[reducible] def xorModule (n : ℕ) : @Module FlatLedger.Gate.F (BitVec n) _ (xorGroup n).toAddCommMonoid :=
  @AddCommGroup.zmodModule 2 _ (xorGroup n) fun x => (@two_nsmul _ (xorGroup n).toAddMonoid x).trans BitVec.xor_self
attribute [local instance 2000] xorGroup xorModule

variable {m : ℕ} (D : Free m) (S : Slh (BitVec 128) Str)
def half (o : ℕ) (vk : Up m) : BitVec 128 := win 128 o (vk.1.getD · false)
def words {n} (σ : BitVec n) (j : ℕ) : BitVec 128 := σ.extractLsb' (128 * j) 128
def msg (k : BitVec 256) : Str := nb 8 0 ++ nb 8 31 ++ bl D.pid ++ bl k
/-- D with the signer S: vk is seed and root, a signature has 1,068 words. -/
abbrev Free.slh : Free m :=
  { D with sig := 128 * 1068, Ver vk k σ := S.Verify (half 0 vk) (half 128 vk) (msg D k) (words σ) }
theorem words_xor (n) (a b c : BitVec (128 * n)) : c = a ^^^ b ↔ ∀ j < n, words a j ^^^ words b j = words c j := by
  refine ⟨fun e j _ => e ▸ BitVec.extractLsb'_xor.symm, fun e => BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  have := congrArg (·.getLsbD (i % 128)) (e (i / 128) (by omega))
  simp only [words, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', Nat.div_add_mod, Nat.mod_lt i (show 0 < 128 by decide),
    decide_true, Bool.true_and] at this
  rw [BitVec.getLsbD_xor, this]
/-- A string in the layout of dm gets 456 zero bits in the place of cm. -/
def pad (s : Str) : Str :=
  if s.length = 568 ∧ s.drop 560 = nb 8 11 then s.take 504 ++ (bl 0#456 ++ s.drop 504) else s
/-- D with the calls of dm padded to the length of those of nf. -/
abbrev Free.pad : Free m := { D with H s := D.H (RealWidths.pad s) }
theorem pad_nf (k c f) : pad (enc (m := m) D.pid (.nf k c f)) = enc (m := m) D.pid (.nf k c f) :=
  if_neg fun h => by simp [enc, body, nb, bl_len] at h
theorem pad_dm (k f) : pad (enc (m := m) D.pid (.dm k f)) = bl k ++ (bl D.pid ++ (bl 0#456 ++ nb 56 f)) ++ nb 8 11 := by
  have a : enc (m := m) D.pid (.dm k f) = (bl k ++ bl D.pid) ++ (nb 56 f ++ nb 8 11) := by simp [enc, body]
  have l : (bl k ++ bl D.pid).length = 504 := by simp [bl_len]
  rw [pad, if_pos ⟨by simp [enc, body, nb, bl_len], List.drop_left' (by simp [body, nb, bl_len])⟩, a, List.take_left' l,
    List.drop_left' l]
  simp
/-- An input is (key, cm, era, tag), hashed as one string of 1,024 bits with pid. -/
def fmt (α : Fin 16 → G) : Gate.Fmt ((D.pad.slh S).par α) where
  I := BitVec 256 × BitVec 456 × BitVec 56 × BitVec 8
  V := BitVec 128
  gI := @Prod.instAddCommGroup _ _ (xorGroup _) (@Prod.instAddCommGroup _ _ (xorGroup _)
    (@Prod.instAddCommGroup _ _ (xorGroup _) (xorGroup _)))
  mI := @Prod.instModule _ _ _ _ (_) (_) (xorModule _) (@Prod.instModule _ _ _ _ (_) (_) (xorModule _)
    (@Prod.instModule _ _ _ _ (_) (_) (xorModule _) (xorModule _)))
  gV := xorGroup _
  mV := xorModule _
  M := Str
  xor _ _ := rfl
  wxor _ _ := rfl
  zero := rfl
  X := rfl
  top := by norm_num
  hh y := win 512 0 (D.H (bl y.1 ++ (bl D.pid ++ (bl y.2.1 ++ bl y.2.2.1)) ++ bl y.2.2.2))
  base k f := (k, 0#456, .ofNat 56 f, 11#8)
  cw c := (0#256, c, 0#56, 0#8)
  td := (0#256, 0#456, 0#56, 1#8)
  nf k c f := by
    change win 512 0 (D.H (pad _)) = win 512 0 (D.H (bl (k ^^^ 0#256 ^^^ 0#256) ++ (bl D.pid ++ (bl (0#456 ^^^ c ^^^ 0#456) ++
      bl (BitVec.ofNat 56 f ^^^ 0#56 ^^^ 0#56))) ++ bl (11#8 ^^^ 0#8 ^^^ 1#8)))
    rw [pad_nf, show 11#8 ^^^ 0#8 ^^^ 1#8 = 10#8 from rfl]
    simp only [BitVec.xor_zero, BitVec.zero_xor, enc, body, nb]
  dm k f := congrArg (fun s => win 512 0 (D.H s)) (pad_dm D k f)
  slh := S
  seed := half 0
  root := half 128
  msg := msg D.pad
  words := words
  ver _ _ _ := Iff.rfl
  sx := words_xor 1068

/-- The hash family with output 0: every signature verifies under the root 0. -/
def S0 : Slh (BitVec 128) Str := open Standards.Fips205 in
  .const ⟨fun x => toByte x.toNat 16, fun X => .ofNat _ (toInt X), fun x => BitVec.eq_of_toNat_eq (by simp [toInt_toByte]; omega), fun X => by
    simp only [BitVec.toNat_ofNat]; exact (toByte_mod _ 16).trans (toByte_toInt X)⟩ 0#128
theorem ver0 (M σ) : S0.Verify (half (m := m) 0 ⟨[], Nat.zero_le _⟩) (half (m := m) 128 ⟨[], Nat.zero_le _⟩) M σ := by
  have : half (m := m) 128 ⟨[], Nat.zero_le _⟩ = 0#128 := BitVec.eq_of_getLsbD_eq fun i hi => by
    simp [half, win_def, BitVec.getLsbD_ofNat, Nat.testBit_ofBits]
  exact this ▸ Slh.const_verify ..

section
variable {W : Type} {P : Par W} (w : P.Wit) (c : P.Cm) (ρ : P.Rest) (ν : P.K) (ow : Ow W P.S)
/-- Two inputs, anchor 65000, fee 1; root, file roots and ports are those that w computes. -/
def stOf : P.Stmt := ⟨⟨⟨2, 0, ρ, [c], [], 0, 0⟩, 65000, 1, c, 0, 0⟩, P.climb false 0 (P.leaf (w.op 1).cm 0) (w.ins 1).path,
  [P.climb true 0 (P.h (P.rcall ((w.ins 1).read 0))) ((w.ins 1).read 0).path]⟩
def poOf (x : ℕ → ℕ) : P.Ports := ⟨fun i => P.h (w.ycall i 1), fun i => P.h (w.ycall i 2), (w.plan 2).B,
  fun j => ⟨ow, P.tg .cv (w.rv j), x j⟩, ν, fun i => P.xor w.k ((w.op i).pad ν i), P.sxor w.σ (P.st w.k)⟩
end
variable (α : Fin 16 → G)
/-- Input 1 spends a note of value 9 from era 0; outputs 3 and 5. -/
def w9 : ((D.slh S0).par α).Wit := ⟨⟨[], Nat.zero_le _⟩, 1#512, 0#_, 2#256, 3#256, 4, 2, 65000, fun j => .ofNat 256 (4 + j),
  fun j => if j = 0 then 3 else 5, fun i => ⟨i == 1, 6#256, 7#256, 8#256, if i = 1 then 9 else 0, 10, 0, 0, 11#256,
    List.replicate 39 (false, 0#512), fun _ => ⟨0, 2 ^ 256 - 1, 2 ^ 256 - 1, 2 ^ 256 - 1, List.replicate 28 (false, 0#512)⟩⟩⟩
abbrev x9 := stOf (w9 D α) 0#456 ⟨[], Nat.zero_le _⟩
abbrev q9 := poOf (w9 D α) 12#256 (0#576, 0#512, 0#576)

theorem rows_met (Φ : Gate.Fmt ((D.slh S0).par α)) : Pub 1 (x9 D α) ∧ ((w9 D α).ins 1).real = true ∧
    (∃ b, Rows Φ 1 (x9 D α) (q9 D α fun j => ((D.slh S0).par α).msk ((w9 D α).v' j) ((w9 D α).rv j)) b) ∧
    ¬ ∃ b, Rows Φ 1 (x9 D α) (q9 D α fun _ => 2 ^ 51) b := by
  have ix : ((D.slh S0).par α).ix 65000 = 1 := by norm_num [Par.ix]
  have pb : ((D.slh S0).par α).pb 65000 = true := by norm_num [Par.pb, Par.ix, Par.era]
  have pub : Pub 1 (x9 D α) := ⟨Nat.two_pos, (by norm_num : 2 ≤ 16), ix.symm, ix.le, by norm_num, ix.trans_lt (by norm_num),
    (by norm_num : 65000 < 2 ^ 64), (by norm_num : 1 < 2 ^ 51), (by norm_num : 0 < 2 ^ 51)⟩
  have one : ∀ i, ((w9 D α).ins i).real = true → i = 1 := fun i h => by simpa [w9] using h
  refine ⟨pub, rfl, (rows_iff_form pub).2 ⟨w9 D α, ⟨fun i _ h => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ h => ?_, fun i _ h => ?_,
    fun i _ h f _ hf => ?_, fun j _ => ⟨rfl, rfl, ?_⟩, rfl, (by norm_num : 1 ≤ 2), (by norm_num : 2 ≤ 4), (by norm_num : 4 < 2 ^ 51),
    le_rfl, (by norm_num : 65000 < 2 ^ 56), by simp [stOf, w9, Finset.sum_range_succ], rfl, ver0 _ _, rfl, fun _ _ _ => rfl⟩,
    fun _ _ => ⟨(by norm_num : 10 < 2 ^ 256), (by norm_num : 0 < 2 ^ 8)⟩⟩, fun h => ?_⟩
  · obtain rfl := one i h
    exact ⟨(by norm_num : 0 < 2 ^ 12), List.length_replicate, rfl⟩
  · exact congrArg (fun e => ((D.slh S0).par α).h ((w9 D α).ycall i e)) ix.symm
  · exact (congrArg (fun e => ((D.slh S0).par α).h ((w9 D α).ycall i (e + 1))) ix.symm).trans (if_pos pb).symm
  · exact if_neg fun e => by subst e; cases h
  · obtain rfl := one i h
    exact ⟨(by norm_num : 9 < 2 ^ 51), (by norm_num : 10 ≤ 2 ^ 256 - 1), (by norm_num : 0 < 256)⟩
  · obtain rfl := one i h
    obtain rfl : f = 0 := Nat.lt_one_iff.mp (hf.trans_eq ix)
    exact ⟨.inl ⟨((D.slh S0).par α).fmt_pos _, ((D.slh S0).par α).fmt_lt _⟩, ⟨Nat.zero_le _, le_rfl, le_rfl, le_rfl⟩,
      List.length_replicate, rfl⟩
  · show (if j = 0 then 3 else 5) < _
    split_ifs <;> norm_num
  · obtain ⟨w, r, -⟩ := (rows_iff_form pub).1 h
    exact (Nat.mod_lt _ (by norm_num)).ne (r.outs 0 Nat.two_pos).2.1.symm
/-- The hypotheses of rows_iff_form hold for a statement with a real input, a read and two names, under the toy signer.
With the masked values of the witness the rows have a solution, and with a masked value out of range they have none. -/
theorem formats_met : Pub 1 (x9 D.pad α) ∧ ((w9 D.pad α).ins 1).real = true ∧
    (∃ b, Rows (fmt D S0 α) 1 (x9 D.pad α)
      (q9 D.pad α fun j => ((D.pad.slh S0).par α).msk ((w9 D.pad α).v' j) ((w9 D.pad α).rv j)) b) ∧
    ¬ ∃ b, Rows (fmt D S0 α) 1 (x9 D.pad α) (q9 D.pad α fun _ => 2 ^ 51) b := rows_met D.pad α (fmt D S0 α)
end BindingLedger.RealWidths
