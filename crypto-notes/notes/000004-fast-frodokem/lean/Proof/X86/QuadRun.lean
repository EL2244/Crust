import Proof.Frodo.KeccakTerm
import Proof.Frodo.Mem
import Proof.X86.WideEval
import Proof.X86.WideProg

/-!
# A symbolic run over the four words of the low 256 bits of each vector register

`Quad.run` runs a list of vector instructions on terms of `Proof/Frodo/KeccakTerm.lean`, one for
each word of 64 bits of the two low lanes of each register. A list either loads words whose terms
are given or stores words at offsets of one register. `Quad.run_sound` is that `wide_run` leaves
the values of the terms.
-/

namespace FrodoAsm.X86.Quad

open trace_event Frodo Wide

/-- Half `h` of a lane. -/
def half (x : BitVec 128) (h : Nat) : BitVec 64 := x.extractLsb' (64 * h) 64

/-- The terms of a register: a lane and a half. -/
abbrev Reg := Nat → Nat → KT

/-- The instructions of the run. -/
inductive Ins where
  | xor (evex : Bool) (sz : vec_width) (d a : BitVec 5) (o : operand)
  | unpack (hi : Bool) (sz : vec_width) (d a : BitVec 5) (o : operand)
  | rol (d : BitVec 5) (o : operand) (k : BitVec 8)
  | rolv (d a : BitVec 5) (o : operand)
  | swap (d : BitVec 5) (o : operand)
  | xor3 (d a : BitVec 5) (o : operand)
  | chi (d a : BitVec 5) (o : operand)
  | chi1 (d a : BitVec 5) (o : operand)
  | chi2 (d a : BitVec 5) (o : operand)
  | insert (d a : BitVec 5) (o : operand)
  | high (d a : BitVec 5) (o : operand)
  | extract (d : BitVec 5) (o : operand)
  | move (d : BitVec 5) (o : operand)
  | low (d : BitVec 5) (o : operand)
  | store (b : BitVec 4) (j : Nat) (a : BitVec 5)

/-- The instruction of the model. -/
def Ins.model : Ins → instruction
  | .xor false sz d a o => VPXOR (VecReg d sz) (VecReg a sz) o
  | .xor true sz d a o => VPXORQ (VecReg d sz) (VecReg a sz) o
  | .unpack false sz d a o =>
    VPUNPCKLQDQ (VecReg d sz) (VecReg a sz) o
  | .unpack true sz d a o =>
    VPUNPCKHQDQ (VecReg d sz) (VecReg a sz) o
  | .rol d o k => VPROLQ (Y d) o (Imm8 k)
  | .rolv d a o => VPROLVQ (Y d) (Y a) o
  | .swap d o => VPSHUFD (Y d) o (Imm8 0x4e)
  | .xor3 d a o => VPTERNLOGQ (Y d) (Y a) o (Imm8 0x96)
  | .chi d a o => VPTERNLOGQ (Y d) (Y a) o (Imm8 0xd2)
  | .chi1 d a o => VPTERNLOGQ (Y d) (Y a) o (Imm8 0xc6)
  | .chi2 d a o => VPTERNLOGQ (Y d) (Y a) o (Imm8 0x9c)
  | .insert d a o => VINSERTI128 (Y d) (Y a) o (Imm8 1)
  | .high d a o => VPINSRQ (X d) (X a) o (Imm8 1)
  | .extract d o => VEXTRACTI128 (X d) o (Imm8 1)
  | .move d o => VMOVDQA64 (Y d) o
  | .low d o => VMOVQ (X d) o
  | .store b j a => VMOVQ (InMem M64 (A b (BitVec.ofNat 64 (8 * j)))) (X a)

/-- A guess of the instruction of the run, which `run` compares with the model's. -/
def guess : instruction → Ins
  | VPXOR (VecReg d sz) (VecReg a _) o => .xor false sz d a o
  | VPXORQ (VecReg d sz) (VecReg a _) o => .xor true sz d a o
  | VPUNPCKLQDQ (VecReg d sz) (VecReg a _) o =>
    .unpack false sz d a o
  | VPUNPCKHQDQ (VecReg d sz) (VecReg a _) o =>
    .unpack true sz d a o
  | VPROLQ (VecReg d _) o (Imm8 k) => .rol d o k
  | VPROLVQ (VecReg d _) (VecReg a _) o => .rolv d a o
  | VPSHUFD (VecReg d _) o _ => .swap d o
  | VPTERNLOGQ (VecReg d _) (VecReg a _) o i =>
    if i = Imm8 0x96 then .xor3 d a o else if i = Imm8 0xd2 then .chi d a o
    else if i = Imm8 0xc6 then .chi1 d a o else .chi2 d a o
  | VINSERTI128 (VecReg d _) (VecReg a _) o _ => .insert d a o
  | VPINSRQ (VecReg d _) (VecReg a _) o _ => .high d a o
  | VEXTRACTI128 (VecReg d _) o _ => .extract d o
  | VMOVDQA64 (VecReg d _) o => .move d o
  | VMOVQ (VecReg d _) o => .low d o
  | VMOVQ (InMem _ (Ea b _ d)) (VecReg a _) =>
    .store b (d.toNat / 8) a
  | _ => .store 0 0 0

/-- The words that a list may load from each register with their terms, and the register and the
count of the words that it may store. A list that may store does not load. -/
structure Cfg where
  /-- The count of the words from a register. -/
  loads : BitVec 4 → Nat
  /-- Their terms. -/
  term : BitVec 4 → Nat → KT
  /-- The register of the stores. -/
  base : BitVec 4 := 0
  /-- The count of the words that may be stored to it. -/
  stores : Nat := 0

/-- The terms of the registers and of the words from the register of the stores. -/
structure Sym where
  /-- The registers. -/
  z : Nat → Reg
  /-- The words. -/
  st : Nat → Option KT

/-- A load of `n` words at displacement `d` is allowed. -/
def Cfg.may (c : Cfg) (b : BitVec 4) (d : BitVec 64) (n : Nat) : Bool :=
  Nat.beq c.stores 0 && Nat.beq (d.toNat % 8) 0 && Nat.ble (d.toNat / 8 + n) (c.loads b)

/-- The terms of a source. -/
def Sym.src (σ : Sym) (c : Cfg) : operand → Option Reg
  | VecReg b _ => some (σ.z b.toNat)
  | InMem M256 (Ea b none d) =>
    if c.may b d 4 then some fun l h => c.term b (d.toNat / 8 + (2 * l + h)) else none
  | InMem M64 (Ea b none d) =>
    if c.may b d 1 then some fun _ _ => c.term b (d.toNat / 8) else none
  | _ => none

/-- A register written at a length with a function of the source. -/
def Sym.put (σ : Sym) (c : Cfg) (sz : vec_width) (d : BitVec 5) (o : operand) (g : Reg → Reg) :
    Option Sym :=
  (σ.src c o).map fun s => ⟨fun r => cond (Nat.beq r d.toNat)
    (fun l h => cond (Nat.blt l (wlanes sz)) (g s l h) (.const 0)) (σ.z r), σ.st⟩

/-- The number of a constant term. -/
def count : KT → Option Nat
  | .const c => some c
  | _ => none

/-- The four terms of a source are constants. -/
def counts (s : Option Reg) : Bool :=
  s.all fun s => [0, 1].all fun l => [0, 1].all fun h => (count (s l h)).isSome

/-- The symbolic state after an instruction. -/
def Sym.step (σ : Sym) (c : Cfg) : Ins → Option Sym
  | .xor _ sz d a o => σ.put c sz d o fun s l h => .xor (σ.z a.toNat l h) (s l h)
  | .unpack hi sz d a o =>
    σ.put c sz d o fun s l h => cond (Nat.beq h 0) (σ.z a.toNat l hi.toNat) (s l hi.toNat)
  | .rol d o k => σ.put c V256 d o fun s l h => .rol (s l h) (k.toNat % 64)
  | .rolv d a o =>
    if counts (σ.src c o) then
      σ.put c V256 d o fun s l h => .rol (σ.z a.toNat l h) ((count (s l h)).getD 0 % 64)
    else none
  | .swap d o => σ.put c V256 d o fun s l h => s l (1 - h)
  | .xor3 d a o =>
    σ.put c V256 d o fun s l h => .xor (.xor (σ.z d.toNat l h) (σ.z a.toNat l h)) (s l h)
  | .chi d a o =>
    σ.put c V256 d o fun s l h => .xor (σ.z d.toNat l h) (.bic (s l h) (σ.z a.toNat l h))
  | .chi1 d a o =>
    σ.put c V256 d o fun s l h => .xor (σ.z a.toNat l h) (.bic (s l h) (σ.z d.toNat l h))
  | .chi2 d a o =>
    σ.put c V256 d o fun s l h => .xor (σ.z a.toNat l h) (.bic (σ.z d.toNat l h) (s l h))
  | .insert d a o =>
    σ.put c V256 d o fun s l h => cond (Nat.beq l 1) (s 0 h) (σ.z a.toNat l h)
  | .high d a o => σ.put c V128 d o fun s l h => cond (Nat.beq h 0) (σ.z a.toNat l 0) (s l 0)
  | .extract d o => σ.put c V128 d o fun s _ h => s 1 h
  | .move d o => σ.put c V256 d o id
  | .low d o => σ.put c V128 d o fun s l h => cond (Nat.beq h 0) (s l 0) (.const 0)
  | .store b j a =>
    if b = c.base ∧ j < c.stores ∧ j < 64 then
      some ⟨σ.z, fun i => cond (Nat.beq i j) (some (σ.z a.toNat 0 0)) (σ.st i)⟩
    else none

/-- The symbolic state after a list. -/
def run (c : Cfg) : List instruction → Sym → Option Sym
  | [], σ => some σ
  | i :: is, σ =>
    if (guess i).model = i then
      match σ.step c (guess i) with
      | some σ' => run c is σ'
      | none => none
    else none

/-- Word `j` from an address. -/
abbrev wordAt (a : BitVec 64) (j : Nat) (m : Memory) : BitVec 64 :=
  load64 (a + BitVec.ofNat 64 (8 * j)) m

/-- A register has the values of terms. -/
def Reg.is (s : Reg) (rho : Nat → BitVec 64) (x : BitVec 512) : Prop :=
  ∀ l h, l < 2 → h < 2 → half (zlane x l) h = (s l h).eval rho

/-- A state has the values of the terms. -/
structure Vals (c : Cfg) (rho : Nat → BitVec 64) (σ : Sym) (v : wide_state) : Prop where
  z : ∀ r : BitVec 5, (σ.z r.toNat).is rho (v.zmm r)
  loads : c.stores = 0 → ∀ b j, j < c.loads b → wordAt (v.regs b) j v.mem = (c.term b j).eval rho
  st : ∀ j t, j < 64 → σ.st j = some t → wordAt (v.regs c.base) j v.mem = t.eval rho

/-- The words that may be loaded and stored are inside the regions. -/
structure Bounds (c : Cfg) (r : BitVec 4 → BitVec 64) (rr ws : List (BitVec 64 × Nat)) : Prop where
  loads : ∀ b off k, 0 < k → off + k ≤ 8 * c.loads b → inside (r b + BitVec.ofNat 64 off) k rr
  stores : ∀ j, j < c.stores → inside (r c.base + BitVec.ofNat 64 (8 * j)) 8 ws

/-- What a run from `v` to `w` with the events `evs` keeps, and what it computes. -/
structure Ran (c : Cfg) (σ σ' : Sym) (v w : wide_state) (evs : List trace_event) : Prop where
  regs : w.regs = v.regs
  zf : w.zf = v.zf
  mem : c.stores = 0 → w.mem = v.mem
  bounds : ∀ rr ws, Bounds c v.regs rr ws → trace_within evs rr ws
  vals : ∀ rho, Vals c rho σ v → Vals c rho σ' w

/-! ## Halves of the functions of lanes -/

private theorem bit_half (x : BitVec 128) (h : Nat) {i : Nat} (hi : i < 64) :
    (half x h).getLsbD i = x.getLsbD (64 * h + i) := by
  rw [half, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]

private theorem half_join (a b : BitVec 64) {h : Nat} (hh : h < 2) :
    half (glue b a) h = cond (Nat.beq h 0) a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bit_half _ _ hi, glue, BitVec.setWidth_eq, BitVec.getLsbD_append]
  match h, hh with
  | 0, _ => rw [Nat.mul_zero, Nat.zero_add, ite_eq_left hi]; rfl
  | 1, _ => rw [Nat.mul_one, ite_eq_right (by omega), Nat.add_sub_cancel_left]; rfl

private theorem sub_half (x : BitVec 128) (h : Nat) :
    (bits_at x (64 * h) 64 : BitVec 64) = half x h := BitVec.setWidth_eq _

private theorem half_rotate (c : Nat → Nat) (x : BitVec 128) {h : Nat} (hh : h < 2) :
    half (move_elements 64 .around c x) h = (half x h).rotateLeft (c h) := by
  rw [← sub_half, ← sub_half]
  exact bits_at_move_elements 64 _ c x hh

private theorem half_tern (imm : BitVec 8) (x y z : BitVec 128) {h i : Nat} (hh : h < 2)
    (hi : i < 64) : (half (truth_table imm x y z) h).getLsbD i = imm.getLsbD
      (4 * ((half x h).getLsbD i).toNat + 2 * ((half y h).getLsbD i).toNat +
        ((half z h).getLsbD i).toNat) := by
  simp only [bit_half _ _ hi, getLsbD_truth_table,
    show 64 * h + i < 128 by omega, decide_true, Bool.true_and]

private theorem half_swap (x : BitVec 128) {h : Nat} (hh : h < 2) :
    half (pshufd 0x4e x) h = half x (1 - h) := by
  have e : pshufd 0x4e x = glue
      (glue (bits_at x 32 32 : BitVec 32) (bits_at x 0 32 : BitVec 32) : BitVec 64)
      (glue (bits_at x 96 32 : BitVec 32) (bits_at x 64 32 : BitVec 32) :
        BitVec 64) := of_lanes_four _
  rw [e, half_join _ _ hh]
  simp only [glue, bits_at, BitVec.setWidth_eq]
  match h, hh with
  | 0, _ => exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)
  | 1, _ => exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)

private theorem half_high (x y : BitVec 128) {h : Nat} (hh : h < 2) :
    half (pinsrq 1 x y) h = cond (Nat.beq h 0) (half x 0) (half y 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bit_half _ _ hi, pinsrq, getLsbD_put_bits, decide_eq_true (by omega), Bool.true_and]
  match h, hh with
  | 0, _ => rw [ite_eq_right (by omega)]; exact (bit_half _ _ hi).symm
  | 1, _ =>
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, BitVec.getLsbD_setWidth,
      decide_eq_true hi, Bool.true_and]
    exact ((bit_half y 0 hi).trans (by rw [Nat.mul_zero, Nat.zero_add])).symm

private theorem half_low (x : BitVec 128) {h : Nat} (hh : h < 2) :
    half (plow 64 x) h = cond (Nat.beq h 0) (half x 0) 0#64 := by
  apply BitVec.eq_of_toNat_eq
  match h, hh with
  | 0, _ | 1, _ =>
    simp [half, plow, Nat.shiftRight_eq_div_pow, Nat.beq]
    try omega

/-! ## Soundness -/

variable {c : Cfg} {σ σ' : Sym} {v : wide_state}

private theorem src_sound {o : operand} {s : Reg} (h : σ.src c o = some s) :
    (∀ rr ws, Bounds c v.regs rr ws → trace_within (wide_loads v.regs o) rr ws) ∧
      ∀ rho, Vals c rho σ v → s.is rho (wide_source v.regs v.zmm v.mem o) := by
  have may : ∀ b d n, c.may b d n = true → c.stores = 0 ∧ d.toNat / 8 + n ≤ c.loads b ∧
      d = BitVec.ofNat 64 (8 * (d.toNat / 8)) := by
    intro b d n hm
    simp only [Cfg.may, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hm
    refine ⟨hm.1.1, hm.2, ?_⟩
    rw [show 8 * (d.toNat / 8) = d.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold Sym.src at h
  split at h
  · cases h
    exact ⟨fun _ _ _ => Arm.trace_within_nil _ _, fun _ hv => hv.z _⟩
  · rename_i b d
    split at h <;> cases h
    obtain ⟨h0, hle, hd⟩ := may _ _ _ ‹_›
    generalize d.toNat / 8 = j at *
    subst hd
    refine ⟨fun _ _ hb => inbounds_load_iff.2 ⟨hb.loads b _ 32 (by decide) (by omega),
      Arm.trace_within_nil _ _⟩, fun rho hv l h hl hh => ?_⟩
    rw [← hv.loads h0 b _ (by omega), wordAt, Nat.mul_add, ← Arm.add_ofNat_add_ofNat]
    refine Eq.trans ?_ (extract_load (N := 256) (K := 32) (n := 64) (k := 8) _ v.mem _ rfl rfl
      (by omega))
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bit_half _ _ hi, getLsbD_zlane, BitVec.getLsbD_extractLsb', decide_eq_true hi,
      decide_eq_true (by omega), show 8 * (8 * (2 * l + h)) + i = 128 * l + (64 * h + i) by omega]
    exact congrArg _ ((BitVec.getLsbD_setWidth _ _ _).trans
      (by rw [decide_eq_true (by omega), Bool.true_and]; rfl))
  · rename_i b d
    split at h <;> cases h
    obtain ⟨h0, hle, hd⟩ := may _ _ _ ‹_›
    generalize d.toNat / 8 = j at *
    subst hd
    refine ⟨fun _ _ hb => inbounds_load_iff.2 ⟨hb.loads b _ 8 (by decide) (by omega),
      Arm.trace_within_nil _ _⟩, fun rho hv l h hl hh => ?_⟩
    rw [← hv.loads h0 b _ hle]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bit_half _ _ hi, getLsbD_zlane, decide_eq_true (by omega), Bool.true_and]
    rw [(wide_operands _ _ _).2.2.2.2.1, getLsbD_replicate_to,
      decide_eq_true (by omega), Bool.true_and,
      show (128 * l + (64 * h + i)) % 64 = i by omega]
    rfl
  · cases h

private theorem put_sound {sz : vec_width} {d : BitVec 5} {o : operand} {g : Reg → Reg}
    (h : σ.put c sz d o g = some σ') {f : Nat → BitVec 128} {ev : List trace_event}
    (hf : ∀ rho s, σ.src c o = some s → (∀ r : BitVec 5, (σ.z r.toNat).is rho (v.zmm r)) →
      s.is rho (wide_source v.regs v.zmm v.mem o) →
      ∀ l h, l < 2 → h < 2 → half (f l) h = (g s l h).eval rho) :
    Ran c σ σ' v ⟨v.regs, upd v.zmm d (wjoin sz f), v.zf, v.mem, ev⟩ (wide_loads v.regs o) := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨rfl, rfl, fun _ => rfl, (src_sound hs).1, fun rho hv => ⟨fun r => ?_, hv.loads, hv.st⟩⟩
  by_cases hr : r = d
  · subst hr
    simp only [Nat.beq_refl, Bool.cond_true, upd_same]
    intro l h hl hh
    by_cases hsz : l < wlanes sz
    · simp only [zlane_wjoin hsz, Nat.blt_eq.mpr hsz, Bool.cond_true]
      exact hf rho s hs hv.z ((src_sound hs).2 rho hv) l h hl hh
    · have : Nat.blt l (wlanes sz) = false := by rwa [← Bool.not_eq_true, Nat.blt_eq]
      simp [zlane_wjoin_above (Nat.le_of_not_lt hsz), this, half, KT.eval]
  · have : Nat.beq r.toNat d.toNat = false := by
      rwa [← Bool.not_eq_true, Nat.beq_eq, BitVec.toNat_inj]
    simp only [this, Bool.cond_false, upd, hr, ite_false]
    exact hv.z r

private theorem eval_cond (rho : Nat → BitVec 64) (b : Bool) (x y : KT) :
    (cond b x y).eval rho = cond b (x.eval rho) (y.eval rho) := by
  cases b <;> rfl

private theorem step_sound {i : Ins} (h : σ.step c i = some σ') :
    Ran c σ σ' v (wide_step i.model v) (wide_events v.regs i.model) := by
  cases i with
  | xor e sz d a o =>
    cases e <;> refine put_sound h fun rho s _ hz hs l k hl hk => ?_ <;>
      rw [KT.eval, ← hz a l k hl hk, ← hs l k hl hk] <;> exact BitVec.extractLsb'_xor
  | unpack hi sz d a o =>
    cases hi <;> refine put_sound h fun rho s _ hz hs l k hl hk => ?_ <;>
      rw [eval_cond, ← hz a l _ hl (by decide), ← hs l _ hl (by decide), punpckqdq,
        half_join _ _ hk, ← sub_half, ← sub_half] <;> rfl
  | rol d o n =>
    refine put_sound h fun rho s _ hz hs l k hl hk => ?_
    rw [KT.eval, ← hs l k hl hk]
    exact half_rotate _ _ hk
  | rolv d a o =>
    rw [Sym.step] at h
    split at h
    · rename_i hc
      refine put_sound h fun rho s he hz hs l k hl hk => ?_
      simp only [counts, he, Option.all_some, List.all_eq_true] at hc
      have h1 := hc l (by simp; omega) k (by simp; omega)
      rw [KT.eval, ← hz a l k hl hk, prolvq, half_rotate _ _ hk, count64, sub_half,
        hs l k hl hk]
      generalize s l k = t at h1
      cases t <;> first | cases h1; done | skip
      simp only [KT.eval, count, Option.getD_some, BitVec.toNat_ofNat]
      congr 1
      omega
    · cases h
  | swap d o =>
    exact put_sound h fun rho s _ hz hs l k hl hk =>
      (half_swap _ hk).trans (hs l _ hl (by omega))
  | xor3 d a o =>
    refine put_sound h fun rho s _ hz hs l k hl hk => BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [half_tern _ _ _ _ hk hi, KT.eval, ← hz a l k hl hk, ← hz d l k hl hk,
      ← hs l k hl hk, BitVec.getLsbD_xor]
    exact (by decide : ∀ x y z : Bool, (0x96 : BitVec 8).getLsbD
      (4 * x.toNat + 2 * y.toNat + z.toNat) = (x ^^ y ^^ z)) _ _ _
  | chi d a o | chi1 d a o | chi2 d a o =>
    refine put_sound h fun rho s _ hz hs l k hl hk => BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [half_tern _ _ _ _ hk hi, KT.eval, ← hz a l k hl hk, ← hz d l k hl hk,
      ← hs l k hl hk, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    generalize BitVec.getLsbD (half (zlane (v.zmm d) l) k) i = x
    generalize BitVec.getLsbD (half (zlane (v.zmm a) l) k) i = y
    generalize BitVec.getLsbD (half (zlane (wide_source v.regs v.zmm v.mem o) l) k) i = z
    revert x y z
    decide
  | insert d a o =>
    refine put_sound h fun rho s _ hz hs l k hl hk => ?_
    match l, hl with
    | 0, hl => exact hz a 0 k hl hk
    | 1, _ => exact hs 0 k (by decide) hk
  | high d a o =>
    refine put_sound h fun rho s _ hz hs l k hl hk => ?_
    rw [eval_cond, ← hz a l _ hl (by decide), ← hs l _ hl (by decide)]
    exact half_high _ _ hk
  | extract d o => exact put_sound h fun rho s _ hz hs l k hl hk => hs 1 k (by decide) hk
  | move d o => exact put_sound h fun rho s _ hz hs l k hl hk => hs l k hl hk
  | low d o =>
    refine put_sound h fun rho s _ hz hs l k hl hk => ?_
    rw [eval_cond, ← hs l _ hl (by decide)]
    exact half_low _ hk
  | store b j a =>
    rw [Sym.step] at h
    split at h <;> cases h
    obtain ⟨rfl, hj, h64⟩ : b = c.base ∧ j < c.stores ∧ j < 64 := ‹_›
    refine ⟨rfl, rfl, fun h0 => by omega, fun _ _ hb => inbounds_store_iff.2
      ⟨hb.stores j hj, Arm.trace_within_nil _ _⟩,
      fun rho hv => ⟨hv.z, fun h0 => by omega, fun i t hi ht => ?_⟩⟩
    by_cases hij : i = j
    · subst hij
      simp only [Nat.beq_refl, Bool.cond_true, Option.some.injEq] at ht
      rw [← ht, ← hv.z a 0 0 (by decide) (by decide)]
      exact (load_store_bits (n := 64) _ _ _ rfl (by decide)).trans
        (BitVec.setWidth_eq_extractLsb' (by decide))
    · have : Nat.beq i j = false := by rwa [← Bool.not_eq_true, Nat.beq_eq]
      simp only [this, Bool.cond_false] at ht
      rw [← hv.st i t hi ht]
      exact load_write_outside (n := 64) (k := 8) (K := 8) _ _ (by omega) (by omega) (by omega)

/-- The run of a list leaves the values of the terms. -/
theorem run_sound {is : List instruction} (h : run c is σ = some σ') :
    Ran c σ σ' v (wide_run is v) (wide_trace is v) := by
  induction is generalizing σ v with
  | nil =>
    cases h
    exact ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => Arm.trace_within_nil _ _, fun _ h => h⟩
  | cons i is ih =>
    rw [run] at h
    split at h
    · rename_i hi
      split at h
      · rename_i σ1 h1
        have s1 := hi ▸ step_sound (v := v) h1
        have s2 := ih (v := wide_step i v) h
        exact ⟨s2.regs.trans s1.regs, s2.zf.trans s1.zf, fun h0 => (s2.mem h0).trans (s1.mem h0),
          fun rr ws hb => (trace_within_append _ _ _ _).2
            ⟨s2.bounds rr ws (s1.regs ▸ hb), s1.bounds rr ws hb⟩,
          fun rho hv => s2.vals rho (s1.vals rho hv)⟩
      · cases h
    · cases h

end FrodoAsm.X86.Quad
