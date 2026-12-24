import Proof.Bridge.Lanes
import Proof.Bridge.X86.Base

/-!
# Vector instructions in the two models

`sim_vec` and `sim_store` reduce a vector instruction to one equation for each element, between
the value that the evaluator computes and the expression of the shared model.
-/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Vec FrodoAsm.X86 trace_event

/-- The same vector register or place in memory. -/
inductive VSrc : operand → Operand → Prop
  | reg (r z) : VSrc (VecReg r z) (.v r.toNat (vbits z))
  | mem (w) {a m} : ea a = some m → VSrc (InMem w a) (.mem m)

/-- The same, or the same general register. -/
inductive Src : operand → Operand → Prop
  | vec {o O} : VSrc o O → Src o O
  | gpr (r z) : Src (GenReg r z) (.r r.toNat (gbits z))

/-- The number of bits of an operand. -/
def obits : operand → Nat
  | VecReg _ z => vbits z
  | GenReg _ z => gbits z
  | InMem w _ => mem_bits w
  | _ => 0

/-- The value of the last source. -/
abbrev source (v : wide_state) (o : operand) : BitVec 512 := wide_source v.regs v.zmm v.mem o

/-- The bits of `x` from `n` up are zero. -/
def Above (n : Nat) (x : BitVec 512) : Prop := ∀ i, n ≤ i → x.getLsbD i = false

theorem above_512 (x : BitVec 512) : Above 512 x := fun _ h => BitVec.getLsbD_of_ge x _ h

theorem above_zx {n : Nat} (x : BitVec n) : Above n (zero_ext x) := fun i h => by
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge x _ h, Bool.and_false]

theorem above_wjoin (z : vec_width) (f : Nat → BitVec 128) : Above (vbits z) (wjoin z f) := fun i h => by
  rw [getLsbD_wjoin, decide_eq_false, Bool.false_and]
  cases z <;> simp only [vbits, wlanes] at h ⊢ <;> omega

/-- An element of `wjoin` is an element of one of its lanes. -/
theorem el_wjoin {z : vec_width} {w k q : Nat} (hk : 128 = w * k) (f : Nat → BitVec 128)
    (h : w * q < vbits z) :
    (wjoin z f).extractLsb' (w * q) w = (f (q / k)).extractLsb' (w * (q % k)) w := by
  have : 128 * (q / k) ≤ w * q := by
    rw [hk, Nat.mul_assoc]; exact Nat.mul_le_mul_left w (Nat.mul_div_le q k)
  rw [el_of_lane _ hk, ← zlane_eq, zlane_wjoin]
  cases z <;> simp only [vbits, wlanes] at h ⊢ <;> omega

/-! ## Operands of the shared model -/

/-- The lanes of the operand `O` are those of `z`. -/
structure Has (nx : W) (reg : Loc → W) (ld : Nat → W) (O : Operand) (z : BitVec 512) : Prop where
  lane : ∀ bw l, l < 8 → ev nx reg ld (lane O bw l) = z.extractLsb' (64 * l) 64
  table : ∀ n l, l < n → l < 8 → ((table O n).getD l (.c 0)).eval reg ld = z.extractLsb' (64 * l) 64

/-- A width of elements. -/
abbrev Elem (w : Nat) : Prop := w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

section
variable {nx : W} {reg : Loc → W} {ld : Nat → W} {O : Operand} {z : BitVec 512}

theorem Has.el (h : Has nx reg ld O z) {w q : Nat} (hw : Elem w) (hq : w * q < 512) :
    ev nx reg ld (el O w q) = (z.extractLsb' (w * q) w).setWidth 64 := by
  rcases hw with rfl | rfl | rfl | rfl
  case inr.inr.inr => exact (h.lane 64 q (by omega)).trans (BitVec.setWidth_eq _).symm
  all_goals
    refine (congrArg (W.ext · _ _) (h.lane _ _ (by omega))).trans ?_
    rw [ext_eq, field_field _ (by omega)]
    congr 2; omega

end

/-! ## Steps -/

section
variable {o : operand} {O : Operand} {s : X86State} {t : State}

theorem has_reg (R : Rel s t) (nx ld) (r : BitVec 5) (n : Nat) :
    Has nx t.reg ld (.v r.toNat n) (s.vregs r) :=
  ⟨fun _ l h => (R.vec r l h).symm, fun n l h h' => by
    simp only [table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
    exact (R.vec r l h').symm⟩

theorem setAll_range (reg : Loc → W) (c n : Nat) (g : Nat → W) (x : Nat) :
    setAll reg ((List.range n).map fun l => (c + l, g l)) x =
      if c ≤ x ∧ x < c + n then g (x - c) else reg x := by
  induction n with
  | zero => exact (ite_eq_right (by omega)).symm
  | succ n ih =>
    rw [List.range_succ, List.map_append, setAll_append]
    show (if x = c + n then g n else _) = _
    rw [ih]
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)

/-- A write of all lanes of a vector register. -/
theorem Rel.put (R : Rel s t) (d : BitVec 5) (v : BitVec 512) {g : Nat → W} (e nx ip)
    (h : ∀ l, l < 8 → v.extractLsb' (64 * l) 64 = g l) :
    Rel ⟨ip, s.registers, upd s.vregs d v, s.opmasks, s.zf, s.memory, e⟩
      ⟨setAll t.reg ((List.range 8).map fun l => (Loc.v d.toNat l, g l)), t.mem, nx⟩ := by
  have out (x : Nat) (h : x < 32) := (setAll_range t.reg (32 + 8 * d.toNat) 8 g x).trans
    (ite_eq_right (by omega))
  refine ⟨fun r => ?_, fun r l hl => ?_, fun r => ?_, ?_, R.mem⟩
  · exact (R.gpr r).trans (out _ (by have := r.isLt; omega)).symm
  · simp only [upd, Loc.v, setAll_range]
    by_cases q : r = d
    · subst q
      rw [ite_eq_left rfl, ite_eq_left (by omega), h l hl]; congr 1; omega
    · have : r.toNat ≠ d.toNat := fun e => q (BitVec.eq_of_toNat_eq e)
      rw [ite_eq_right q, ite_eq_right (by omega)]; exact R.vec r l hl
  · exact (R.k r).trans (out _ (by have := r.isLt; simp only [Loc.k]; omega)).symm
  · exact R.zf.trans (by rw [← out _ (by decide)]; rfl)

/-- What the shared model reads of an operand as a number of `w` bits, which is all of `o` if that
is in memory. -/
def Low (nx : W) (reg : Loc → W) (ld : Nat → W) (o : operand) (O : Operand) (z : BitVec 512) : Prop :=
  ∀ w e, w ≤ 64 → (in_memory o = true → obits o = w) → scalar O w = some e →
    ev nx reg ld e = (z.extractLsb' 0 w).setWidth 64

/-- A source in memory of 128 bits or more is the number that its bytes make. -/
theorem source_mem (v : wide_state) (w a) (h : 128 ≤ mem_bits w) : source v (InMem w a) =
    .ofNat 512 (load_nat (mem_address v.regs a) (mem_bits w / 8) v.mem) := by
  have e {n k : Nat} (hn : n = 8 * k) (p m) :
      (BitVec.ofNat n (load_nat p k m)).setWidth 512 = .ofNat 512 (load_nat p k m) := by
    subst hn
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (load_nat_lt p k m)]
  cases w
  · rfl
  · exact e (k := 32) rfl _ _
  · exact e (k := 16) rfl _ _
  all_goals exact absurd h (by decide)

/-- The low bits of a smaller source in memory are the number that its bytes make. -/
theorem source_low (v : wide_state) (w a) (h : mem_bits w ≤ 64) :
    ((source v (InMem w a)).extractLsb' 0 (mem_bits w)).setWidth 64 =
      .ofNat 64 (load_nat (mem_address v.regs a) (mem_bits w / 8) v.mem) := by
  have e {n k : Nat} (hn : n = 8 * k) (h : n ≤ 512) (h0 : 0 < n) (p m) :
      ((replicate_to (BitVec.ofNat n (load_nat p k m)) : BitVec 512).extractLsb' 0 n).setWidth 64 =
        .ofNat 64 (load_nat p k m) := by
    rw [field_replicate _ (by rw [Nat.zero_mod]; omega) (by omega), Nat.zero_mod, ← zx_eq_field,
      BitVec.setWidth_eq]
    subst hn
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (load_nat_lt p k m)]
  cases w <;> first | exact absurd h (by decide) | exact e rfl (by decide) (by decide) _ _

/-- An instruction that writes `n` bits to the vector register `d`, from vector registers and `o`. -/
theorem sim_vec {j : instruction} {i : Instr} {d : BitVec 5} {n w bw : Nat} {f : Nat → E}
    {g : wide_state → BitVec 512} (c : wide_class j = true)
    (hj : ∀ v, wide_step j v = ⟨v.regs, upd v.zmm d (g v), v.zf, v.mem, wide_loads v.regs o ++ v.ev⟩)
    (src : Src o O) (hn : n = 128 ∨ n = 256 ∨ n = 512) (hw : Elem w)
    (hi : Instr.effect i = some { acc := load [O] bw (obits o / 8) 1, sets := setLanes d.toNat (n / 64) (pack w f) })
    (ha : ∀ v, Above n (g v))
    (h : ∀ (v : wide_state) nx reg ld, (∀ (r : BitVec 5) m, Has nx reg ld (.v r.toNat m) (v.zmm r)) →
      (VSrc o O → 128 ≤ obits o → Has nx reg ld O (source v o)) → Low nx reg ld o O (source v o) →
      ∀ q, q < n / w → (g v).extractLsb' (w * q) w = (ev nx reg ld (f q)).setWidth w) : Sim j i := by
  refine ⟨_, hi, fun s t u R => ?_⟩
  have a := wide_effect c (hj (view s)) (zf_some _)
  have lanes {ld} (h : ∀ q, q < n / w →
      (g (view s)).extractLsb' (w * q) w = (ev s.RIP t.reg ld (f q)).setWidth w)
      (l) (hl : l < 8) : (g (view s)).extractLsb' (64 * l) 64 =
        ev s.RIP t.reg ld (if l < n / 64 then pack w f l else zero) := by
    split
    · rw [← field_zx (k := n) _ (by omega)]
      refine (pack_eval hw (fun q hq => (h q hq).symm.trans (field_zx _ ?_).symm) ‹_›).symm
      rcases hw with rfl | rfl | rfl | rfl <;> omega
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_extractLsb', ha _ _ (by omega), Bool.and_false]
      exact BitVec.getLsbD_zero.symm
  have low (x : W) {w} (h : w ≤ 64) (ld e) (q : ev s.RIP t.reg ld e = x) :
      ev s.RIP t.reg ld (e.trunc w) = (x.setWidth w).setWidth 64 := by
    unfold E.trunc; split
    · show W.ext (ev s.RIP t.reg ld e) 0 w = _
      rw [q, ext_eq, zx_eq_field x]
    · obtain rfl : w = 64 := by omega
      rw [q, BitVec.setWidth_eq, BitVec.setWidth_eq]
  rcases src with (⟨r, z⟩ | @⟨y, p, m, hm⟩) | ⟨r, z⟩
  · have b := h (view s) s.RIP t.reg (fun _ => 0) (has_reg R _ _) (fun _ _ => has_reg R _ _ _ _) fun w e hw _ q => by
      cases z <;> cases q
      rw [low _ hw _ (.reg _) (R.vec r 0 (by decide)).symm, zx_field _ hw]; rfl
    refine ⟨_, _, rfl, _, a, ?_, rfl, rfl⟩
    simp only [setLanes, List.map_map, List.map_nil, List.append_nil]
    exact R.put d _ _ _ _ (lanes b)
  · obtain ⟨b1, b3⟩ := ea_facts hm
    have b3 : E.eval (fun _ => 0#64) s.RIP t.reg (fun _ => 0#64) m.addr = _ := b3 s t _ _ R
    have w0 (l) (hl : l < 8) :=
      (lane_load (n := 512) s.memory (mem_address s.registers p) (mem_bits y / 8) l (by omega)).symm
    have b := h (view s) s.RIP t.reg (s.memory.word (mem_address s.registers p) (mem_bits y / 8)) (has_reg R _ _)
      (fun _ big => ⟨fun _ l hl => by
        simp only [lane, b1, source_mem _ _ _ big]; exact w0 l hl, fun n l h hl => by
        simp only [table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, b1,
          source_mem _ _ _ big]
        exact w0 l hl⟩) fun w e hw hb q => by
      simp only [scalar, b1] at q; cases q
      obtain rfl : mem_bits y = w := hb rfl
      exact (word_zero ..).trans (source_low (view s) y p hw).symm
    refine ⟨_, _, by simp [Micro.step, load, memOf, b1, Nat.mod_one, b3, obits]; exact ⟨rfl, rfl⟩, _, a, ?_, rfl, ?_⟩
    · simp only [setLanes, List.map_map]
      exact R.put d _ _ _ _ (lanes (R.mem ▸ b))
    · simp [told, load, memOf, wide_loads]
  · have b := h (view s) s.RIP t.reg (fun _ => 0) (has_reg R _ _) nofun fun w e hw _ q => by
      simp only [scalar] at q
      split at q <;> cases q
      rw [low _ hw _ (.reg _) (R.gpr r).symm, zx_eq_field (s.registers r)]
      exact congrArg _ (field_zx _ (by omega)).symm
    refine ⟨_, _, rfl, _, a, ?_, rfl, rfl⟩
    simp only [setLanes, List.map_map, List.map_nil, List.append_nil]
    exact R.put d _ _ _ _ (lanes b)

/-- The store of the low bits of a register. -/
theorem wide_store_eq {w : mem_width} (h : 64 ≤ mem_bits w) (a x m) : wide_store w a x m =
    store_nat a (mem_bits w / 8) (x.setWidth (mem_bits w)).toNat m := by
  cases w <;> first | exact absurd h (by decide) | skip
  · exact congrArg (fun y : BitVec 512 => store_nat a 64 y.toNat m) (BitVec.setWidth_eq x).symm
  · rfl
  · exact congrArg (fun y : BitVec 128 => store_nat a 16 y.toNat m) ((zlane_eq ..).trans (zx_eq_field x).symm)
  · refine congrArg (fun y : BitVec 64 => store_nat a 8 y.toNat m) ?_
    rw [zlane_eq, zero_ext, zx_field _ (by decide)]; exact (zx_eq_field x).symm

/-- An instruction that stores the low bits of a value of vector registers. -/
theorem sim_store {j : instruction} {i : Instr} {w : mem_width} {a : address_form} {m : MemOp}
    {f : Nat → E} {g : wide_state → BitVec 512} (c : wide_class j = true)
    (hj : ∀ v, wide_step j v = ⟨v.regs, v.zmm, v.zf, wide_store w (mem_address v.regs a) (g v) v.mem,
      Stores (mem_address v.regs a) (mem_bits w / 8) :: v.ev⟩)
    (hm : ea a = some m) (hk : 64 ≤ mem_bits w)
    (hi : Instr.effect i = some
      { acc := some { addr := m.addr, size := mem_bits w / 8, store := (List.range ((mem_bits w / 8 + 7) / 8)).map f } })
    (h : ∀ (v : wide_state) nx reg ld, (∀ (r : BitVec 5) m, Has nx reg ld (.v r.toNat m) (v.zmm r)) →
      ∀ l, l < mem_bits w / 64 → (g v).extractLsb' (64 * l) 64 = ev nx reg ld (f l)) : Sim j i := by
  refine ⟨_, hi, fun s t u R => ?_⟩
  have b := h (view s) s.RIP t.reg (fun _ => 0) (has_reg R _ _)
  have n : mem_bits w % 64 = 0 ∧ mem_bits w ≤ 512 := by
    cases w <;> first | exact absurd hk (by decide) | decide
  have ne : ¬ (mem_bits w / 8 + 7) / 8 = 0 := by omega
  have b3 : E.eval (fun _ => 0#64) s.RIP t.reg (fun _ => 0#64) m.addr = _ := (ea_facts hm).2 s t _ _ R
  refine ⟨_, _, by simp [Micro.step, Nat.mod_one, b3, ne]; exact ⟨rfl, rfl⟩, _,
    wide_effect c (hj (view s)) (zf_some _), ?_, rfl, ?_⟩
  case refine_2 => simp [told, ne]
  refine ⟨R.gpr, R.vec, R.k, R.zf, (wide_store_eq hk ..).trans ?_⟩
  refine R.mem ▸ write_lanes _ _ _ fun l hl => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
    field_zx _ (by omega)]
  exact (b l (by omega)).symm

/-! ## The shapes of operands -/

theorem at_size_src {w} (h : at_size w o = some O) : ∃ a m, o = InMem w a ∧ ea a = some m ∧ O = .mem m := by
  unfold at_size at h
  split at h <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at h
  obtain ⟨rfl, m, h, rfl⟩ := h
  exact ⟨_, _, rfl, h, rfl⟩

theorem vr_src {z} (h : vr z o = some O) : ∃ r, o = VecReg r z ∧ O = .v r.toNat (vbits z) := by
  unfold vr at h
  split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

theorem vm_src {z} (h : vm z o = some O) : VSrc o O ∧ obits o = vbits z := by
  unfold vm at h
  split at h
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.reg .., by rename_i z; cases z <;> rfl⟩
  · obtain ⟨a, m, rfl, g, rfl⟩ := at_size_src h
    exact ⟨.mem _ g, by cases z <;> rfl⟩

theorem gm_src {z} (h : gm z o = some O) : Src o O ∧ obits o = gbits z ∧
    (∃ e, scalar O (gbits z) = some e) ∧ ((∃ r, O = .r r (gbits z)) ∨ ∃ m, O = .mem m) := by
  unfold gm at h
  split at h
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rename_i r z
    exact ⟨.gpr .., by cases z <;> rfl, ⟨_, ite_eq_left ⟨r.isLt, by cases z <;> rfl⟩⟩, .inl ⟨_, rfl⟩⟩
  · obtain ⟨a, m, rfl, g, rfl⟩ := at_size_src h
    exact ⟨.vec (.mem _ g), by cases z <;> rfl, ⟨_, by simp only [scalar, (ea_facts g).1]; rfl⟩, .inr ⟨_, rfl⟩⟩

theorem byte_src (h : byte o = some O) : ∃ c, o = Imm8 c ∧ O = .imm (c.setWidth 64) := by
  unfold byte at h
  split at h <;> cases h
  exact ⟨_, rfl, rfl⟩

theorem vto_inv {m zs d f i} (h : vto m zs d f = some i) : ∃ r z l, z ∈ zs ∧ d = VecReg r z ∧
    (f z).mapM id = some l ∧ i = Dec.vI m (.v r.toNat (vbits z) :: l) := by
  unfold vto at h
  split at h <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at h
  obtain ⟨a, l, b, rfl⟩ := h
  exact ⟨_, _, _, a, rfl, b, rfl⟩

theorem all1 {a : Option Operand} {l} (h : [a].mapM id = some l) : ∃ x, a = some x ∧ l = [x] := by
  cases a <;> cases h; exact ⟨_, rfl, rfl⟩
theorem all2 {a b : Option Operand} {l} (h : [a, b].mapM id = some l) :
    ∃ x y, a = some x ∧ b = some y ∧ l = [x, y] := by
  cases a <;> cases b <;> cases h; exact ⟨_, _, rfl, rfl, rfl⟩
theorem all3 {a b c : Option Operand} {l} (h : [a, b, c].mapM id = some l) :
    ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧ l = [x, y, z] := by
  cases a <;> cases b <;> cases c <;> cases h; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem v3_inv {m zs d a b i} (h : v3 m zs d a b = some i) : ∃ r x z O, z ∈ zs ∧
    d = VecReg r z ∧ a = VecReg x z ∧ VSrc b O ∧ obits b = vbits z ∧
    i = Dec.vI m [.v r.toNat (vbits z), .v x.toNat (vbits z), O] := by
  obtain ⟨r, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, O, h1, h2, rfl⟩ := all2 g
  obtain ⟨x, rfl, rfl⟩ := vr_src h1
  exact ⟨r, x, z, O, hz, rfl, rfl, (vm_src h2).1, (vm_src h2).2, rfl⟩

theorem v3i_inv {m zs d a b c i} (h : v3i m zs d a b c = some i) : ∃ r x z O k, z ∈ zs ∧
    d = VecReg r z ∧ a = VecReg x z ∧ c = Imm8 k ∧ VSrc b O ∧
    obits b = vbits z ∧
    i = Dec.vI m [.v r.toNat (vbits z), .v x.toNat (vbits z), O, .imm (k.setWidth 64)] := by
  obtain ⟨r, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, O, _, h1, h2, h3, rfl⟩ := all3 g
  obtain ⟨x, rfl, rfl⟩ := vr_src h1
  obtain ⟨k, rfl, rfl⟩ := byte_src h3
  exact ⟨r, x, z, O, k, hz, rfl, rfl, rfl, (vm_src h2).1, (vm_src h2).2, rfl⟩

theorem vshift_inv {m zs d a c i} (h : vshift m zs d a c = some i) : ∃ r x z k, z ∈ zs ∧
    d = VecReg r z ∧ a = VecReg x z ∧ c = Imm8 k ∧
    i = Dec.vI m [.v r.toNat (vbits z), .v x.toNat (vbits z), .imm (k.setWidth 64)] := by
  obtain ⟨r, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, _, h1, h2, rfl⟩ := all2 g
  obtain ⟨x, rfl, rfl⟩ := vr_src h1
  obtain ⟨k, rfl, rfl⟩ := byte_src h2
  exact ⟨r, x, z, k, hz, rfl, rfl, rfl, rfl⟩

/-! ## The shapes of meanings -/

theorem vbits_ok (z) : vbits z = 128 ∨ vbits z = 256 ∨ vbits z = 512 := by cases z <;> decide

theorem VSrc.same {z} (h : VSrc o O) (n : obits o = vbits z) : same (vbits z) [O] = true := by
  rcases h with ⟨r, y⟩ | _
  · cases y <;> cases z <;> first | cases n | skip
    all_goals simp [Vec.same, vbits, r.isLt]
  · cases z <;> rfl

theorem VSrc.whole (h : VSrc o O) : isBcast [O] = false := by
  rcases h with _ | ⟨_, h⟩
  · rfl
  · exact (ea_facts h).1

theorem vec_eq (m d n r w f size) : vec (Dec.vI m (.v d n :: r)) w f size =
    some { acc := load r w (size.getD (n / 8)) 1, sets := setLanes d (n / 64) (pack w f) } := rfl

theorem load_skip (a n r w k) : load (.v a n :: r) w k 1 = load r w k 1 := rfl

theorem load_imm (v w k) : load [O, .imm v] w k 1 = load [O] w k 1 := by cases O <;> rfl

theorem imm8_eq (k : BitVec 8) : Vec.imm8 (k.setWidth 64) = k.toNat := by
  have := k.isLt
  simp only [Vec.imm8, BitVec.toNat_setWidth]; omega

variable {m : VMn} {z : vec_width} (d a : BitVec 5) (h : VSrc o O) (n : obits o = vbits z)
include h n

theorem VSrc.un (f) : un (Dec.vI m [.v d.toNat (vbits z), O]) f = f (vbits z) O :=
  ite_eq_left (by simpa [Vec.same, Dec.vI, d.isLt] using h.same n)

theorem VSrc.unI (v f) : unI (Dec.vI m [.v d.toNat (vbits z), O, .imm v]) f = f (vbits z) O (Vec.imm8 v) :=
  ite_eq_left (by simpa [Vec.same, Dec.vI, d.isLt] using h.same n)

theorem VSrc.bin (f) : bin (Dec.vI m [.v d.toNat (vbits z), .v a.toNat (vbits z), O]) f =
    f (vbits z) (.v d.toNat (vbits z)) (.v a.toNat (vbits z)) O :=
  (ite_eq_left (by simpa [Vec.same, Dec.vI, d.isLt, a.isLt] using h.same n)).trans (by cases h <;> rfl)

theorem VSrc.binI (v f) : binI (Dec.vI m [.v d.toNat (vbits z), .v a.toNat (vbits z), O, .imm v]) f =
    f (vbits z) (.v d.toNat (vbits z)) (.v a.toNat (vbits z)) O (Vec.imm8 v) :=
  ite_eq_left (by simpa [Vec.same, Dec.vI, d.isLt, a.isLt] using h.same n)

end

end FrodoAsm.Bridge.X86
