import Proof.Bridge.Fields
import Proof.Bridge.Mem
import Proof.Bridge.X86.Tr

/-! # Addresses, the step of the class, and general operands in the two models of x86-64 -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Dec FrodoAsm.X86 trace_event

variable {s : X86State} {t : State}

/-- The value of an expression of the shared model. -/
abbrev ev (nx : W) (reg : Loc → W) (ld : Nat → W) : E → W := E.eval (fun _ => 0) nx reg ld

/-- The two models compute one address. -/
theorem ea_facts {a : address_form} {m : MemOp} (h : ea a = some m) : m.bcast = false ∧
    ∀ s t nx ld, Rel s t → ev nx t.reg ld m.addr = mem_address s.registers a := by
  unfold ea at h
  split at h <;> cases h <;> refine ⟨rfl, fun s t nx ld R => ?_⟩
  · simp [MemOp.addr, E.add, E.op2, E.reg, E.c, E.eval, Src.eval, Op.eval, mem_address, ← R.gpr]
  · rename_i b x k d
    have : ∀ k : BitVec 2, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases this k with rfl | rfl | rfl | rfl <;>
      simp [MemOp.addr, E.add, E.op2, E.reg, E.c, E.nat, E.eval, Src.eval, Op.eval, mem_address,
        ← R.gpr, BitVec.mul_comm] <;> ac_rfl

theorem ea_eval {a : address_form} {m : MemOp} (h : ea a = some m) (R : Rel s t) (nx ld) :
    ev nx t.reg ld m.addr = mem_address s.registers a := (ea_facts h).2 s t nx ld R

/-- What the evaluator reads of a state. -/
abbrev view (s : X86State) : wide_state := ⟨s.registers, s.vregs, some s.zf, s.memory, s.events⟩

/-- An instruction of the class steps to what the evaluator gives, with any zero flag that the
evaluator allows. -/
theorem wide_effect {j : instruction} (c : wide_class j = true) {v : wide_state} {z : Bool}
    (hv : wide_step j (view s) = v) (hz : zf_holds v.zf z) :
    x86_effect j s ⟨s.RIP, v.regs, v.zmm, s.opmasks, z, v.mem, v.ev⟩ := by
  subst hv
  cases j <;> first | exact ⟨c, z, rfl, hz⟩ | cases c

theorem zf_some (b : Bool) : zf_holds (some b) b := fun _ h => Option.some.inj h

theorem zf_none (b : Bool) : zf_holds none b := nofun

/-- A zero flag that no assignment changes. -/
theorem Rel.kept (R : Rel s t) {reg : Loc → W} (h : reg Loc.zf = t.reg Loc.zf) :
    zf_holds (some s.zf) (reg Loc.zf != 0) := by
  rw [h, ← R.zf]; exact zf_some _

/-- A step that leaves the vector and mask registers alone. -/
theorem Rel.scalar (R : Rel s t) {s' : X86State} {z : List (Loc × W)} {m : Mem} {ip : W}
    (hz : ∀ p ∈ z, p.1 < 20) (hv : s'.vregs = s.vregs) (hk : s'.opmasks = s.opmasks)
    (gpr : ∀ r : BitVec 4, s'.registers r = setAll t.reg z r.toNat)
    (zf : s'.zf = (setAll t.reg z Loc.zf != 0)) (mem : s'.memory = m) :
    Rel s' ⟨setAll t.reg z, m, ip⟩ := by
  have keep (l : Nat) (h : 20 ≤ l) : setAll t.reg z l = t.reg l :=
    setAll_of_not_mem _ fun p hp e => by have : p.1 < 20 := hz p hp; exact absurd (e ▸ this) (Nat.not_lt.2 h)
  refine ⟨gpr, fun r l hl => ?_, fun r => ?_, zf, mem⟩
  · rw [hv, R.vec r l hl]; exact (keep _ (by simp only [Loc.v]; omega)).symm
  · rw [hk, R.k r]; exact (keep _ (by simp only [Loc.k]; omega)).symm

/-- What an access gives to the expressions of its instruction. -/
def loaded (acc : Option Access) (nx : W) (t : State) : Nat → W :=
  match acc with
  | some x => if x.load then t.mem.word (ev nx t.reg (fun _ => 0) x.addr) x.size else fun _ => 0
  | none => fun _ => 0

theorem ext32 (x : W) : x.ext 0 32 = low32 x := by
  rw [ext_eq, low32, zx_eq_field x]

theorem low32_twice (x : W) : low32 (low32 x) = low32 x := by
  simp only [low32, zx_zx _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]

theorem low32_sub (x y : W) : low32 (low32 x - low32 y) = low32 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [low32, BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega

theorem trunc32 (e : E) (nx reg ld) : ev nx reg ld (e.trunc 32) = low32 (ev nx reg ld e) := by
  simp [ev, low32, E.trunc, E.ext, E.op1, E.eval, Op.eval, ext_eq, BitVec.setWidth_eq_extractLsb']

/-- The operand `y` makes the load of `o`, and `e` has the value `g` of the value of `o`. -/
structure Source (g : W → W) (o : operand) (y : Operand) (e : E) : Prop where
  value : ∀ {s t} nx, Rel s t →
    ev nx t.reg (loaded (loadOf [y]) nx t) e = g (gpr_source s.registers s.memory o)
  kind : (loadOf [y] = none ∧ ∀ r, wide_loads r o = []) ∨
    ∃ a m, o = InMem M64 a ∧ ea a = some m ∧ y = .mem { m with size := 8 }

theorem source_reg (r : BitVec 4) (z w) : Source id (GenReg r z) (.r r.toNat w) (.reg r.toNat) :=
  ⟨fun _ R => (R.gpr r).symm, .inl ⟨rfl, fun _ => rfl⟩⟩

theorem source_rm {o y} (h : rm G64 o = some y) :
    ∃ e, Source id o y e ∧ y.read 64 = some e ∧ y.width = some 64 := by
  unfold rm at h
  split at h
  next r y =>
    obtain ⟨rfl, h'⟩ := Option.ite_none_right_eq_some.1 h
    cases h'
    exact ⟨_, source_reg .., by simp [Operand.read, r.isLt, gbits, E.trunc],
      by simp [Operand.width, r.isLt, okWidth, gbits]⟩
  next w a =>
    obtain ⟨rfl, h'⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h'
    refine ⟨.m 0, ⟨fun {s t} nx R => ?_, .inr ⟨a, m, rfl, hm, rfl⟩⟩, rfl, rfl⟩
    show t.mem.word (ev nx t.reg (fun _ => 0) m.addr) 8 0 = load64 (mem_address s.registers a) s.memory
    rw [ea_eval hm R, word_zero, R.mem]; rfl
  next => cases h

theorem source_rmi {o y} (h : rmi G64 o = some y) : ∃ e, Source id o y e ∧ y.read 64 = some e := by
  unfold rmi at h
  split at h
  case h_3 => exact (source_rm h).imp fun _ h => ⟨h.1, h.2.1⟩
  all_goals
    cases h
    refine ⟨_, ⟨fun nx R => ?_, .inl ⟨rfl, fun _ => rfl⟩⟩, rfl⟩
    simp [gbits, gpr_source, E.c, E.eval, Src.eval, ext_eq]

/-- The values that a step assigns. -/
def assigned (sets : List (Loc × E)) (undef : List Loc) (nx : W) (u : Loc → W) (t : State) (ld : Nat → W) :
    List (Loc × W) :=
  sets.map (fun p => (p.1, ev nx t.reg ld p.2)) ++ undef.map fun l => (l, u l)

/-- An instruction that loads its operand `o` if that is in memory, writes `v` to the register `d`
if there is one, and writes flags. -/
theorem sim_general {j i g o y e} (d : Option (BitVec 4)) {v : E} {fl undef} (c : wide_class j = true)
    (S : Source g o y e)
    (hi : Instr.effect i =
      some { acc := loadOf [y], sets := d.toList.map (fun r => (r.toNat, v)) ++ fl, undef })
    (hf : ∀ l ∈ fl.map (·.1) ++ undef, 16 ≤ l ∧ l < 20)
    (h : ∀ s t u ld, Rel s t → ev s.RIP t.reg ld e = g (gpr_source s.registers s.memory o) →
      ∃ f, wide_step j (view s) =
          ⟨d.elim s.registers fun r => upd s.registers r (ev s.RIP t.reg ld v), s.vregs, f, s.memory,
            wide_loads s.registers o ++ s.events⟩ ∧
        ∀ reg : Loc → W, reg Loc.zf = t.reg Loc.zf →
          zf_holds f (setAll reg (assigned fl undef s.RIP u t ld) Loc.zf != 0)) : Sim j i := by
  refine ⟨_, hi, fun s t u R => ?_⟩
  obtain ⟨f, hv, hz⟩ := h s t u _ R (S.value s.RIP R)
  generalize hl : loaded (loadOf [y]) s.RIP t = ld at hv hz
  have flags : ∀ p ∈ assigned fl undef s.RIP u t ld, 16 ≤ p.1 ∧ p.1 < 20 := fun p hp => hf _ <| by
    simp only [assigned, List.mem_append, List.mem_map] at hp ⊢
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact .inl ⟨q, hq, rfl⟩
    · exact .inr hq
  have split : assigned (d.toList.map (fun r => (r.toNat, v)) ++ fl) undef s.RIP u t ld =
      d.toList.map (fun r => (r.toNat, ev s.RIP t.reg ld v)) ++ assigned fl undef s.RIP u t ld := by
    cases d <;> rfl
  have lt (r : BitVec 4) : r.toNat < 16 := r.isLt
  have R' : Rel ⟨s.RIP, d.elim s.registers fun r => upd s.registers r (ev s.RIP t.reg ld v), s.vregs,
      s.opmasks, setAll t.reg
        (assigned (d.toList.map (fun r => (r.toNat, v)) ++ fl) undef s.RIP u t ld) Loc.zf != 0, s.memory,
      wide_loads s.registers o ++ s.events⟩
      ⟨setAll t.reg (assigned (d.toList.map (fun r => (r.toNat, v)) ++ fl) undef s.RIP u t ld),
        t.mem, s.RIP⟩ := by
    refine R.scalar (fun p hp => ?_) rfl rfl (fun r => ?_) rfl R.mem
    · rw [split] at hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp
        exact Nat.lt_trans (lt r) (by decide)
      · exact (flags p hp).2
    · rw [split, setAll_append, setAll_of_not_mem (l := r.toNat) _ fun p hp =>
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt r) (flags p hp).1)]
      cases d <;> simp [setAll, upd, R.gpr, BitVec.toNat_inj]
  have X := wide_effect c hv (z := setAll t.reg
      (assigned (d.toList.map (fun r => (r.toNat, v)) ++ fl) undef s.RIP u t ld) Loc.zf != 0) (by
    rw [split, setAll_append]
    refine hz _ (setAll_of_not_mem _ fun p hp => ?_)
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp
    exact Nat.ne_of_lt (Nat.lt_trans (lt r) (by decide)))
  subst hl
  rcases S.kind with ⟨k, l⟩ | ⟨a, m, rfl, hm, rfl⟩
  · rw [k] at X R' ⊢
    exact ⟨_, _, rfl, _, X, R', rfl, by rw [l]; rfl⟩
  · refine ⟨_, _, by simp only [Micro.step, loadOf, Nat.mod_one]; rfl, _, X, R', rfl, ?_⟩
    rw [wide_loads, ← ea_eval hm R s.RIP fun _ => 0]; rfl

theorem set64 (r : BitVec 4) (v : E) : setReg r.toNat 64 v = (r.toNat, v) := by
  simp [setReg, Nat.not_le.2 r.isLt, E.trunc]

theorem set32 (r : BitVec 4) (v : E) : setReg r.toNat 32 v = (r.toNat, v.trunc 32) := by
  simp [setReg, Nat.not_le.2 r.isLt]

theorem width64 (r : BitVec 4) : (Operand.r r.toNat 64).width = some 64 := by
  simp [Operand.width, r.isLt, okWidth]

theorem width32 (r : BitVec 4) : (Operand.r r.toNat 32).width = some 32 := by
  simp [Operand.width, r.isLt, okWidth]

theorem read64 (r : BitVec 4) : (Operand.r r.toNat 64).read 64 = some (.reg r.toNat) := by
  simp [Operand.read, r.isLt, E.trunc]

theorem read32 (r : BitVec 4) : (Operand.r r.toNat 32).read 32 = some ((E.reg r.toNat).trunc 32) := by
  simp [Operand.read, r.isLt]

theorem general_inv {z o} (h : is_general z o = true) : ∃ r, o = GenReg r z := by
  cases o <;> first | cases h | skip
  exact ⟨_, by rw [eq_of_beq h]⟩

end FrodoAsm.Bridge.X86
