import Proof.Bridge.X86.Shift

/-! # Moves, addresses, jumps and the return -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Dec FrodoAsm.X86 trace_event

theorem mov_eq {x y : Operand} {w e} (hw : x.width = some w) (he : y.read w = some e) :
    Instr.effect (sI .mov [x, y]) = X86.assign x false [y] e := by
  show (x.width.bind fun w => (y.read w).bind (X86.assign x false [y] ·)) = _
  rw [hw, Option.bind_some, he, Option.bind_some]

theorem sim_move64 {r o y e} (c : wide_class (MOV (GenReg r G64) o) = true) (S : Source id o y e)
    (rd : y.read 64 = some e) : Sim (MOV (GenReg r G64) o) (sI .mov [.r r.toNat 64, y]) := by
  have O : oneMem [.r r.toNat 64, y] = true := by cases y <;> rfl
  refine sim_general (some r) (v := e) (fl := []) (undef := []) c S
    (by rw [mov_eq (width64 r) rd, X86.assign, O, set64]; rfl) nofun
    fun s t u ld R h => ⟨some s.zf, by rw [h]; rfl, fun _ q => R.kept q⟩

theorem sim_move32 {r o y e} (c : wide_class (MOV (GenReg r G32) o) = true) (S : Source low32 o y e)
    (rd : y.read 32 = some e) : Sim (MOV (GenReg r G32) o) (sI .mov [.r r.toNat 32, y]) := by
  have O : oneMem [.r r.toNat 32, y] = true := by cases y <;> rfl
  refine sim_general (some r) (v := e.trunc 32) (fl := []) (undef := []) c S
    (by rw [mov_eq (width32 r) rd, X86.assign, O, set32]; rfl) nofun
    fun s t u ld R h => ⟨some s.zf, by rw [trunc32, h, low32_twice]; rfl, fun _ q => R.kept q⟩

theorem sim_save {r a m} (c : wide_class (MOV (InMem M64 a) (GenReg r G64)) = true) (hm : ea a = some m) :
    Sim (MOV (InMem M64 a) (GenReg r G64)) (sI .mov [.mem { m with size := 8 }, .r r.toNat 64]) := by
  refine ⟨_, (mov_eq (w := 64) rfl (read64 r)).trans rfl, fun s t u R => ?_⟩
  have A : E.eval _ _ _ _ (MemOp.addr { m with size := 8 }) = _ := ea_eval hm R s.RIP fun _ => 0
  refine ⟨_, _, by simp only [Micro.step, Nat.mod_one, A]; rfl, _, wide_effect c rfl (zf_some _),
    ?_, rfl, rfl⟩
  refine ⟨R.gpr, R.vec, R.k, R.zf, ?_⟩
  show store_nat _ 8 (s.registers r).toNat s.memory = _
  rw [write_word, R.mem, R.gpr]
  rfl

theorem sim_MOV {a b i} (h : tr (MOV a b) = some i) (c : wide_class (MOV a b) = true) : Sim (MOV a b) i := by
  have two (h : alu2 .mov [G64, G32] a b = some i) : Sim (MOV a b) i := by
    obtain ⟨-, h'⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨x, hx, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h'
    have c' := c
    simp only [wide_class, Bool.or_eq_true, Bool.and_eq_true] at c'
    rcases c' with (⟨p, -⟩ | ⟨p, q⟩) | ⟨p, q⟩
    · obtain ⟨r, rfl⟩ := general_inv p
      cases hx
      obtain ⟨e, S, rd⟩ := source_rmi hy
      exact sim_move64 c S rd
    · obtain ⟨r, rfl⟩ := general_inv q
      obtain ⟨a, rfl⟩ : ∃ e, a = InMem M64 e := by
        cases a <;> first | exact ⟨_, by rw [eq_of_beq p]⟩ | cases p
      cases hy
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 (show rm G64 _ = some x from hx)
      exact sim_save c hm
    · obtain ⟨r, rfl⟩ := general_inv p
      cases hx
      rcases q with q | q
      · obtain ⟨x, rfl⟩ := general_inv q
        cases hy
        exact sim_move32 c ⟨fun nx R => by rw [trunc32, gpr_source, R.gpr]; rfl, .inl ⟨rfl, fun _ => rfl⟩⟩
          (read32 x)
      · cases b <;> first | cases q | skip
        cases hy
        exact sim_move32 c ⟨fun nx R => by rw [gpr_source, ← low32_twice, ← ext32, ← ext32]; rfl,
          .inl ⟨rfl, fun _ => rfl⟩⟩ rfl
  dsimp only [tr] at h
  split at h
  · cases h
    exact sim_move64 c ⟨fun _ _ => by simp [E.c, E.eval, Core.Src.eval, ext_eq, gpr_source],
      .inl ⟨rfl, fun _ => rfl⟩⟩ rfl
  · cases h
    refine sim_move32 c ⟨fun _ _ => ?_, .inl ⟨rfl, fun _ => rfl⟩⟩ rfl
    simp only [ev, E.c, E.eval, Core.Src.eval, ext_eq, gpr_source, low32]
    congr 1
    ext k hk
    simp [hk, BitVec.getElem_signExtend, show k < 64 by omega]
  · exact two h
  · exact two h
  · cases h

theorem sim_LEA {a b i} (h : tr (LEA a b) = some i) (c : wide_class (LEA a b) = true) : Sim (LEA a b) i := by
  dsimp only [tr] at h
  split at h
  case h_2 => cases h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
  rename_i r
  exact sim_general (some r) (v := m.addr) (fl := []) (undef := []) c (source_reg r G64 64)
    (by rw [Option.toList, List.map, ← set64]; rfl) nofun
    fun s t u ld R _ => ⟨some s.zf, by rw [ea_eval hm R]; rfl, fun _ q => R.kept q⟩

theorem sim_ENDBR64 {i} (h : tr ENDBR64 = some i) : Sim ENDBR64 i := by
  cases h
  exact ⟨{}, rfl, fun s t u R => ⟨_, _, rfl, s, rfl, ⟨R.gpr, R.vec, R.k, R.zf, R.mem⟩, rfl, rfl⟩⟩

theorem sim_RET {i} (h : tr RET = some i) : Sim RET i := by
  cases h
  refine ⟨_, rfl, fun s t u R => ?_⟩
  have sp : s.registers 4#4 = t.reg 4 := R.gpr 4#4
  have ra : load64 (s.registers 4#4) s.memory = t.mem.word (t.reg 4) 8 0 := by
    rw [word_zero, sp, ← R.mem]; rfl
  refine ⟨_, _, by simp only [Micro.step, Nat.mod_one]; rfl, _, rfl, ?_, ?_, ?_⟩
  · refine R.scalar (by simp [X86.rsp]) rfl rfl (fun r => ?_) R.zf R.mem
    show upd s.registers 4#4 (s.registers 4#4 + 8) r =
      if r.toNat = (4#4).toNat then t.reg 4 + 8 else _
    simp only [upd, BitVec.toNat_inj, R.gpr]
    rfl
  · exact ra
  · exact congr (congrArg (fun a b => Jumps s.RIP a :: Loads b 8 :: s.events) ra) sp

theorem sim_JCC {a b i} (h : tr (JCC a b) = some i) : Sim (JCC a b) i := by
  have go (d : W) (hd : ∀ r m, gpr_source r m b = d) : Sim (JCC a b) (sI (.jcc (cond a)) [.rel d]) := by
    refine ⟨_, rfl, fun s t u R => ?_⟩
    have c : jump_target a b s =
        if ev s.RIP t.reg (fun _ => 0) (cond a).holds = 0 then s.RIP else s.RIP + d := by
      rw [jump_target, hd, R.zf]
      cases a <;> by_cases q : t.reg Loc.zf = 0 <;>
        simp [condition.holds, q, cond, CC.holds, flagNot, E.op1, E.reg, E.eval, Core.Src.eval, Op.eval,
          W.ofBool] <;>
        simp [show ¬ t.reg Loc.zf = 0#64 from q]
    exact ⟨_, _, rfl, _, rfl, ⟨R.gpr, R.vec, R.k, R.zf, R.mem⟩, c,
      congrArg (fun x => Jumps s.RIP x :: s.events) c⟩
  dsimp only [tr] at h
  split at h <;> cases h <;> exact go _ fun _ _ => rfl

end FrodoAsm.Bridge.X86
