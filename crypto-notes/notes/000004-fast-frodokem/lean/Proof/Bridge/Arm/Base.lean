import Proof.Bridge.Arm.Classes
import Proof.Bridge.Mem

/-! # Registers of the two models of aarch64 under reads and writes -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core Isa.A64 Isa.A64.Decode FrodoAsm.Arm

/-- The place of general register `r`, 31 being the stack pointer. -/
def gloc (r : BitVec 5) : Loc := if r = 31 then spLoc else xLoc r.toNat

/-- `Rel` but for memory. -/
structure Regs (x : BitVec 5 → W) (q : BitVec 5 → BitVec 128) (f : Bool) (g : Loc → W) : Prop where
  gpr : ∀ r, x r = g (gloc r)
  vec : ∀ r l, l < 2 → (q r).extractLsb' (64 * l) 64 = g (Loc.v r.toNat l)
  z : f = (g zLoc != 0)

variable {s : ArmState} {t : State} {x : BitVec 5 → W} {q : BitVec 5 → BitVec 128} {f : Bool}
  {g : Loc → W}

theorem Rel.regs (R : Rel s t) : Regs s.registers s.vregs s.z t.reg := ⟨R.gpr, R.vec, R.z⟩

theorem Regs.rel {p p' m ev} (R : Regs x q f g) : Rel ⟨p, x, q, f, m, ev⟩ ⟨g, m, p'⟩ :=
  ⟨R.gpr, R.vec, R.z, rfl⟩

theorem Regs.rel' {p p' m m' ev} (R : Regs x q f g) (h : m = m') :
    Rel ⟨p, x, q, f, m, ev⟩ ⟨g, m', p'⟩ := h ▸ R.rel

theorem gloc_eq (r : BitVec 5) :
    @Eq Nat (gloc r) (32 + 8 * r.toNat + if r.toNat = 31 then 5 else 7) := by revert r; decide

private theorem far {a b : Nat} (h : a ≠ b) (v : W) (g : Loc → W) :
    (if @Eq Loc a b then v else g a) = g a := ite_eq_right h

/-- A write to a general register or the stack pointer. -/
theorem Regs.setx (R : Regs x q f g) (d : BitVec 5) {v v' : W} (hv : v = v') :
    Regs (upd x d v) q f (setAll g [(gloc d, v')]) := by
  subst hv
  have e := gloc_eq d
  refine ⟨fun r => ?_, fun r l h => (R.vec r l h).trans (far ?_ _ _).symm, ?_⟩
  · by_cases h : r = d
    · simp [h, upd, setAll]
    · have : r.toNat ≠ d.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      have := gloc_eq r
      rw [upd_ne _ _ _ _ h, R.gpr]
      exact (far (by split at e <;> split at this <;> omega) _ _).symm
  · simp only [Loc.v]; split at e <;> omega
  · simp only [setAll]
    rw [far (by simp only [zLoc, Loc.zf]; omega)]
    exact R.z

/-- A write to a vector register. -/
theorem Regs.setq (R : Regs x q f g) (d : BitVec 5) (v : BitVec 128) {a b c e : W}
    (ha : v.extractLsb' 0 64 = a) (hb : v.extractLsb' 64 64 = b) :
    Regs x (upd q d v) f (setAll g [(Loc.v d.toNat 0, a), (Loc.v d.toNat 1, b), (Loc.v d.toNat 2, c),
      (Loc.v d.toNat 3, e)]) := by
  refine ⟨fun r => ?_, fun r l h => ?_, ?_⟩
  · have := gloc_eq r
    simp only [setAll]
    iterate 4 rw [far (by simp only [Loc.v]; split at this <;> omega)]
    exact R.gpr r
  · by_cases h' : r = d
    · have : l = 0 ∨ l = 1 := by omega
      rcases this with rfl | rfl <;> simp [h', upd, setAll, Loc.v, ha, hb]
    · have : r.toNat ≠ d.toNat := fun e => h' (BitVec.eq_of_toNat_eq e)
      simp only [setAll]
      iterate 4 rw [far (by simp only [Loc.v]; omega)]
      rw [upd_ne _ _ _ _ h']; exact R.vec r l h
  · simp only [setAll]
    iterate 4 rw [far (by simp only [zLoc, Loc.zf, Loc.v]; omega)]
    exact R.z

/-- A write to the four flags, of which the working model has one. -/
theorem Regs.setf (R : Regs x q f g) {f' : Bool} {n z c v : W} (hz : f' = (z != 0)) :
    Regs x q f' (setAll g [(nLoc, n), (zLoc, z), (cLoc, c), (vLoc, v)]) := by
  refine ⟨fun r => ?_, fun r l h => ?_, hz⟩
  all_goals
    have := gloc_eq r
    simp only [setAll]
    iterate 4 rw [far (by simp only [nLoc, zLoc, cLoc, vLoc, Loc.sf, Loc.zf, Loc.cf, Loc.of, Loc.v]; omega)]
    first | exact R.gpr r | exact R.vec r l h

/-! ## Registers in encodings -/

/-- General register `r` as a source, 31 being zero. -/
def zreg (r : BitVec 5) : E := if r = 31 then .c 0 else .reg (gloc r)

theorem rd_z (r : BitVec 5) : rd 64 r.toNat = some (zreg r) := by revert r; decide
theorem rd_sp (r : BitVec 5) : rd 64 (orSp r) = some (.reg (gloc r)) := by revert r; decide
theorem base_sp (r : BitVec 5) : base (orSp r) = some (.reg (gloc r)) := by revert r; decide
theorem loc_sp (r : BitVec 5) : (if orSp r == 32 then spLoc else xLoc (orSp r)) = gloc r := by
  revert r; decide
theorem lt32 (r : BitVec 5) : (32 ≤ r.toNat) = False := eq_false (Nat.not_le.2 r.isLt)
theorem ne32 (r : BitVec 5) : (r.toNat == 32) = false := by revert r; decide
theorem orSp_ne31 (r : BitVec 5) : (orSp r == 31) = false := by revert r; decide

theorem wr_x {d : BitVec 5} (h : d ≠ 31#5) (v : E) : wr 64 d.toNat v = some [(gloc d, v)] := by
  have := d.isLt
  have : d.toNat ≠ 31 := fun e => h (BitVec.eq_of_toNat_eq e)
  simp [wr, gloc, h, E.trunc, this, show d.toNat ≠ 32 by omega, show d.toNat < 31 by omega]

theorem wr_sp (d : BitVec 5) (v : E) : wr 64 (orSp d) v = some [(gloc d, v)] := by
  by_cases h : d = 31
  · subst h; rfl
  · have : d.toNat ≠ 31 := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [orSp, ite_eq_right this, wr_x h]

theorem eval_sp (R : Rel s t) (r : BitVec 5) (sym nx ld) :
    (E.reg (gloc r)).eval sym nx t.reg ld = s.registers r := (R.regs.gpr r).symm

theorem eval_x (R : Rel s t) {r : BitVec 5} (h : r ≠ 31#5) (sym nx ld) :
    (zreg r).eval sym nx t.reg ld = s.registers r := by
  rw [zreg, ite_eq_right (show ¬ r = 31 from h)]; exact eval_sp R ..

theorem eval_zreg (R : Rel s t) (r : BitVec 5) (sym nx ld) :
    (zreg r).eval sym nx t.reg ld = ((Term.zsrc r).read s).x := by
  by_cases h : r = 31#5
  · subst h; rfl
  · have : Nat.beq r.toNat 31 = false := by clear R; revert r; decide
    rw [eval_x R h, Term.zsrc, this]
    rfl

theorem six_lt (i : BitVec 6) : (64 ≤ i.toNat) = False := eq_false (Nat.not_le.2 i.isLt)

/-- The effect of an instruction with registers from fields. -/
macro "arm_effect" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Instr.effect, A64.sem, A64.src, width, rd_z, rd_sp, wr_sp, ne32, orSp_ne31, ite_true,
    ite_false, bind, Option.bind, pure, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.false_eq_true, decide_false, List.append_nil,
    BitVec.isLt, six_lt, $ts,*]; try rfl))

/-! ## Instructions that write registers only -/

/-- The value of an expression that reads no memory. -/
abbrev val (s : ArmState) (t : State) (e : E) : W := e.eval (fun _ => 0) s.PC t.reg fun _ => 0

/-- Values of expressions. -/
macro "arm_values" R:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [val, E.add, E.sub, E.and, E.or, E.xor, E.not, E.shl, E.shr, E.ext, E.nat, E.op1, E.op2, E.c,
    E.eval, Src.eval, Op.eval, eval_zreg $R, eval_sp $R, $ts,*])

theorem sim_sets {n : Term.Ins} {i : Instr} {sets : List (Loc × E)}
    (hm : Instr.effect i = some { sets })
    (h : ∀ s t, Rel s t → ∃ x q f,
      n.parts.foldl Term.Micro.step s = ⟨s.PC, x, q, f, s.memory, s.events⟩ ∧
      Regs x q f (setAll t.reg (sets.map fun p => (p.1, val s t p.2)))) : Sim n.rel i := by
  refine ⟨_, hm, fun s t u R => .inr ?_⟩
  obtain ⟨x, q, f, hr, hR⟩ := h s t R
  refine ⟨⟨_, t.mem, s.PC⟩, _, by simp only [Micro.step, List.map_nil, List.append_nil]; rfl, _,
    fun _ => hr.symm, by rw [R.mem]; exact hR.rel, rfl, rfl⟩

/-- An operation into a general register. -/
theorem sim_gen {i : Instr} {d : BitVec 5} {e : E} {f : Term.FX} {k : Nat} {a b : Term.Src}
    (hm : Instr.effect i = some { sets := [(gloc d, e)] })
    (h : ∀ s t, Rel s t → f.eval k (a.read s) (b.read s) = val s t e) :
    Sim (Term.Ins.gen d f k a b).rel i :=
  sim_sets hm fun s t R => ⟨_, _, _, rfl, R.regs.setx d (h s t R)⟩

/-- A number into a general register. -/
theorem sim_setc {i : Instr} {d : BitVec 5} {n : Nat}
    (hm : Instr.effect i = some { sets := [(gloc d, .c (BitVec.ofNat 64 n))] }) :
    Sim (Term.Ins.mk false [.setc d n]).rel i :=
  sim_sets hm fun _ _ R => ⟨_, _, _, rfl, R.regs.setx d rfl⟩

/-- The sum of a register and a number into a general register. -/
theorem sim_addc {i : Instr} {d a : BitVec 5} {n : Nat} {e : E}
    (hm : Instr.effect i = some { sets := [(gloc d, e)] })
    (h : ∀ s t, Rel s t → s.registers a + BitVec.ofNat 64 n = val s t e) :
    Sim (Term.Ins.mk false [.addc d a n]).rel i :=
  sim_sets hm fun s t R => ⟨_, _, _, rfl, R.regs.setx d (h s t R)⟩

/-- An operation into a vector register, lane by lane. -/
theorem sim_vec {i : Instr} {d : BitVec 5} {e : Nat → E} {f : Term.FQ} {k : Nat} {a b c : Term.Src}
    (hm : Instr.effect i = some { sets := vset d.toNat 128 e })
    (h : ∀ s t, Rel s t → ∀ l, l < 2 →
      (f.eval k (a.read s) (b.read s) (c.read s)).extractLsb' (64 * l) 64 = val s t (e l)) :
    Sim (Term.Ins.vec d f k a b c).rel i :=
  sim_sets hm fun s t R =>
    ⟨_, _, _, rfl, R.regs.setq d _ (h s t R 0 (by decide)) (h s t R 1 (by decide))⟩

end FrodoAsm.Bridge.Arm
