import NistP.Machine.Strict.Check
import Isa.Sym.EvalSound
import Isa.Sym.OpLemmas
import Isa.AbiLemmas
/-! # Soundness of the abstract values of `Check.lean` -/
namespace Isa.Strict
open Isa.Core X86
set_option linter.unusedSimpArgs false

/-- Where the bases lie. -/
structure Ctx where
  env : Env
  floor : W
  reg : Loc → W     -- the registers at the call
  ret : W           -- the return address

def Ctx.β (X : Ctx) : Base → W
  | .stk => X.floor
  | .arg i => X.reg (argReg i)
  | .dat j => X.env.sym (.data j)
  | .code i => X.env.sym (.code i)
  | .ret => X.ret

/-- The value in the plain run (x) and in the watched run (y). -/
def V.R (X : Ctx) : V → W → W → Prop
  | .c w, x, y => x = w ∧ y = w
  | .p b o, x, y => x = X.β b + o ∧ y = x
  | .same, x, y => y = x
  | .junk, _, _ => True

theorem V.R.eq {X : Ctx} {v : V} {x y : W} (h : V.R X v x y) (hj : v.isJunk = false) : y = x := by
  cases v with
  | c w => exact h.2.trans h.1.symm
  | p b o => exact h.2
  | same => exact h
  | junk => simp [V.isJunk] at hj

/-- What the configuration says of the bases. -/
structure Cfg.Ok (C : Cfg) (X : Ctx) : Prop where
  within : ∀ b o, C.within b o = true → (X.β b).toNat + o.toNat < 2 ^ 64
  res : X.floor.toNat % C.m = C.r

theorem Cfg.Ok.res_pow {C : Cfg} {X : Ctx} (K : C.Ok X) {k r : Nat} (h : C.res k = some r) (u : W) :
    (X.floor + u).toNat % 2 ^ k = (r + u.toNat) % 2 ^ k := by
  unfold Cfg.res at h
  split at h
  · cases h
    rename_i hm
    have d1 : 2 ^ k ∣ C.m := Nat.dvd_of_mod_eq_zero hm.2
    have d2 : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hm.1
    have h1 : X.floor.toNat % 2 ^ k = C.r % 2 ^ k := by rw [← K.res, Nat.mod_mod_of_dvd _ d1]
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ d2, Nat.add_mod, h1, Nat.add_mod (C.r % 2 ^ k) (BitVec.toNat u), Nat.mod_mod]
  · cases h

theorem within_add {C : Cfg} {X : Ctx} (K : C.Ok X) {b : Base} {u : W} (h : C.within b u = true) :
    (X.β b + u).toNat = (X.β b).toNat + u.toNat := by
  have := K.within b u h
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt this

theorem add_left_comm' (a b c : W) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

theorem ptrOp_sound {C : Cfg} {X : Ctx} (K : C.Ok X) {o : Op} {a b c v : V} {x x' y y' z z' : W} (e : ptrOp C o a b c = some v)
    (ha : V.R X a x x') (hb : V.R X b y y') (hc : V.R X c z z') : V.R X v (o.eval x y z) (o.eval x' y' z') := by
  unfold ptrOp at e
  split at e
  · cases e; obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by simp only [Op.eval, BitVec.add_assoc], rfl⟩
  · cases e; obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by simp only [Op.eval]; exact add_left_comm' _ _ _, rfl⟩
  · split at e
    · cases e; obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hc
      exact ⟨by simp only [Op.eval, BitVec.add_assoc], rfl⟩
    · cases e
  · cases e; obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by simp only [Op.eval]; bv_omega, rfl⟩
  · split at e
    · cases e; rename_i hxy; subst hxy; obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simp only [Op.eval]; bv_omega, by simp only [Op.eval]; bv_omega⟩
    · cases e
  · split at e
    · cases e; rename_i h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simp [Op.eval], by simp [Op.eval]⟩
    · cases e
  · split at e
    · cases e; rename_i h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simp [Op.eval], by simp [Op.eval]⟩
    · cases e
  · split at e
    · cases e; rename_i h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simp [Op.eval], by simp [Op.eval]⟩
    · cases e
  · split at e
    · cases e; rename_i b0 u h; obtain ⟨rfl, rfl⟩ := ha
      have hw := within_add K h.2
      have hne : X.β b0 + u ≠ 0 := by
        intro h0; rw [h0] at hw; simp at hw; omega
      have e0 : Op.eval .eqz (X.β b0 + u) y z = 0 := by simp only [Op.eval]; rw [decide_eq_false hne]; rfl
      exact ⟨e0, e0⟩
    · cases e
  · split at e
    · cases e; rename_i h; obtain ⟨rfl, hn⟩ := h; obtain ⟨rfl, rfl⟩ := ha
      exact ⟨by simp only [Op.eval]; exact Sym.ext_all _ hn, rfl⟩
    · cases e
  · rename_i u w
    obtain ⟨rfl, rfl⟩ := ha; obtain ⟨hy, hy'⟩ := hb
    rw [hy, hy']
    split at e
    · rename_i lo len hm
      split at e
      · rename_i h64
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
        refine ⟨?_, rfl⟩
        simp only [Op.eval, Ctx.β]
        rw [Sym.and_high_mask hm h64, K.res_pow hr]
        bv_omega
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
        have e1 : ∀ z, Op.eval .and (X.β .stk + u) w z = BitVec.ofNat 64 ((r + u.toNat) % 2 ^ (lo + len)) &&& w := by
          intro z
          simp only [Op.eval, Ctx.β]
          rw [Sym.and_low_mask hm, K.res_pow hr]
        exact ⟨e1 z, e1 z'⟩
    · cases e
  · split at e
    · cases e; rename_i h
      obtain ⟨rfl, rfl, rfl, h1, h2⟩ := h
      obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hc
      refine ⟨?_, ?_⟩ <;>
      · simp only [Op.eval, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
        rw [Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _), within_add K h1, within_add K h2]
        simp
    · cases e
  · cases e

theorem opV_sound {C : Cfg} {X : Ctx} (K : C.Ok X) {o : Op} {a b c : V} {x x' y y' z z' : W}
    (ha : V.R X a x x') (hb : V.R X b y y') (hc : V.R X c z z') : V.R X (opV C o a b c) (o.eval x y z) (o.eval x' y' z') := by
  unfold opV
  split
  · obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hc
    exact ⟨rfl, rfl⟩
  · split
    · exact ptrOp_sound K ‹_› ha hb hc
    · split
      · rename_i h0
        obtain ⟨ho, hab⟩ := h0
        rcases hab with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := ha
          rcases ho with rfl | rfl <;> exact ⟨by simp [Op.eval], by simp [Op.eval]⟩
        · obtain ⟨rfl, rfl⟩ := hb
          rcases ho with rfl | rfl <;> exact ⟨by simp [Op.eval], by simp [Op.eval]⟩
      · split
        · trivial
        · rename_i hj
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hj
          show _ = _
          rw [ha.eq hj.1.1, hb.eq hj.1.2, hc.eq hj.2]

def RegsR (X : Ctx) (regs : Array V) (r r' : Loc → W) : Prop := ∀ l, V.R X (getReg regs l) (r l) (r' l)
def LdR (X : Ctx) (ld : Array V) (f f' : Nat → W) : Prop := ∀ k, V.R X (ld.getD k (.c 0)) (f k) (f' k)

theorem srcV_sound {X : Ctx} {regs ld : Array V} {r r' : Loc → W} {f f' : Nat → W} (hr : RegsR X regs r r') (hl : LdR X ld f f')
    (s : Src) : V.R X (srcV regs ld s) (s.eval r f) (s.eval r' f') := by
  cases s with
  | loc l => exact hr l
  | m i => exact hl i
  | c v => exact ⟨rfl, rfl⟩

theorem evalV_sound {C : Cfg} {X : Ctx} (K : C.Ok X) {i : Nat} {regs ld : Array V} {r r' : Loc → W} {f f' : Nat → W}
    (hr : RegsR X regs r r') (hl : LdR X ld f f') :
    ∀ e : E, V.R X (evalV C i regs ld e) (e.eval X.env.sym (X.env.sym (.code (i + 1))) r f)
      (e.eval X.env.sym (X.env.sym (.code (i + 1))) r' f')
  | .src s => srcV_sound hr hl s
  | .sym s => by cases s <;> exact ⟨by simp [E.eval, symV, Ctx.β], rfl⟩
  | .next => ⟨by simp [E.eval, Ctx.β], rfl⟩
  | .op o a b c => by
    unfold evalV
    split
    · rename_i s v hx
      rw [Sym.andExt_eval hx, Sym.andExt_eval hx]
      exact opV_sound K (srcV_sound hr hl s) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    · split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hab := Sym.sameE_eq hc.2
        subst hab
        simp only [E.eval]
        rw [Sym.cancels_eval hc.1 (a.eval X.env.sym (X.env.sym (.code (i + 1))) r f),
          Sym.cancels_eval hc.1 (a.eval X.env.sym (X.env.sym (.code (i + 1))) r' f')]
        exact opV_sound K ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (evalV_sound K hr hl c)
      · have ha := evalV_sound (i := i) K hr hl a
        have hb := evalV_sound (i := i) K hr hl b
        have hc := evalV_sound (i := i) K hr hl c
        cases hm : muxConst o (evalV C i regs ld a) with
        | some v =>
          simp only [muxConst] at hm
          split at hm
          · rename_i ho; subst ho
            cases hv : evalV C i regs ld a <;> rw [hv] at hm <;> simp [V.const?] at hm
            subst hm
            rw [hv] at ha
            obtain ⟨h1, h2⟩ := ha
            simp only [E.eval, Op.eval, h1, h2]
            split
            · exact hc
            · exact hb
          · cases hm
        | none => exact opV_sound K ha hb hc
  | .sel x alts => by
    have hx := evalV_sound (i := i) K hr hl x
    unfold evalV
    cases hc : (evalV C i regs ld x).const? with
    | some v =>
      have hv : evalV C i regs ld x = .c v := by
        cases h : evalV C i regs ld x <;> rw [h] at hc <;> simp [V.const?] at hc
        rw [hc]
      rw [hv] at hx
      obtain ⟨h1, h2⟩ := hx
      simp only [E.eval, h1, h2, List.getD_eq_getElem?_getD]
      cases alts[v.toNat]? with
      | none => exact ⟨rfl, rfl⟩
      | some s => exact srcV_sound hr hl s
    | none =>
      simp only
      split
      · trivial
      · rename_i hj
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false] at hj
        show _ = _
        simp only [E.eval, List.getD_eq_getElem?_getD]
        rw [hx.eq hj.1]
        cases hs : alts[(x.eval X.env.sym (X.env.sym (.code (i + 1))) r f).toNat]? with
        | none => rfl
        | some s =>
          have hm := List.mem_of_getElem? hs
          exact (srcV_sound hr hl s).eq (by simpa using hj.2 s hm)

end Isa.Strict
