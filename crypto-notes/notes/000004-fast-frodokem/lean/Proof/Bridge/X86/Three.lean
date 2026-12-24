import Proof.Bridge.X86.Vec

/-! # Instructions on whole vectors, from one equation for each element -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Vec FrodoAsm.X86

/-- The elements of the operand `O` below bit `n` are those of `x`. -/
def Els (nx : W) (reg : Loc → W) (ld : Nat → W) (O : Operand) (n : Nat) (x : BitVec 512) : Prop :=
  ∀ w q, Elem w → w * q < n → ev nx reg ld (el O w q) = (x.extractLsb' (w * q) w).setWidth 64

theorem Has.els {nx reg ld O x} (h : Has nx reg ld O x) (z) : Els nx reg ld O (vbits z) x :=
  fun _ _ hw hq => h.el hw (by have := vbits_ok z; omega)

/-- The evaluator writes `g` of the register `d`, the register `a` and the source `b` to `d`. -/
abbrev Writes (j : instruction) (d a : BitVec 5) (b : operand)
    (g : BitVec 512 → BitVec 512 → BitVec 512 → BitVec 512) : Prop :=
  ∀ v, wide_step j v = ⟨v.regs, upd v.zmm d (g (v.zmm d) (v.zmm a) (source v b)), v.zf, v.mem,
    wide_loads v.regs b ++ v.ev⟩

/-- `j` writes `g` of the destination and two sources, and the shared model the elements `f`. -/
theorem sim_three {j : instruction} {i : Instr} {d a : BitVec 5} {z : vec_width} {b : operand}
    {O : Operand} {w : Nat} {f : Nat → E} (g : BitVec 512 → BitVec 512 → BitVec 512 → BitVec 512)
    (c : wide_class j = true) (src : VSrc b O) (n : obits b = vbits z) (hw : Elem w)
    (hi : Instr.effect i = some
      { acc := load [O] w (vbits z / 8) 1, sets := setLanes d.toNat (vbits z / 64) (pack w f) })
    (hx : Writes j d a b g) (ha : ∀ u x y, Above (vbits z) (g u x y))
    (he : ∀ nx reg ld u x y, Els nx reg ld (.v d.toNat (vbits z)) (vbits z) u →
      Els nx reg ld (.v a.toNat (vbits z)) (vbits z) x → Els nx reg ld O (vbits z) y →
      (Operand.v a.toNat (vbits z) = O → x = y) → ∀ q, w * q < vbits z →
      (g u x y).extractLsb' (w * q) w = (ev nx reg ld (f q)).setWidth w) : Sim j i := by
  have := vbits_ok z
  refine sim_vec c hx (.vec src) this hw (by rw [n]; exact hi) (fun _ => ha _ _ _)
    fun v nx reg ld hr ho _ q hq => he nx reg ld _ _ _ ((hr d _).els z) ((hr a _).els z)
      ((ho src (by omega)).els z) (fun e => ?_) q ?_
  · rcases src with ⟨r, y⟩ | _
    · rw [BitVec.eq_of_toNat_eq (Operand.v.inj e).1]; rfl
    · cases e
  · rcases hw with rfl | rfl | rfl | rfl <;> omega

/-- An element of `wmap3` is an element of the function of three lanes. -/
theorem el_wmap3 {z : vec_width} {w k q : Nat} (hk : 128 = w * k)
    (f : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128) (u x y : BitVec 512) (h : w * q < vbits z) :
    (wmap3 z f u x y).extractLsb' (w * q) w =
      (f (u.extractLsb' (128 * (q / k)) 128) (x.extractLsb' (128 * (q / k)) 128)
        (y.extractLsb' (128 * (q / k)) 128)).extractLsb' (w * (q % k)) w := by
  rw [wmap3, el_wjoin hk _ h, zlane_eq, zlane_eq, zlane_eq]

section
variable {mk : operand → operand → operand → instruction} {m : VMn} {zs : List vec_width} {w k : Nat}
  {d a b c : operand} {i : Instr}

/-- The instructions `mk` of three operands are `g` in each lane of 128 bits. -/
abbrev Does (mk : operand → operand → operand → instruction)
    (g : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128) : Prop :=
  ∀ z d a b, Writes (mk (VecReg d z) (VecReg a z) b) d a b (wmap3 z g)

theorem sim_bin {f : Operand → Operand → Operand → Nat → E}
    (g : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128) (h : v3 m zs d a b = some i)
    (c : wide_class (mk d a b) = true) (hw : Elem w)
    (hm : ∀ r n l, isBcast l = false → let i := Dec.vI m (.v r n :: l)
      i.effect = bin i fun _ d a b => vec i w (f d a b))
    (hx : Does mk g)
    (he : ∀ z ∈ zs, ∀ nx reg ld D A B u x y, Els nx reg ld D (vbits z) u → Els nx reg ld A (vbits z) x →
      Els nx reg ld B (vbits z) y → (A = B → x = y) → ∀ q, w * q < vbits z →
      (wmap3 z g u x y).extractLsb' (w * q) w = (ev nx reg ld (f D A B q)).setWidth w) :
    Sim (mk d a b) i := by
  obtain ⟨r, x, z, O, hz, rfl, rfl, src, n, rfl⟩ := v3_inv h
  exact sim_three (wmap3 z g) c src n hw ((hm _ _ [_, O] src.whole).trans (src.bin r x n _)) (hx z r x b)
    (fun _ _ _ => above_wjoin _ _) fun nx reg ld => he z hz nx reg ld _ _ _

/-- The expression `F` is `G` on elements of `w` bits. -/
abbrev Is2 (w : Nat) (F : E → E → E) (G : BitVec w → BitVec w → BitVec w) : Prop :=
  ∀ nx reg ld A B a b, ev nx reg ld A = a.setWidth 64 → ev nx reg ld B = b.setWidth 64 →
    (ev nx reg ld (F A B)).setWidth w = G a b

/-- `g` is `G` on each of the `k` elements of two lanes. -/
abbrev Each (k : Nat) (g : BitVec 128 → BitVec 128 → BitVec 128) (G : BitVec w → BitVec w → BitVec w) : Prop :=
  ∀ x y q, q < k →
    (g x y).extractLsb' (w * q) w = G (x.extractLsb' (w * q) w) (y.extractLsb' (w * q) w)

variable {F : E → E → E} (G : BitVec w → BitVec w → BitVec w) (g : BitVec 128 → BitVec 128 → BitVec 128)

theorem Each.whole {G : BitVec w → BitVec w → BitVec w} {g} (hg : Each k g G) (hk : 128 = w * k)
    {z q} (u x y : BitVec 512) (hq : w * q < vbits z) :
    (wmap3 z (fun _ => g) u x y).extractLsb' (w * q) w =
      G (x.extractLsb' (w * q) w) (y.extractLsb' (w * q) w) := by
  have hpos : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  rw [el_wmap3 hk _ _ _ _ hq, hg _ _ _ (Nat.mod_lt q hpos), ← el_of_lane x hk, ← el_of_lane y hk]

theorem sim_map2 (h : v3 m zs d a b = some i) (c : wide_class (mk d a b) = true) (hw : Elem w)
    (hk : 128 = w * k) (hm : ∀ l, Instr.effect (Dec.vI m l) = map2 (Dec.vI m l) w F)
    (hx : Does mk fun _ => g) (hg : Each k g G) (hF : Is2 w F G) : Sim (mk d a b) i :=
  sim_bin (fun _ => g) h c hw (fun _ _ _ _ => hm _) hx fun _ _ _ _ _ _ _ _ u x y _ hA hB _ q hq =>
    (hg.whole hk u x y hq).trans (hF _ _ _ _ _ _ _ (hA w q hw hq) (hB w q hw hq)).symm

theorem sim_map2' (h : v3 m zs d a b = some i) (c : wide_class (mk d a b) = true) (hw : Elem w)
    (hk : 128 = w * k) (hm : ∀ r n l, let i := Dec.vI m (.v r n :: l); i.effect = map2' i w zero F)
    (hx : Does mk fun _ => g) (hg : Each k g G) (hF : Is2 w F G) (h0 : ∀ a, G a a = 0) :
    Sim (mk d a b) i :=
  sim_bin (fun _ => g) h c hw (fun _ _ _ _ => hm ..) hx fun _ _ _ _ _ _ _ _ u x y _ hA hB e q hq => by
    rw [hg.whole hk u x y hq]
    split
    next k => rw [e k, h0]; exact (BitVec.setWidth_zero w 64).symm
    next => exact (hF _ _ _ _ _ _ _ (hA w q hw hq) (hB w q hw hq)).symm

/-- An operation on each element of a register, with a byte. -/
theorem sim_shift {F : E → Nat → E} (G : Nat → BitVec w → BitVec w)
    (g : Nat → BitVec 128 → BitVec 128) (h : vshift m zs d a c = some i)
    (cl : wide_class (mk d a c) = true) (hw : Elem w) (hk : 128 = w * k)
    (hm : ∀ l, Instr.effect (Dec.vI m l) = match l with
      | [.v _ n, a, .imm v] =>
        if same n l then vec (Dec.vI m l) w fun j => F (el a w j) (Vec.imm8 v) else none
      | _ => Instr.effect (Dec.vI m l))
    (hx : ∀ z d a (k : BitVec 8), Writes (mk (VecReg d z) (VecReg a z) (Imm8 k)) d a (VecReg a z)
      (wmap3 z fun _ x _ => g k.toNat x))
    (hg : ∀ n x q, q < k → (g n x).extractLsb' (w * q) w = G n (x.extractLsb' (w * q) w))
    (hF : ∀ nx reg ld A a k, k < 256 → ev nx reg ld A = a.setWidth 64 →
      (ev nx reg ld (F A k)).setWidth w = G k a) : Sim (mk d a c) i := by
  obtain ⟨r, x, z, n, hz, rfl, rfl, rfl, rfl⟩ := vshift_inv h
  refine sim_three _ cl (.reg x z) rfl hw ((hm _).trans (ite_eq_left ?_)) (hx z r x n)
    (fun _ _ _ => above_wjoin _ _) fun nx reg ld u y y' _ hA _ _ q hq => ?_
  · cases z <;> simp [Vec.same, vbits, r.isLt, x.isLt]
  · rw [Each.whole (G := fun a _ => G n.toNat a) (fun a _ => hg n.toNat a) hk u y y' hq, imm8_eq]
    exact (hF _ _ _ _ _ _ n.isLt (hA w q hw hq)).symm

end

end FrodoAsm.Bridge.X86
