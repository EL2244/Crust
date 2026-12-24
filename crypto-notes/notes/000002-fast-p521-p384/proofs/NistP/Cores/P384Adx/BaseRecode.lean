import NistP.Cores.P384Adx.BaseRowsSound
import NistP.Cert.Shell.Tactic
import Isa.Word.Text
/-!
# The recoding of the fixed-base core
-/
set_option exponentiation.threshold 400

namespace NistP.Cores.P384Adx
open Isa NistP.Word Isa.Word NistP.Models.P384Adx NistP.Shell NistP.Arith

fn_table ref from "base_recode.fn"

/-- The six words of the signs and the masks. -/
def Recodes (c : Form) (g : List W → List W) : Prop :=
  ∀ x, 1 ≤ val 64 (sub x 0 6) → val 64 (sub x 0 6) < params384.n →
    val 64 (sub (g x) 0 6) = signs (val 64 (sub x 0 6)) ∧
    (g x).getD 6 0 = (c.mask (minus (val 64 (sub x 0 6)))).1 ∧ (g x).getD 7 0 = (c.mask (minus (val 64 (sub x 0 6)))).2

theorem recodes_of {c : Form} {g : List W → List W} {a b : Nat} (ha : (c.mask false).2.toNat = a) (hb : (c.mask true).2.toNat = b)
    (h : ∀ x, 1 ≤ val 64 (sub x 0 6) → val 64 (sub x 0 6) < params384.n →
      (val 64 (sub x 0 6) % 2 = 1 → 2 * val 64 (sub (g x) 0 6) + 1 = val 64 (sub x 0 6) + 2 ^ 384 ∧
        (word (g x) 6).toNat = 0 ∧ (word (g x) 7).toNat = a) ∧
      (val 64 (sub x 0 6) % 2 = 0 → 2 * val 64 (sub (g x) 0 6) + 1 + val 64 (sub x 0 6) = params384.n + 2 ^ 384 ∧
        (word (g x) 6).toNat = 2 ^ 64 - 1 ∧ (word (g x) 7).toNat = b)) : Recodes c g := by
  intro x h1 h2
  obtain ⟨o, e⟩ := h x h1 h2
  generalize val 64 (sub x 0 6) = k at *
  simp only [signs, minus, makeOdd, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hk
    obtain ⟨u, v, w⟩ := o hk
    exact ⟨by simp only; omega, BitVec.eq_of_toNat_eq v, BitVec.eq_of_toNat_eq (w.trans ha.symm)⟩
  · obtain ⟨u, v, w⟩ := e (by omega)
    exact ⟨by simp only; omega, BitVec.eq_of_toNat_eq v, BitVec.eq_of_toNat_eq (w.trans hb.symm)⟩

theorem n_eq : params384.n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 := by
  decide +kernel

theorem swap_sel {a b m t u r : W} (h1 : t = a ^^^ b) (h2 : u = m &&& t) (h3 : r = a ^^^ u) :
    (m.toNat = 0 → r.toNat = a.toNat) ∧ (m.toNat = 18446744073709551615 → r.toNat = b.toNat) := by
  subst h1 h2 h3
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show m = 0#64 from BitVec.eq_of_toNat_eq h]; simp
  · rw [show m = BitVec.allOnes 64 from BitVec.eq_of_toNat_eq h, BitVec.allOnes_and, ← BitVec.xor_assoc]; simp

theorem sbb_borrow {a b c r d : W} (h1 : r = Op.sbb.eval a b c) (h2 : d = (Op.borrow 64).eval a b c) :
    r.toNat + b.toNat + c.toNat % 2 = a.toNat + 18446744073709551616 * d.toNat ∧ d.toNat ≤ 1 ∧
      r.toNat < 18446744073709551616 := by
  subst h1 h2
  have := a.isLt
  have := b.isLt
  have e : (c &&& 1).toNat = c.toNat % 2 := by simp
  simp only [Op.eval, W.ofBool, BitVec.toNat_sub, e, decide_eq_true_eq]
  split <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] <;> omega

theorem half_word {σ : Nat → W} {a b : Atom} {r : W} (h : r = catEval σ [⟨a, 1, 63⟩, ⟨b, 0, 1⟩]) :
    r.toNat = (a.eval σ).toNat / 2 + 9223372036854775808 * ((b.eval σ).toNat % 2) := by
  have := (a.eval σ).isLt
  rw [h, catEval, BitVec.toNat_ofNat]
  simp only [catNat, Nat.shiftRight_eq_div_pow]
  omega

theorem low_mask {σ : Nat → W} {a : Atom} {b m : W} (h1 : b = catEval σ [⟨a, 0, 1⟩]) (h2 : m = b - 1#64) :
    ((a.eval σ).toNat % 2 = 1 → m = 0#64) ∧ ((a.eval σ).toNat % 2 = 0 → m = 18446744073709551615#64) := by
  subst h1 h2
  constructor <;> intro h <;> simp [catEval, catNat, h]

set_option hygiene false in
macro "recode_tac" : tactic => `(tactic| (
  intro x
  rw [n_eq]
  fn_intro
  simp only [val, seg, Nat.reduceAdd, Nat.reducePow, Nat.mul_zero, Nat.add_zero]
  intro h1 h2
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, -⟩ := hs
  have x0 := swap_sel (a := σ 0) (b := σ 6) (m := σ 18) (t := σ 19) (u := σ 20) (r := σ 21) e19 e20 e21
  have x1 := swap_sel (a := σ 1) (b := σ 8) (m := σ 18) (t := σ 22) (u := σ 23) (r := σ 24) e22 e23 e24
  have x2 := swap_sel (a := σ 2) (b := σ 10) (m := σ 18) (t := σ 25) (u := σ 26) (r := σ 27) e25 e26 e27
  have x3 := swap_sel (a := σ 3) (b := σ 12) (m := σ 18) (t := σ 28) (u := σ 29) (r := σ 30) e28 e29 e30
  have x4 := swap_sel (a := σ 4) (b := σ 14) (m := σ 18) (t := σ 31) (u := σ 32) (r := σ 33) e31 e32 e33
  have x5 := swap_sel (a := σ 5) (b := σ 16) (m := σ 18) (t := σ 34) (u := σ 35) (r := σ 36) e34 e35 e36
  have s0 := sbb_borrow (b := σ 0) (c := 0) (r := σ 6) (d := σ 7) (e6.trans (BitVec.sub_zero _).symm) e7
  have s1 := sbb_borrow (b := σ 1) (c := σ 7) (r := σ 8) (d := σ 9) e8 e9
  have s2 := sbb_borrow (b := σ 2) (c := σ 9) (r := σ 10) (d := σ 11) e10 e11
  have s3 := sbb_borrow (b := σ 3) (c := σ 11) (r := σ 12) (d := σ 13) e12 e13
  have s4 := sbb_borrow (b := σ 4) (c := σ 13) (r := σ 14) (d := σ 15) e14 e15
  have s5 := sbb_borrow (b := σ 5) (c := σ 15) (r := σ 16) e16 rfl
  have h0 := half_word (r := σ 38) e38
  have h1' := half_word (r := σ 39) e39
  have h2' := half_word (r := σ 40) e40
  have h3 := half_word (r := σ 41) e41
  have h4 := half_word (r := σ 42) e42
  have h5 := half_word (r := σ 43) e43
  have m := low_mask (b := σ 17) (m := σ 18) e17 e18
  have t : σ 37 = σ 18 ^^^ _ := e37
  generalize Op.eval (.borrow 64) _ _ _ = d at s5
  simp only [Atom.eval, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod] at s0 s1 s2 s3 s4 s5 h0 h1' h2' h3 h4 h5 m
  have hN : ((σ 6).toNat + 18446744073709551616 * ((σ 8).toNat + 18446744073709551616 * ((σ 10).toNat + 18446744073709551616 * ((σ 12).toNat + 18446744073709551616 * ((σ 14).toNat + 18446744073709551616 * ((σ 16).toNat)))))) + ((σ 0).toNat + 18446744073709551616 * ((σ 1).toNat + 18446744073709551616 * ((σ 2).toNat + 18446744073709551616 * ((σ 3).toNat + 18446744073709551616 * ((σ 4).toNat + 18446744073709551616 * ((σ 5).toNat)))))) =
      0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 := by
    clear * - s0 s1 s2 s3 s4 s5 h2; omega
  have hK : 2 * ((σ 38).toNat + 18446744073709551616 * ((σ 39).toNat + 18446744073709551616 * ((σ 40).toNat + 18446744073709551616 * ((σ 41).toNat + 18446744073709551616 * ((σ 42).toNat + 18446744073709551616 * ((σ 43).toNat)))))) + (σ 21).toNat % 2 = ((σ 21).toNat + 18446744073709551616 * ((σ 24).toNat + 18446744073709551616 * ((σ 27).toNat + 18446744073709551616 * ((σ 30).toNat + 18446744073709551616 * ((σ 33).toNat + 18446744073709551616 * ((σ 36).toNat)))))) + 2 ^ 384 := by
    clear * - h0 h1' h2' h3 h4 h5; omega
  have c6 : (σ 6).toNat % 2 + (σ 0).toNat % 2 = 1 := by clear * - s0; omega
  have par : ((σ 0).toNat + 18446744073709551616 * ((σ 1).toNat + 18446744073709551616 * ((σ 2).toNat + 18446744073709551616 * ((σ 3).toNat + 18446744073709551616 * ((σ 4).toNat + 18446744073709551616 * ((σ 5).toNat)))))) % 2 = (σ 0).toNat % 2 := by clear * -; omega
  rw [par, t]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have z := congrArg BitVec.toNat (m.1 h)
    rw [x0.1 z, x1.1 z, x2.1 z, x3.1 z, x4.1 z, x5.1 z] at hK
    rw [m.1 h]
    exact ⟨by clear * - hK h; omega, rfl, by simp only [Atom.eval]; decide⟩
  · have z := congrArg BitVec.toNat (m.2 h)
    rw [x0.2 z, x1.2 z, x2.2 z, x3.2 z, x4.2 z, x5.2 z] at hK
    rw [m.2 h]
    exact ⟨by clear * - hK hN h c6; omega, rfl, by simp only [Atom.eval]; decide⟩))

theorem recodes_small (F : Calls) : Recodes smallForm (ref.small.eval F) :=
  recodes_of (a := 0xff0000000000) (b := 0xffff00ffffffffff) (by decide) (by decide) (by recode_tac)

theorem recodes_large (F : Calls) : Recodes largeForm (ref.large.eval F) :=
  recodes_of (a := 0xff000000) (b := 0xffffffff00ffffff) (by decide) (by decide) (by recode_tac)

end NistP.Cores.P384Adx
