import Faest.QProof.QSanityDeutsch
/-! In three rows of mutants.txt, two edits leave behaviour unchanged and a third produces a statement that is also true. -/
namespace Faest.Equivalent
open Prog hiding pure bind
variable (C : Ctx)

/-- Key generation that draws `n` high bits. -/
def keyGenFrom {S : Sig} (n : Nat) : Prog S (C.Key × PK C.P) :=
  .unif 2 fun t => (bits n).bind fun hi => (bits C.P.nx).bind fun x =>
    let k : C.Key := BitVec.ofNat _ (4 * hi.toNat + t.val)
    .pure (k, ⟨x, C.owf x k⟩)

theorem cut_off {n : Nat} (h : C.P.lam - 2 ≤ n) (t : Nat) (g : C.Key → Rat) :
    avg (fun hi : BitVec n => g (.ofNat _ (4 * hi.toNat + t))) = avg fun hi : BitVec (C.P.lam - 2) => g (.ofNat _ (4 * hi.toNat + t)) := by
  rw [← Reg.setWidth h]
  refine avg_congr fun hi => congrArg g (BitVec.eq_of_toNat_eq ?_)
  have d : 2 ^ C.P.lam ∣ 4 * 2 ^ (C.P.lam - 2) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [← Nat.mul_mod_mul_left, Nat.add_mod, Nat.add_mod (_ % (_ * _)), Nat.mod_mod_of_dvd _ d]

/-- Bits beyond the first `λ − 2` are cut off, in games without oracles and in those with the random oracle. -/
theorem more_key_bits (n : Nat) (h : C.P.lam - 2 ≤ n) :
    (∀ f, (keyGenFrom C n).expect f = C.keyGen.expect f) ∧
    ∀ m (game : _ → Prog (RO m) Bool), probROM ((keyGenFrom C n).bind game) = probROM (C.keyGen.bind game) := by
  refine ⟨fun f => ?_, fun m game => ?_⟩
  · simp only [keyGenFrom, Ctx.keyGen, expect_unif, expect_bind, expect_bits, expect_pure]
    with_reducible exact avg_congr fun t => cut_off C h t fun k => avg fun x => f (k, ⟨x, C.owf x k⟩)
  · simp only [probROM_eq, keyGenFrom, Ctx.keyGen, wp_unif, wp_bind, wp_bits, wp_pure]
    with_reducible exact avg_congr fun t => cut_off C h t fun k => avg fun x => wp (game (k, ⟨x, C.owf x k⟩)) [] _

/-- The signer never reads the default for a hidden leaf. -/
theorem hidden_leaf_exists (uh iv keys δ) (i : Fin C.P.tau) (a b) :
    ((C.leaves uh iv keys).getD i []).getD (C.idx δ i) a = ((C.leaves uh iv keys).getD i []).getD (C.idx δ i) b := by
  have : C.idx δ i < C.P.N i := BitVec.isLt _
  simp [Ctx.leaves, this]

/-- `QDeutsch` holds for every bit of the first value. -/
theorem deutsch_any_bit (i : Nat) (h : i < 8) :
    let check (b : Bool) : Prog (RO 8) Bool := .query ⟨.H0, [false]⟩ fun a0 => .query ⟨.H0, [true]⟩ fun a1 =>
      .pure (b == (a0.getLsbD i == a1.getLsbD 0))
    (∃ p : QProg (RO 8) 8 4 Bool, p.AtMost (fun _ => true) (fun _ => true) 1 ∧ probQROM (p.bind fun b => .ofProg (check b)) = 1) ∧
    ∀ p : Prog (RO 8) Bool, p.AtMost (fun _ => true) 1 → probROM (p.bind check) ≤ 1 / 2 :=
  ⟨⟨Deutsch.prog i, by simp [Deutsch.prog, QProg.AtMost], Deutsch.quantum⟩,
    fun p hp => by rw [probROM_eq]; exact Deutsch.one_le h p hp⟩

end Faest.Equivalent
