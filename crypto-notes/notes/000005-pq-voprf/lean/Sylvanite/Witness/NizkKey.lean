import Sylvanite.Spec.Suite
import Meta.Num
import Sylvanite.Witness.NizkClient
import Sylvanite.Spec.Lemmas.Math.Nizk.KeySuites
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.PkCert.SuiteTables
/-!
Without its test `∑_Ω Q_j = t_j` the key verifier accepts every public key. Keys without a witness
exist for every matrix `A` (`SuiteId.noWitness`, Witness/MoreKeySuites.lean).
-/
set_option linter.unusedSectionVars false
open ENNReal Matrix
namespace Sylvanite.Witness.Cheat
open Nizk Privacy Params

section TailB
variable {F St X Con Grp : Type} [Field F] [Fintype F] [DecidableEq F] [Inhabited X] [Fintype X]
  [Fintype Con] [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq : ℕ}
  (T : TailB F St X Con Grp m k l η nz ρ nb dq)

/-- The prover takes every target to be zero. -/
def zeroTargets : TailB F St X Con Grp m k l η nz ρ nb dq :=
  { T with front := { T.front with b := 0 }, quad := { T.quad with tgt := 0 } }

theorem noFinal_zeroTargets : noFinal T.iop = withMsg (noFinal (zeroTargets T).iop) T.msg := by
  have hA : (zeroTargets T).formA = T.formA := rfl
  have hD : (zeroTargets T).formD = T.formD := rfl
  have h1 : (zeroTargets T).derive = T.derive := by
    funext st ms xs i p
    simp only [TailB.derive, TailB.chalβ, TailB.chalΓ, TailB.bodyAt, TailB.interp, hA, hD]
    simp only [zeroTargets]
  have h2 : (zeroTargets T).ok = T.ok := by
    funext st ms xs
    simp only [TailB.ok, zeroTargets]
  have h3 : (zeroTargets T).rows = T.rows := by
    funext W c r
    rcases r with (r | r) | r <;> simp only [TailB.rows, TailB.rowW, TailB.rowA, TailB.interp,
      TailB.sumΩ, TailB.shifted, zeroTargets]
  simp only [noFinal, withMsg, TailB.iop, h1, h2, h3]
  simp only [zeroTargets]

theorem zeroTargets_holds (st) : (zeroTargets T).quad.Holds st 0 := fun n => by
  simp [Quad.lhs, zeroTargets]

theorem zeroTargets_proj (st x) : (zeroTargets T).front.proj st x 0 = 0 := by
  funext r; simp [Front.proj, zeroTargets]

/-- The same tail with statements read through `f`. -/
def pull {St' : Type} (f : St' → St) : TailB F St' X Con Grp m k l η nz ρ nb dq :=
  { T with
    front := ⟨fun s => T.front.A (f s), fun s => T.front.b (f s), fun s => T.front.zok (f s)⟩
    quad := ⟨fun s => T.quad.lin (f s), T.quad.pairs, fun s => T.quad.quad (f s),
      fun s => T.quad.tgt (f s)⟩ }

theorem pull_iop {St' : Type} (f : St' → St) : (pull T f).iop = T.iop.comap f := rfl

theorem pull_wf {St' : Type} (f : St' → St) {g} (wf : T.Wf g) : (pull T f).Wf g := { wf with }

theorem noFinalB {D : Type} [Inhabited D] [DecidableEq D] [Fintype D]
    [DecidableEq (Q St (TailB.Msg F (k + l) η nz ρ dq) (Leaf F (TailB.Row m ρ nb) η) D)]
    {g} (wf : T.Wf g) (hl : 0 < l) {φΓ φβ φp : ℝ≥0∞}
    (hΓ : Pr (U X) (fun x => T.decΓ x = none) ≤ φΓ) (hβ : Pr (U X) (fun x => T.decβ x = none) ≤ φβ)
    (hp : Pr (U X) (fun x => T.grind x = true ∧ T.pos x = none)
      ≤ φp * Pr (U X) fun x => T.grind x = true) {st} (hz : T.front.zok st 0 = true) :
    refused D (zeroTargets T).iop (noFinal T.iop) st 0 ≤ (φΓ + φβ)
      + (Pr (U X) (fun x => T.grind x = false) ^ T.maxNonce + φp)
      + (((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card D : ℝ≥0∞)⁻¹) := by
  have wf₀ : (zeroTargets T).Wf g := { wf with }
  rw [noFinal_zeroTargets]
  refine (refused_noFinal (TailB.complete wf₀) (wf₀.pos.opens hl) (zeroTargets_holds _ st) _).trans
    ((TailB.restart_le _ wf₀ hΓ hβ hp st 0 (T₀ := 0) [] le_rfl).trans (le_of_eq ?_))
  rw [Pr_eq_zero _ fun x h => by
    cases ((congrArg _ (zeroTargets_proj T st x)).trans hz).symm.trans h]
  simp [zeroTargets]
end TailB

variable {P : Params} (c : KeyCfg P) (H : Hashes P)
open Classical

/-- Tail B of the key proof for the matrix `A`. -/
noncomputable def underA (A : P.MatA) : TailB (ZMod P.q) (PubKey H) (Raw c.B) (Fin c.nc) (Fin c.nr)
    c.nr c.k c.l c.η (c.J + 0) c.ρ c.nb c.dq :=
  pull (c.tail H) (·, A)

/-- It is the oracle proof that `KeyCfg.sys` runs. -/
theorem underA_iop (A) : (underA c H A).iop = (c.tail H).iop.comap (·, A) := pull_iop ..

def KeyCheats : Prop :=
  ∀ A pk, refused Digest (zeroTargets (underA c H A)).iop (noFinal (underA c H A).iop) pk 0 ≤ (2 ^ 190)⁻¹

variable {c H}

theorem key_final {a} (ok : c.Ok num(level) a) (hg : c.g ≤ 24)
    (hn : c.η * (c.nr + c.ρ * c.nb + c.ρ) + c.ρ * (c.J + c.nc) ≤ 2 ^ 20)
    (hl : c.l ≤ 2 ^ 5 ∧ 2 * c.l ≤ 2 ^ c.logD) (A pk) :
    refused Digest (zeroTargets (underA c H A)).iop (noFinal (underA c H A).iop) pk 0
      ≤ (2 ^ 190)⁻¹ := by
    have key : ∀ a b l B : ℕ, 256 * (a + b + l) + 1 ≤ 17 * B → a + b ≤ 2 ^ 20 → a * 256 ≤ 17 * B ∧
      b * 256 ≤ 17 * B ∧ l * 256 + 1 ≤ 17 * B ∧ a ≤ 2 ^ 20 ∧ b ≤ 2 ^ 20 ∧ 1 ≤ 17 * B := by omega
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key _ _ _ _ ok.blocks hn
    clear hn
    have u : ∀ {a b : ℕ}, a ≤ b → ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ (2 ^ a)⁻¹ := fun h =>
      ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two h)
    have v : ∀ n : ℕ, n ≤ 2 ^ 20 → (n : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ (2 ^ 200)⁻¹ := fun n h => by
      have := div_le_inv_of_nat (x := n) (y := 2 ^ 256) (z := 2 ^ 200)
        ((Nat.mul_le_mul_left _ h).trans (by norm_num))
      rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
    have h2 : Pr (U (Raw c.B)) (fun x => Raw.grind c.g x = false) ^ 2 ^ 32 ≤ (2 ^ 200)⁻¹ := by
      rw [Raw.grind_false ok.num.g_le k6]
      exact (grind_tail hg).trans (u (by norm_num))
    have h3 : c.l * ((c.l : ℝ≥0∞) / 2 ^ c.logD) ^ 256 ≤ (2 ^ 200)⁻¹ := by
      have : (c.l : ℝ≥0∞) / 2 ^ c.logD ≤ 2⁻¹ := by
        simpa using div_le_inv_of_nat (z := 2) hl.2
      refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' this _)) ?_
      rw [← ENNReal.inv_pow]; exact v _ (hl.1.trans (by norm_num))
    have h4 := ok.num.fresh_le.trans (u (show 200 ≤ num(digestBits) by norm_num))
    have hΓ : Pr (U (Raw c.B)) (fun x => (underA c H A).decΓ x = none) ≤ (2 ^ 200)⁻¹ := by
      simp only [underA, pull, KeyCfg.tail, TailB.ofStreams]
      exact (Raw.mat_none ok.num.bits_le ok.num.le_q (TailB.rowIx c.nr c.ρ c.nb) k1).trans (v _ k4)
    have hβ : Pr (U (Raw c.B)) (fun x => (underA c H A).decβ x = none) ≤ (2 ^ 200)⁻¹ := by
      simp only [underA, pull, KeyCfg.tail, TailB.ofStreams]
      exact (Raw.mat_none (n := c.J + 0 + c.nc) ok.num.bits_le ok.num.le_q finSumFinEquiv k2).trans
        (v _ k5)
    have hz : (underA c H A).front.zok pk 0 = true := by
      simp [underA, pull, KeyCfg.tail, TailB.ofStreams, Front.ofProj, Proj.zok]
    refine (noFinalB _ (pull_wf _ _ (ok.wf H)) ok.num.l_pos hΓ hβ
      (Raw.pos_none ok.num.g_le ok.num.logN_le k3) hz).trans ?_
    rw [KeyCfg.card_digest, ZMod.card]
    refine (add_le_add (add_le_add le_rfl (add_le_add h2 h3))
      (add_le_add h4 (u (show 200 ≤ num(digestBits) by norm_num)))).trans ?_
    have := div_le_inv_of_nat (x := 6) (y := 2 ^ 200) (z := 2 ^ 190) (by norm_num)
    rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
    refine le_trans (le_of_eq ?_) this
    generalize ((2 : ℝ≥0∞) ^ 200)⁻¹ = x
    ring

open Suites

protected theorem _root_.Sylvanite.SuiteId.keyCheats (s : SuiteId) (H : Hashes s.P) : KeyCheats s.key H :=
  key_final s.keyOk (by cases s <;> decide +kernel) (by cases s <;> (rw [KeyLayout.nc_eq]; decide +kernel))
    (by cases s <;> decide +kernel)

end Sylvanite.Witness.Cheat
