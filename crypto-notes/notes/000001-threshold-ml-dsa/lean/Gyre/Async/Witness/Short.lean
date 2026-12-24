import Gyre.Async.Proof.Digests.BaseMaps
import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Statement
import Gyre.Async.Witness.Digests.Tag
import Gyre.Async.Witness.Keygen.CtlRun
import Gyre.Async.Witness.Keys.SignVal
import Common.Ladder.Proof.Law
import Common.Tools.Prog
import Quantum.Proof.BuiltSame
/-! # The short claims are not empty, and safety fails with one rule off -/
open Gyre.Async.Digests.Wit Gyre.Async.Game Gyre.Async.Game.Ctl Common Common.Coin
noncomputable section
namespace Gyre.Async.Claim
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Base.Ctl Gyre.Async.JoinRun Gyre.Async.Digests Classical
/-- A setup with a corrupt party and an adversary that acts meet the premises, at the bound that serves all committees. -/
def Met : Prop := ∃ (p : Game.Setup K48) (𝒜 : Adversary K48), Premises p 𝒜 38 0 1 ∧ p.cor 3 = true ∧
  ∀ v, ¬ (𝒜 v).Calls (· matches .inl (.old (.act _))) 0
theorem met : Met := ⟨encryptSetup Wit.formTag, fun _ => .ask (.inl (.old (.act (.start 0 0)))) fun _ =>
    .ret ⟨[], [], 0, fun _ => false⟩, ⟨Wit.formTag_fits.1, Wit.formTag_fits.2.1,
    Nat.mul_le_mul_right _ (by norm_num), fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩⟩, rfl,
  fun _ h => absurd h.1 (by decide)⟩
section
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
/-- The game of `Safe`, with the rules that `F` names switched off. -/
def runUnder (F : Faults) (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L)))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (_, σ) ← (𝒜 u).serve (fun x σ => pure (p.reply H τ υ ς (c.step F) x σ)) .init
  pure (decide ¬ Sound c σ)
variable (L) in
/-- `Safe`, for the game with the rules that `F` names switched off. -/
def SafeUnder (F : Faults) : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adversary L) (e n a : ℕ), Premises p 𝒜 e n a →
  ∀ᶠ S in Filter.atTop, Coin.Pr (runUnder F p H Ex S (seeded 𝒜)) ≤ luck e n a + 1 / 2 ^ 138
theorem safeUnder_none : SafeUnder L .none ↔ Safe L := Iff.rfl
end
/-- A setup in which party 0 alone is honest. -/
def lone : Game.Setup K48 := { encryptSetup fun _ => 0 with cor := fun q => decide (q ≠ 0) }
/-- It starts a process of party 0, shows it an OPEN on a committee with three corrupt parties, and makes it join. -/
def lure : Adversary K48 := fun _ => .ask (.inl (.old (.act (.start 0 0)))) fun _ =>
  .ask (.inl (.old (.act (.read 0 0 (.opn Ctl.keygen))))) fun _ =>
  .ask (.inl (.old (.act (.loc 0 (.join Ctl.keygen))))) fun _ => .ret ⟨[], [], 0, fun _ => false⟩
theorem lured {c : Ctx Fq (V K48) ℕ} (hc : c.cor = fun q => decide (q ≠ 0)) (H τ υ ς u) :
    ∃ r, (seeded lure u).serve (fun x σ => (pure (lone.reply H τ υ ς (c.step (.only .joinUnapproved)) x σ) : Coin.P _)) .init = pure r ∧
      ¬ Sound c r.2 := by
  have mv {a σ σ'} (h1 : lone.resolve τ ς σ a = some a) (h2 : c.step (.only .joinUnapproved) a σ = some σ') (h3 : used σ' = []) :
      (lone.reply H τ υ ς (c.step (.only .joinUnapproved)) (.old (.act a)) σ).2 = σ' := by
    have k : lone.Capped σ' := by simp [Setup.Capped, h3]
    simp [Setup.reply, Setup.move, h1, h2, Option.filter, k]
  have e1 := mv (a := .start 0 0) (σ := .init) (σ' := ⟨[⟨0, 0, true, fun _ => [], []⟩], [], []⟩) rfl
    (by simp [Ctx.step, hc, State.init]) rfl
  have e2 := mv (a := .read 0 0 (.opn Ctl.keygen)) (σ := ⟨[⟨0, 0, true, fun _ => [], []⟩], [], []⟩)
    (σ' := ⟨[Ctl.heard []], [], []⟩) rfl (by
      have : Ctx.openOk (.only .joinUnapproved) (Ctl.keygen : Sid ℕ (V K48)) = true := keygen_four.2.1
      simp [Ctx.step, State.running, Ctx.valid, this, Ctl.heard]
      rfl) rfl
  obtain ⟨σ, e3, j⟩ : ∃ σ, (lone.reply H τ υ ς (c.step (.only .joinUnapproved)) (.old (.act (.loc 0 (.join Ctl.keygen))))
      ⟨[Ctl.heard []], [], []⟩).2 = σ ∧ σ.Joined Ctl.keygen := by
    have a (au) : c.act (.only .joinUnapproved) au (Ctl.heard []) (.join Ctl.keygen) =
        some { facts := [.joined Ctl.keygen 1 []], posts := hellos Ctl.keygen 1 } := by
      have h1 : positionIn (Ctl.keygen : Sid ℕ (V K48)).committee (Ctl.heard (A := V K48) []).party = some 1 := rfl
      have h2 : (Ctl.keygen : Sid ℕ (V K48)).life 1 = some (Ctl.heard (A := V K48) []).life := rfl
      have h4 : c.aboveMark (Ctl.heard []) Ctl.keygen = true := rfl
      have hs : c.shareFor (.only .joinUnapproved) (Ctl.heard []) Ctl.keygen 1 = some [] := rfl
      simp [Ctx.act, Ctx.actJoin, h1, hs, Ctl.current_heard, h2, h4, hellos, Faults.only,
        show Flag.joinAnyPosition ≠ .joinUnapproved by decide]
    refine ⟨_, mv rfl (by simp only [Ctx.step, State.running]; simp [Ctl.heard]; rfl) rfl, 1, [], ?_⟩
    exact ⟨_, .head _, .head _⟩
  refine ⟨(⟨[], [], 0, fun _ => false⟩, σ), ?_, fun s => ?_⟩
  · rw [← e3, ← e2, ← e1]; rfl
  · have := (s.2.2.1 _ j).1
    simp [Ctx.committeeOk, hc, Ctl.keygen, Sid.committee, r4] at this
set_option exponentiation.threshold 400 in
/-- `Safe` fails if a process may join a session that it has not approved (rule J4). -/
theorem needs_approval : letI := Fintype.ofFinite K48; ¬ SafeUnder K48 (.only .joinUnapproved) := by
  intro h
  let _ := Fintype.ofFinite K48
  have : (Filter.atTop : Filter (Game.Inputs K48)).NeBot := by
    have i (α : Type) : IsDirectedOrder (Finset α) := inferInstance
    rw [← Filter.prod_atTop_atTop_eq, ← Filter.prod_atTop_atTop_eq, ← Filter.prod_atTop_atTop_eq]
    infer_instance
  obtain ⟨S, e⟩ := (h lone 0 0 lure 38 0 3 ⟨encryptSetup_ok fun _ => 0, fun _ => rfl,
    Nat.mul_le_mul_right _ (by norm_num), fun _ => by simp [lure, Coin.Prog.Calls]⟩).exists
  have sure {β : Type} [Fintype β] [Nonempty β] {f : β → Coin.P Bool} (k : ∀ b T, prob (f b) T = 1) (T) : prob (Coin.unif β >>= f) T = 1 := by
    simp only [prob_unif_bind, k, mul_one, PMF.tsum_coe]
  have one : Coin.Pr (runUnder (.only .joinUnapproved) lone 0 0 S (seeded lure)) = 1 := by
    rw [Pr_eq, runUnder, sure fun B => sure fun k => sure fun _ => sure fun _ => sure fun _ => sure fun _ T => ?_]
    · rfl
    dsimp only
    obtain ⟨r, er, hr⟩ := lured (c := lone.game (B, k, 0) 0 _ _ _) rfl 0 _ _ _ (B, k, 0)
    erw [er]
    simp [prob, Coin.law, hr, pure, bind, Coin.Prog.bind]
  rw [one] at e
  unfold luck at e
  norm_num at e
end Gyre.Async.Claim
