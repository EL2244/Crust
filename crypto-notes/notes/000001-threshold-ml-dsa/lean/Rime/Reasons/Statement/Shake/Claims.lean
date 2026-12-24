import Rime.Reasons.Statement.Shake.IdentityRow
import Rime.Reasons.Statement.Shake.PlainStreams
import Rime.Reasons.Statement.Shake.Rows
import Rime.Witness.Shake.Spec
/-! # Rime with the identity scheme as code and reasons: the claims

Covers says that a scheme that makes no call gives the game of Rime.Reasons.Model.Game on whole streams, with the same
reasons. Follows says that the game is the game that shows secrets under explain, and Costs counts the calls that
explain makes. Each bounds the wins by the right sides for the game that shows secrets, at the adversary that explain
makes: with rnd named by the forger, on plain streams, and under EUF-CMA of the hedged signer, for the party h and,
but on plain streams, for the party with the fewest runs. Printed adds the count qH of the adversary's own calls to
the win, for the party with the fewest runs and not on plain streams. Forgets says that an adversary that reads no
reason has its chance in Rime.Proof.Shake.Game. Met meets the premises on the adversary with a chance of a win above
0, and no witness reaches a reason for a scheme that makes calls. Below joins the claims for the game that shows
secrets, with the rows of its solvers.

*Limits.* There is no form with numbers. The rows stand at the game that shows secrets and ask for a cap on calls on
all branches, which Lifts gives only if the cap on moves holds on all branches. So a quantum bound ends at named
solvers when it is read at the adversary that Trims of Rime.Reasons.Statement cuts at the cap on moves. The step to
the party with the fewest runs and the rows of the key-only end are in Rime.Reasons.Statement.Streams. The premises
and limits of Rime.Proof.Shake.Spec and Rime.Reasons.Statement.Claims hold here. -/
open Rime.Bound Rime.Model Rime.Reasons Rime.Shake.Identity Rime.Witness.Shake
noncomputable section
namespace Rime.Shake.Reasons
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Reasons (Why Premise Three)
variable {ρ : Row} {σ VK D : Type}

/-- The adversary in the types of Rime.Reasons.Model.Game, for a scheme that makes no call. -/
def same {W : World ρ.n} (C : Whole.Coding (signer ρ W)) (A : Player ρ W W.identity.Sig C.L D (Output ρ W W.identity.Sig)) :
    _root_.Rime.Reasons.Player (full C) D (Model.Output ρ W) := fun vk =>
  (fun f => ⟨sameRec f.record, f.ctx, f.msg, f.sig⟩) <$> (A vk).via fun
    | .inl z => call (Sum.inl z) | .inr y => (fun r => (sameBack y r.1, r.2)) <$> call (Sum.inr (sameMove y))
/-- For a scheme that makes no call, the game is that of Rime.Reasons.Model.Game on whole streams of both hashes, with the
same reasons. -/
def Covers : Prop := ∀ (ρ : Row) (W : World ρ.n) (C : Whole.Coding (signer ρ W)) x k least weak A,
  (game x C (fixedScheme W C.L) (reasons C (fixedScheme W C.L)) k least weak).chance A =
    Reasons.chance (_root_.Rime.Reasons.reasons W) x (full C) k least weak (same C A)
/-- For each scheme whose routines draw nothing, and each verdict on the output and the state, an adversary has the same
chance in the game with reasons as explain gives it in the game that shows secrets. -/
def Follows : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (σ : Type) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ),
  S.Each Drawless → ∀ (x : Tests) (α : Type) (last : α → State ρ W σ → Code C.L Bool) (A : Player ρ W σ C.L (Option Why) α),
  (Game.on (law C.L) (opening C S) (host x C S (reasons C S)) last).chance A =
    (Game.on (law C.L) (opening C S) (host x C S (Shown.shows x C S)) last).chance (explain C S A)
/-- A cap on the own calls of explain for N moves, where a routine of the scheme makes at most c calls. -/
def spent (W : World ρ.n) (c N : ℕ) : ℕ := (30 * work (setting ρ W) (Share.work ρ) + ρ.n * c) * (N + 2)
/-- explain keeps the count N of moves and adds at most spent calls, for counted calls and for gains. -/
def Costs : Prop := ∀ (ρ : Row) (W : World ρ.n) (σ : Type) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) c, S.Ok c →
  ∀ (A : Player ρ W σ C.L (Option Why) (Output ρ W σ)) N, Sends Sum.isLeft A N → Sends Sum.isLeft (explain C S A) N ∧
    (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (explain C S A i) (q + spent W c N)) ∧
    ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (spent W c N)).Bounds Sum.isLeft (explain C S A)
/-- A quantum adversary of this game. Under Caps it calls the two functions in superposition, and its moves and their
replies are classical. -/
abbrev QuantumAdversary (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) (D : Type) :=
  _root_.Quantum.Attacker (Keys ρ W) (Hash ⊕ Move ρ W σ) (Replies ρ W σ L D) (Output ρ W σ)
/-- explain makes of a quantum adversary F the one whose tree is F's tree under explains, which is pointwise on oracle
calls. It has F's registers, first vector, acts, slots and layers, and at most spent more classical calls. This cap
holds on all branches if the cap on moves does, and on the branches that can happen if the cap on moves holds on
these. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n) (σ : Type) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) c, S.Ok c →
  Law.Pointwise Sum.isLeft Sum.isLeft 1 (explains C S) ∧ ∀ (F : QuantumAdversary ρ W σ C.L (Option Why)) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : QuantumAdversary ρ W σ C.L ShownValues :=
      ⟨F.S, F.start, fun vk => Hosted.tree (explains C S) (fun a _ => .ret a) (F.tree vk) (opened vk)⟩
    F'.shadow = explain C S F.shadow ∧ F'.Meets (fun _ => false) (Law.Plain Sum.isLeft · 1) q d 0 ∧
    (∀ N, Sends Sum.isLeft F.shadow N → ∀ i, (F'.tree i).Live Sum.isLeft F.start (h + spent W c N)) ∧
    ∀ N, Sends Sum.isLeft (fun i => (F.tree i).skel) N →
      Sends Sum.isLeft (fun i => (F'.tree i).skel) N ∧ F'.Caps Sum.isLeft 1 q d (h + spent W c N) ∧
      ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
        F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d (h + spent W c N)
/-- For each tell, an adversary that reads no second part has its chance in Rime.Proof.Shake.Game, with and with no count
of calls. -/
def Forgets : Prop := ∀ (ρ : Row) (W : World ρ.n) (σ : Type) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (D : Type)
  (τ : Tell ρ W σ C.L D) x k least weak A,
  (game x C S τ k least weak).chance (forget D A) = (Shake.game x C S k least weak).chance A ∧
  printed x C S τ k least weak (forget D A) = Least.printed x C S k least weak A
/-- The game answers a call by one call at the same string, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n) σ (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (D : Type)
  (τ : Tell ρ W σ C.L D) x k least weak z s, (game x C S τ k least weak).host (.inl z) s = .ask (.inr z) fun r => .ret (r, s)

/-- The bounds for the adversaries and gains that meet P, at the adversary that explain makes and at gains that count its
calls too. With named rnd and under EUF-CMA of the hedged signer they hold for the party h and for the party with the
fewest runs. On plain streams they hold with named rnd alone, and for the party h alone. -/
def Each (P : Premise) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    let B := explain (code w) S A; let u := v.under id (spent (marked W₀ lab σ) c N)
    let fixedParty := (game x (code w) S (reasons (code w) S) k False weak).chance A
    let someParty := (game x (code w) S (reasons (code w) S) k True weak).chance A
    fixedParty ≤ Shown.side S c C' ld y weak B u N ∧ someParty ≤ Least.Shown.fewest S c C' ld y weak B u N ∧
    fixedParty ≤ Plain.Shown.side S c C' ld y weak B u N ∧
    ∀ d, fixedParty ≤ Identity.Shown.side S d c C' ld y weak B u N ∧ someParty ≤ Shown.fewest S d c C' ld y weak B u N
/-- The adversary that stops with the output d in place of an oracle call past the qH-th. -/
def capped {W : World ρ.n} {L : ℕ} (k : Model.Counts) (d : Output ρ W σ) (A : Player ρ W σ L D (Output ρ W σ)) :
    Player ρ W σ L D (Output ρ W σ) := fun vk => Roster.Core.cut Sum.isLeft d (A vk) k.qH
/-- The win with the count qH of the adversary's oracle calls, for the party with the fewest runs, with named rnd and
under EUF-CMA of the hedged signer. -/
def Printed : Prop := Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests)
    (k : Model.Counts) weak N A out, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → Sends Sum.isLeft A N →
  let B := explain (code w) S (capped k out A); let u := (Gains.counted k.qH).under id (spent (marked W₀ lab σ) c N)
  printed x (code w) S (reasons (code w) S) k True weak A ≤ Least.Shown.fewest S c C' ld y weak B u N ∧
  ∀ d, printed x (code w) S (reasons (code w) S) k True weak A ≤ Shown.fewest S d c C' ld y weak B u N
/-- In the frame of Rime.Witness.Shake.Spec, with a toy scheme that calls both functions, a quantum adversary meets the
premises and wins with a chance above 0. No clause asks that it read a reason or call a function, or that its cap on
moves hold on all branches. -/
def Met : Prop := Witness.Shake.Each fun ρ W₀ lab w x least weak =>
  ∃ (F : QuantumAdversary ρ (marked W₀ lab Tag) Tag (code w).L (Option Why)) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
    Sends Sum.isLeft F.shadow N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧
    (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
    0 < (game x (code w) (toy _) (reasons (code w) (toy _)) (Witness.counts ρ) least weak).chance F.shadow
/-- The claims for the game that shows secrets, with the rows of its solvers. -/
def Below : Prop := Shown.Claims ∧ Least.Shown.Claims ∧ Plain.Shown.Claims ∧ Rows.Shown.Claims ∧ Identity.Shown.Claims ∧ Shown.Row
/-- All claims of this file. -/
def Claims : Prop := Below ∧ Covers ∧ Follows ∧ Costs ∧ Lifts ∧ Forgets ∧ Host ∧ Three Each ∧ Printed ∧ Met
end Rime.Shake.Reasons
