import Rime.Proof.Shake.Game
import Rime.Reasons.Model.Reasons
/-! # Rime: the identity scheme as code, with reasons

The game is that of Rime.Proof.Shake.Game, with the same moves, states and win. Each reply has a second part, as in
Rime.Reasons.Model.Game. The reasons are those of Rime.Reasons.Model.Reasons, with Verify as code at reply 2 and in
Check. The reason runs Verify again after the refused step, so it is that of the party if the scheme draws nothing, as
the bounds ask. -/
open Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Reasons
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Reasons (Why firstOf orSay naming unnamed loadWhy roundKeys)
variable {ρ : Row} {W : World ρ.n} {σ α D : Type}

/-- A reply that holds no signature. -/
def unsigned : Reply ρ W σ → Option (Rime.Reply (setting ρ W))
  | .one e => some (.one e) | .two _ => none | .three e l => some (.three e l) | .four e => some (.four e)
section
variable (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (p : Description (setting ρ W)) (i : Party (setting ρ W))
/-- Why party i refuses a reply. keysOf reads the secrets. -/
def roundWhy (keysOf : Rime.Run (setting ρ W) → Rime.Reply (setting ρ W) → Y (signer ρ W) (List Key)) : Run ρ W σ → Reply ρ W σ → Step C Why
  | .two _ _ vw₁ e₁ mine, .two e => do
    let v ← OptionT.lift (each ρ.n fun j => (up C (roundDigest vw₁ j (e j).1) >>= (passes C S (p.keys j) "round" · (e j).2)).run)
    up C (firstOf [
      orSay .coordinator (test (e i = mine)),
      unnamed (parties _) fun j => need (v j),
      naming (parties _) fun j => test (W.kem.valid (e j).1.ek),
      naming (parties _) fun j => do test ((← H (.coin (← H (.description p)) j (e j).1.coin)) = (e₁ j).coin)] (pure .nobody))
  | .two .., _ => pure .coordinator
  | .other a, r => (unsigned r).elim (pure .coordinator) fun y => up C do Rime.Reasons.roundWhy p i (← keysOf a y) a y
/-- The bytes of the box, if Check and the mac pass. -/
def unboxed (seed : Key) (r : Rec ρ W σ) : Step C Bytes := do
  let g ← check C S p r; up C (unbox seed g.gid (number i) (r.seals i).1)
/-- Why Recover refuses the data r. -/
def recoverWhy (r : Rec ρ W σ) (box : Option Bytes) : Y (signer ρ W) Why := firstOf [
  orSay .malformed (test (∀ j, Listed j (r.pub.ids j).2.1 (r.pub.ids j).2.2 ∧ (r.seals j).1.1.length = 32 * secretLength j))]
  (box.elim (pure .nobody) fun b => loadWhy i r.pub (keys b))
end
section
variable (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ)
/-- Why a move fails at the state s. It fails itself if no step of an honest party runs. keysOf and boxOf read the
secrets. -/
def whyWith (keysOf : Party (setting ρ W) → Rime.Run (setting ρ W) → Rime.Reply (setting ρ W) → Y (signer ρ W) (List Key))
    (boxOf : Description (setting ρ W) → Party (setting ρ W) → Rec ρ W σ → Step C Bytes) : Move ρ W σ → State ρ W σ → Step C Why
  | .name _, _ => failure
  | .start j, s => up C (Rime.Reasons.why W.C (.start j) s.base)
  | .deliver m r, s => do
    let p ← up C (need s.base.description); let (j, _) ← up C (need s.base.runs[m]?); let a ← up C (need (s.live m))
    up C (test (j ∉ W.C)); roundWhy C S p j (keysOf j) a r
  | .recover j r, s => do
    let p ← up C (need s.base.description); up C (test (j ∉ W.C)); up C (recoverWhy j r (← OptionT.lift (boxOf p j r).run))
  | .ack j gid, s => up C (Rime.Reasons.why W.C (.ack j gid) s.base)
  | .request m y, s => up C (Rime.Reasons.why W.C (.request m y) s.base)
/-- The reason as the party computes it, from its own secrets. -/
def why (y : Move ρ W σ) (s : State ρ W σ) : Step C Why :=
  whyWith C S roundKeys (fun p j => unboxed C S p j (s.base.seed j)) y s
end

/-- What the game shows beside a reply: quiet after a move that is answered, and tell after one that is refused. -/
structure Tell (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) (D : Type) where
  /-- The value beside a reply that is no refusal. -/
  (quiet : D)
  /-- The code that gives the value beside a refusal, from the move and the state before it. -/
  (tell : Move ρ W σ → State ρ W σ → Code L D)
/-- The reasons of honest parties. -/
def reasons (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) : Tell ρ W σ C.L (Option Why) :=
  ⟨none, fun y s => (why C S y s).run⟩
/-- The reply is a refusal. -/
def refuses : (y : Move ρ W σ) → y.Reply → Bool
  | .name _, _ => false | .recover .., b => !b | .start _, r | .deliver .., r | .ack .., r | .request .., r => r.isNone
/-- The reply to a move, with its second part. -/
abbrev Told (D : Type) (y : Move ρ W σ) : Type := y.Reply × D
/-- What the adversary gets: a whole stream for a call of either function, and the reply with its second part to a move. -/
abbrev Replies (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) (D : Type) := Two (Ans L) (Told (ρ := ρ) (W := W) (σ := σ) D)
/-- An adversary: given the honest identity keys, a program that calls the two functions, makes moves and reads both parts
of each reply. -/
abbrev Player (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) (D α : Type) :=
  Keys ρ W → Prog (Hash ⊕ Move ρ W σ) (Replies ρ W σ L D) α
variable (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (τ : Tell ρ W σ C.L D)
/-- The move runs as in Rime.Proof.Shake.Game. If it is refused, the tell runs on the state before the move. -/
def answer (y : Move ρ W σ) (s : State ρ W σ) : Code C.L (Told D y × State ρ W σ) := do
  let r ← Shake.answer x C S y s
  (fun d => ((r.1, d), r.2)) <$> if refuses y r.1 then τ.tell y s else pure τ.quiet
/-- How the game answers a call: a call of either function by that function, and a move through answer. -/
def host : (y : Hash ⊕ Move ρ W σ) → State ρ W σ → Code C.L (Replies ρ W σ C.L D y × State ρ W σ)
  | .inl z, s => (·, s) <$> call z
  | .inr y, s => answer x C S τ y s
variable (k : Counts) (least : Prop) (weak : Bool)
/-- The game for the win with no cap on oracle calls. -/
def game : Game (Keys ρ W) (Replies ρ W σ C.L D) (Output ρ W σ) :=
  .on (law C.L) (opening C S) (host x C S τ) (final C S k least weak)
/-- The game for an adversary that also reports a number of oracle calls, which must not pass qH. -/
def counting : Game (Keys ρ W) (Replies ρ W σ C.L D) (Output ρ W σ × ℕ) :=
  .on (law C.L) (opening C S) (host x C S τ) fun f s => (· && decide (f.2 ≤ k.qH)) <$> final C S k least weak f.1 s
/-- The chance of a win with at most qH oracle calls of the adversary. -/
def printed (A : Player ρ W σ C.L D (Output ρ W σ)) : ℝ := (counting x C S τ k least weak).chance fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
end Rime.Shake.Reasons
