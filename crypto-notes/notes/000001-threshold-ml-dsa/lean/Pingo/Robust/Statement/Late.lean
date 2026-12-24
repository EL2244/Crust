import Pingo.Robust.Statement.Attempts

/-! # Robust Pingo: exponents that are drawn at the turn

In `Statement/Attempts` the adversary names the exponents with the team. Here the game draws them at a call `turn` that the adversary times, also after the toss, images, audits and scores.
`Late` says that this game is the other one, played by a relay that draws the exponents when the attempt is named and hides them until the turn. `Statement/LateRamp` has the end on a ramp.

**What the game gives for free.** It draws from one fixed distribution, apart from all else, gives one vector to all signers and to the test, and refuses steering and releases until the
turn. In the protocol this rests on Lemma T (b) and (e), the stop at `tn` and the setting of the hash on `(tn, b)`, at `Q_h 2⁻²⁵⁴` (`2⁻⁷⁴` at the cap on calls). These are not joined here (single steps are in `Statement/Tosses`). The bound does not
use that exponents are uniform, and the relay's draw is not priced, so the claim has content for distributions that are cheap to sample. A name here
stands for a signer set (a pool in proofs/pingo-robust.md). No control shows that the claim fails without the wait on steering. -/
noncomputable section
namespace Pingo.Robust
open Common Common.KeyOnly Function Classical JointTest JointTest.Test
open Finset hiding image
variable {T : Test}

/-- A name and exponents give a team. The crew, the toss, the draws and the scores do not read the exponents. -/
structure Naming (a : Turn T) where
  Named : Type
  team : Named → (T.Member → ZMod 512) → T.Team
  turn : ∀ A e, a (team A e) = e
  blind : ∀ A e e', T.crew (team A e) = T.crew (team A e') ∧ T.toss (team A e) = T.toss (team A e') ∧
    ∀ κ k, T.draw κ k (team A e) = T.draw κ k (team A e')
  mute : ∀ A e e' κ k, T.score κ k (team A e) = T.score κ k (team A e')
/-- The calls that wait for the turn, and the call that `name` replaces. -/
def Waits : Act T → Prop | .inl (.last ..) | .inl (.release _) => True | _ => False
def Starts : Act T → Prop | .inl (.start _) => True | _ => False

namespace Naming
variable {a : Turn T} (P : Naming a) (μ : PMF (T.Member → ZMod 512)) (N : Counts)
/-- Name an attempt, turn it, or make another call. -/
inductive Move | name (A : P.Named) | turn | other (x : Act T)
abbrev Move.Reply : P.Move → Type | .name _ => Unit | .turn => Option (T.Member → ZMod 512) | .other x => Robust.Reply T x
abbrev Call := Unit ⊕ ℕ × P.Move
abbrev Answer : P.Call → Type := Two (fun _ => Public) fun x => x.2.Reply
/-- One call. The second part of the state holds the names of the attempts that wait for their turn. -/
def step (κ : T.Known) (k : Key) : (x : P.Call) → Slots T T.Slot × (ℕ → Option P.Named) →
    Prog (Ask (T.Latent × Pair)) Ask.Ans (P.Answer x × Slots T T.Slot × (ℕ → Option P.Named))
  | .inl _, s => pure (k.pub, s)
  | .inr (n, .name A), s => pure ((), if n < N.a ∧ s.1.1 n = none then
      ((update s.1.1 n (some ({ team := P.team A 0 }, ∅)), s.1.2), update s.2 n (some A)) else s)
  | .inr (n, .turn), s => (s.2 n).elim (pure (none, s)) fun A => (fun e =>
      (some e, (update s.1.1 n ((s.1.1 n).map fun z => ({ z.1 with team := P.team A e }, z.2)), s.1.2), update s.2 n none)) <$> sample μ
  | .inr (n, .other x), s => if Starts x ∨ Waits x ∧ s.2 n ≠ none then pure (refuse x, s) else
      (fun r => (r.1, r.2, s.2)) <$> route a (F := id) N (·.toSeen) (fun A => { team := A }) refuse (act a κ k) n x s.1
/-- The game, as a signer whose simulator is not read. -/
abbrev signer (κ : T.Known) (k : Key) : Signer where
  Call := P.Call
  Reply := P.Answer
  State := Slots T T.Slot × (ℕ → Option P.Named)
  Side := T.Latent × Pair
  Sim := Unit
  key := pure k
  start := ((fun _ => none, 0), fun _ => none)
  step := P.step μ N κ
  valid _ := True
  simStart := ()
  sim p x s := pure ((match x with | .inl _ => p | .inr (_, .name _) => () | .inr (_, .turn) => none | .inr (_, .other x) => refuse x, []), s)
abbrev Player := T.Open → Prog (Bytes ⊕ P.Call) (Two (fun _ => Out) P.Answer) (Bytes × Sig)
/-- The chance of a valid signature on a message on which no attempt was steered. -/
def forgery (deal : PMF (T.Known × Pair)) (A : P.Player) : ℝ := Pr do
  let u ← sample (Common.unif (Rho × Mat)); let d ← sample deal; let k : Key := (u, d.2)
  let ((msg, s), _, l) ← (A (T.seen d.1)).serve (hostAll (P.signer μ N d.1 k) ⟨N.a, 64, 0⟩ k) (((fun _ => none, 0), fun _ => none), [])
  pure ((← accepts call 55 k.pub.pk msg s) ∧ msg ∉ l)
/-- The relay. For each named attempt it keeps the exponents until the turn. -/
def relay : (x : Bytes ⊕ P.Call) → (ℕ → Option (Option (T.Member → ZMod 512))) → Prog (Bytes ⊕ Robust.Call T) (Two (fun _ => Out) (Robust.Answer T))
    (Two (fun _ => Out) P.Answer x × (ℕ → Option (Option (T.Member → ZMod 512))))
  | .inl y, s => (·, s) <$> call (R := Two _ (Robust.Answer T)) (.inl y)
  | .inr (.inl u), s => (·, s) <$> call (R := Two _ (Robust.Answer T)) (.inr (.inl u))
  | .inr (.inr (n, .name A)), s => if n < N.a ∧ s n = none then do
      let e ← sample μ
      (·, update s n (some (some e))) <$> call (R := Two _ (Robust.Answer T)) (.inr (.inr (n, .inl (.start (P.team A e)))))
    else pure ((), s)
  | .inr (.inr (n, .turn)), s => pure ((s n).join, update s n ((s n).map fun _ => none))
  | .inr (.inr (n, .other x)), s => if Starts x ∨ Waits x ∧ (s n).join ≠ none then pure (refuse x, s) else
      (·, s) <$> call (R := Two _ (Robust.Answer T)) (.inr (.inr (n, x)))
/-- The player that names exponents with the team. -/
def early (A : P.Player) : Robust.Player T := fun o => Prod.fst <$> (A o).serve (P.relay μ N) fun _ => none
def Player.Calls {P : Naming a} (A : P.Player) (q m : ℕ) : Prop := ∀ o, Law.Calls Sum.isLeft (A o) q ∧ Law.Calls Sum.isRight (A o) m
end Naming

/-- **Exponents drawn at the turn.** For each fixed distribution of the exponents, a player and its relay forge with one chance, and the relay makes at most as many calls. -/
def Late : Prop := ∀ (T : Test) (a : Turn T) (P : Naming a) μ (N : Counts) (A : P.Player),
  (∀ deal, P.forgery μ N deal A = forgery a N deal (P.early μ N A)) ∧ ∀ q m, A.Calls q m → (P.early μ N A).Calls q m

end Pingo.Robust
