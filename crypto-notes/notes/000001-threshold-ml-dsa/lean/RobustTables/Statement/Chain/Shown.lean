import RobustTables.Statement.Run.Game

/-! # Robust Frazil: the run for `u` on messages, with `e_u` shown early

This is the game of `Run/Game` with two more gifts to the adversary. The making of a nonce shows `e_u`, as in `Parties`, so it may name points of `C⁺` on `û`
that read `e_u`, as those of proofs/frazil-robust.md do. And it may name attempts that the run of their batch leaves out. On these the run reads a nonce and a
mask `r` of zero. The slot that it names for an attempt is not tied to the
layout of the run. The game stands between batches on messages and `Parties`. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
namespace Firm.Course
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (U : Sets p.Party p.f) (N : ℕ)
set_option linter.unusedVariables false in
/-- A move of `Parties`, by the code `play`. No party passes by the move `pass`. -/
def shownMoved {σ : Type} (Y : X.Course) {M : Type → Type 1} [Monad M] (play : (x : X.Move) → σ → M (x.Reply × σ)) : (x : X.Move) → σ → M (x.Reply × σ)
  | .pass .., s => pure ((), s)
  | x, s => play x s
/-- For each batch, the attempts that its run leaves out. -/
abbrev Cut := Name → Option (Finset Name)
/-- The first move `pass` on a batch names these attempts. If an offer comes first, none is left out. -/
def leaving (D : Cut) : Y.Calls C → Cut
  | .inr (.inl (.pass _ b K)) => update D b (some ((D b).getD K))
  | .inr (.inr (.offer b _)) => update D b (some ((D b).getD ∅))
  | _ => D
/-- The attempt is left out. -/
def Omitted (X : Firm p) (D : Cut) (a : Name) : Prop := ∃ K ∈ D (X.batch (.attempt a)), a ∈ K
/-- The values that runs read. -/
def Under.less (v : Under) (X : Firm p) (D : Cut) : Under := ⟨fun a => if Omitted X D a then 0 else v.x a, v.s, fun a => if Omitted X D a then 0 else v.r a⟩
/-- The named points that runs read. -/
def unnamed (F : X.Front) (D : Cut) : X.Front := { F with names := fun
  | some (.attempt a) => if Omitted X D a then some {} else F.names (some (.attempt a))
  | y => F.names y }
/-- A pass on a false `e_u` at an attempt that the run reads, or with another set `K` than an earlier pass. An adversary that leaves out all attempts keeps the second way alone. The translator
leaves out only attempts for which the request of the batch makes no nonce, which no claim states apart. -/
def BreaksRead (s : X.State) (D : Cut) (b : Name) (u : Y.Sight) : Prop :=
  (∃ a ∈ X.attempts b, ¬ Omitted X D a ∧ u.first.1 a ≠ (s.2.2.nonces a).reply) ∨ ∃ K ∈ s.1.chosen b, K ≠ u.first.2
/-- One call of the adversary. -/
def shownHost (key : Key) : (x : Y.Calls C) → X.State × Y.Track × Prop × Cut → Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State × Y.Track × Prop × Cut) :=
  let play (x : X.Move) (s : X.State) : Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State) := lift (lift (move C U.1 N key x s))
  fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Oracle.Val) (.inl (.inl (.inl z)))))
  | .inr (.inl x), (s, T, broken, D) => (fun r => (r.1, r.2, T, broken, leaving (Y := Y) (C := C) D (.inr (.inl x)))) <$> shownMoved Y play x s
  | .inr (.inr x), (s, T, broken, D) => do
    let D := leaving D (.inr (.inr x))
    let (r, T, passed) ← running U (unnamed s.1 D) ((trueUnder key s.2.2).less X D) T x
    passed.elim (pure (r, s, T, broken, D)) fun y => (fun t => (r, t.2, T, broken ∨ BreaksRead s D y.2.1 y.2.2, D)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) s
/-- A run of the game under a key. -/
def shownRan {α : Type} (key : Key) (P : Y.Player C α) : X.Whole (α × X.State × Y.Track × Prop × Cut) := do
  let w ← sample (wordStreams (Y.words C)); let t ← sample (tallyStreams (Y.tallying C))
  tooled (trueTools w t) (.start _, ()) (P.serve (shownHost U N key) (({}, {}, {}), {}, False, fun _ => none))
/-- The game. The adversary wins by a forgery or by a broken run. -/
def shownGame (ν : Shares → PMF Pair) (P : KeyShown → Y.Player C (Bytes × Sig)) : Common.P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let (y, s, _, broken, _) ← closed ν (shownRan U N key (P w))
  pure ((← forged key s.2.1.desk.book y) ∨ broken)
/-- The simulator of `Run/Game`, which passes `e_u` on and notes the attempts that are left out. -/
def shownFeigned : (x : Y.Calls C) → Notebook X × Y.Track × Cut → Y.Over C (Bytes ⊕ X.Move) (Two (fun _ => Out) Move.Reply) (x.Reply × Notebook X × Y.Track × Cut) :=
  let play (x : X.Move) (n : Notebook X) : Y.Over C (Bytes ⊕ X.Move) (Two (fun _ => Out) Move.Reply) (x.Reply × Notebook X) :=
    (fun r : x.Reply => (r, n.after x r)) <$> lift (lift (call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inr x)))
  fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inl z)))
  | .inr (.inl x), (n, T, D) => (fun r => (r.1, r.2, T, leaving (Y := Y) (C := C) D (.inr (.inl x)))) <$> shownMoved Y play x n
  | .inr (.inr x), (n, T, D) => do
    let D := leaving D (.inr (.inr x))
    let (r, T, passed) ← running U (unnamed n.front D) (Under.less ⟨0, 0, -n.e⟩ X D) T x
    passed.elim (pure (r, n, T, D)) fun y => (fun t => (r, t.2, T, D)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) n
/-- The adversary against `Parties`. -/
def unshown {α : Type} (P : Y.Player C α) : X.Player α := Prod.fst <$> tooled drawnTools (.start _, .start _, .start) (P.serve (shownFeigned U) ({}, {}, fun _ => none))
end Firm.Course
open Firm Firm.Course

/-- **The step of `RunReduces` holds with `e_u` shown early and attempts left out,** at the same price. As there, the key is a stock key and `H` is a random oracle. -/
def ShownStep : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (ν : Shares → PMF Pair) (P : KeyShown → Y.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → Y.Ok → 0 < Y.least → (∀ w, (P w).Calls h h' m) →
  Pr (shownGame U Q ν P) ≤ Y.price C h' m + Pr (game C U.1 Q ν fun w => unshown U (P w)) ∧ ∀ w, (unshown U (P w)).Calls h h' m

end RobustTables
