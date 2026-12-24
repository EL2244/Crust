import Refine.Freshet.Statement.Prepare.Game
/-! # Runs of the game in which all links hold -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare
variable [Lock] {Y : Setting}

/-- The adversary makes the listed moves, whatever the replies. -/
def sends : List (Move Y) → Prog (Move Y) Move.Reply Unit
  | [] => .ret ()
  | x :: xs => .ask x fun _ => sends xs
/-- Some run of the game on these moves ends in the state s. -/
def EndsIn (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (xs : List (Move Y)) (s : State Y) : Prop :=
  ((), s) ∈ (Common.fixed (fun _ => ()) ((sends xs).serve (host T a k) .start)).support
/-- **Some run keeps all links.** Four parties, one of them corrupt, play one session. The honest parties greet, join, deal, decide, vouch and
vote, and each sends a finalize vote, while all links hold, every call returns and no mark of a win is set. This is one run on one table,
under stand-ins whose identity keys bind nothing and whose links hide nothing, and no chance is claimed. -/
def SoundRun : Prop := Refine.RangeKeys.Wide → ∃ (Y : Setting) (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (xs : List (Move Y)) (s : State Y),
  Y.Ok ∧ Y.s.n = 4 ∧ Y.U = 1 ∧ (∀ i, k i ∈ Y.keygen.support) ∧ EndsIn T a k xs s ∧ s.sound ∧ ¬ s.broke ∧ ¬ s.fooled ∧ ¬ s.Twice ∧
    ¬ s.found ∧ ¬ s.misled ∧ ∃ pk M, ∀ i ∉ Y.C, (i, pk, M) ∈ s.finals
/-- **Control: the identity keys are needed.** If they bind nothing, a card of the adversary's own is a win once the list is named, although
all links hold, every call returns, no mark of a win is set and no party was asked for anything. -/
def OwnCardWins : Prop := Refine.RangeKeys.Wide → ∃ (Y : Setting) (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (keys : Slice U8) (s : State Y)
  (o : Code.Output), Y.Ok ∧ (∀ i, k i ∈ Y.keygen.support) ∧ (∀ pk m σ, σ.length = 3309 → Y.O.verify 65 pk m σ = true) ∧
    EndsIn T a k [.enrol keys] s ∧ s.sound ∧ ¬ s.broke ∧ ¬ s.fooled ∧ ¬ s.Twice ∧ ¬ s.found ∧ ¬ s.misled ∧ Forged T a o s
/-- **Control: joins need the identity keys.** If they bind nothing, a dealer sends its dealing to a key that its honest receiver did not make for it in
this session. All links hold, every call returns, and no other mark of a win is set. -/
def ForgedJoinWins : Prop := Refine.RangeKeys.Wide → ∃ (Y : Setting) (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (xs : List (Move Y)) (s : State Y),
  Y.Ok ∧ (∀ i, k i ∈ Y.keygen.support) ∧ (∀ pk m σ, σ.length = 3309 → Y.O.verify 65 pk m σ = true) ∧
    EndsIn T a k xs s ∧ s.sound ∧ ¬ s.broke ∧ ¬ s.fooled ∧ ¬ s.Twice ∧ ¬ s.found ∧ s.misled ∧ ∀ o, Forged T a o s
/-- **Control: a found seed is a win.** Each honest party has dealt, and no guess was made. One guess then names a hidden value. All links hold, every call
returns, and no other mark of a win is set. -/
def GuessWins : Prop := Refine.RangeKeys.Wide → ∃ (Y : Setting) (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (xs : List (Move Y)) (x : Bytes) (s s' : State Y),
  Y.Ok ∧ (∀ i, k i ∈ Y.keygen.support) ∧ EndsIn T a k xs s ∧ (∀ i ∉ Y.C, ∃ κ, (s.notes κ i).seed ≠ none) ∧ s.tried = [] ∧ ¬ s.found ∧
    Hidden s.notes s.shown x ∧ host T a k (.guess x) s = pure ((), s') ∧ s'.sound ∧ ¬ s'.broke ∧ ¬ s'.fooled ∧ ¬ s'.Twice ∧ ¬ s'.misled ∧ s'.found ∧
    ∀ o, Forged T a o s'
/-- **Control: a known key wins by a finalization.** On one table, under stand-ins for the fixed functions, an honest party vouches for a card whose key has the
vector 0, so that all know a secret key. The card passes the crate's test, and a finalization passes the verifier under it, although no party sent a vote. All
links hold, every call returns and no mark of a win is set, so the finalization alone wins. -/
def KnownKeyWins : Prop := Refine.RangeKeys.Wide → ∃ (Y : Setting) (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (xs : List (Move Y)) (s : State Y)
  (o : Code.Output), Y.Ok ∧ (∀ i, k i ∈ Y.keygen.support) ∧ EndsIn T a k xs s ∧ s.sound ∧ ¬ s.broke ∧ s.finals = [] ∧ s.votes = [] ∧
    ¬ s.fooled ∧ ¬ s.found ∧ ¬ s.misled ∧
    (∃ grp ∈ s.group, ∃ c, @card.Carded.check (Y.X (based Y a)) grp.setting grp.members o.count o.card = .ok (.Ok c) ∧
      (cardedOf c).terms.keyFor (Y.view (bytes o.M.val)) = (PK.of a 0).encode ∧
      (cardedOf c).tab ++ (cardedOf c).terms.bytes ∈ s.vouched ∧ (cardedOf c).Takes (Accepts T a) (bytes o.M.val) (bytes o.fin.val)) ∧ Forged T a o s
/-- **Control: the marks are needed.** On a table whose digests of messages are zero, an honest party sends notarize votes on two messages of one view. All links
hold, every call returns, and no other mark of a win is set. -/
def ZeroMarkWins : Prop := Refine.RangeKeys.Wide → ∃ (Y : Setting) (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (xs : List (Move Y)) (s : State Y),
  Y.Ok ∧ (∀ i, k i ∈ Y.keygen.support) ∧ (∀ x, (T (.g (.digest x)) : Dig) = 0) ∧ EndsIn T a k xs s ∧ s.sound ∧ ¬ s.broke ∧
    ¬ s.fooled ∧ ¬ s.found ∧ ¬ s.misled ∧ (∃ κ, ∃ i ∉ Y.C, ∃ M M', M ≠ M' ∧ Y.view M = Y.view M' ∧ Y.view M < Y.K * Y.row.L ∧
      (κ, i, false, M) ∈ s.votes ∧ (κ, i, false, M') ∈ s.votes) ∧ s.Twice ∧ ∀ o, Forged T a o s

end Refine.Freshet.Whole
