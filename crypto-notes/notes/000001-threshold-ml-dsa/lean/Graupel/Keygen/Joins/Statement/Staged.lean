import Graupel.Keygen.Joins.Statement.Own
import Graupel.Turns.Keys.Statement.Graupel
/-! # Forms of signing on Graupel's table, after the protocol of key generation

A form is a scheme with the stages of Graupel.Turns.Keys.Statement.Stages. Here it runs as a later game: a party takes steps once it has
stored, on what it stored. A short reduction leads from the ideal key generation of Ideal to the game with stages, where the seeds are
independent and one change serves all parties. It shows the seed of spread, exchanges two points of the oracles for the halves c1, and
refuses moves to parties that have not stored.

*Counts.* A message counts as signed at answered attempts, or at a true release. The second count is that of form (ii) of Theorem 2 in
proofs/graupel-strong.md. It reads the two ciphertexts under the key that the shares of the T least honest parties give, as these
parties formed them in round 29, and nothing is released while a share is missing. Each honest signer's own ciphertexts are read, where
that file reads those of the least one, so this count excuses no more. It needs T honest parties, so at 17 of 25 it bears 8 corrupt parties
and not 16. On request and with tokens both counts fall at the locks, also if no share of z has left. No count reads the value and the
bit in the clear.

*Limits of all forms in this folder.* Corruption is static and the adversary is classical. The form runs on the first key that is stored.
The model does not run the specification's check before round 24, so parties may store in other sessions. Such a store is a win if no
honest party went on in both sessions (see Many), and else its key has no cover. So this is not the game of
Graupel.Keygen.Links.Statement.Own, where a forgery under the key of any session wins, and no claim ties the two. The whole bound of a form, with its terms on the PRF and the hash, stands under the
power 639 / 640 and in the sum over the Q sessions. So each problem has Q solvers, and an advantage of 2 ^ (-128) on the PRF of signing
costs 2 ^ (-127.5) for each session (computed), where proofs/graupel-keygen.md pays it once.

*Work* is not counted. Each solver for the KEM, the PRF, the hash or the engine of key generation runs the form, with the evaluator on all
blocks and the goal, which tests all pairs of a list (2 ^ 122 tests at 2 ^ 61 signatures as written). The sampler that the ideal key
generation asks for is that of Whole.Costs, about 2 ^ 51 products of exact reals (estimated). Each last step tests Twice on all pairs of sessions, and resharing draws 128 ML-KEM keys
for each committee of the line. Counts has the counts of calls. -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Common.Threshold Whole
open Tamper (Change)
open Tamper.Release (Test Opens Answered)
open Turns.Keys (terms Dealt Noting Player Stage)
open OnRequest (Rule)
variable {E : Evaluator} (T N : ℕ) (C : Finset Party)

/-! ## The two counts -/
inductive Count | answered | released
/-- Keys that hold the opening key x and nothing else. -/
def carrying (x : RQ) : Keys := ⟨View.start.table, 0, 0, 0, 0, fun k => (coefficients x k).valMinAbs⟩
/-- The test on a last message, for the record f of formed shares. It does not read its first argument. -/
def Count.test : Count → Formed → Test E
  | answered, _ => Answered | released, f => fun _ p a k v => ∃ x ∈ f.key T N C, Opens (carrying x) p a k v
/-- The same count after the ideal key generation, where a release is read under the opening key. -/
def Count.ideal : Count → Turns.Keys.Count | answered => .answered | released => .passed
def Count.Fits : Count → Prop | answered => True | released => T ≤ #(honest N C)
/-- The call z, with the halves c1 at the seeds s and u exchanged. -/
def turn (s u : Key) : (z : Oracle) → Prog Oracle Oracle.Ans z.Ans
  | .halvesSk y => call (Oracle.halvesSk (Equiv.swap s u y)) | .halvesOk y => call (Oracle.halvesOk (Equiv.swap s u y)) | z => call z

/-! ## A form -/
variable {Aux Mark O X Y α : Type} {RO : O → Type}
variable (E) in
/-- The stages, the model and the oracles of a scheme, the state of a party that has stored, the change that carries Graupel's change, the
record for a test, the goal, and the part of the adversary's output that the goal reads. -/
structure Form (S : Scheme (terms Aux Mark) O RO) (X Y α : Type) where
  (dealt : Dealt S X) (model : Model S) (oracles : Routing O RO) (load : Secrets → S.State) (shared : S.Shared) (change : Change → X)
  (note : Test E → Noting S Y) (win : List Y → Goal S α) (out : α → α)
variable {S : Scheme (terms Aux Mark) O RO} (P : Form E S X Y α) (c : Count)
namespace Form
/-- The form with the response on request. -/
def held (W : Rule S) : Form E W.scheme X Y α :=
  ⟨P.dealt.held W, W.model P.model, P.oracles, fun p => (P.load p, W.empty), P.shared, P.change, fun t => Noting.held W (P.note t),
    fun l => W.goal (P.win l), P.out⟩
/-- The form on its own oracles. The state holds the parties that have stored, the record of shares, whether two stored tables differ,
the game of the scheme and the record of last messages. The adversary also wins if two parties store different tables. -/
def signing (D : Type) : Later O RO D α where
  S := (Finset Party × Formed × Prop) × Config S × List Y
  Q := (Party × ℕ × (Command (terms Aux Mark) ⊕ S.In)) ⊕ P.oracles.Z
  R := Two (fun _ => Option (S.Out × List (Note (terms Aux Mark)))) P.oracles.V
  isOracle := Sum.isRight
  init := ((∅, fun _ => none, False),
    ⟨⟨View.start.table, C.toList.map .corrupt⟩, fun i => P.load ⟨i, T, N, View.start.table, 0, 0, 0⟩, P.shared⟩, [])
  answer
    | .inl (i, run, x), (u, g, l) => if i ∈ u.1 then
        (fun r => (r.1, u, r.2, P.note (c.test T N C u.2.1) (carrying 0) g (.step i run x) r.1 ++ l)) <$> P.model.answer (.step i run x) g
      else pure (none, u, g, l)
    | .inr z, s => (·, s) <$> P.oracles.down z
  store y | (u, g, l) => let p := y.secrets
    ((insert p.id u.1, y.formed, u.2.2 ∨ u.1.Nonempty ∧ p.table ≠ g.log.pub),
      ⟨{ g.log with pub := p.table }, update g.state p.id (P.load p), g.shared⟩, l)
  last a s := (s.1.2.2 ∨ ·) <$> P.win s.2.2 (P.out a) s.2.1
/-- **The form as a later game.** -/
def later (D : Type) : After D α := (P.signing T N C c D).over P.oracles
/-- The chance in the game with stages. -/
def chance : Player .ideal S X α → ℝ := P.dealt.chance .ideal C P.model (P.note c.ideal.test) P.win

/-! ## The reduction -/
variable {D : Type}
abbrev Moves := Prog _ (Turns.Keys.Reply .ideal (Move.Reply (S := S)) X)
def ora {β : Type} (p : Prog O RO β) : Moves (S := S) (X := X) β := p.via fun z => call (Sum.inl (Sum.inl (Move.oracle z)))
/-- The answers, for the shown seed s and the seed u of the table. The state is the stage and the parties that have stored. -/
def relay (s u : Key) : (x : Ideal.Call (P.later T N C c D)) → Stage × Finset Party → Moves (S := S) (X := X) (x.Ans × Stage × Finset Party)
  | .oracle z, k => (·, k) <$> ora ((turn s u z).via P.oracles.up)
  | .later (.inr z), k => (·, k) <$> ora (P.oracles.down z)
  | .later (.inl (i, run, x)), k => (·, k) <$> if i ∈ k.2 then call (Sum.inl (Sum.inl (Move.step i run x))) else pure none
  | .choose h, k => (fun r => (r, if r.isSome then (.changing, k.2) else k)) <$> call (Sum.inr h)
  | .name d, (.changing, l) => (fun _ => ((), .signing, l)) <$> call (Sum.inl (Sum.inr (P.change d.change)))
  | .store i, (.signing, l) => pure ((), .signing, if i ∈ honest N C then insert i l else l)
  | .name _, k | .store _, k => pure ((), k)
variable {T N C c} in
/-- The adversary in the game with stages. -/
def staged (B : Ideal.Adversary (P.later T N C c D)) : Player .ideal S X α := fun y => let s := spread y.1.ρ y.1.seed
  (fun r => P.out r.1) <$> (B (IdealKeygen.seeded s y.1)).serve (P.relay T N C c s y.1.seed) (.choosing, ∅)

/-! ## The shape of the claims -/
/-- After the ideal key generation the form is below its game with stages, and the reduction keeps the counts. -/
def Staged : Prop := ∀ (D : Type) (B : Ideal.Adversary (P.later T N C c D)),
  Ideal.chance T N C _ B ≤ P.chance C c (P.staged B) ∧ ∀ qH M, Ideal.Counted B qH M → Turns.Keys.Bounded .ideal (P.staged B) qH M
/-- After all rounds of key generation on real messages, the chance of a win lies under the terms of key generation around b. -/
def Secure (b : Player .ideal S X α → ℕ → ℕ → ℝ) : Prop := ∀ R (J : Links.Joint (Program.setup T N C R)) loads,
  Links.Joins.Own.Within J loads (F := P.later T N C c J.late.Hist) fun B => b (P.staged B)
end Form
end Graupel.Keygen.Joins
