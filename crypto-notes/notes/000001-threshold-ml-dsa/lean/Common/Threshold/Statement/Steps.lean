import Common.Threshold
/-! # Each clause of the notions decides some play: statements

The toy here is as broken as a scheme can be: its verifier accepts each signature, and its machines note what the network
tells them. So a play is won exactly if the log protects the key and does not excuse the output, and the network can write
each log. Each claim names a play that one notion excuses and the next one does not, or two plays that differ in one step.
So no two notions coincide, and each clause of the levels, of the three ways of counting, of the strong and the one-more
form and of protection changes the verdict on some play. The plays are those of three of five with one corrupt party.

The claims part the notions play by play. They do not show a scheme that meets one notion against all adversaries and
loses the next one; `Witness/Abort` has such a scheme for levels 1 and 2. -/
noncomputable section
namespace Common.Threshold.Steps
open Classical Finset Function Common

abbrev toy : Types :=
  { Id := ℕ, Card := ℕ, Pub := Unit, Key := Unit, Msg := ℕ, Sig := ℕ, Aux := List ℕ, Token := ℕ, Mark := ℕ }
/-- Any three of the parties 1 to 5 sign under the dealt key. -/
def home : Holding toy := ⟨(), 3, {1, 2, 3, 4, 5}, 0⟩
/-- Machine `i` carries the card `i`, but for machine 0, which is a clone of party 1. So no machine carries the card 0. A request
echoes for party `c` the entry `c` of its list. -/
abbrev puppet : Scheme toy Empty fun _ => Unit where
  In := Note toy
  Out := Unit
  State := Unit
  setup := pure ((), fun _ => (), ())
  card _ i := max i 1
  given _ h := h = home
  coins := .pure ()
  step _ _ x _ _ := pure (((), x.getRight?.toList), ())
  ideal _ _ x _ := x.elim
  verify _ _ _ _ := pure True
  echo aux c := aux[c]?
abbrev static : Model puppet := .static fun c => c.T - 1
abbrev adaptive : Model puppet := .adaptive fun c => c.T - 1
abbrev roaming : Model puppet := .roaming fun c => c.T - 1
/-- The adversary that makes the moves in order and gives the output `a`. -/
def script {α : Type} (moves : List (Move puppet)) (a : α) : Adversary puppet α := fun _ =>
  moves.foldr (fun x k => .ask x fun _ => k) (.ret a)
/-- The chance of the play, with party 5 corrupt from the start unless `C` says otherwise. -/
def chance {α : Type} (M : Model puppet) (win : Goal puppet α) (moves : List (Move puppet)) (a : α) (C : Finset ℕ := {5}) : ℝ :=
  M.adv .closed C win (script moves a)
def tell (i run : ℕ) (t : Command toy) : Move puppet := .step i run (.inl t)
def note (i run : ℕ) (y : Note toy) : Move puppet := .step i run (.inr y)
/-- A request on the message 0 unless `m` says otherwise. -/
def ask (D : Finset ℕ) (aux : List ℕ := []) (m : ℕ := 0) (h : Holding toy := home) : Request toy := ⟨h, D, m, aux⟩
/-- Machine `i` approves the request and releases for the mark `y`. -/
def answers (i : ℕ) (r : Request toy) (y : ℕ := 1) (run : ℕ := 0) : List (Move puppet) :=
  [tell i run (.sign r), note i run (.release y)]
/-- The output: the signature `s` on the message 0. -/
def forgery (s : ℕ := 10) (h : Holding toy := home) : Forgery toy := ⟨h, 0, s⟩
/-- The three ways of counting: at approval, at release and per mark. -/
def ways : List (Fin 5 → Goal puppet (Forgery toy)) := [static.unapproved, static.unanswered, static.unreleased]
/-- The play loses under the first goal and wins under the second. -/
def Parts (win win' : Goal puppet (Forgery toy)) (moves : List (Move puppet)) : Prop :=
  chance static win moves forgery = 0 ∧ chance static win' moves forgery = 1
/-- The parties issue the tokens 11, 12, .. -/
def issue (l : List ℕ) : List (Move puppet) := l.map fun i => note i 9 (.token (10 + i))

/-! ## The levels -/
/-- **Each level excuses less than the one below, in each way of counting.** One honest party answers. Two answer for
different signers. Two of three answer a request that echoes the tokens of all three. Two of three answer a request whose
token for the third is not its own. -/
def Levels : Prop := ∀ way ∈ ways,
  Parts (way 0) (way 1) (answers 1 (ask {1, 2, 5})) ∧
  Parts (way 1) (way 2) (answers 1 (ask {1, 2, 5}) ++ answers 2 (ask {2, 3, 5})) ∧
  Parts (way 2) (way 3) (issue [1, 2, 3] ++ answers 1 (ask {1, 2, 3} [0, 11, 12, 13]) ++ answers 2 (ask {1, 2, 3} [0, 11, 12, 13])) ∧
  Parts (way 3) (way 4) (issue [1, 2] ++ answers 1 (ask {1, 2, 3} [0, 11, 12, 13]) ++ answers 2 (ask {1, 2, 3} [0, 11, 12, 13]))
/-- **With tokens, level 4 does not give level 3 at release.** Both honest signers answer, one of them on a token that it did
not issue. So the premise on tokens in `Hierarchy` is needed. -/
def FourWithoutThree : Prop := Parts (static.unanswered 4) (static.unanswered 3)
  (issue [1] ++ answers 1 (ask {1, 2, 5} [0, 11, 12]) ++ answers 2 (ask {1, 2, 5} [0, 11, 12]))
/-- **The exact sets.** A party that the request does not name answers too. At release levels 3 and 4 do not excuse this. -/
def Outsider : Prop := ∀ level ∈ [(3 : Fin 5), 4], Parts (static.unapproved level) (static.unanswered level)
  (answers 1 (ask {1, 2, 5}) ++ answers 2 (ask {1, 2, 5}) ++ answers 3 (ask {1, 2, 5}))

/-! ## The ways of counting -/
/-- **Approval, release, mark.** Both honest signers approve the message 0 and release only in their runs on the message 1.
Both release, for different marks. -/
def Ways : Prop :=
  (∀ level, Parts (static.unapproved level) (static.unanswered level) ([tell 1 0 (.sign (ask {1, 2, 5})),
    tell 2 0 (.sign (ask {1, 2, 5}))] ++ answers 1 (ask {1, 2, 5} [] 1) 1 1 ++ answers 2 (ask {1, 2, 5} [] 1) 1 1)) ∧
  ∀ level ≠ 0, Parts (static.unanswered level) (static.unreleased level)
    (answers 1 (ask {1, 2, 5}) 1 ++ answers 2 (ask {1, 2, 5}) 2)
/-- The mark of a signature is its tens. -/
def tens : Marking puppet := { mark _ _ _ s := pure (s / 10) }
/-- **The strong form.** Both honest signers release for the mark 1, which excuses the message per mark. One signature with
this mark is no win. A signature with another mark is one, and so are two signatures with this mark. -/
def Strong : Prop := ∀ level, let moves := answers 1 (ask {1, 2, 5}) ++ answers 2 (ask {1, 2, 5})
  chance static (static.unreleased level) moves (forgery 20) = 0 ∧
  chance static (static.strong tens level) moves (forgery 10, 10) = 0 ∧
  chance static (static.strong tens level) moves (forgery 20, 20) = 1 ∧
  chance static (static.strong tens level) moves (forgery 10, 11) = 1
/-- **The one-more form.** Party 1 approves the message once for these signers, once for others, and another message
once. The budget is 1: one signature, or one signature twice, is no win, and two signatures are. -/
def OneMore : Prop :=
  let moves := [tell 1 0 (.sign (ask {1, 2, 5})), tell 1 1 (.sign (ask {1, 3, 5})), tell 1 2 (.sign (ask {1, 2, 5} [] 1))]
  let win := static.oneMore fun w h m => static.times w h m {1, 2, 5} 1
  chance static win moves (home, 0, [10]) = 0 ∧ chance static win moves (home, 0, [10, 10]) = 0 ∧
    chance static win moves (home, 0, [10, 20]) = 1
/-- **What excuses nothing.** All honest parties named answer a request that names the key under another label, act as
coordinators of the request itself, and do other work. -/
def NoExcuse : Prop := ∀ way ∈ ways, ∀ level,
  let other : Holding toy := ⟨(), 3, {1, 2, 3, 4, 5}, 1⟩
  chance static (way level) (answers 1 (ask {1, 2, 5} [] 0 other) ++ answers 2 (ask {1, 2, 5} [] 0 other) ++
    [tell 1 1 (.coordinate (ask {1, 2, 5})), note 1 1 (.release 1), tell 2 1 (.other []), note 2 1 (.release 1)]) forgery = 1

/-! ## Protection -/
/-- A committee within the bound. -/
def next : Committee toy := ⟨2, {6, 7, 8}, 1⟩
/-- A committee of the corrupt party and of a card that no machine carries. -/
def unfit : Committee toy := ⟨2, {0, 5}, 2⟩
/-- **A new committee excuses only once an honest new party took the key.** The move is agreed, and two new parties answer
under the new holding. -/
def Taken : Prop := ∀ way ∈ ways, ∀ level,
  let agreed := [tell 1 0 (.reshare home next []), tell 2 0 (.reshare home next []), tell 6 0 (.reshare home next [])] ++
    answers 6 (ask {6, 7} [] 0 ⟨(), next⟩) 1 1 ++ answers 7 (ask {6, 7} [] 0 ⟨(), next⟩) 1 1
  chance static (way level) agreed forgery = 1 ∧ chance static (way level) (agreed ++ [note 6 0 (.key ())]) forgery = 0
/-- **Consents to a move.** Two consents toward the unfit committee end the claim above level 0 if they name one session,
and not if they name two. One consent ends it at level 0 and for secrecy. -/
def Consents : Prop :=
  let moves (a b : List ℕ) := [tell 1 0 (.reshare home unfit a), tell 2 0 (.reshare home unfit b)]
  let secrecy := static.recovered fun _ _ (_ : Unit) => True
  (∀ way ∈ ways, (∀ level ≠ 0, chance static (way level) (moves [1] [1]) forgery = 0 ∧
    chance static (way level) (moves [1] [2]) forgery = 1) ∧ chance static (way 0) [tell 1 0 (.reshare home unfit [])] forgery = 0) ∧
  chance static secrecy [] (home, ()) = 1 ∧ chance static secrecy [tell 1 0 (.reshare home unfit [])] (home, ()) = 0
/-- **Birth.** One honest party that ends key generation with the key protects it. A key that it notes in another run, or for
another committee, is not born. -/
def Birth : Prop := ∀ way ∈ ways, ∀ level,
  chance static (way level) [tell 6 0 (.keygen next []), note 6 0 (.key ())] (forgery 10 ⟨(), next⟩) = 1 ∧
  chance static (way level) [tell 6 0 (.keygen next []), note 6 1 (.key ())] (forgery 10 ⟨(), next⟩) = 0 ∧
  chance static (way level) [tell 6 0 (.keygen ⟨2, {6, 7, 8}, 3⟩ []), note 6 0 (.key ())] (forgery 10 ⟨(), next⟩) = 0
/-- **A corrupt clone makes its party corrupt.** With machine 0 corrupt, party 1 counts toward the threshold. -/
def Clone : Prop :=
  chance static (static.unapproved 1) (answers 2 (ask {1, 2, 3}) ++ answers 3 (ask {1, 2, 3})) forgery {0} = 0 ∧
  chance static (static.unapproved 1) (answers 2 (ask {1, 2, 3}) ++ answers 3 (ask {1, 2, 3})) forgery ∅ = 1
/-- **Erasure.** Three parties note an erasure and are then corrupted. The key stays protected under mobile corruption if
they erased this holding, and not if they erased another one. Under adaptive corruption it is lost. -/
def Erasure : Prop := ∀ level,
  let moves (h : Holding toy) := [note 2 0 (.erased h), note 3 0 (.erased h), note 4 0 (.erased h), .corrupt 2, .corrupt 3, .corrupt 4]
  chance roaming (roaming.unapproved level) (moves home) forgery ∅ = 1 ∧
  chance roaming (roaming.unapproved level) (moves ⟨(), next⟩) forgery ∅ = 0 ∧
  chance adaptive (adaptive.unapproved level) (moves home) forgery ∅ = 0
end Common.Threshold.Steps
