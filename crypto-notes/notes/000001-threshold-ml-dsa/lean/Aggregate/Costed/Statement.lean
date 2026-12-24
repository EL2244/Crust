import Aggregate.Descent.Statement.Players
import Aggregate.Statement.Lazy
import Cost.Statement.Machine
/-! # The descent, for programs whose steps are counted

`Aggregate.Descent` leaves the cost of a player free. Here a player is a program of the step machine of
`Cost.Statement.Machine`, and its cost is the length of its text plus its budget of steps. So the premises for each level
and the game at depth 0 speak of bounded work, and finitely many programs have a given cost.

A program gets the trapdoor and the set-up's salt by pointer, asks for salts and for entries of the table, and pays for
the bits of each call and of its output. It has fair bits, a private oracle of bits for each code and a lent routine, the step down,
at a flat fee beside the bits of the move. A format may lend further draws and routines at fees of its own. `Lawful` bounds the
work of no lent routine and not that of the reading of a move. So all fees are trusted, and a format has content only if its
codes are those of the machine's file and its routines and reading are written out and cheap. Each further routine makes the
premises and the game at depth 0 speak of more programs. The tree's format (`Tree.format`) lends the step down alone. A program of cost `g` holds some `5 g` bits of
advice on each fixed hash, so the games are hard only through what the challenger draws after it.

The extractors stay assumed, one for each program. As in `Descent`, that premise asks no more than one inequality between two
games: a program that wins one level lower meets it, and so does the hardness of the level (`Idles`). A hard game at depth
`J` gives small errors and a hard game at depth 0 (`Circle`), and `Descends` is the other direction. The growth of cost caps the depth at which the bound
says anything. No claim here makes the player of a reduction a program. That claim is `Planted.Programmed`, for a format
that lends the reduction's routines. Cost is one number, so it does not tell text,
steps and calls apart, and no rate between steps and gates is given. Programs are classical, memory is free, and a read
costs twice the length of its address. -/
noncomputable section
namespace Aggregate.Costed
open Classical Common Descent Cost Finset
open Cost.Data (code)
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place}

/-- How programs write moves. `Said` is what a player writes and `Words` what an extractor adds, which `serves` judges. The
step down at level `j + 1` reads the table at the places `reads` and writes the move `next`. A place and a trapdoor have at
most `room` bits, and the step from a served move writes at most `long`. A format may lend further draws and routines under the numbers
below `top`, each with no more calls than its fee. By default it lends none, and the tolls of `lent` are not read. -/
structure Format (F : Form Γ D) (S : Shape) (Named : Type) where
  (Said Words : Type) [said : Data Said] [words : Data Words] [any : Nonempty Said] [more : Nonempty Words]
  move : Said → Move S Named
  lose : Move S Named
  serves : S.Obj → Words → Prop
  reads : Said → List Place
  next : ℕ → Place → D.Trapdoor → D.Table → Said × Words → Said
  (fee room long : ℕ)
  top : ℕ := 0
  lent : Library := ⟨fun _ _ => .pure (.num 0), fun _ _ => .ret (.num 0), fun _ _ => 1, fun _ => 0⟩
  lentFair : ∀ j v, (lent.box j v).Calls (fun _ => true) (lent.fee j v) := by intros; trivial
attribute [instance] Format.said Format.words Format.any Format.more
/-- One code names a place, and one plays. -/
structure Program where (names plays : Code) (steps : ℕ)
/-- The cost of a program. -/
def Program.cost (P : Program) : ℕ := P.names.size + P.plays.size + P.steps

variable {F : Form Γ D} {S : Shape} {Named : Type} [Data Place] [Nonempty Place] [Data F.List'] [Data F.Salt] [Data D.Entry] [Data D.Trapdoor]
  [Nonempty D.Trapdoor] (M : Format F S Named) (run : F.Held → Named → S.Run)
local instance : Data Empty := ⟨Empty.elim⟩
/-- The replies to calls for a salt or an entry. -/
abbrev Reply (F : Form Γ D) : F.List' ⊕ Place → Type := Two (fun _ => F.Salt) fun _ => D.Entry
namespace Format
/-- The step down, on the place, the trapdoor and an extractor's output. -/
def down (j : ℕ) (a : Place) (K : D.Trapdoor) (y : M.Said × M.Words) : Prog (F.List' ⊕ Place) (Reply F) M.Said :=
  (M.next j a K · y) <$> Lazy.look (fun β => call (Sum.inr β)) (M.reads y.1)
/-- Below `top` stands what the format lends. From `top` on, each distribution is a fair bit. Routine `top + j + 1` is the step down, on a program's input paired with an
output. It gives 0 on what is too long or no code. -/
def library : Library where
  law j v := if j < M.top then M.lent.law j v else (unif (Fin 2)).map fun i => .num i
  box j v := if j < M.top then M.lent.box j v else let a := v.fst.fst.fst; let K := v.fst.snd.fst
    if M.top < j ∧ a.size + K.size ≤ M.room ∧ Codes (Place × D.Trapdoor × M.Said × M.Words) (.pair a (.pair K v.snd)) then
      coded (M.down (j - M.top - 1) (decode a) (decode K) (decode v.snd)) else .ret (.num 0)
  fee j v := if j < M.top then M.lent.fee j v else if j = M.top then 1 else M.fee + v.snd.size
  toll _ := 0
/-- A run of code, with its private oracle. -/
def exec {Q : Type} (R : Q → Type) [Data Q] [∀ x, Data (R x)] (c : Code) (v : Val) : Prog Q R (Val × ℕ) :=
  aside (fun z => M.library.law z.1 z.2) (link M.library c v)
/-- The program as a player. It gives nothing if its steps and the bits of its output pass the budget, or if its output is
no code. -/
def player (α : Type) [Data α] [Nonempty α] (P : Program) : F.Player (Option α) where
  State := Place × Val × ℕ
  names := (fun r => (decode r.1.fst, decode r.1.fst, r.1.snd, r.2)) <$> M.exec (fun _ : Empty => Unit) P.names (.num 0)
  plays z K T s := (fun r => if z.2.2 + r.2 + r.1.size ≤ P.steps ∧ Codes α r.1 then some (decode r.1) else none) <$>
    (M.exec (Reply F) P.plays (.pair (.pair (code z.1) z.2.1) (code (K, s)))).via (Lazy.given T)
/-- The class of these programs, for `FoldSound` and `Hard`. Its type of extractors is empty, and `Knows` takes their place. -/
def programs : Programs.{0} S ℕ where
  Player := Program
  Extractor := Empty
  size := Program.cost
  law P := law run (thenApply (M.player M.Said P) fun _ s => s.elim M.lose M.move)
  lawExt := Empty.elim
  down _ := Empty.elim
  law_down _ E := E.elim
/-- The value of the game at depth `J`, for programs of cost at most `g`. -/
def value (J g : ℕ) : ℝ := ⨆ P : {P : Program // P.cost ≤ g}, pr ((M.programs run).law P.1) (Win S J)
/-- The move wins at depth `j + 1` with true claims, and the words serve its child if that has level `j + 1`. -/
def Served (j : ℕ) (h : F.Held) (y : M.Said × M.Words) : Prop := let o := out run h (M.move y.1)
  Accepted S j o ∧ (S.level o.kid = j + 1 → M.serves o.kid y.2)
/-- **The premise on recursion** at level `j + 1`. Each program has an extractor, a program of cost at most `grow g`. -/
def Knows (grow : ℕ → ℕ) (εK a : ℕ → ℝ) (j : ℕ) : Prop := ∀ g (P : Program), P.cost ≤ g → ∃ E : Program, E.cost ≤ grow g ∧
  √(pr ((M.programs run).law P) (Accepted S j)) ≤ √(εK g +
    pr (Env.closed.law (challenge (M.player (M.Said × M.Words) E))) fun r => ∃ y ∈ r.2, M.Served run j r.1 y) + a g
/-- Codes other than those of salts are one to one and fit, the fee is at least the count of reads, the losing move loses, and the step keeps a win. -/
structure Lawful : Prop where
  codes : Function.Injective (code : F.List' ⊕ Place → Val) ∧ Function.Injective (code : D.Entry → Val) ∧
    Function.Injective (code : D.Trapdoor → Val) ∧ Function.Injective (code : M.Said × M.Words → Val)
  fits : ∀ a : Place, ∀ z ∈ D.world.support, (code a).size + (code z.1).size ≤ M.room
  fair : ∀ s, (M.reads s).length ≤ M.fee
  loses : ¬ S.rel M.lose.2.1
  steps : ∀ j h y T, (∀ β ∈ M.reads y.1, T β = h.table β) → M.Served run j h y →
    let s := M.next j h.place h.trapdoor T y; Win S j (out run h (M.move s)) ∧ (code s).size ≤ M.long
/-- The bound on the game at depth `J`. A level costs the extractor, the fee, the bits of the new move, and a call with the routine's number. -/
def bound (grow : ℕ → ℕ) (εF εK a : ℕ → ℝ) (J g : ℕ) : ℝ := let up g := grow g + M.fee + M.long + J + M.top.size + 9
  (√(∑ k ∈ range J, (εF (up^[k] g) + εK (up^[k] g)) + M.value run 0 (up^[J] g)) + ∑ k ∈ range J, a (up^[k] g)) ^ 2
/-- The premises for the levels up to `J`. -/
def Premises (grow : ℕ → ℕ) (εF εK a : ℕ → ℝ) (J : ℕ) : Prop := (∀ g, 0 ≤ εF g ∧ 0 ≤ εK g ∧ 0 ≤ a g) ∧
  ∀ j < J, FoldSound (M.programs run) εF j ∧ M.Knows run grow εK a j

/-- **The descent.** An extractor with the lent step is a program, so each level adds a known cost. -/
def Descends : Prop := M.Lawful run → ∀ grow εF εK a J g, M.Premises run grow εF εK a J →
  M.value run J g ≤ M.bound run grow εF εK a J g
/-- **Cost counts text and calls.** No program is free, and finitely many have a given cost. If an event needs a passing node
and a salt of a fixed set `X` among those that the challenger gave on request, its chance is at most `g` times the share of `X`. -/
def Counts : Prop := M.Lawful run → ∀ g, (∀ P : Program, 2 ≤ P.cost) ∧ Finite {P : Program // P.cost ≤ g} ∧
  ∀ (E : Out S → Prop) (X : Finset F.Salt) (P : Program), P.cost ≤ g →
    (∀ h m, E (out run h m) → S.rel m.2.1 ∧ ∃ x ∈ h.lists, x.2 ∈ X) →
    pr ((M.programs run).law P) E ≤ g * (X.card / Fintype.card F.Salt)
/-- **What the premise is worth.** Programs that win one level lower give it with no extraction, at a few more steps for any
fixed words `w`. The hardness of the level gives it too. -/
def Idles : Prop := M.Lawful run → ∀ (w : M.Words) εK a j, let c := 3 * (code w).size + 3
  (∀ grow : ℕ → ℕ, (∀ g (P : Program), P.cost ≤ g → ∃ P' : Program, P'.cost ≤ grow g ∧ √(pr ((M.programs run).law P)
    (Accepted S j)) ≤ √(εK g + pr ((M.programs run).law P') (Win S j)) + a g) → M.Knows run (grow · + c) εK a j) ∧
  ((∀ g, 0 ≤ εK g ∧ 0 ≤ a g) → Hard (M.programs run) εK a j → M.Knows run (· + c) εK a j)
/-- **The circle.** The premises hold at the value that the descent bounds, which is at least the value at depth 0. -/
def Circle : Prop := ∀ J, M.Premises run (fun _ => 2) (M.value run J) (M.value run J) 0 J ∧
  ∀ g, M.value run 0 g ≤ M.value run J g
end Format

/-! ## The test of a tuple

It finds the digits by division, and calls the free test `good` on them. The step down of `Tree.format` runs it, and `Tree.Lends` claims that this format is
lawful if the term lists pass their tests and the losing move loses. -/
variable {ι κ : Type} {P : ℕ} (T : Trapdoor ι κ) (t : Tuple ι κ P)
/-- Test the counts, divide if the set holds the planted index, test the digits, and compare the remainder with the range of the noise. -/
def passes : Prop := let star := ∃ i ∈ t.set, T.star = some i; let X := if star then Tree.divide T t else 0
  t.cs = #t.set ∧ t.cs ≤ T.capS ∧ t.ci ≤ T.capI ∧ (star → T.good X) ∧
    ∀ k, (t.phase k - (Tree.least T t k + T.Λ * X k : ℤ)).val ≤ Tree.most T t k - Tree.least T t k
/-- **The test decides decodability,** where a tuple with the planted index is readable. -/
def Tests : Prop := 0 < P → (passes T t → Decodable T t) ∧
  (((∃ i ∈ t.set, T.star = some i) → Tree.Readable T t) → Decodable T t → passes T t)
end Aggregate.Costed
