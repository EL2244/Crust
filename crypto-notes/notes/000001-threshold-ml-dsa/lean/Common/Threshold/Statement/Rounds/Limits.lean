import Common.Threshold.Statement.Rounds.Controls
import Common.Threshold.Resources
/-! # What the form of a claim adds, and what the goals still leave out

`Coordinator.Claims` closes two escapes: refusals of the model's rule that show who is corrupt, and numbers that no committee
can meet. It tests these numbers only on committees that are given or that `makes` or `moves` admits, with a threshold from 1 to their size, and on others, such
as those of adopted keys, only `served` asks that they are met. It catches a key that ends with too few holders if `keep` is large enough, which a reader
checks, and lateness is
remembered. Else late holders stay on record, and only a later task tests them. Two escapes stay open: terms that only a search can meet, since programs have no running time, and a
move that erases nothing because it ends with a true finding. Some readings show that rightful refusals do not count
against a scheme. Two cases still do: a move back to an erased holding and a cap for each key. Each needs a premise on the
cheaters' picks and an excuse for what other coordinators did, the first also labels that order epochs, and no claim here
shows that these suffice. In a third case a party that has left makes an adoption due on its word.

The claims on a thin move, late holders, a move with no erasure and a move back are facts on written logs, for each
coordinator, and no run that reaches these logs is built. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness

/-! ## A rule that shows who is corrupt -/
namespace Prober
variable {X Y : Type} [AddCommMonoid X] (g : X → Y) (p : PMF (Fin 3 → X))
abbrev types (X Y : Type) : Types := { Id := Fin 3, Card := Fin 3, Pub := Y, Key := Y, Msg := Unit, Sig := X }
def holding (k : Y) : Holding (types X Y) := ⟨k, 3, univ, 0⟩
def said : Command (types X Y) ⊕ Option (Fin 3) → X → X | .inl (.sign _), s => s | _, _ => 0
/-- Three additive shares, with no public value against which one share could be checked. A message names its sender. -/
abbrev sums : Scheme (types X Y) Empty fun _ => Unit where
  In := Option (Fin 3)
  Out := X
  State := X
  setup := .draw p fun x => pure (g (∑ i, x i), x, ())
  card _ i := i
  given pub h := h = holding pub
  coins := .pure ()
  step _ _ x _ s := pure ((said x s, []), s)
  ideal _ _ x := x.elim
  verify _ k _ s := pure (g s = k)
/-- No party sends a message, so the relay of `Threshold/Network` carries a message only in the name of an unclean party. -/
def wire : Wire (sums g p) := ⟨fun _ _ _ => [], id, none⟩
abbrev plain : Model (sums g p) := .static fun _ => 1
abbrev relay : Model (sums g p) := (plain g p).over (wire g p)
def naming (P : Finset (Fin 3)) (silence : Bool) : List (Finding (types X Y)) := P.toList.map fun c => ⟨{c}, silence⟩
/-- After a wrong sum, the coordinator writes to each party in the name of each other party. Two replies convict the named
sender. -/
abbrev prober : Coordinator (sums g p) where
  Mem := ℕ
  fresh := 0
  lead pub s t n := match t with
    | .sign h P _ => if h ≠ holding pub then pure ({ found := naming P true }, n) else if P ≠ univ then pure ({}, n) else
      .ask (.round fun _ => some (Nat.pair s n, .inl (.sign ⟨h, univ, (), ()⟩))) fun a =>
      if ∃ c, a c = none then pure ({ found := naming {c | a c = none} true }, n + 1)
      else if g (∑ c, (a c).getD 0) = pub then pure ({ sig := some (∑ c, (a c).getD 0) }, n + 1) else
      .ask (.round fun c => some (Nat.pair s n, .inr (some (c + 1)))) fun b =>
      .ask (.round fun c => some (Nat.pair s n, .inr (some (c + 2)))) fun d =>
      pure ({ found := naming {j | b (j + 2) ≠ none ∧ d (j + 1) ≠ none} false ++ naming {c | b c = none ∧ d c = none} true }, n + 1)
    | _ => pure ({}, n)
def task (pub : Y) : Task (types X Y) := .sign (holding pub) univ ()
/-- Party 0 is corrupt and answers `v` to each request. -/
def liar (v : X) (c : Fin 3) : Option (Option (sums g p).Out) := if c = 0 then some (some v) else none
end Prober
open Prober in
/-- **A coordinator that reads the rule's refusals is caught by `refused`.** On the relay it checks no share, and yet frames
nobody, names a party at each failure and is served. One false share makes it send a request that the rule refuses to an
honest party. With no rule, the same share makes it frame a party. The premise asks that this share is false for each
outcome of the dealer, which uniform shares do not meet. The last part meets it with a dealer that has one outcome. -/
def ProberIsRefused : Prop := (∀ (X Y : Type) [AddCommMonoid X] (g : X → Y) (p : PMF (Fin 3 → X)),
  let K := prober g p; let M := relay g p
  (∀ pub, (wire g p).Faithful pub) ∧
  (∀ B C n, K.adv B M .closed C n (K.framed M 1) = 0 ∧ K.adv B M .closed C n (K.unexplained M {} 1) = 0) ∧
  (∀ C s, #C ≤ 1 → K.adv (obedient s fun pub _ => task pub) M .closed C 1 (K.served M {}) = 1) ∧
  ∀ v s, (∀ x ∈ p.support, g (v + x 1 + x 2) ≠ g (∑ i, x i)) →
    once K M {0} task s (liar g p v) .closed (K.refused M) = 1 ∧
      once K (plain g p) {0} task s (liar g p v) .closed (K.framed (plain g p) 1) = 1) ∧
  ∀ x ∈ (PMF.pure fun _ : Fin 3 => 1).support, 0 + x 1 + x 2 ≠ ∑ i, x i

/-- **The two goals that each claim bounds can be void.** A rule that allows each step in the coordinator's runs, on each log,
refuses no request to an able party, and a coordinator that announces no key misleads nobody. A rule with a cap does not
meet the first premise. -/
def FormIsCheap : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (B : Cheaters S)
  (M : Model S) C n keep,
  ((∀ w i run x, K.link run = B.name → M.allows w i run x) → FixedAndRandom fun E => K.adv B M E C n (K.refused M) = 0) ∧
  ((∀ pub s t m, Leaves (·.1.key = none) (K.lead pub s t m)) → FixedAndRandom fun E => K.adv B M E C n (K.misled M keep) = 0)

/-! ## Terms that only a search can meet -/
namespace Copier
variable {X Y : Type} (g : X → Y) (p : PMF X)
abbrev types (X Y : Type) : Types := { Id := Fin 3, Card := Fin 3, Pub := Y, Key := Y, Msg := ℕ × X, Sig := X }
def holding (k : Y) : Holding (types X Y) := ⟨k, 2, univ, 0⟩
/-- The set-up publishes `g x` and forgets `x`. The parties hold nothing, and a signature is a preimage of the key. -/
abbrev empty : Scheme (types X Y) Empty fun _ => Unit where
  In := Unit
  Out := Unit
  State := Unit
  setup := .draw p fun x => pure (g x, fun _ => (), ())
  card _ i := i
  given pub h := h = holding pub
  coins := .pure ()
  step _ _ _ _ _ := pure (((), []), ())
  ideal _ _ x := x.elim
  verify _ k _ s := pure (g s = k)
/-- A message is well formed if it carries a preimage of the key, which the coordinator copies. -/
abbrev copier : Coordinator (empty g p) where
  Mem := Unit
  fresh := ()
  signs pub m := g m.2 = pub
  lead _ _ t _ := pure (match t with | .sign _ _ m => { sig := some m.2 } | _ => {}, ())
/-- The last task carries a preimage of the key. -/
def inverted (M : Model (empty g p)) (s : ℕ) := (copier g p).goal s M fun w r _ _ =>
  pure (∃ h P m, r.task = .sign h P m ∧ g m.2 = w.pub)
end Copier
open Copier in
/-- **A limit.** The copier meets the form of a claim on all goals with error 0, before each judge, and the deaf judge is never
slandered. It is served by a rule for tasks that inverts `g`, and by no cheaters that do not. So a reader must check that the
rule is cheap. -/
def CopierPasses : Prop := ∀ (X Y : Type) [Nonempty X] (g : X → Y) (p : PMF X) (E : Env Empty fun _ => Unit),
  let K := copier g p; let M : Model (empty g p) := .static fun _ => 1
  (∀ k keep J, K.Claims M keep E [.failed {}, .stalled {}, .hung {}, .framed k, .unexplained {} k, .unproved {} k J]
    fun _ _ _ => 0) ∧ (∀ k C A, deaf.slandered M k E C A = 0) ∧
  (∀ C s, #C ≤ 1 → K.adv (obedient s fun pub _ => .sign (holding pub) univ (0, invFun g pub)) M E C 1 (K.served M {}) = 1) ∧
  ∀ B C n, K.adv B M E C n (K.served M {}) ≤ K.adv B M E C n (inverted g p M)

/-! ## The law on numbers and cards -/
/-- **Numbers that no committee can meet break the form.** A need above the size of a committee empties each goal that reads
it, and a card of no machine is always to blame. No claim holds if a committee that is given or that `makes` or `moves` admits, with a threshold from 1 to its size, bears nothing or is too
small for the need of a listed goal, or if a committee is given and each given one has a card of no machine. A claim bounds each
listed goal at its own coordinator and model. -/
def LawBinds : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S),
  (∀ (need : Need τ) pub t P, K.Due pub t →
    (∃ x ∈ t.old, #x.1.com.parties < need.old x.1.com) ∨ (∃ x ∈ t.new, #x.1.parties < need.new x.1) → ¬ t.Has need P) ∧
  (∀ s w r l c b, (∀ i, S.card w.pub i ≠ c) → c ∈ r.task.parties → ¬ K.Able s w r l c ∧ K.Stands s w r l 1 ⟨{c}, b⟩) ∧
  ∀ keep E aims ε, ((∀ pub, ((∃ h, S.given pub h) ∧ ∀ h, S.given pub h → ∃ c ∈ h.com.parties, ∀ i, S.card pub i ≠ c) ∨
    ∃ c, ((∃ y, S.given pub ⟨y, c⟩) ∨ K.makes pub c ∨ K.moves pub c) ∧ 0 < c.T ∧ c.T ≤ #c.parties ∧
      (¬ M.tolerates c ∅ ∨ ∃ a ∈ aims, #c.parties < a.needs.old c ∨ #c.parties < a.needs.new c)) → ¬ K.Claims M keep E aims ε) ∧
    (K.Claims M keep E aims ε → ∀ a ∈ aims, ∀ B C n, K.adv B M E C n (a.goal K M) ≤ ε B C n)

/-! ## A key that ends with one honest holder -/
namespace Thin
abbrev types : Types := { Id := Fin 7, Card := Fin 7, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
def old : Holding types := ⟨(), 2, {0, 1, 2}, 0⟩
def new : Committee types := ⟨2, {3, 4, 5, 6}, 1⟩
variable {O : Type} {RO : O → Type} (S : Scheme types O RO) (o : S.Out)
/-- Party 6 is corrupt, party 3 notes the key, and nobody else takes a step. -/
def log : Log S := ⟨(), [.step 3 0 (.inl (.reshare old new ())) o [.key ()], .corrupt 6]⟩
abbrev ask : Input S := (0, .inl (.reshare old new ()))
/-- Parties 4 and 5 are late, and the coordinator lists all four takers as holders. -/
def move : Record S := ⟨.reshare old old.com.parties new new.parties, [[⟨3, ask S, some (some (o, [.key ()])), some o⟩,
  ⟨4, ask S, none, none⟩, ⟨5, ask S, none, none⟩, ⟨6, ask S, none, some o⟩]], { key := some ((), new.parties) }⟩
end Thin
open Thin in
/-- **A thin move misleads.** A key moves from 2 of 3 to 2 of 4, and one honest party takes it. If late parties stay late for
good, no later task to sign has two ready parties on either holding, so robustness asks nothing more. The move itself then
wins `misled` at two holders, and does not at one. In each case all four takers are on record after it. -/
def ThinMoveMisleads : Prop := ∀ (O : Type) (RO : O → Type) (S : Scheme types O RO) (o : S.Out) (K : Coordinator S) s st sh,
  (∀ pub i, S.card pub i = i) → S.given () old → let M : Model S := .static fun _ => 1
  (move S o).Made (log S o) ⟨(), new⟩ new.parties ∧ (∀ c ∈ new.parties, Holds (log S o) [move S o] ⟨(), new⟩ c) ∧
    Leaves Not (K.misled M (fun _ => 1) s [move S o] ⟨log S o, st, sh⟩) ∧
    (K.remembers → Leaves id (K.misled M (fun _ => 2) s [move S o] ⟨log S o, st, sh⟩) ∧ ∀ (r : Record S) h P, r.task = .sign h P () → h = old ∨ h = ⟨(), new⟩ → K.Due () r.task →
      ¬ r.task.Has {} (K.Ready s (log S o) r [move S o]))

/-! ## Late holders, and a move with no erasure -/
namespace Late
abbrev types : Types := { Id := Fin 4, Card := Fin 4, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
def com : Committee types := ⟨3, univ, 0⟩
variable {O : Type} {RO : O → Type} (S : Scheme types O RO) (o : S.Out)
abbrev ask : Input S := (0, .inl (.keygen com ()))
abbrev took (i : Fin 4) : Event S := .step i 0 (.inl (.keygen com ())) o [.key ()]
abbrev kept (i : Fin 4) : Frame S := ⟨i, ask S, some (some (o, [.key ()])), some o⟩
abbrev all : Verdict types := { key := some ((), univ) }
/-- Party 3 is corrupt and silent. -/
def logX : Log S := ⟨(), [took S o 0, took S o 1, took S o 2, .corrupt 3]⟩
def recX : Record S := ⟨.keygen com univ, [[kept S o 0, kept S o 1, kept S o 2, ⟨3, ask S, none, none⟩]], all⟩
/-- Party 2 is corrupt and answers as an honest party, and party 3 is honest and late. -/
def logY : Log S := ⟨(), [took S o 0, took S o 1, .corrupt 2]⟩
def recY : Record S := ⟨.keygen com univ, [[kept S o 0, kept S o 1, ⟨2, ask S, none, some o⟩, ⟨3, ask S, none, none⟩]], all⟩
end Late
open Late in
/-- **A late holder counts.** In a key generation at 3 of 4, the coordinator hears three replies in both worlds, and lists all
four parties. It is not stalled at three takers in the first world, and does not mislead at three holders in the second,
unless it remembers lateness. -/
def LateHolderCounts : Prop := ∀ (O : Type) (RO : O → Type) (S : Scheme types O RO) (o : S.Out) (K : Coordinator S) s st sh,
  (∀ pub i, S.card pub i = i) → let M : Model S := .static fun _ => 1
  (recX S o).frames.map (fun f => (f.card, f.input, f.heard)) = (recY S o).frames.map (fun f => (f.card, f.input, f.heard)) ∧
  Leaves Not (K.stalled M { new _ := 3 } s [recX S o] ⟨logX S o, st, sh⟩) ∧
  (¬ K.remembers → Leaves Not (K.misled M (·.T) s [recY S o] ⟨logY S o, st, sh⟩))
namespace Unerased
abbrev types : Types := { Id := Fin 5, Card := Fin 5, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
def old : Holding types := ⟨(), 2, {0, 1}, 0⟩
def new : Committee types := ⟨2, {2, 3, 4}, 1⟩
variable {O : Type} {RO : O → Type} (S : Scheme types O RO) (o : S.Out)
abbrev cmd : Command types := .reshare old new ()
abbrev did (i : Fin 5) (n : List (Note types)) : Event S := .step i 0 (.inl cmd) o n
abbrev kept (i : Fin 5) (n : List (Note types)) : Frame S := ⟨i, (0, .inl cmd), some (some (o, n)), some o⟩
abbrev held : Frame S := ⟨4, (0, .inl cmd), none, none⟩
/-- Nobody is corrupt, and nobody notes an erasure. -/
def log : Log S := ⟨(), [did S o 0 [], did S o 1 [], did S o 2 [.key ()], did S o 3 [.key ()]]⟩
/-- Taker 4 is late. The coordinator announces the key and names that taker as silent. -/
def move : Record S := ⟨.reshare old {0, 1} new new.parties,
  [[held S], [kept S o 0 [], kept S o 1 [], kept S o 2 [.key ()], kept S o 3 [.key ()], held S]],
  { key := some ((), new.parties), found := [⟨{4}, true⟩] }⟩
end Unerased
open Unerased in
/-- **A limit: a move beside one late taker needs no erasure.** Both old holders were on time and erase nothing, the old
holding leaves the record, and in each model no goal is won at the default need. -/
def UnerasedPasses : Prop := ∀ (O : Type) (RO : O → Type) (S : Scheme types O RO) (o : S.Out) (K : Coordinator S) (M : Model S)
  s st sh J, (∀ pub i, S.card pub i = i) → let g : Config S := ⟨log S o, st, sh⟩; let l := [move S o]
  (∀ i run h, ¬ g.log.Noted i run (.erased h)) ∧ (¬ (move S o).Missed 0 ∧ ¬ (move S o).Missed 1) ∧ (∀ c, ¬ Holds g.log l old c) ∧
  ∀ win ∈ [K.failed M {}, K.stalled M {}, K.hung M {}, K.framed M 1, K.unexplained M {} 1, K.misled M fun _ => 2, K.refused M,
    K.unproved M {} 1 J], Leaves Not (win s l g)

/-! ## Rightful refusals -/
/-- **What does not count against a scheme.** (1) A task on a key is done though takers that are late or excused were left
out, and though such parties of the pool, or those that held nothing, did not erase. (2) A step of any machine for another
coordinator opens the excuses. (3) Public blame asks nothing once a machine was told to move the holding, or once a reply
was held back in some session. (4) A party took the key if it noted it in a run of the session, whichever step made the note. -/
def RefusalsExcused : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) s
  (g : Config S) r l, let w := g.log; let Owes c := w.Clean c ∧ ¬ K.Excused s w r c ∧ ¬ K.Late r l c
  (∀ k Q h D, r.task.new = some (k, Q) → r.Made w h D → (∀ c ∈ Q, Owes c → c ∈ D ∧ r.Took w h c) →
    (∀ x ∈ r.task.old, ∀ c ∈ x.2, Owes c → Holds w l x.1 c → w.Party c fun i => ∃ run, w.Noted i run (.erased x.1)) →
    Leaves id (K.done s M w r l)) ∧
  (∀ i run x o n, K.link run ≠ s → .step i run x o n ∈ w.events → ∀ c ∈ r.task.parties, K.excuses s w r c →
    ¬ K.Able s w r l c ∧ K.Stands s w r l 1 ⟨{c}, true⟩) ∧
  (∀ need k J, (∃ x ∈ r.task.old, ∃ i run c a, w.Started i run (.reshare x.1 c a)) ∨
    (∃ q ∈ r :: l, ∃ f ∈ q.frames, f.heard = none ∧ ¬ f.Kept) → Leaves Not (K.unproved M need k J s (r :: l) g)) ∧
  ∀ h Q a i, ∀ f ∈ r.frames, r.task = .keygen h.com Q → S.card w.pub i = f.card → w.Started i f.input.1 (.keygen h.com a) →
    w.Noted i f.input.1 (.key h.key) → r.Took w h f.card
/-- The cheaters pick only tasks that meet `P`, given the sessions so far. -/
def Cheaters.Picks {τ O RO} {S : Scheme τ O RO} (B : Cheaters S) (P : List (Record S) → Task τ → Prop) : Prop :=
  ∀ l b, Leaves (P l ·.1) (B.pick l b)
/-- **A premise on the picks narrows each goal** to last tasks that meet it. By its type, such a premise reads this
coordinator's records alone. -/
def PicksBind : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (E : Env O RO) C n P (Q : Log S → Record S → List (Record S) → Prop → Prog O RO Prop), B.Picks P →
  K.adv B M E C n (fun s => K.goal s M fun w r l d => (· ∧ ¬ P l r.task) <$> Q w r l d) = 0

/-! ## Cases that stay due -/
namespace Leaving
abbrev types : Types := { Id := Fin 4, Card := Fin 4, Pub := Unit, Key := ℕ, Msg := ℕ, Sig := ℕ, Token := ℕ }
/-- The holding of party `i` alone. -/
def heldBy (i : Fin 4) : Holding types := ⟨0, 1, {i}, 0⟩
def toward (i j : Fin 4) : Command types := .reshare (heldBy i) (heldBy j).com ()
abbrev got : List (Note types) := [.key 0, .token 5]
/-- A machine remembers the holdings that it erased, and never takes them again. It takes a key on the command alone. A
message tells it to erase. -/
abbrev scheme : Scheme types Empty fun _ => Unit where
  In := Holding types
  Out := Bool
  State := List (Holding types)
  setup := pure ((), fun _ => [], ())
  card _ i := i
  given _ h := h = heldBy 0
  coins := pure ()
  step i _ x _ gone := pure (match x with
    | .inl (.reshare h c _) => if i ∉ c.parties then ((true, []), gone) else
        (if ⟨h.key, c⟩ ∈ gone then (false, []) else (true, [.key h.key, .token 5]), gone)
    | .inl _ => ((true, []), gone)
    | .inr h => ((true, [.erased h]), h :: gone))
  ideal _ _ x := x.elim
  verify _ _ _ _ := pure True
abbrev model : Model scheme := .roaming fun _ => 0
def state (l : List (Event scheme)) : Config scheme := ⟨⟨(), l⟩, fun _ => [], ()⟩
abbrev kept (c : Fin 4) (run : ℕ) (x : Command types ⊕ Holding types) (o : Bool) (n : List (Note types)) : Frame scheme :=
  ⟨c, (run, x), some (some (o, n)), some o⟩
/-- The steps and the record of a move from `i` to `j`, after which `i` erases. -/
def steps (i j : Fin 4) (run : ℕ) : List (Event scheme) := [.step i run (.inr (heldBy i)) true [.erased (heldBy i)],
  .step j run (.inl (toward i j)) true got, .step i run (.inl (toward i j)) true []]
def move (i j : Fin 4) (run : ℕ) : Record scheme := ⟨.reshare (heldBy i) {i} (heldBy j).com {j},
  [[kept i run (.inr (heldBy i)) true [.erased (heldBy i)]],
    [kept i run (.inl (toward i j)) true [], kept j run (.inl (toward i j)) true got]], { key := some (0, {j}) }⟩
/-- The move from 2 back to 1, which party 1 refuses. -/
def back (v : Verdict types) : Record scheme := ⟨.reshare (heldBy 2) {2} (heldBy 1).com {1},
  [[kept 2 9 (.inl (toward 2 1)) true [], kept 1 9 (.inl (toward 2 1)) false []]], v⟩
end Leaving
open Leaving in
/-- **A limit: a move back to an erased holding.** The key goes from party 0 to 1 to 2, each old party erases, and the next
task sends it back to 1. If party 1 refuses, correctness fails with nobody corrupt. If it takes the key, it can be corrupted
under mobile corruption while the key still counts as protected. A claim must bar such a pick. -/
def MoveBackFails : Prop := ∀ (K : Coordinator scheme) s v, (∀ run ∈ [1, 4, 9], K.link run = s) → K.moves () (heldBy 1).com →
  let past := steps 1 2 4 ++ steps 0 1 1
  scheme.step 1 9 (.inl (toward 2 1)) () [heldBy 1] = pure ((false, []), [heldBy 1]) ∧
  Leaves id (K.failed model {} s [back v, move 1 2 4, move 0 1 1]
    (state ([.step 1 9 (.inl (toward 2 1)) false [], .step 2 9 (.inl (toward 2 1)) true []] ++ past))) ∧
  let w := (state (.corrupt 1 :: steps 2 1 9 ++ past)).log
  w.Corrupt 1 ∧ (move 2 1 9).Made w (heldBy 1) {1} ∧ model.Protects w false (heldBy 0)
/-- **A limit: a cap for each key.** After any number of signing sessions a given key is still on record, and each well-formed
message is due. So a session that ends with no signature fails if all parties are clean and on time, however much of the
key is spent. A claim must bound the picks, and that is not enough (`SpentElsewhereFails`). -/
def SpentKeyFails : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) s
  (g : Config S) r l h P m, r.task = .sign h P m → (∀ q ∈ l, ∃ h P m, q.task = .sign h P m) → S.given g.log.pub h →
  K.signs g.log.pub m → P ⊆ h.com.parties → h.com.T ≤ #P → r.task.Safe M g.log → (∀ c ∈ P, g.log.Clean c) →
  (∀ f ∈ (r :: l).flatMap (·.frames), f.Kept) → (∀ i run x o n, .step i run x o n ∈ g.log.events → K.link run = s) →
  r.verdict.sig = none → Leaves id (K.failed M {} s (r :: l) g)
namespace Capped
abbrev types : Types := { Id := Unit, Card := Unit, Pub := Unit, Key := Unit, Msg := ℕ, Sig := Bool, Label := Unit }
abbrev request (m : ℕ) : Command types := .sign ⟨⟨(), 1, univ, ()⟩, univ, m, ()⟩
/-- One party, which signs once and then refuses. -/
abbrev scheme : Scheme types Empty fun _ => Unit where
  In := Empty
  Out := Bool
  State := Bool
  setup := pure ((), fun _ => false, ())
  card _ i := i
  given _ h := h = ⟨(), 1, univ, ()⟩
  coins := .pure ()
  step _ _ _ _ spent := pure ((!spent, []), true)
  ideal _ _ x := x.elim
  verify _ _ _ s := pure (s = true)
abbrev asker : Coordinator scheme where
  Mem := Unit
  fresh := ()
  lead _ s _ _ := .ask (Act.round (S := scheme) fun _ => some (Nat.pair s 0, .inl (request 0))) fun o => .ret ({ sig := o () }, ())
/-- Another coordinator spends the key, and then one task is picked. -/
abbrev spender : Cheaters scheme where
  σ := Unit
  name := 0
  first _ := ()
  pick _ _ := .ask (Move.step (S := scheme) () (Nat.pair 1 0) (.inl (request 7))) fun _ => .ret (.sign ⟨(), 1, univ, ()⟩ univ 0, ())
  answer _ _ := .ask (Move.step (S := scheme) () (Nat.pair 0 0) (.inl (request 0))) fun o => .ret (fun _ => o.map (·.1), ())
end Capped
open Capped in
/-- **A limit: a key that is spent elsewhere.** With nobody corrupt, the first and only session fails with chance 1. So a cap
also needs an excuse for a key that another coordinator spent. -/
def SpentElsewhereFails : Prop := let M : Model scheme := .static fun _ => 0
  asker.adv spender M .closed ∅ 1 (asker.failed M {}) = 1

namespace Vouching
open Leaving
abbrev Word := Holding types × Committee types
/-- A holder that is told to move its key posts its word on a log. A taker takes the key if a party of the old committee has
posted that word. A message tells a machine to erase. -/
abbrev scheme : Scheme types Empty fun _ => Unit where
  In := Holding types
  Out := Unit
  State := List (Holding types)
  Shared := List (Fin 4 × Word)
  Ask := Entry (Fin 4) Word
  Ans := Entry.Ans
  setup := pure ((), fun i => if i = 0 then [heldBy 0] else [], [])
  card _ i := i
  given _ h := h = heldBy 0
  coins := pure ()
  step i _ x _ held := match x with
    | .inl (.reshare h c _) => if h ∈ held then .ask (.inr (.append (h, c))) fun _ => .ret (((), []), held) else
      .ask (.inr .read) fun l => .ret (if i ∈ c.parties ∧ ∃ j ∈ h.com.parties, (j, h, c) ∈ l
        then (((), [.key h.key, .token 5]), ⟨h.key, c⟩ :: held) else (((), []), held))
    | .inl _ => .ret (((), []), held)
    | .inr h => .ret (((), [.erased h]), held.filter (· ≠ h))
  ideal := Resource.log.serve
  verify _ _ _ _ := pure True
abbrev model : Model scheme := .roaming fun _ => 0
abbrev task : Task types := .adopt (heldBy 1) {1} 5
/-- Under other coordinators, party 0 moves the key to 2 and erases. It is then corrupted, and posts its word for a move to 1,
which party 1 takes. The task is to adopt that share. -/
abbrev leaver : Cheaters scheme where
  σ := Unit
  name := 0
  first _ := ()
  pick _ _ := .ask (.step 0 2 (.inl (toward 0 2))) fun _ => .ask (.step 2 2 (.inl (toward 0 2))) fun _ =>
    .ask (.step 0 2 (.inr (heldBy 0))) fun _ => .ask (.corrupt 0) fun _ =>
    .ask (.ideal (some 0) (.append (heldBy 0, (heldBy 1).com))) fun _ => .ask (.step 1 6 (.inl (toward 0 1))) fun _ => .ret (task, ())
  answer _ _ := pure (fun _ => none, ())
end Vouching
open Leaving Vouching in
/-- **A limit: a party that has left still vouches.** In each run, a machine takes a key only on the word of a party of the old
committee that is corrupt, or that had this holding and was told to move it. Mobile corruption does not count a party that
erased first. So the adoption of a share on its word is safe and due, and a coordinator with no excuses that declines it at
once fails with chance 1. Shares have no value here, so it is not shown that the refusal is right, or that a coordinator
which accepts fails later. A coordinator that declines unread fails beside honest parties too. -/
def LongRangeIsDue : Prop :=
  (∀ α C (A : Adversary Vouching.scheme α), Leaves (fun y => let w := y.2.log
    ∀ i run h c a o n k, .step i run (.inl (.reshare h c a)) o n ∈ w.events → .key k ∈ n → ∃ j ∈ h.com.parties, w.Corrupt j ∨
      (j = 0 ∧ h = heldBy 0 ∨ Got w h j fun _ _ _ => True) ∧ ∃ run a, w.Started j run (.reshare h c a)) (Vouching.model.play C A)) ∧
  ∀ (K : Coordinator Vouching.scheme) found m, K.adopts → K.link 2 ≠ 0 → K.link 6 ≠ 0 → (∀ s w r c, ¬ K.excuses s w r c) →
    K.lead () 0 task K.fresh = pure ({ found := found }, m) → K.adv leaver Vouching.model .closed ∅ 1 (K.failed Vouching.model {}) = 1
end Common.Threshold.Rounds
