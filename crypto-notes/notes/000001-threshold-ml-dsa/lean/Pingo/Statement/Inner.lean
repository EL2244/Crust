import Pingo.Statement.Exact

/-! # Pingo: the inner game

The reduction has two layers. The outer one (`Statement/Wire`) runs the adversary and the public steps of the honest signers, and
keeps the tables of the protocol's oracles. It gives each digest its meaning, and it asks the *inner game* for all that reads a
secret. This file holds the calls of the inner game, the *ledger* of what was asked and answered, and the rules on order and
single use. A call that breaks a rule is a *foul*: it gets a fixed answer and changes nothing. The simulator `fake` answers the calls from the game
on attempts. -/
noncomputable section
namespace Pingo
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family}

/-- What a cheater fixed before the toss: its masked `κ` and masked leaf. -/
abbrev Fixed := Option ((Fin 128 → ℤ) × (Leaf → ℤ))
/-- What a view holds: the content, the attempt, the weights, and what is read of each proof. -/
structure Scene (Γ : Family) where (ct : Dig) (k : Serial) (γ : Slot Γ → F) (item : Slot Γ → Item Γ)
/-- The calls. Signers are named by their places, and they are honest. `pool`, `list`, `content` and `view` give a digest its meaning, and
`bind` ties a signer to a content. `read` reads a known tape, and `coins` gives the masked coins. `kappa`, `point`, `cells`, `gate`, `reply`,
`score`, `part` and `respond` give what a signer sends, and `leaf` and `commit` draw secrets whose digests the caller draws. `toss` gives
the cheaters' strings for what they fixed. `opens` shows `sd` and the pads of a state, and steers the block on a message if it
completes a content. `prove`, `weights` and `coin` run a proof on coins of the caller. A call `try` tests a guess at a secret. -/
inductive Inner (Γ : Family)
  | read (G : Finset (Party Γ)) (c : Cell Γ) | pool (pid : Dig) (L : Layout Γ) | coins (pid : Dig)
  | kappa (pid : Dig) (n j : Place Γ) | leaf (pid : Dig) (b k : Serial) (j : Place Γ)
  | tryLeaf (pid : Dig) (b k : Serial) (i : Party Γ) (salt : Salt)
  | list (lst pid : Dig) | point (lst : Dig) (j : Place Γ) | tryTurn (lst : Dig) (a : Fin (Γ.row.f + 1) → F)
  | toss (pid : Dig) (b k : Serial) (x : Place Γ → Fixed)
  | commit (pid : Dig) (b : Serial) (j : Place Γ) | cells (pid : Dig) (b k : Serial) (j : Place Γ) (w : Γ.tw.W)
  | trySd (pid : Dig) (b : Serial) (i : Party Γ) (sd : Sd)
  | content (ct pid : Dig) (b : Serial) | bind (ct : Dig) (j : Place Γ) | gate (ct : Dig) (j i : Place Γ)
  | tryGate (ct : Dig) (j i : Party Γ) (g : Salt) | reply (ct : Dig) (j : Place Γ) (known : Sd)
  | opens (ct : Dig) (j : Place Γ) (last : Option (Bytes × Cells))
  | score (pid : Dig) (b k : Serial) (j : Place Γ) (c : Challenge)
  | prove (ct : Dig) (k : Serial) (j : Place Γ) | weights (ct : Dig) (j : Place Γ) (w : Fin 37 → F)
  | coin (ct : Dig) (j : Place Γ) (s : F)
  | view (vw : Dig) (x : Scene Γ) | part (vw : Dig) (j : Place Γ) (p : Slot Γ) | respond (vw : Dig) (j : Place Γ)
  | tryKey (vw : Dig) (i : Party Γ) (x : F)
abbrev Inner.Ans : Inner Γ → Type
  | read _ c => c.Ans | coins _ => Coins | kappa .. => Fin 128 → ℤ | point .. => F × Option (Fin (Γ.row.f + 1) → F)
  | toss .. => Party Γ → Γ.tw.W | cells .. => Pad 10 | gate .. => Salt × Sd | reply .. => Sd | opens .. => Sd × Cells
  | score .. => Score | prove .. => Option (Salt × (Leaf → ℤ) × (Later → ℤ)) | weights .. => F × F | coin .. => F × F ⊕ F
  | part .. => F | respond .. => Vec 5 Fq | tryKey .. => Option (Vec 5 Fq)
  | pool .. | leaf .. | tryLeaf .. | list .. | tryTurn .. | commit .. | trySd .. | content .. | bind .. | tryGate .. | view .. => Unit
instance (x : Inner Γ) : Nonempty x.Ans := by cases x <;> infer_instance

/-- The calls so far with their answers, the newest first. -/
abbrev Ledger (Γ : Family) := List (Σ x : Inner Γ, x.Ans)
namespace Ledger
variable (C : Finset (Party Γ)) (l : Ledger Γ)
/-- The call was made. -/
def Has (x : Inner Γ) : Prop := ∃ a, ⟨x, a⟩ ∈ l
/-- The answer to the call, if it was made. -/
def got (x : Inner Γ) : Option x.Ans := l.dlookup x
def layout (pid : Dig) : Option (Layout Γ) := l.findSome? fun | ⟨.pool p L, _⟩ => if p = pid then some L else none | _ => none
def listed (lst : Dig) : Option Dig := l.findSome? fun | ⟨.list x p, _⟩ => if x = lst then some p else none | _ => none
/-- The pool and block of a content, with the layout. -/
def place (ct : Dig) : Option (Dig × Serial × Layout Γ) :=
  (l.findSome? fun | ⟨.content x p b, _⟩ => if x = ct then some (p, b) else none | _ => none).bind fun y =>
    (l.layout y.1).map (y.1, y.2, ·)
def scene (vw : Dig) : Option (Scene Γ) := l.findSome? fun | ⟨.view x s, _⟩ => if x = vw then some s else none | _ => none
def twist (pid : Dig) (b k : Serial) (j : Place Γ) : Option Γ.tw.W :=
  l.findSome? fun | ⟨.cells p b' k' j' w, _⟩ => if (p, b', k', j') = (pid, b, k, j) then some w else none | _ => none
def scored (pid : Dig) (b k : Serial) (j : Place Γ) : Option (Challenge × Score) :=
  l.findSome? fun | ⟨.score p b' k' j' c, o⟩ => if (p, b', k', j') = (pid, b, k, j) then some (c, o) else none | _ => none
def tossed (pid : Dig) (b k : Serial) : Option ((Place Γ → Fixed) × (Party Γ → Γ.tw.W)) :=
  l.findSome? fun | ⟨.toss p b' k' x, ω⟩ => if (p, b', k') = (pid, b, k) then some (x, ω) else none | _ => none
/-- The proof of `j` on a content: the attempt and the answer. -/
def proved (ct : Dig) (j : Place Γ) : Option (Serial × Salt × (Leaf → ℤ) × (Later → ℤ)) :=
  l.findSome? fun | ⟨.prove c k j', some a⟩ => if (c, j') = (ct, j) then some (k, a) else none | _ => none
/-- The weights of its folding with the first pair, and the later coins with their answers, the oldest first. -/
def weighed (ct : Dig) (j : Place Γ) : Option ((Fin 37 → F) × F × F) :=
  l.findSome? fun | ⟨.weights c j' w, a⟩ => if (c, j') = (ct, j) then some (w, a) else none | _ => none
def folded (ct : Dig) (j : Place Γ) : List (F × (F × F ⊕ F)) :=
  (l.filterMap fun | ⟨.coin c j' s, a⟩ => if (c, j') = (ct, j) then some (s, a) else none | _ => none).reverse
/-- The set `U*` of a layout: a fixed set of `f` places that holds the corrupt ones. -/
def _root_.Pingo.Layout.star (L : Layout Γ) (C : Finset (Party Γ)) : Finset (Place Γ) :=
  epsilon fun U => #U = Γ.row.f ∧ Seeds.within L.S.toEmbedding C ⊆ U
/-- The state of `j` in the block is open. -/
def Opened (pid : Dig) (b : Serial) (j : Place Γ) : Prop := ∃ ct L last, l.place ct = some (pid, b, L) ∧ l.Has (.opens ct j last)
/-- The caller can compute `sd` of `j`: it has replied and, for a keeper, all honest idle signers have sent their gates. -/
def Openable (pid : Dig) (b : Serial) (j : Place Γ) : Prop := ∃ ct L, l.place ct = some (pid, b, L) ∧ (∃ x, l.Has (.reply ct j x)) ∧
  (j ∈ Γ.keepers b → ∀ p, L.S p ∉ C → ¬ Γ.Active b p → l.Has (.gate ct p j))
/-- The label of the toss is open: a signer outside `U*` has sent its point on it. -/
def Tossed (lst : Dig) : Prop := ∃ pid L j, l.listed lst = some pid ∧ l.layout pid = some L ∧ j ∉ L.star C ∧ l.Has (.point lst j)
/-- The item is the proof that `j` made, with the coins that it used. -/
def Own (pid : Dig) (b : Serial) (ct : Dig) (k : Serial) (j : Place Γ) (x : Item Γ) : Prop :=
  (∃ w o, l.twist pid b k j = some w ∧ l.scored pid b k j = some (x.P.c, o) ∧ x.P = publicOf x.P.c w o) ∧
  l.got (.kappa pid (turnOf j b) j) = some x.κ ∧ l.proved ct j = some (k, x.π.salt, x.π.leaf, x.π.later) ∧
  l.weighed ct j = some (x.coins.w, x.π.pairs 0) ∧ l.folded ct j = List.ofFn fun n : Fin 9 =>
    (x.coins.s n, if h : n.val + 1 < 9 then .inl (x.π.pairs ⟨_, h⟩) else .inr x.π.last)
/-- All honest signers but `j` have sent their parts toward the keeper in slot `p`. -/
def Closes (L : Layout Γ) (vw : Dig) (j : Place Γ) (p : Slot Γ) : Prop := ∀ j', L.S j' ∉ C → j' ≠ j → l.Has (.part vw j' p)
end Ledger

/-! ## Values that tapes give -/
section Tapes
variable (T : Tapes Γ) (L : Layout Γ)
def cellsAt (c : Cell Γ) (U : Sets Γ.row.T Γ.row.f) : c.Ans := T (L.group U) c
def piecesAt (x : Masked Γ) (U : Sets Γ.row.T Γ.row.f) : ℤ := Masks.read (x.size + 43) (Masks.fill (cellsAt T L (.piece x) U)) 0
def bitsAt (pid : Dig) (b k : Serial) (p : Place Γ) (l : Fin 13) := cellsAt T L (.bit pid b k p l)
def masksAt (n : Name Γ) (p : Place Γ) : Shared (Sets Γ.row.T Γ.row.f → ℤ) :=
  ⟨fun t => piecesAt T L (.kappa n.pid (turnOf p n.b) n.i t), fun e => piecesAt T L (.leaf n.pid n.b n.i e),
    fun e => piecesAt T L (.later n.ct n.k n.i e), fun l U => (bitsAt T L n.pid n.b n.k p l U).toNat⟩
def foldsAt (n : Name Γ) (m : Option (Fin 9 × Bool)) := cellsAt T L (.elem (.fold n.ct n.k n.i m))
/-- The integers behind a proof. -/
def Item.values (x : Item Γ) : Shared ℤ := Relation.values x.p (masksAt T L x.name x.p) ⟨x.κ, x.π.leaf, x.π.later⟩
/-- The check value of a proof, where `read` reads a shared value from its pieces and `s` holds the entries so read. -/
def Item.check (x : Item Γ) (read : (Sets Γ.row.T Γ.row.f → F) → F) (s : Shared F) : F :=
  let μ m := read (without x.p (foldsAt T L x.name m))
  Folding.point 9 x.π.pairs x.coins.s x.π.last x.coins.γ (levels μ) (claim (Γ := Γ) x.P s (μ none) x.coins.w)
/-- Its value, and the point of place `j`. -/
def Item.delta (x : Item Γ) : F := x.check T L value ((x.values T L).map Int.cast)
def Item.pointAt (x : Item Γ) (j : Place Γ) : F := x.check T L (Γ.places.point · j)
  (Relation.points Γ.places x.p (masksAt T L x.name x.p) ⟨x.κ, x.π.leaf, x.π.later⟩ j)
/-- The weighted check values of the cheaters' proofs sum to zero. -/
def Scene.Clears (C : Finset (Party Γ)) (s : Scene Γ) : Prop := ∑ p with L.S (s.item p).p ∈ C, s.γ p * (s.item p).delta T L = 0
/-- The values `(κ, a, u)` behind what place `p` fixed. -/
def early (pid : Dig) (b : Serial) (p : Place Γ) (x : Fixed) : Option Early := x.map fun x =>
  ⟨fun t => x.1 t - value (without p (piecesAt T L (.kappa pid (turnOf p b) (L.S p) t))),
    fun e => x.2 e + e.centre - value (without p (piecesAt T L (.leaf pid b (L.S p) e)))⟩
end Tapes

/-! ## The rules -/
namespace Ledger
variable (C : Finset (Party Γ)) (T : Tapes Γ) (l : Ledger Γ)
/-- Place `j` of the pool is honest, and active in block `b`. -/
def Acts (pid : Dig) (b : Serial) (j : Place Γ) (P : Layout Γ → Prop) : Prop :=
  ∃ L ∈ l.layout pid, L.S j ∉ C ∧ b < L.blocks ∧ Γ.Active b j ∧ P L
/-- What a view that releases must meet: the content was closed on a message with the pick `c` of attempt `k`, the listed scores
pass the window, and each cheater's proof has its lengths, stands on what it fixed and on its string of the toss, and is true. -/
def Releasable (pick : Dig → Serial → Serial → Option Challenge) (pid : Dig) (b : Serial) (L : Layout Γ) (s : Scene Γ) : Prop :=
  (∃ j y, l.Has (.opens s.ct j (some y))) ∧ (∀ p, pick pid b s.k = some (s.item p).P.c) ∧
  (∃ d ∈ l.got (.coins pid), Γ.row.InWindow (Coin.total (d b s.k) univ fun p => (s.item p).P.sent)) ∧
  ∃ y ∈ l.tossed pid b s.k, ∀ p, let x := s.item p; L.S x.p ∈ C →
    y.1 x.p = some (x.κ, x.π.leaf) ∧ (⟨x.κ, x.π.leaf, x.π.later⟩ : Sent).Lengths Γ.row ∧ ¬ Γ.tw.void (y.2 (L.S x.p)) ∧
    x.P = publicOf x.P.c (y.2 (L.S x.p)) x.P.sent ∧ HoldsMod Γ.row x.P (x.values T L)
/-- The rules. Here `pick` gives the pick of each attempt that was steered. The rules read the tapes of groups with a corrupt
member only. -/
def Allows (pick : Dig → Serial → Serial → Option Challenge) : Inner Γ → Prop
  | .read G _ => ¬ Disjoint G C
  | .pool pid _ => l.layout pid = none
  | .coins pid => l.layout pid ≠ none
  | .kappa pid n j => ¬ l.Has (.kappa pid n j) ∧ ∃ L ∈ l.layout pid, L.S j ∉ C ∧ L.Uses n ∧ Γ.Active n j
  | .leaf pid b k j => ¬ l.Has (.leaf pid b k j) ∧ l.Acts C pid b j (k < ·.size)
  | .list lst pid => l.listed lst = none ∧ l.layout pid ≠ none
  | .point lst j => ∃ pid ∈ l.listed lst, (∃ L ∈ l.layout pid, L.S j ∉ C) ∧ ∀ x, l.listed x = some pid → ¬ l.Has (.point x j)
  | .toss pid b k _ => l.tossed pid b k = none ∧ (∃ L ∈ l.layout pid, b < L.blocks ∧ k < L.size) ∧ ∀ j, ¬ l.Opened pid b j
  | .commit pid b j => ¬ l.Has (.commit pid b j) ∧ l.Acts C pid b j fun L => ∀ k < L.size, l.Has (.leaf pid b k j)
  | .cells pid b k j _ => l.twist pid b k j = none ∧ l.Has (.commit pid b j) ∧ l.Acts C pid b j (k < ·.size)
  | .content ct pid b => l.place ct = none ∧ ∃ L ∈ l.layout pid, b < L.blocks
  | .bind ct j => ∃ y ∈ l.place ct, y.2.2.S j ∉ C ∧ ∀ x, l.place x = some y → ¬ l.Has (.bind x j)
  | .gate ct j i => ¬ l.Has (.gate ct j i) ∧ l.Has (.bind ct j) ∧
      ∃ y ∈ l.place ct, ¬ Γ.Active y.2.1 j ∧ i ∈ Γ.keepers y.2.1 ∧ y.2.2.S i ∉ C
  | .reply ct j _ => (∀ x, ¬ l.Has (.reply ct j x)) ∧ l.Has (.bind ct j) ∧
      ∃ y ∈ l.place ct, Γ.Active y.2.1 j ∧ (∀ k < y.2.2.size, l.twist y.1 y.2.1 k j ≠ none) ∧ l.Has (.commit y.1 y.2.1 j)
  | .opens ct j last => (∃ x, l.Has (.reply ct j x)) ∧ ∃ y ∈ l.place ct, ¬ l.Opened y.1 y.2.1 j ∧
      (j ∈ Γ.keepers y.2.1 → ∀ p, y.2.2.S p ∉ C → ¬ Γ.Active y.2.1 p → l.Has (.gate ct p j)) ∧
      (last.isSome → (∀ k < y.2.2.size, l.tossed y.1 y.2.1 k ≠ none) ∧ ∀ p, y.2.2.S p ∉ C →
        l.Has (.bind ct p) ∧ (Γ.Active y.2.1 p → p ≠ j → l.Opened y.1 y.2.1 p))
  | .score pid b k j c => l.scored pid b k j = none ∧ l.Has (.coins pid) ∧ l.Opened pid b j ∧ JointTest.Fit c ∧
      ∃ w ∈ l.twist pid b k j, ¬ Γ.tw.void w
  | .prove ct k j => (∀ k', ¬ l.Has (.prove ct k' j)) ∧ l.Has (.bind ct j) ∧
      ∃ y ∈ l.place ct, l.scored y.1 y.2.1 k j ≠ none ∧ l.Has (.kappa y.1 (turnOf j y.2.1) j)
  | .weights ct j _ => l.proved ct j ≠ none ∧ l.weighed ct j = none
  | .coin ct j s => l.weighed ct j ≠ none ∧ (l.folded ct j).length < 9 ∧ s ≠ 0 ∧ s ≠ 1
  | .view vw s => l.scene vw = none ∧ ∃ y ∈ l.place s.ct, s.k < y.2.2.size ∧ ∀ p, let x := s.item p
      x.p = Γ.seat x.p y.2.1 p ∧ ∃ c, x.name = ⟨y.1, y.2.1, y.2.2.S x.p, s.ct, s.k, c⟩
  | .respond vw j => ∃ s ∈ l.scene vw, (∀ x, ∀ s' ∈ l.scene x, s'.ct = s.ct → ¬ l.Has (.respond x j)) ∧
      ∃ y ∈ l.place s.ct, ∃ p, (s.item p).p = j ∧ l.Own y.1 y.2.1 s.ct s.k j (s.item p)
  | .part vw j p => ¬ l.Has (.part vw j p) ∧ Keeps p ∧ ∃ s ∈ l.scene vw, l.Has (.bind s.ct j) ∧
      ∃ y ∈ l.place s.ct, (Γ.Active y.2.1 j → l.Has (.respond vw j)) ∧
        (l.Closes C y.2.2 vw j p → s.Clears T y.2.2 C → l.Releasable C T pick y.1 y.2.1 y.2.2 s)
  | .tryLeaf .. | .tryTurn .. | .trySd .. | .tryGate .. | .tryKey .. => True
end Ledger

/-! ## Known terms -/
section Known
variable (C : Finset (Party Γ)) (T : Tapes Γ) (L : Layout Γ)
/-- The cell `c` on the tapes of pairs. -/
def pairAt (c : Cell Γ) (l l' : Place Γ) : c.Ans := T {L.S l, L.S l'} c
/-- The part that the rules give to place `l` toward the keeper `i`. -/
def Scene.partAt (s : Scene Γ) (vw : Dig) (i l : Place Γ) : F :=
  Seeds.part Γ.places i (cellsAt T L (.elem (.key vw (L.S i)))) (cellsAt T L (.elem (.blind vw (L.S i))))
    (pairAt T L (.elem (.pad vw (L.S i)))) l (Folding.total s.γ fun p => (s.item p).pointAt T L l)
/-- The key of the keeper `i`. -/
def keyAt (vw : Dig) (i : Place Γ) : F := value (without i (cellsAt T L (.elem (.key vw (L.S i)))))
/-- The hidden set whose piece is kept in each mask of `j`. -/
def Layout.kept (j : Place Γ) (U : Sets Γ.row.T Γ.row.f) : Prop :=
  U.1 = epsilon fun V => #V = Γ.row.f ∧ Seeds.within L.S.toEmbedding C ⊆ V ∧ j ∉ V
/-- The sum of all pieces of a value known to `j` but the kept one. -/
def others (j : Place Γ) (r : Sets Γ.row.T Γ.row.f → ℤ) : ℤ := value (without j fun U => if L.kept C j U then 0 else r U)
end Known

/-- Values for the cells of groups with no corrupt member, by the set or the pair of places in a layout. -/
abbrev Hid (Γ : Family) := (c : Cell Γ) → Sets Γ.row.T Γ.row.f ⊕ Place Γ × Place Γ → c.Ans
/-- The tapes as a pool with the layout `L` reads them, where groups with no corrupt member read `H`. A pair is named by its lower
place first. -/
def merge (C : Finset (Party Γ)) (L : Layout Γ) (T : Tapes Γ) (H : Hid Γ) : Tapes Γ := fun G c =>
  if ¬ Disjoint G C then T G c
  else if e : ∃ U, G = L.group U then H c (.inl e.choose)
  else if e : ∃ p : Place Γ × Place Γ, p.1 < p.2 ∧ G = {L.S p.1, L.S p.2} then H c (.inr e.choose) else T G c

/-! ## The simulator -/
/-- The state of the simulator: its own tapes, its values for honest groups, the number of the first attempt of each pool, the next free number, the picks, and
the keys and locks of released views. -/
structure Sim (Γ : Family) where
  (tapes : Tapes Γ) (hid : Hid Γ) (first : Dig → ℕ := 0) (next : ℕ := 0) (pick : Dig → Serial → Serial → Option Challenge := fun _ _ _ => none)
  (key : Dig → Party Γ → Option F := fun _ _ => none) (lock : Dig → Option (Place Γ → Vec 5 Fq) := fun _ => none)

def Sim.at (s : Sim Γ) (C : Finset (Party Γ)) (L : Layout Γ) : Tapes Γ := merge C L s.tapes s.hid

section Fake
variable (C : Finset (Party Γ)) (h : Handed Γ) (some' : 0 < Γ.row.active) (o : h.Open) (key : KeyOnly.Public)
/-- A program that calls FIPS 204's hash and the game on attempts. -/
abbrev Below := Common.Prog (Bytes ⊕ (test Γ C h some').Call) (Two (fun _ => Out) (test Γ C h some').Reply)
variable {C h some'}
/-- A call on attempt `k` of block `b`, which is started first. -/
def onAttempt (s : Sim Γ) (L : Layout Γ) (pid : Dig) (b k : Serial) (x : (test Γ C h some').Act) : Below C h some' x.Reply :=
  let n := s.first pid + b * L.size + k
  if e : #(L.team b) = Γ.row.active then do
    let _ ← call (R := Two _ (test Γ C h some').Reply) (.inr (.inr (n, .start ⟨_, e⟩)))
    call (R := Two _ (test Γ C h some').Reply) (.inr (.inr (n, x)))
  else pure x.refuse
/-- A masked value with a draw from the majorant in place of the entry and the kept piece. -/
def blank (C : Finset (Party Γ)) (T : Tapes Γ) (L : Layout Γ) (j : Place Γ) (x : Masked Γ) : PMF ℤ :=
  (others C L j (piecesAt T L x) + ·) <$> Masks.bar (x.size + 43)
/-- The locks of a released view: uniform, apart from the lock of one honest keeper, which the released sum sets. -/
def release (s : Sim Γ) (l : Ledger Γ) (L : Layout Γ) (pid : Dig) (b : Serial) (vw : Dig) (x : Scene Γ) :
    Below C h some' (Place Γ → Vec 5 Fq) := do
  let c := (s.pick pid b x.k).getD 0; let H := (Γ.actives b).filter (L.S · ∉ C)
  let z ← onAttempt s L pid b x.k (.release fun i => ∑ p with L.S (x.item p).p = i, ((x.item p).values s.tapes L).score (x.item p).P)
  let v := modq (z.getD 0).1 + if e : #(L.team b) = Γ.row.active then scale c (h.shares o ⟨_, e⟩) else 0
  let u ← sample (unif (Place Γ → Vec 5 Fq)); let K := (Γ.keepers b).filter (L.S · ∉ C)
  pure fun i => if K.min = i then ∑ j ∈ H, ((l.got (.respond vw j)).getD 0 -
      Seeds.pads (Γ.actives b \ H) (pairAt s.tapes L (.mask vw)) j) - v - ∑ j ∈ K.erase i, u j else u i
/-- How the simulator answers an allowed call. -/
def fake (l : Ledger Γ) : (x : Inner Γ) → Sim Γ → Below C h some' (x.Ans × Sim Γ)
  | .read G c, s => pure (s.tapes G c, s)
  | .pool pid L, s => pure ((), { s with first := update s.first pid s.next, next := s.next + L.blocks * L.size })
  | .coins pid, s => (·, s) <$> (l.got (.coins pid)).elim ((fun d b k =>
      if ∃ L ∈ l.layout pid, b < L.blocks ∧ k < L.size then d b k else 0) <$> sample (unif Coins)) pure
  | .kappa pid n j, s => (·, s) <$> (l.layout pid).elim (pure 0) fun L =>
      every fun t => sample (blank C (s.at C L) L j (.kappa pid n (L.S j) t))
  | .point lst j, s => pure ((((l.listed lst).bind l.layout).elim (0, none) fun L =>
      let r := cellsAt (s.at C L) L (.elem (.toss lst))
      (Γ.places.point r j, if j ∉ L.star C then some (Seeds.coeffs Γ.places r) else none)), s)
  | .toss pid b k x, s => (·, s) <$> (l.layout pid).elim (pure (Classical.arbitrary _)) fun L =>
      (·.getD (Classical.arbitrary _)) <$> onAttempt s L pid b k (.toss fun i =>
        if e : ∃ p, L.S p = i then early s.tapes L pid b e.choose (x e.choose) else none)
  | .opens ct j last, s => (l.place ct).elim (pure (0, s)) fun (pid, b, L) => do
    let sd := (l.findSome? fun | ⟨.reply c j' x, a⟩ => if (c, j') = (ct, j) then some (a - x) else none | _ => none).getD 0 -
      ∑ p, (l.got (.gate ct p j)).elim 0 (·.2)
    let r ← below L.size (0, none) fun k => (l.twist pid b k j).elim (pure (0, none)) fun w => do
      let x := JointTest.cells ((← last.elim (onAttempt s L pid b k (.draw (L.S j) w)) fun y =>
        onAttempt s L pid b k (.last (L.S j) w y.1 (y.2 k))).getD 0)
      let c ← last.elim (pure none) fun y => (do steer Γ.rules key (← digest call key.pk y.1) (x + y.2 k)).via fun z =>
        call (R := Two _ (test Γ C h some').Reply) (.inl z)
      pure ((l.got (.cells pid b k j w)).getD 0 - x, c.map (·.c))
    pure ((sd, fun k => (r k).1), if last.isSome then { s with pick := update s.pick pid (update (s.pick pid) b fun k => (r k).2) } else s)
  | .score pid b k j c, s => (·, s) <$> (l.layout pid).elim (pure 0) fun L => do
    (← onAttempt s L pid b k (.score (L.S j) c)).elim (sample (unif _)) fun v =>
      pure (v - (l.got (.coins pid)).elim 0 (· b k) + ∑ p ∈ Γ.actives b,
        if L.S p ∈ C then (Coin.mask p (bitsAt s.tapes L pid b k p) : Score) else -(l.scored pid b k p).elim 0 (·.2))
  | .prove ct k j, s => (·, s) <$> (l.place ct).elim (pure none) fun (pid, b, L) => do
    let salt ← sample (unif Salt); let x ← every fun e => sample (blank C (s.at C L) L j (.leaf pid b (L.S j) e))
    let y ← every fun e => (· + match e with
      | .half n => others C L j (fun U => (bitsAt (s.at C L) L pid b k j n U).toNat) / 2
      | _ => 0) <$> sample (blank C (s.at C L) L j (.later ct k (L.S j) e))
    pure (if (⟨(l.got (.kappa pid (turnOf j b) j)).getD 0, x, y⟩ : Sent).Lengths Γ.row then some (salt, x, y) else none)
  | .coin ct j _, s => (·, s) <$> if (l.folded ct j).length < 8 then .inl <$> sample (unif _) else .inr <$> sample (unif _)
  | .part vw j p, s => ((l.scene vw).bind fun x => (l.place x.ct).map (x, ·)).elim (pure (0, s)) fun (x, pid, b, L) =>
    if l.Closes C L vw j p ∧ x.Clears s.tapes L C then do
      let i := Γ.seat j b p
      let ξ ← if L.S i ∈ C then pure (keyAt s.tapes L vw i) else sample (unif F)
      let u ← (s.lock vw).elim (release o s l L pid b vw x) pure
      pure (ξ - ∑ q, if L.S q ∈ C then x.partAt s.tapes L vw i q else (l.got (.part vw q p)).getD 0,
        { s with
          key := if L.S i ∈ C then s.key else update s.key vw (update (s.key vw) (L.S i) (some ξ))
          lock := update s.lock vw (some u) })
    else (·, s) <$> sample (unif F)
  | .tryKey vw i x, s => pure (if s.key vw i = some x then ((l.scene vw).bind (l.place ·.ct)).bind fun y =>
      (s.lock vw).bind fun u => if e : ∃ p, y.2.2.S p = i then some (u e.choose) else none else none, s)
  | .cells .., s | .gate .., s | .reply .., s | .weights .., s | .respond .., s => (·, s) <$> sample (unif _)
  | .leaf .., s | .tryLeaf .., s | .list .., s | .tryTurn .., s | .commit .., s | .trySd .., s | .content .., s | .bind .., s
  | .tryGate .., s | .view .., s => pure ((), s)
end Fake

/-! ## Runs -/
/-- A program that calls FIPS 204's hash and the inner game. -/
abbrev Outer (Γ : Family) := Common.Prog (Bytes ⊕ Inner Γ) (Two (fun _ => Out) Inner.Ans)
/-- Answers the calls of such a program: the hash by `hash`, and an allowed call by `host`. The state holds the ledger and the flag
for a foul. The rules read the tapes and picks that `look` finds in the state of the host. -/
def guarded {Q σ : Type} {R : Q → Type} (C : Finset (Party Γ)) (hash : Bytes → Common.Prog Q R Out)
    (look : σ → Tapes Γ × (Dig → Serial → Serial → Option Challenge))
    (host : Ledger Γ → (x : Inner Γ) → σ → Common.Prog Q R (x.Ans × σ)) :
    (x : Bytes ⊕ Inner Γ) → Ledger Γ × Prop × σ → Common.Prog Q R (Two (fun _ => Out) Inner.Ans x × Ledger Γ × Prop × σ)
  | .inl y, s => (·, s) <$> hash y
  | .inr x, (l, foul, s) => if l.Allows C (look s).1 (look s).2 x then
      (fun a => (a.1, ⟨x, a.1⟩ :: l, foul, a.2)) <$> host l x s else pure (Classical.arbitrary _, l, True, s)
/-- The player of the game on attempts that runs `D` beside the simulator. -/
def simulated {α : Type} (C : Finset (Party Γ)) (h : Handed Γ) (some' : 0 < Γ.row.active)
    (D : h.Open → KeyOnly.Public → Outer Γ α) : (test Γ C h some').Player α := fun o => do
  let key ← call (R := Two _ (test Γ C h some').Reply) (.inr (.inl ()))
  let T ← sample (unif (Tapes Γ)); let H ← sample (unif (Hid Γ))
  Prod.fst <$> (D o key).serve (guarded C (fun y => call (R := Two _ (test Γ C h some').Reply) (.inl y))
    (fun s => (s.tapes, s.pick)) (fake o key)) ([], False, { tapes := T, hid := H })
end Pingo
