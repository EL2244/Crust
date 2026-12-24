import Graupel.Adaptive.Keygen.Statement.ManyRounds
import Graupel.Adaptive.Keygen.Statement.RoundsKeyed
/-! # Many key generations on real messages under adaptive corruption: the tags and streams under keys

The game of ManyRounds, with the keys and the oracle of RoundsKeyed. The first reply of a run names the keys that the party holds in
this run, and the session of the run reads its streams under these keys. A fall shows the keys of the party. The four keys of the
coins of a party serve all its sessions, on inputs that name the session or its digest. The term for collisions has content only on
a one-to-one encoding of all fields of each reply. The specified digest skips some, and two calls then put the term at 1. The search
for keys grows with the m + 1 keys of a pair. The cap Q of ManyRounds stays here, and Uncapped removes it. Tags are
not public here, and the other differences and limits of RoundsKeyed, Keyed and ManyRounds hold. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.SessionsKeyed
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Links (Lines Coins)
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Program (layout rules draw)
open MoulinUnaided.EngineWire
open Net (Seat Base rivals)
open Rounds (Joint Nonces)
open ManyRounds (Move)
open Keyed (pairOf)
open RoundsKeyed (Naming joint Echoing Spot hashed between label Inner Cell under up Book proper Own Reads Hashed searches)
set_option exponentiation.threshold 512
variable (T : ℕ) {N : ℕ} (J : Joint N) (m : ℕ) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n Q : ℕ)

/-! ## The body of ManyRounds.forge, beside a second family of calls -/
abbrev Stage := (ManyRounds.Desk (joint J m) × ManyRounds.Halls (N := N) (ManyRounds.Stage T (joint J m) F)) × Tosses.State ((joint J m).plan ∅)
def Stage.start : Stage T J m F := ((.start _, default, [], []), .init _)
def inner (s : Crs (Base N)) (x : Move T (joint J m) F) (u : Stage T J m F) : Prog (Inner J m) (Inner.Ans J m) (x.Ans × Stage T J m F) :=
  (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$> ((ManyRounds.ownMoves T _ F n s x u.1.1).serve (ManyRounds.below T _ loads F Q) u.1.2).serve
    (fun | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)) u.2
def played {Z : Type} {V : Z → Type} (A : Crs (Base N) → Prog (Move T (joint J m) F ⊕ Z) (Two (Move.Ans T _ F) V) (Nonces N × Forgery types)) :
    Prog (Inner J m ⊕ Z) (Two (Inner.Ans J m) V) Prop := do
  let s ← Moulin.Engine.draws Moulin.Engine.crs
  let r ← (A s).serve (fun | .inl x, u => up J m (inner T J m loads F n Q s x u) | .inr z, u => (·, u) <$> call (Sum.inr z)) (.start T J m F)
  up J m ((ManyRounds.won T _ F c r.1 r.2.1.2).via fun z => call (Sum.inl z))

/-! ## The game -/
/-- A move of ManyRounds but for looks and falls, a fall, and the calls of the oracle on keys. -/
inductive Call
  | move (x : Move T (joint J m) F) | fall (j : Party) | pair (k : Key) (x : Keygen.Links.Input J.late.Name J.late.Hist)
  | own (k : Digest) (d : (joint J m).late.Drawn J.late.Hist) | tag (k : Key) (y : Echoing N (Net.Digest N))
abbrev Shown := List (RoundsKeyed.Shown J m (E := E))
abbrev Call.Ans : Call T J m F → Type
  | move x => x.Ans | fall _ => Option (Shown J m (E := E) × (Party → Fin (m + 1) → Key) × (Fin 4 → Digest))
  | pair .. => Lines | own .. => Coins | tag .. => Key
abbrev Adversary := Crs (Base N) → Prog (Call T J m F) (Call.Ans T J m F) (Nonces N × Forgery types)
variable {m} in
/-- The names in the first reply of the run of party i that the session s lists. -/
def holding (b : Book (N := N) m) (s : Nonces N) (i : Party) : Party → Naming m :=
  if l : i.val < N then ((s ⟨i, l⟩).getLeft?.bind (b.named ⟨i, l⟩)).getD default else default
variable {T J m F} in
/-- The moves of ManyRounds, where form gives the names of a first reply. The order to begin round 23 marks the keys of the coordinator. -/
def moving {X : Type} {R : X → Type} (game : (x : Move T (joint J m) F) → Prog X R x.Ans)
    (form : Seat N → (Party → Naming m) → Party → Naming m) : (x : Move T (joint J m) F) → Book (N := N) m → Prog X R (x.Ans × Book (N := N) m)
  | .early (.look _), b | .within _ (.look _), b | .fall _, b => pure (none, b)
  | .within s (.order i (.begin x y z _)), b =>
      (·, b) <$> game (.within s (.order i (.begin x y z fun j => if (holding b s i j).isRight then 1 else 0)))
  | .early (.reply j i r x t names), b => let names := form j names
      (fun y => (y, if y.join.isSome ∧ b.named j i = none then { b with named := update b.named j (update (b.named j) i names) } else b)) <$>
        game (.early (.reply j i r x t names))
  | x, b => (·, b) <$> game x
variable {T J m F} in
/-- Answers by the moves of ManyRounds. The last three functions answer the calls of the oracle. -/
def passing {X : Type} {R : X → Type} (K : RoundsKeyed.Keys m) (game : (x : Move T (joint J m) F) → Prog X R x.Ans)
    (pair : Finset Party → Key → Keygen.Links.Input J.late.Name J.late.Hist → Prog X R Lines)
    (own : Finset Party → Digest → (joint J m).late.Drawn J.late.Hist → Prog X R Coins)
    (tag : Finset Party → Key → Echoing N (Net.Digest N) → Prog X R Key) : (x : Call T J m F) → Book (N := N) m → Prog X R (x.Ans × Book (N := N) m)
  | .move x, b => moving game (fun j => proper K b.fallen j.party) x b
  | .fall j, b => (·.elim (none, b) fun y => (some (y, fun i => K.1 (min i j, max i j), K.2 j), { b with fallen := insert j b.fallen })) <$>
      game (.fall j)
  | .pair k x, b => (·, b) <$> if x.1 = x.2.1 then pure 0 else pair b.fallen k x
  | .own k d, b => (·, b) <$> own b.fallen k d
  | .tag k y, b => (·, b) <$> if y.2.1 = y.2.2.1 then pure 0 else tag b.fallen k y
/-- **The chance that A forges under keys.** -/
def forge (A : Adversary T J m F) : ℝ := (Env.random Cell.law).Pr do
  let K ← sample (unif (RoundsKeyed.Keys m))
  (played T J m loads F c n Q fun s => Prod.fst <$> (A s).serve (passing K (fun x => call (Sum.inl x))
    (fun _ k x => call (Sum.inr (Sum.inl (Sum.inl (k, J.late.hashed x))))) (fun _ k d => call (Sum.inr (Sum.inl (Sum.inr (k, (label J m d).2)))))
    fun _ k y => call (Sum.inr (Sum.inr (k, hashed J y)))) (.start m)).via (under J m K)

/-! ## The reduction and the solver -/
/-- The adversary of ManyRounds for the keys K, as in RoundsKeyed. A look needs no session. -/
def looking (K : RoundsKeyed.Keys m) (A : Adversary T J m F) (s : Crs (Base N)) :
    Prog (Move T (joint J m) F ⊕ Own) (Two (Move.Ans T _ F) fun _ => Coins) (Nonces N × Forgery types) :=
  let name (C : Finset Party) (p : Party × Party) (k : Key) : Naming m :=
    if e : (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, K.1 p b = k then .inl e.2.choose else .inr k
  Prod.fst <$> (A s).serve (passing K (fun x => call (Sum.inl x))
    (fun C k x => let p := pairOf x; let a := name C p k
      (fun y : Option (Option Lines) => y.join.getD 0) <$>
        call (Sum.inl (Move.within (J := joint J m) default (.look (.inl ((a, if a.isLeft then p else p.swap), x))))))
    (fun C k d => let l := label J m d; if l.2.1 ∈ C ∧ K.2 l.2.1 l.1 = k then (fun y : Option (Option Coins) => y.join.getD 0) <$>
      call (Sum.inl (Move.within (J := joint J m) default (.look (.inr d)))) else call (Sum.inr (k, l.2)))
    fun C k y => (fun y : Option (Option Key) => y.join.getD 0) <$> call (Sum.inl (Move.early (J := joint J m)
      (.look ((name C (between y) k, min y.2.1 y.2.2.1, max y.2.1 y.2.2.1), y))))) (.start m)
def unkeyed (A : Adversary T J m F) : ManyRounds.Adversary T (joint J m) F := fun s => do
  aside (fun _ => unif Coins) (looking T J m F (← sample (unif (RoundsKeyed.Keys m))) A s)
/-- The solver against the hash, as in RoundsKeyed. -/
def toHash (A : Adversary T J m F) : Prog Empty Nothing (Hashed J × Hashed J) := do
  let K ← sample (unif (RoundsKeyed.Keys m))
  let (_, t) ← ((played T J m loads F c n Q (looking T J m F K A)).via fun z => call (Sum.inr z)).serve
    (keeps (laws (laws (Wire.Cell.law _) fun _ => unif Key) fun _ => unif Coins)) fun _ => none
  let Met (d : J.late.Hist) := ∃ z, t (.inl z) ≠ none ∧ Reads d z
  pure (if e : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ J.late.digest p.1 = J.late.digest p.2 then
    Channels.parting J.late.hash e.choose.1.1 e.choose.2.1 e.choose.1.2 e.choose.2.2 else (.inl default, .inl default))

/-! ## The claims -/
variable {T J m F} in
/-- The marks of ManyRounds.Counted: calls of oracles and streams, calls of G, later moves, and orders to runs together with looks at openings. -/
def marks : Move T (joint J m) F → Fin 4 → Bool
  | x, 0 => match x with | .within _ x => Wire.isOracle _ T N F (.inl x) | _ => false
  | x, 1 => match x with | .within _ (.hash _) | .early (.hash _) => true | _ => false
  | x, 2 => match x with | .within _ x => Wire.isMessage _ T N F (.inl x) | .fall _ | .pass .. => true | _ => false
  | x, 3 => match x with | .early (.begin ..) | .early (.reply ..) | .early (.opening ..) => true | _ => false
/-- These counts, where a fall is a later move, and qF calls of the oracle on keys. -/
structure Counted (A : Adversary T J m F) (qH q qF M m' : ℕ) : Prop where
  moves : ∀ k s, Law.Calls (fun | .move x => marks x k | .fall _ => k = 2 | _ => false) (A s) (![qH, q, M, m'] k)
  keyed : ∀ s, Law.Calls (fun | .pair .. | .own .. | .tag .. => true | _ => false) (A s) qF
def keyTerms (A : Adversary T J m F) (qF : ℕ) : ℝ := searches m qF +
  Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (J.late.hash y)) (toHash T J m loads F c n Q A)
def Always (p : ∀ T N (J : Joint N) m (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) (_ _ : ℕ),
    Adversary T J m F → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ T N J m loads E F c n Q A qH q qF M m', N ≤ 128 → Counted T J m F A qH q qF M m' → p T N J m loads E F c n Q A qH q qF M m'
/-- **Under keys**, with no factor for the number of parties or sessions. -/
def Hides : Prop := Always fun T _ J m loads _ F c n Q A _ _ qF _ _ =>
  forge T J m loads F c n Q A ≤ ManyRounds.forge T (joint J m) loads F c n Q (unkeyed T J m F A) + keyTerms T J m loads F c n Q A qF
/-- The adversary of ManyRounds keeps the counts. -/
def Costs : Prop := Always fun T _ J m _ _ F _ _ _ A qH q _ M m' => ManyRounds.Counted T (joint J m) F (unkeyed T J m F A) qH q M m'
/-- The bound of ManyRounds.Holds for the adversary X of ManyRounds. -/
def total (b : Net.Bound) (ε : ℝ) (X : ManyRounds.Adversary T J F) (qH q M m' : ℕ) : ℝ := ∑ h : Seat N with h.val < T,
  let ρ := rules N N (rivals N h) 0 n; let P := (draw (ManyRounds.after T J loads F c Q h) N N (rivals N h) 0).after layout
  let B := ManyRounds.cell T J loads F c n Q h X
  Rounds.tosses q m' + P.trapdoorTerms ρ B + Moulin.Engine.soundnessError n + Moulin.Engine.factor n * (P.hidingTerms ρ B + ∑ g ∈ range Q,
    (Keygen.Links.guesses (q + 128 * M) M + checks (qH + 16390 * M) +
      price (b T N F c ε (ManyRounds.forger T J loads F c n Q h g X) (qH + 16390 * M) (M + 1))))
end Graupel.Adaptive.Keygen.SessionsKeyed
