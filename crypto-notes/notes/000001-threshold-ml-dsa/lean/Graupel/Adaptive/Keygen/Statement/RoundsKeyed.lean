import Graupel.Adaptive.Keygen.Statement.Keyed
import Graupel.Adaptive.Keygen.Statement.Rounds
/-! # All rounds on real messages under adaptive corruption: the tags and streams under keys

The game of Rounds, where each tag of rounds 0 to 22 and each secret stream of the later rounds is the value of one random oracle on a
key and the hashed input. The adversary calls this oracle, and a fall shows the keys of the party. A pair has m + 1 uniform keys, and
the first reply of a run names the one that the party holds with each peer. So two parties may hold one key or unlike keys, in each
run anew. For a peer that has fallen the coordinator may name any key. Each party has four uniform keys for its coins.

*Differences.* Those of Keyed hold here: a call of the oracle names its input before the hash, an input for coins names the party
and, but for the coin key, the session, and the key of the errors is not derived. The coins of rounds 0 to 22, the pieces of tosses and the four keys do not
come from hk. A call may hit each of the m + 1 keys of a pair, where the proof of Lemma 4 in proofs/adaptive-graupel.md ties a key to its session and counts two. The keys of
pairs are ideal in this file, and Made makes them from a KEM.

*Terms and work.* The term for collisions has content only on a one-to-one encoding of all four fields of each reply of rounds 0 to
22. The specified digest skips some, and two calls then put the term at 1. No claim here ties m to n, and Made takes m = 2 n. A party with n starts needs
2 n + 1 keys for a pair, so one start costs 2 ^ (-126.4) at 2 ^ 128 calls, and 2 ^ 20 starts cost 2 ^ (-107), more than the other
terms at T = 2, where Theorem B of that file has 2 ^ (-126). At 2 ^ 21 keys the term passes 1 from 2 ^ 235 calls on. As written, the layer draws
2 ^ 40 bytes of keys and scans them, up to 2 ^ 149 steps, and toHash takes about 2 ^ 256 steps (all computed). So the terms have
content only for solvers that index their tables. Work is not counted. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo)
open Graupel.Keygen.Links (Tools Lines Coins CoinInput guesses)
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Program (layout rules draw)
open MoulinUnaided.EngineWire
open Net (Seat Base rivals)
open Rounds (Joint Move Front Message Tag)
open Keyed (pairOf)
set_option exponentiation.threshold 512
variable (T : ℕ) {N : ℕ} (J : Joint N) (m : ℕ) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)

/-! ## Keys and the oracle -/
/-- A name picks one of the keys of a pair, or it is a key of the coordinator. -/
def Naming : Type := Fin (m + 1) ⊕ Key
instance : Inhabited (Naming m) := ⟨.inl 0⟩
@[reducible] def joint : Joint N := { J with KeyName := Naming m, neK := inferInstance }
abbrev Keys := (Party × Party → Fin (m + 1) → Key) × (Party → Fin 4 → Digest)
/-- The input of a tag: the echo, the sender, the receiver, the replies D and the listed value. -/
abbrev Echoing (N : ℕ) (D : Type) := Echo × Seat N × Seat N × D × List ℕ
/-- The oracle on keys: streams of pairs, coins and tags. -/
abbrev Spot (N : ℕ) := Keyed.Spot ⊕ Key × Echoing N Digest
abbrev Spot.Ans : Spot N → Type := Two Keyed.Spot.Ans fun _ => Key
/-- The history of the replies d. -/
def history (d : Net.Digest N) : J.late.Hist := (d.getLast?.elim (fun _ => .inr 0) (·.nonces), d.map .inl)
def hashed (y : Echoing N (Net.Digest N)) : Echoing N Digest := (y.1, y.2.1, y.2.2.1, J.late.digest (history J y.2.2.2.1), y.2.2.2.2)
def between {D : Type} (y : Echoing N D) : Party × Party := (min y.2.1.party y.2.2.1.party, max y.2.1.party y.2.2.1.party)
def label : (joint J m).late.Drawn J.late.Hist → Fin 4 × Party × Digest × CoinInput
  | .masks s i => (0, i, J.late.sid s, .masks) | .errors s i d => (1, i, J.late.sid s, .errorKey (J.late.digest d))
  | .opening s i d x => (2, i, J.late.sid s, .opening (J.late.digest d) x) | .coinKey i d x => (3, i, 0, .coinKey (J.late.digest d) x)
/-- The cells of Rounds, and the point of the oracle that each one reads under the keys K. -/
abbrev Inner := Wire.Cell (joint J m).late ⊕ Tag (joint J m)
abbrev Inner.Ans : Inner J m → Type := Two (Wire.Cell.Ans (joint J m).late) fun _ => Key
abbrev Cell (N : ℕ) := Ask ⊕ Wire.Spot ⊕ Spot N
abbrev Cell.Ans : Cell N → Type := Two Ask.Ans (Two (fun _ => Keygen.Links.Vow) Spot.Ans)
def Cell.law : (z : Cell N) → PMF z.Ans := laws (laws Query.law Keygen.Whole.Stream.dist) (laws (fun _ => unif _)
  (laws (laws (fun _ => unif _) fun _ => unif _) fun _ => unif _))
def under (K : Keys m) : (z : Inner J m ⊕ Spot N) → Prog (Cell N) Cell.Ans (Two (Inner.Ans J m) Spot.Ans z)
  | .inl (.inl (.inl z)) => call (Sum.inl z) | .inl (.inl (.inr (.inl x))) => call (Sum.inr (Sum.inl x))
  | .inl (.inl (.inr (.inr (.inl z)))) => call (Sum.inr (Sum.inr (Sum.inl (Sum.inl (z.1.1.elim (K.1 (pairOf z.2)) id, J.late.hashed z.2)))))
  | .inl (.inl (.inr (.inr (.inr d)))) => let l := label J m d; call (Sum.inr (Sum.inr (Sum.inl (Sum.inr (K.2 l.2.1 l.1, l.2)))))
  | .inl (.inr z) => call (Sum.inr (Sum.inr (Sum.inr (z.1.1.elim (K.1 (between z.2)) id, hashed J z.2))))
  | .inr y => call (Sum.inr (Sum.inr y))

/-! ## The body of Rounds.forge, beside a second family of calls -/
abbrev Stage := ((Front (joint J m) × Finset Party) × Wire.Stage (joint J m).late T N F) × Tosses.State ((joint J m).plan ∅)
def Stage.start : Stage T J m F := (((.start _, ∅), false, Keygen.Links.Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅),
  ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, []), .init _)
def inner (s : Crs (Base N)) (x : Move T (joint J m) F) (u : Stage T J m F) : Prog (Inner J m) (Inner.Ans J m) (x.Ans T _ F × Stage T J m F) :=
  (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$> ((Rounds.tracked n (Rounds.own T _ F s) x u.1.1).serve (Rounds.below T _ loads F) u.1.2).serve
    (fun | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)) u.2
def up {Z α : Type} {V : Z → Type} (p : Prog (Inner J m) (Inner.Ans J m) α) : Prog (Inner J m ⊕ Z) (Two (Inner.Ans J m) V) α :=
  p.via fun z => call (R := Two (Inner.Ans J m) V) (.inl z)
def played {Z : Type} {V : Z → Type} (A : Crs (Base N) → Prog (Move T (joint J m) F ⊕ Z) (Two (Move.Ans T _ F) V) (Forgery types)) :
    Prog (Inner J m ⊕ Z) (Two (Inner.Ans J m) V) Prop := do
  let s ← Moulin.Engine.draws Moulin.Engine.crs
  let r ← (A s).serve (fun | .inl x, u => up J m (inner T J m loads F n s x u) | .inr z, u => (·, u) <$> call (Sum.inr z)) (.start T J m F)
  let (_, s, _, g, l) := r.2.1.2
  up J m ((((∃ i, (s i).round = 32) ∧ ·) <$> Wire.onAsk _ (onQuery ((model F T N).forged 4 (c.new T N F l) r.1 g))).via fun z => call (Sum.inl z))

/-! ## The game -/
/-- A move of Rounds but for looks and falls, a fall, and the calls of the oracle on keys. -/
inductive Call
  | move (x : Move T (joint J m) F) | fall (j : Party) | pair (k : Key) (x : Keygen.Links.Input J.late.Name J.late.Hist)
  | own (k : Digest) (d : (joint J m).late.Drawn J.late.Hist) | tag (k : Key) (y : Echoing N (Net.Digest N))
abbrev Shown := Keygen.Links.Seat (joint J m).late × State E × List (State E)
abbrev Call.Ans : Call T J m F → Type
  | move x => x.Ans T _ F | fall _ => Option (Shown J m (E := E) × (Party → Fin (m + 1) → Key) × (Fin 4 → Digest))
  | pair .. => Lines | own .. => Coins | tag .. => Key
abbrev Adversary := Crs (Base N) → Prog (Call T J m F) (Call.Ans T J m F) (Forgery types)
/-- The fallen parties, the names in the first reply of each run, and the names with which each party went on. -/
structure Book where (fallen : Finset Party) (named : Seat N → ℕ → Option (Party → Naming m)) (went : Party → Party → Naming m)
variable {J m} in
/-- Names in their proper form. A key of the coordinator counts only for a fallen peer, and a key of the pair counts as such. -/
def proper (K : Keys m) (C : Finset Party) (i : Party) (names : Party → Naming m) (j : Party) : Naming m :=
  (names j).elim .inl fun k => if j ∉ C then .inl 0 else if e : ∃ b, K.1 (min i j, max i j) b = k then .inl e.choose else .inr k
variable {T J m F} in
/-- The moves of Rounds, where form gives the names of a first reply. The order to begin round 23 marks the keys of the coordinator. -/
def moving {Q : Type} {R : Q → Type} (game : (x : Move T (joint J m) F) → Prog Q R (x.Ans T _ F))
    (form : Seat N → (Party → Naming m) → Party → Naming m) : (x : Move T (joint J m) F) → Book (N := N) m → Prog Q R (x.Ans T _ F × Book (N := N) m)
  | .look _, b | .late (.look _), b | .late (.fall _), b => pure (none, b)
  | .late (.order i (.begin x y z _)), b => (·, b) <$> game (.late (.order i (.begin x y z fun j => if (b.went i j).isRight then 1 else 0)))
  | .reply j i r x t names, b => let names := form j names
      (fun y => (y, if y.isSome ∧ b.named j i = none then { b with named := update b.named j (update (b.named j) i names) } else b)) <$>
        game (.reply j i r x t names)
  | .pass j i t, b => (fun y => (y, if y then { b with went := update b.went j.party ((b.named j i).getD default) } else b)) <$> game (.pass j i t)
  | x, b => (·, b) <$> game x
variable {T J m F} in
/-- Answers by the moves of Rounds. The last three functions answer the calls of the oracle. -/
def passing {Q : Type} {R : Q → Type} (K : Keys m) (game : (x : Move T (joint J m) F) → Prog Q R (x.Ans T _ F))
    (pair : Finset Party → Key → Keygen.Links.Input J.late.Name J.late.Hist → Prog Q R Lines)
    (own : Finset Party → Digest → (joint J m).late.Drawn J.late.Hist → Prog Q R Coins)
    (tag : Finset Party → Key → Echoing N (Net.Digest N) → Prog Q R Key) : (x : Call T J m F) → Book (N := N) m → Prog Q R (x.Ans × Book (N := N) m)
  | .move x, b => moving game (fun j => proper K b.fallen j.party) x b
  | .fall j, b => (·.elim (none, b) fun y => (some (y, fun i => K.1 (min i j, max i j), K.2 j), { b with fallen := insert j b.fallen })) <$>
      game (.late (.fall j))
  | .pair k x, b => (·, b) <$> if x.1 = x.2.1 then pure 0 else pair b.fallen k x
  | .own k d, b => (·, b) <$> own b.fallen k d
  | .tag k y, b => (·, b) <$> if y.2.1 = y.2.2.1 then pure 0 else tag b.fallen k y
def Book.start : Book (N := N) m := ⟨∅, fun _ _ => none, fun _ => default⟩
/-- **The chance that A forges under keys.** -/
def forge (A : Adversary T J m F) : ℝ := (Env.random Cell.law).Pr do
  let K ← sample (unif (Keys m))
  (played T J m loads F c n fun s => Prod.fst <$> (A s).serve (passing K (fun x => call (Sum.inl x))
    (fun _ k x => call (Sum.inr (Sum.inl (Sum.inl (k, J.late.hashed x))))) (fun _ k d => call (Sum.inr (Sum.inl (Sum.inr (k, (label J m d).2)))))
    fun _ k y => call (Sum.inr (Sum.inr (k, hashed J y)))) (.start m)).via (under J m K)

/-! ## The reduction and the solver -/
abbrev Own := Digest × Party × Digest × CoinInput
/-- The adversary of Rounds for the keys K. It answers a call at a key that a fall has shown by a look under this key, a call at another
key of a pair by a look under a key of the coordinator, and a call at another key of coins from a table of its own. -/
def looking (K : Keys m) (A : Adversary T J m F) (s : Crs (Base N)) :
    Prog (Move T (joint J m) F ⊕ Own) (Two (Move.Ans T _ F) fun _ => Coins) (Forgery types) :=
  let name (C : Finset Party) (p : Party × Party) (k : Key) : Naming m :=
    if e : (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, K.1 p b = k then .inl e.2.choose else .inr k
  Prod.fst <$> (A s).serve (passing K (fun x => call (Sum.inl x))
    (fun C k x => let p := pairOf x; let a := name C p k
      (fun y : Option Lines => y.getD 0) <$> call (Sum.inl (Move.late (J := joint J m) (.look (.inl ((a, if a.isLeft then p else p.swap), x))))))
    (fun C k d => let l := label J m d; if l.2.1 ∈ C ∧ K.2 l.2.1 l.1 = k then (·.getD 0) <$> call (Sum.inl (Move.late (J := joint J m) (.look (.inr d))))
      else call (Sum.inr (k, l.2)))
    fun C k y => (·.getD 0) <$> call (Sum.inl (Move.look (J := joint J m) ((name C (between y) k, min y.2.1 y.2.2.1, max y.2.1 y.2.2.1), y)))) (.start m)
def unkeyed (A : Adversary T J m F) : Rounds.Adversary T (joint J m) F := fun s => do
  aside (fun _ => unif Coins) (looking T J m F (← sample (unif (Keys m))) A s)
variable {J m} in
/-- The histories whose digests a cell reads. The name of a session is the digest of its empty history. -/
def Reads (d : J.late.Hist) : Inner J m → Prop
  | .inl (.inr (.inr z)) => match z with
    | .inl (_, _, _, .pad _ d') | .inl (_, _, _, .tag _ d') | .inr (.coinKey _ d' _) => d = d'
    | .inl (_, _, _, .point s d') | .inl (_, _, _, .encrypt s d') | .inr (.errors s _ d') | .inr (.opening s _ d' _) => d = d' ∨ d = (s, [])
    | .inl (_, _, _, .stored s) | .inr (.masks s _) => d = (s, [])
  | .inr z => d = history J z.2.2.2.2.1
  | _ => False
abbrev Hashed := J.late.Name ⊕ Digest × (J.late.Past ⊕ Keygen.Links.Part)
/-- The solver against the hash. It plays Rounds with tables of its own, takes two histories that it met with one digest, and walks both
chains back to the last inputs at which they differ. -/
def toHash (A : Adversary T J m F) : Prog Empty Nothing (Hashed J × Hashed J) := do
  let K ← sample (unif (Keys m))
  let (_, t) ← ((played T J m loads F c n (looking T J m F K A)).via fun z => call (Sum.inr z)).serve
    (keeps (laws (laws (Wire.Cell.law _) fun _ => unif Key) fun _ => unif Coins)) fun _ => none
  let Met (d : J.late.Hist) := ∃ z, t (.inl z) ≠ none ∧ Reads d z
  pure (if e : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ J.late.digest p.1 = J.late.digest p.2 then
    Channels.parting J.late.hash e.choose.1.1 e.choose.2.1 e.choose.1.2 e.choose.2.2 else (.inl default, .inl default))

/-! ## The claims -/
/-- The counts of Rounds, where a fall is a move of the later rounds, and qF calls of the oracle on keys. -/
structure Counted (A : Adversary T J m F) (qH q qF M m' : ℕ) : Prop where
  oracles : ∀ s, Law.Calls (fun | .move (.late x) => Wire.isOracle _ T N F (.inl x) | _ => false) (A s) qH
  hashes : ∀ s, Law.Calls (fun | .move (.late (.hash _)) | .move (.hash _) => true | _ => false) (A s) q
  keyed : ∀ s, Law.Calls (fun | .pair .. | .own .. | .tag .. => true | _ => false) (A s) qF
  later : ∀ s, Law.Calls (fun | .move (.late x) => Wire.isMessage _ T N F (.inl x) | .move (.pass ..) | .fall _ => true | _ => false) (A s) M
  early : ∀ s, Law.Calls (fun | .move (.begin ..) | .move (.reply ..) | .move (.opening ..) => true | _ => false) (A s) m'
/-- Guessed keys and two keys of a pair that meet. -/
def searches (m qF : ℕ) : ℝ := ((m + 1) * qF + 2 ^ 14 * (m + 1) ^ 2) / 2 ^ 256
def keyTerms (A : Adversary T J m F) (qF : ℕ) : ℝ := searches m qF +
  Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (J.late.hash y)) (toHash T J m loads F c n A)
def Always (p : ∀ T N (J : Joint N) m (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) (_ : ℕ),
    Adversary T J m F → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ T N J m loads E F c n A qH q qF M m', N ≤ 128 → Counted T J m F A qH q qF M m' → p T N J m loads E F c n A qH q qF M m'
/-- **Under keys**, with no factor for the number of parties. -/
def Hides : Prop := Always fun T _ J m loads _ F c n A _ _ qF _ _ =>
  forge T J m loads F c n A ≤ Rounds.forge T (joint J m) loads F c n (unkeyed T J m F A) + keyTerms T J m loads F c n A qF
/-- The adversary of Rounds keeps the counts. -/
def Costs : Prop := Always fun T _ J m _ _ F _ _ A qH q _ M m' => Rounds.Counted T (joint J m) F (unkeyed T J m F A) qH q M m'
/-- The bound of Rounds.Holds for the adversary X of Rounds. -/
def total (b : Net.Bound) (ε : ℝ) (X : Rounds.Adversary T J F) (qH q M m' : ℕ) : ℝ := ∑ h : Seat N with h.val < T,
  let ρ := rules N N (rivals N h) 0 n; let P := (draw (Rounds.after T J loads F c h) N N (rivals N h) 0).after layout
  let B := Rounds.cell T J loads F c n h X
  Rounds.tosses q m' + P.trapdoorTerms ρ B + Moulin.Engine.soundnessError n + Moulin.Engine.factor n * (P.hidingTerms ρ B + guesses q M +
    checks (qH + 6 * M) + price (b T N F c ε (Rounds.forger T J loads F c n h X) (qH + 6 * M) (M + 1)))
/-- **All rounds under keys**, for a bound b after the ideal key generation. -/
def Holds (b : Net.Bound) : Prop := Always fun T N J m loads E F c n A qH q qF M m' => ∀ ε, 2 ≤ T → T ≤ N → 0 ≤ ε → IdealKeygen.Blind E →
  IdealKeygen.Correct E ε → forge T J m loads F c n A ≤
    keyTerms T J m loads F c n A qF + total T (joint J m) loads F c n b ε (unkeyed T J m F A) qH q M m'
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ Graupel.keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))
/-- At 2 ^ 128 calls the searches cost at most 2 ^ (-126.9) for two keys of a pair and 2 ^ (-106.9) for 2 ^ 21. -/
def Figures : Prop := ∀ q : ℕ, q ≤ 2 ^ 128 → searches 1 q ≤ 2 ^ (-126.9 : ℝ) ∧ searches (2 ^ 21 - 1) q ≤ 2 ^ (-106.9 : ℝ)
end Graupel.Adaptive.Keygen.RoundsKeyed
