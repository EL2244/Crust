import RobustTables.Statement.Run.Forms
import RobustTables.Statement.Claims

/-! # Robust Frazil, the run for `u`: the game and the claims

In `Parties` the run for `u` is ideal: `e_u` shows when a nonce is made, and all parties that pass hold the true `e_u` and one set `K`. Here it runs on
messages. A preparer starts it once, when it is ready, takes replies from the adversary, and does what `pass` does only on its own pass of the tally. All
other moves are those of `Parties`. Words and the tally are the steps of `RobustTools`. Masks and blinds have a hidden piece of `C⁺`.

**A false pass counts as a win.** If a party passes on a false `e_u`, or with another set `K` than an earlier one, the run is *broken*, and the adversary
has won.

**What stays ideal, and is not priced.** Key generation, batches, signatures for claims and pair keys, as in `Parties`. The hidden streams are uniform
draws: words and tallies of the sets that hold `C`, and the hidden pieces of `r`, of the masks of levels, of `x₀` and of the blinds. The protocol of proofs/frazil-robust.md takes them
from seeds under premise (P2′). That `e_u` is uniform given the nonce and the key, the first clause of Lemma 1 (b), is built into the vault. All preparers
hold one name for the run and the set `O` of the batch, so the rule that refuses another set `O` has no move. Accounts after a failed check have no move.
Their constants are messages that were sent, and they are taken to show nothing more. A corrupt prover may also name `r`, masks, blinds and words in a
summary at any time. By Lemma A (b) the answer reads points of `C` alone, which is assumed here. `Both/Game` joins this game with the game on accounts, and
`Chain/Game` joins it with the game on batches, within the limits that it lists.

**More for the adversary.** It names the points of `C⁺` on the key and the known streams of words once, before the first offer, and those on `r`, masks and
blinds batch by batch. A reply of another form than the one that is due changes nothing, and unused entries of a reply enter the chain. A party starts
without waiting for the others. An element of round 1 carries one value for each slot, and the bundles of proofs/frazil-robust.md are known sums of these messages. Block
counts may be 1, and a check among `3f + 1` may fold. The weights of (A2) read the set `K`, as in `Parties`, where Table 1 reads the last digest of the run.

**Less for the adversary.** Two cases of proofs/frazil-robust.md are not covered.
* *The points of `C⁺` on `û` are named before `e_u` shows.* In that file `û` is the scaled form of `r` plus the scaled `e_u`, so these points read `e_u`.
  Here they are part of the one move `name`, which comes before the lock and the run, and the making of a nonce does not show `e_u`. So from Mask on a run
  of that file is no case of this game. The step from points that read `e_u` to points that are named ahead is not proved.
* *A batch has one name for its run.* This name hashes the name of the batch and a string, which stands for the last digest of the batch. The first start
  fixes the string, a start on another string is refused, and a call on such a name is answered only once the values of the batch stand. This rests on three
  facts that are not priced: all parties that are ready hold one last digest (Lemma B (a)), nobody guesses the true replies under it, and the request has no
  other field that may differ. So blinds read the name here, where they read `rid` in that file, and masks, `x₀` and blinds are not tested on two names.

**Other departures.** The layout fixes the slot of an attempt. The last digest stands for the name of the tally. A root and the reveal are one act. There is
one key, so the rule on `kid` is not modelled. The check has the second form of proofs/frazil-robust.md, as `Forms` says.

**Where the terms have content.** Running time is not counted. A first reply holds a function on all names and is hashed whole, so one lookup in the table
of the chain, in the game and in `unrun`, decides whether two such functions are equal. A short adversary can use this as a free search, which `unrun` then
makes too. The known streams are tables on all digests, named in one move. If they come from a random function, as in the proof of Theorem 3, an adversary
as written draws the whole table, and the forger inherits this. So the terms have content only for adversaries whose replies are finite data in one form and
whose known streams are cheap functions or are drawn as they are read. This class is not written here. Beside the maps that `Claims` names, those of
`Course` must be cheap.

**The work of `unrun`,** as a remark. It runs the adversary once, reads `e_u`, names and stages alone, makes no other search and opens no blind, so the
conditional draw of tallies is not used. For each message and entry it forms the known part of the word anew, which reads the streams of up to 735,471 sets
at each place among 25 holders beside 8. By hand this is about `2^36` products in the ring for a start among 17 preparers on 36 attempts, so up to `2^156`
at `m = 2^120`. A new call of the chain draws all weights of a check. The last entry of a tally is drawn on a class of an ideal, through a chosen
representative, which is cheap in a Galois ring. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (bits)
open RobustTools (Wording Tallying Committing holding)
/-- Uniform streams for words and for tallies. -/
def wordStreams {H : Type} [Fintype H] {f : ℕ} (G : Wording H f) : PMF G.Table := unif G.Table
def tallyStreams {H : Type} [Fintype H] {f : ℕ} (G : Tallying H f) : PMF G.Table := unif G.Table
namespace Firm.Course
variable {p : Profile} {X : Firm p} (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party)

/-! ## Oracles and tools -/
/-- The chain of digests, and the hash of tallies. -/
abbrev Extra := SeedEngine.Hashing (Name × Bytes) Y.Dg Y.Reply ⊕ (Y.tallying C).commits.Hash
variable {Y C} in
abbrev Extra.Val : Y.Extra C → Type := Two (SeedEngine.Hashing.Ans Y.Coins) fun _ => Y.Dg
variable {Y C} in
def Extra.law : (z : Y.Extra C) → PMF z.Val
  | .inl (.name _) => (unif Y.Dg : PMF Y.Dg) | .inl (.step ..) => (unif (Y.Dg × Y.Coins) : PMF (Y.Dg × Y.Coins)) | .inr _ => (unif Y.Dg : PMF Y.Dg)
abbrev words := Y.wording C (holding p.f C)
/-- A message under words, or a step of a tally. -/
abbrev Tool := (Y.words C).Send ⊕ (Y.tallying C).commits.Act (Y.tallying C).Own
variable {Y C} in
abbrev Tool.Reply : Y.Tool C → Type := Two (fun _ => Y.Msg) (Committing.Act.Ans (Y.tallying C).Blinds)
/-- Code over calls `Q` and the further oracles, and code that uses the tools too. -/
abbrev Below (Q : Type) (A : Q → Type) := Prog (Q ⊕ Y.Extra C) (Two A Extra.Val)
abbrev Over (Q : Type) (A : Q → Type) := Prog ((Q ⊕ Y.Extra C) ⊕ Y.Tool C) (Two (Two A Extra.Val) Tool.Reply)
/-- An entry of a tally with its salt. -/
abbrev Shown := (Y.tallying C).Entry × Salt
inductive Phase | talking | committed | over
/-- The known streams, the offers with the hidden masks, the string in the name of each run, and the runs of each party. -/
structure Track where
  (known : Option Y.Known := none) (offers : Name → Option (Y.Offer × Y.Masks) := fun _ => none) (string : Name → Option Bytes := fun _ => none)
  runs : p.Party → Name → Option (Y.Sight × Phase) := fun _ _ => none
/-- The new moves: the further oracles, the naming of known values, and the steps of a run. -/
inductive Turn
  | ask (z : Y.Extra C) | fix (k : Y.Known) | offer (b : Name) (o : Y.Offer)
  | start (j : p.Party) (b : Name) (x : Bytes) | reply (j : p.Party) (b : Name) (y : Y.Reply) | root (j : p.Party) (b : Name) (ρ : Y.Dg)
  | list (j : p.Party) (b : Name) (E : p.Party → Y.Shown C)
variable {Y C} in
/-- A reply is answered by the next message or by the commit of the tally. -/
abbrev Turn.Reply : Y.Turn C → Type
  | ask z => Option z.Val | fix _ | offer .. => Unit | start .. => Option Y.Msg | reply .. => Option (Y.Msg ⊕ Y.Dg)
  | root .. => Option (Y.Shown C) | list .. => Option Prop
/-- The adversary calls `H`, and makes the moves of `Parties` and the new ones. -/
abbrev Calls := Bytes ⊕ X.Move ⊕ Y.Turn C
variable {Y C} in
abbrev Calls.Reply : Y.Calls C → Type := Two (fun _ => Out) (Two Move.Reply Turn.Reply)
abbrev Player := Prog (Y.Calls C) Calls.Reply
variable {Y C} {Q : Type} {A : Q → Type}
/-- The true tools, on the hidden streams `w` of words and `t` of tallies. -/
def trueTools (w : (Y.words C).Table) (t : (Y.tallying C).Table) : (x : Y.Tool C) → (Y.tallying C).commits.State × Unit →
    Y.Below C Q A (x.Reply × (Y.tallying C).commits.State × Unit)
  | .inl c, s => pure (Wording.real w c, s)
  | .inr x, s => (Tallying.steps (fun x _ => .pure (Tallying.real t x, ())) (fun _ _ _ _ _ => True) False x s).via fun z => own (V := Extra.Val) (.inr z)
/-- Their simulations, in which a party that may not pass a tally fails. -/
def drawnTools : (x : Y.Tool C) → (Y.words C).Log × (Y.tallying C).commits.State × (Y.tallying C).Log →
    Y.Below C Q A (x.Reply × (Y.words C).Log × (Y.tallying C).commits.State × (Y.tallying C).Log)
  | .inl c, s => (fun r => (r.1, r.2, s.2)) <$> sample (Wording.ideal c s.1)
  | .inr x, s => (fun r => (r.1, s.1, r.2)) <$>
      (Tallying.steps Tallying.ideal (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True x s.2).via fun z => own (V := Extra.Val) (.inr z)
/-- Code with its tools answered by `h`. -/
def tooled {α τ : Type} (h : (x : Y.Tool C) → τ → Y.Below C Q A (x.Reply × τ)) (s : τ) (x : Y.Over C Q A α) : Prog Q A α := aside Extra.law
  (Prod.fst <$> x.serve (fun | .inl z, s => (·, s) <$> call (R := Two A Extra.Val) z | .inr z, s => h z s) s)

/-! ## The steps of a run, on any values under the points -/
def extra (z : Y.Extra C) : Y.Over C Q A z.Val := lift (own (V := Extra.Val) z)
def tool (x : Y.Tool C) : Y.Over C Q A x.Reply := own (V := Tool.Reply) x
def Track.put (T : Y.Track) (j : p.Party) (b : Name) (u : Y.Sight) (x : Phase) : Y.Track := { T with runs := update T.runs j (update (T.runs j) b (some (u, x))) }
variable (U : Sets p.Party p.f) (F : X.Front) (v : Under) (T : Y.Track)
/-- A step of a party that is ready, on a batch whose values stand. -/
def onBatch {β : Type 1} (j : p.Party) (b : Name) (no : β) (f : Y.Ground → β) : β := match T.known, T.offers b with
  | some k, some o => if F.stage j b = .ready then f ⟨v, k, o.1, o.2, fun a => F.at' (some (.attempt a))⟩ else no
  | _, _ => no
/-- One move of a run. It also gives the party, the batch and the view of a pass. -/
def running : (x : Y.Turn C) → Y.Over C Q A (x.Reply × Y.Track × Option (p.Party × Name × Y.Sight))
  | .ask z => (·, T, none) <$> if ∃ b x, z = .inl (.name (b, x)) ∧ T.offers b = none then pure none else some <$> extra z
  | .fix k => pure ((), { T with known := some (T.known.getD k) }, none)
  | .offer b o => if T.known ≠ none ∧ T.offers b = none ∧ ∀ a ∈ X.attempts b, F.names (some (.attempt a)) ≠ none then
      (fun μ => ((), { T with offers := update T.offers b (some (o, μ)) }, none)) <$> sample (unif Y.Masks)
    else pure ((), T, none)
  | .start j b x => onBatch F v T j b (pure (none, T, none)) fun G => if T.runs j b = none ∧ ∀ y ∈ T.string b, y = x then do
      let g : Y.Dg ← extra (.inl (.name (b, x))); let u : Y.Sight := ⟨g, g, []⟩
      let m : Y.Msg ← tool (.inl (u.sending C U.1 G b j))
      pure (some m, { T.put j b u .talking with string := update T.string b (some x) }, none)
    else pure (none, T, none)
  | .reply j b y => onBatch F v T j b (pure (none, T, none)) fun G => match T.runs j b with
    | some (u, .talking) => if u.Takes b y then do
        let a : Y.Dg × Y.Coins ← extra (.inl (.step (u.said.length + 1) u.last y))
        let u : Y.Sight := { u with last := a.1, said := u.said ++ [(y, a.2)] }
        if (∃ g, y = Reply.level g) ∧ SeedEngine.Meets Y.node a.2.2 then pure (none, T.put j b u .over, none)
        else if u.said.length < Sight.rounds Y b then do
          let m : Y.Msg ← tool (.inl (u.sending C U.1 G b j))
          pure (some (Sum.inl m), T.put j b u .talking, none)
        else do
          let h : Option Y.Dg ← tool (.inr (.commit u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G b j U)))
          pure (h.map Sum.inr, T.put j b u (if h = none then .over else .committed), none)
      else pure (none, T, none)
    | _ => pure (none, T, none)
  | .root j b ρ => onBatch F v T j b (pure (none, T, none)) fun _ => match T.runs j b with
    | some (u, .committed) => (fun r : Option (Y.Shown C) => (r, T, none)) <$> tool (.inr (.root u.last j ρ))
    | _ => pure (none, T, none)
  | .list j b E => onBatch F v T j b (pure (none, T, none)) fun _ => match T.runs j b with
    | some (u, .committed) => (fun r : Option Prop => (r, if r = none then T else T.put j b u .over, if r = some True then some (j, b, u) else none)) <$>
        tool (.inr (.list u.last j E))
    | _ => pure (none, T, none)
/-- A move of `Parties`, by the code `play`. The move `pass` is gone, the layout fixes the slot of an attempt, and the making of a nonce no longer shows
`e_u`. The named points on `û` pass unchanged, so they do not read `e_u`. -/
def moved {σ : Type} (Y : X.Course) {M : Type → Type 1} [Monad M] (play : (x : X.Move) → σ → M (x.Reply × σ)) : (x : X.Move) → σ → M (x.Reply × σ)
  | .pass .., s => pure ((), s)
  | .name (some (.attempt a)) m n, s => play (.name (some (.attempt a)) { m with slot := Y.slotOf a } n) s
  | .late (.call (.nonce a k) n), s => (fun r => ((r.1.1.map fun _ => 0, r.1.2), r.2)) <$> play (.late (.call (.nonce a k) n)) s
  | x, s => play x s

/-! ## The game -/
abbrev Oracle (X : Firm p) := ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead
abbrev Oracle.Val : Oracle X → Type := Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val
/-- The true values. -/
def trueUnder (key : Key) (V : Vault p) : Under := ⟨fun a => (V.nonces a).x, key.2, fun a => ∑ U, (V.nonces a).known U + (V.nonces a).hidden⟩
/-- A pass on a false `e_u`, or with another set `K` than an earlier pass. -/
def Breaks (s : X.State) (b : Name) (u : Y.Sight) : Prop := (∃ a ∈ X.attempts b, u.first.1 a ≠ (s.2.2.nonces a).reply) ∨ ∃ K ∈ s.1.chosen b, K ≠ u.first.2
-- From here to the game `N` is the cap on attempts, which the claims call `Q`. The number of holders is `p.N`, and `Q` above is a type of calls.
variable (N : ℕ)
/-- One call of the adversary in the game. -/
def host (key : Key) : (x : Y.Calls C) → X.State × Y.Track × Prop → Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State × Y.Track × Prop) :=
  let play (x : X.Move) (s : X.State) : Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State) := lift (lift (move C U.1 N key x s))
  fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Oracle.Val) (.inl (.inl (.inl z)))))
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> moved Y play x s.1
  | .inr (.inr x), (s, T, broken) => do
    let (r, T, passed) ← running U s.1 (trueUnder key s.2.2) T x
    passed.elim (pure (r, s, T, broken)) fun y => (fun t => (r, t.2, T, broken ∨ Breaks s y.2.1 y.2.2)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) s
/-- A run of the game under a key. -/
def ran {α : Type} (key : Key) (P : Y.Player C α) : X.Whole (α × X.State × Y.Track × Prop) := do
  let w ← sample (wordStreams (Y.words C)); let t ← sample (tallyStreams (Y.tallying C))
  tooled (trueTools w t) (.start _, ()) (P.serve (host U N key) (({}, {}, {}), {}, False))
/-- The game. The adversary wins by a forgery or by a broken run. -/
def runGame (ν : Shares → PMF Pair) (P : KeyShown → Y.Player C (Bytes × Sig)) : Common.P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let (y, s, _, broken) ← closed ν (ran U N key (P w))
  pure ((← forged key s.2.1.desk.book y) ∨ broken)

/-! ## The simulator -/
/-- Its record: the stages and names, the items that are made, whether a key stands, and each `e_u`. -/
structure Notebook (X : Firm p) where (front : X.Front := {}) (made : Set Item := ∅) (keyed : Prop := False) (e : Name → Fin 256 → Short := 0)
def Notebook.after (n : Notebook X) : (x : X.Move) → x.Reply → Notebook X
  | .lock j b, r => if r = none then n else { n with front := n.front.move j b .locked }
  | .late (.call .key _), r => { n with keyed := n.keyed ∨ r.1 ≠ none }
  | .late (.call (.coin c) _), _ => if n.keyed then { n with made := insert (.coin c) n.made } else n
  | .late (.call (.nonce a _) _), r => r.1.elim n fun e => { n with made := insert (.attempt a) n.made, e := update n.e a e }
  | .late (.call (.kit κ _) _), r => if r.1 = none then n else { n with made := insert (.kit κ) n.made }
  | x, _ => { n with front := n.front.note n.made x }
/-- It runs the code of the parties on a nonce and a key of zero and on `r = -e_u`, beside the simulations of words and tallies. -/
def feigned : (x : Y.Calls C) → Notebook X × Y.Track → Y.Over C (Bytes ⊕ X.Move) (Two (fun _ => Out) Move.Reply) (x.Reply × Notebook X × Y.Track) :=
  let play (x : X.Move) (n : Notebook X) : Y.Over C (Bytes ⊕ X.Move) (Two (fun _ => Out) Move.Reply) (x.Reply × Notebook X) :=
    (fun r : x.Reply => (r, n.after x r)) <$> lift (lift (call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inr x)))
  fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inl z)))
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> moved Y play x s.1
  | .inr (.inr x), (n, T) => do
    let (r, T, passed) ← running U n.front ⟨0, 0, -n.e⟩ T x
    passed.elim (pure (r, n, T)) fun y => (fun t => (r, t.2, T)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) n
/-- The adversary against `Parties`. -/
def unrun {α : Type} (P : Y.Player C α) : X.Player α := Prod.fst <$> tooled drawnTools (.start _, .start _, .start) (P.serve (feigned U) ({}, {}))

/-! ## Counts and price -/
def Calls.Tries : Y.Calls C → Bool | .inr (.inl x) => x.Tries | .inr (.inr (.ask _)) => true | _ => false
/-- At most `h` calls of `H`, `h'` of the other oracles or tests on keys, and `m` other moves, calls of `H₊` and showings among them. -/
def Player.Calls {α : Type} (P : Y.Player C α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft P h ∧
  Law.Calls Calls.Tries P h' ∧ Law.Calls (fun x => x.isRight && !Calls.Tries x) P m
variable (Y C) in
/-- The check under hashed coins, collisions in the chain, and the terms of tallies. -/
def price (h' m : ℕ) : ℝ := (h' + m) * (14 / Y.least) + 3 * (h' + m) ^ 2 / Fintype.card Y.Dg + ((Y.tallying C).commits.bound ⟨h', h', m, m, m⟩).toReal
end Firm.Course
open Firm Firm.Course

/-- **The run for `u` shows `e_u` alone, and all that pass hold the true `e_u` and one set `K`** (the second clause of Lemma 1 (b) on messages, without
accounts), whatever answers `H`. -/
def RunStep : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (ν : Shares → PMF Pair) (key : Key) (α : Type) (P : Y.Player C α) (test : X.Test α) (E : Firm.Hashing) (h h' m : ℕ), X.Fine C U.1 ε → Y.Ok → 0 < Y.least →
  P.Calls h h' m →
  E.Pr (do let r ← closed ν (ran U Q key P); pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2)) ≤
    E.Pr (do let r ← closed ν (played C U.1 Q key (unrun U P)); test r.1 r.2.2.1.toCore r.2.2.2) + Y.price C h' m ∧ (unrun U P).Calls h h' m
/-- **True replies pass.** On the true values the true reply to round 1 is `e_u`. If all replies of a view are true, all entries of the tally sum to zero,
for all coins, blinds and words. -/
def RunPasses : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (ε : ℝ)
  (G : Y.Ground) (b : Name) (u : Y.Sight), X.Fine C U.1 ε → Y.Ok →
  (∀ K, Sight.TrueAt U.1 G b { u with said := [] } (.first (fun a c => (product (G.under.x a) G.under.s c : Short) - G.under.r a c) K)) ∧
  (u.said.length = Sight.rounds Y b → u.AllTrue U.1 G b → ∀ (β : Option X.R.Slot → Sets p.Party p.f → Y.Λ) (w : Sets p.Party p.f → RobustTools.Coeffs p.Party Y.Λ),
    ∑ j ∈ X.crew b, RobustTools.entry Y.slotsΛ default (X.crew b) β (u.tested U.1 G b j) w j = 0)
/-- **The bound of Theorem 3 for this game,** over ideal batches, accounts, signatures, pair keys and hidden streams, in numbers. It ends in key-only
forgery with `t` given. With `2^256` residues, digests of 64 bytes, up to 25 holders, `h' = 2^128` and `m = 2^120` the price is under `2^-123`. By hand it
is `2^-124.1` there among 25 holders, and `2^-122.2` at `m = 2^128`, which is no part of the claim. -/
def RunNumbers : Prop := (∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (d : MoulinTables.Chains) (C : Finset p.Party)
    (U : Sets p.Party p.f) (Q : ℕ) (ε a : ℝ) (P : KeyShown → Y.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → Y.Ok → 0 < Y.least → ChainsFit d →
    p.dev = devs 17 d → Q ≤ 2 ^ 65 → (∀ w, (P w).Calls h h' m) →
    Pr (runGame U Q (drawn 17 d) P) ≤ Y.price C h' m + factors p.N * ((3 * h' + 34 * m) * ε + floor Q (h + 1088 * m) (66 * m) +
      2 ^ (0.19 + a / 256) * max (endTerm C U.1 Q (reduce C U.1 Q (drawn 17 d) (roundings 17) fun w => unrun U (P w)) (h + 1088 * m) (66 * m)) (bits a))) ∧
  ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party), p.N ≤ 25 → 2 ^ 256 ≤ Y.least →
    2 ^ 512 ≤ Fintype.card Y.Dg → Y.price C (2 ^ 128) (2 ^ 120) ≤ bits 123
/-- **A forger or a false pass in this game gives a forger in the game with the ideal run,** at the written adversary and with the same counts of calls. -/
def RunReduces : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ)
  (ε : ℝ) (ν : Shares → PMF Pair) (P : KeyShown → Y.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → Y.Ok → 0 < Y.least → (∀ w, (P w).Calls h h' m) →
  Pr (runGame U Q ν P) ≤ Y.price C h' m + Pr (game C U.1 Q ν fun w => unrun U (P w)) ∧ ∀ w, (unrun U (P w)).Calls h h' m
/-- **The bound ends in the lattice problems:** ML-DSA-65's MLWE and SelfTargetMSIS in the form with two calls, as in `ToLattices`. The forger calls the
hash at most `h + 36,992 m` times. -/
def RunToLattices : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (d : MoulinTables.Chains) (C : Finset p.Party)
  (U : Sets p.Party p.f) (Q : ℕ) (ε a : ℝ) (P : KeyShown → Y.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → Y.Ok → 0 < Y.least → ChainsFit d →
  p.dev = devs 17 d → Q ≤ 2 ^ 65 → (∀ w, (P w).Calls h h' m) →
  let B := forger C U.1 Q (reduce C U.1 Q (drawn 17 d) (roundings 17) fun w => unrun U (P w))
  Pr (runGame U Q (drawn 17 d) P) ≤ Y.price C h' m + factors p.N * ((3 * h' + 34 * m) * ε + floor Q (h + 1088 * m) (66 * m) +
    2 ^ (0.19 + a / 256) * max (latticeTerm B (h + 1088 * m) (66 * m)) (bits a)) ∧ ∀ k, Law.Calls (fun _ => true) (B k) (h + 36992 * m)

end RobustTables
