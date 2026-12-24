import MoulinTables.Statement.Two.Wire.Game
import MoulinTables.Statement.Two.Honest

/-! # The honest run on messages in two rounds

The *clerk* runs a coordinator of the ideal steps on messages. It keeps a copy of the book, makes the move that stands for each call, and reads the
answers of the ideal steps from the messages: it adds terms, opens bodies, walks the tables, uncovers a row, opens bundles and unlocks points. The
adversary names zero as each point, key, seed and label of `C⁺`, so the terms of its parties are zero, and its garblers add nothing. This holds for
the honest members of `C⁺` too, also with no corrupt party, and no other values of `C⁺` are played. As in proofs/frazil.md, a
position counts as a pass if the response under the accept keys is short. A party reclaims after a pass alone.

The claims are for fixed functions in place of all oracles but `H₊`. They need short noise (`Tame`) and locks that a reject seed does not open (`Wide`).
Both are tests on the end of a run, and `Wide` reads only the views that were sent. No chance is
claimed for them. The value `w*` is formed from the true sum, and not from the digits of the terms that were sent. -/
noncomputable section
namespace MoulinTables.Two.Wire
namespace Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p}

def play (x : Bytes ⊕ Move R) : Player R (Two (fun _ => Out) Move.Reply x) := call (R := Two (fun _ => Out) Move.Reply) x
/-- A call of the game, with zero points. -/
def relay' (x : Call p) : Player R (x.Reply × Option (Message R)) := play (.inr (.call x fun _ => {}))
/-- A call of `Hash`. -/
def peek (z : Hash R) : Player R z.Val := play (.inr (.hash z))
variable (R) in
/-- The copy of the book, the messages, the summed keys `ξ` of a coin, the view that released a position, and the keys that an attempt has shown. -/
structure Tally where
  book : Book p := {}
  msg : (l : Label p) → p.Party → l.Msg R × Bare R := fun _ _ => 0
  gate : Name → p.Party → R.K := 0
  views : Name → ℕ → View p := fun _ _ => { list := ⟨∅, [], 0, []⟩ }
  keys : Name → p.Party → Bunch R := 0
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The values at the lanes, from the points `Z` of the signers `S` outside `C`. -/
def decode (S : Finset p.Party) (Z : p.Party → Vec 5 Fq) : Vec 5 Fq := fun i =>
  ∑ s with s.val = i.val % (p.T - p.f), ∑ j ∈ S \ C, R.ptsQ.weight (R.lanes.x s) S j * Z j ⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩
def Short (z : Vec 5 Fq) : Prop := size (centred z) < 2 ^ 20
namespace Tally
variable (T : Tally R)
def add (j : p.Party) : Option (Message R) → Tally R
  | some ⟨l, m⟩ => { T with msg := update T.msg l (update (T.msg l) j m) }
  | none => T
def sum (l : Label p) (S : Finset p.Party) : l.Msg R := ∑ j ∈ S \ C, (T.msg l j).1
/-- Notes what a step shows, once all honest signers have sent on the view with the coin that List has shown. -/
def noteView (v : View p) : Tally R := let n := v.list.coin
  if T.book.Agreed C v ∧ ∃ r ∈ T.book.records n, v.toss = r.toss then
    { T with
      gate := if v.steps.length = 1 then update T.gate n (T.sum C (.step v) v.list.signers).1 else T.gate
      views := update T.views n fun i => if Released v i then v else T.views n i }
  else T
/-- Walks the tables of the garbler `g` along `x` from the label `k`. It gives the key of the row at the end. -/
def walk (a : Name) (x : Residues p) (g : p.Party) (k : Labels R) : Player R R.K := do
  let y : Garbled R := (T.msg (.commit a) g).2.2; let d := ∑ n, stride R n (x n)
  let e : Fin 5 → Exit R ← each 5 fun n => (y.1 n (x n) - ·) <$> peek (.first a g n (x n) (k n))
  (y.2.1 d - ·) <$> peek (.last a g d (∑ n, e n))
/-- Opens the bodies of position `i`. It gives `v` modulo the primes, the keys under both bundles, and the values at the lanes under the accept keys. -/
def opens (i : Fin 16) (v : View p) : Player R (Residues p × (Bool → p.Party → Bunch R) × Vec 5 Fq) := do
  let S := v.list.signers; let a := attemptAt v i; let G := R.garblers a \ C
  let m (j : p.Party) : (Label.step v).Msg R × Bare R := T.msg (.step v) j
  let b : p.Party → Body R × Vec 5 Fq ← each p.N fun j =>
    peek (.body v i j (T.gate v.list.coin j, (List.range i).map fun n => T.keys (attemptAt v n) j))
  let total : Body R := ∑ j ∈ S \ C, ((m j).1.2 i - (b j).1); let x := total.1; let t := cellAt R (∑ n, stride R n (x n))
  let k : p.Party → R.K ← each p.N fun g => T.walk a x g (total.2 g)
  let h : p.Party → p.Party → R.K ← each p.N fun g => each p.N fun o => peek (.row a g t o (k g))
  let seed (o : p.Party) : R.K := (T.sum C (.commit a) (R.panel a)).2.2 t o - ∑ g ∈ G, h g o
  let u : p.Party → Bunch R × Bunch R ← each p.N fun g => do
    pure (← peek (.bundle a g false (seed g)), ← peek (.bundle a g true (seed g)))
  let keys (c : Bool) (l : p.Party) : Bunch R := fun g =>
    if g ∈ G then (T.msg (.commit a) g).2.2.2.2 c l - (if c then (u g).2 else (u g).1) l else 0
  let lock : p.Party → Vec 5 Fq ← each p.N fun j => peek (.lock v i j (keys true j))
  pure (x, keys, decode (R := R) C S fun j => (m j).2.1 i - (b j).2 - lock j)
end Tally
/-- The answers of the vault to the copy of the book: the reply `r` of the move, a sum of messages, and the answer `z`. -/
def told (T : Tally R) (z : Fm p.seeds × Option (Vec 5 Fq)) : (x : Call p) → x.Reply → (y : Ask p) → y.Reply
  | .key, r, .key => r
  | .attempt .., r, .attempt .. | .commit .., r, .commit .. => r.getD 0
  | _, _, .complete l => invFun R.enc (T.sum C (.list l) l.signers)
  | _, _, .answer .. => z
  | _, _, y => blank y
/-- The copy calls `H` and `H₊` through the game. -/
def hears (ans : (y : Ask p) → y.Reply) : (y : Bytes ⊕ Ask p) → Player R (Two (fun _ => Out) Ask.Reply y)
  | .inl y => play (.inl y) | .inr (.plus κ l i) => Prod.fst <$> relay' (.plus κ l i) | .inr y => pure (ans y)
/-- The step of the copy. -/
def mirror (T : Tally R) (z : Fm p.seeds × Option (Vec 5 Fq)) (x : Call p) (r : x.Reply) : Player R (x.Reply × Tally R) :=
  (fun o => (o.1, { T with book := o.2 })) <$> (Book.step C ∅ Q x T.book).via (hears (told C T z x r))
/-- The Commits of the parties in a list. -/
def commits (a : Name) : List p.Party → Tally R → Player R (Tally R)
  | [], T => pure T
  | j :: L, T => do commits a L (T.add j (← play (.inr (.commit j a))))
/-- The clerk. The coordinator keeps the sums `e` of Commit. -/
def clerk (e : Name → Vec 5 Fq) : (x : Bytes ⊕ Call p) → Tally R → Player R (Two (fun _ => Out) Call.Reply x × Tally R)
  | .inl z, T => (·, T) <$> play (.inl z)
  | .inr (.commit a s), T => do
    let T ← commits a (p.preparers \ C).toList T; let m := T.sum C (.commit a) p.preparers
    mirror C Q T (0, none) (.commit a s) (some (m.1, m.2.1))
  | .inr (.ask n), T => match (T.book.records n).filter fun r => r.asked < r.ready.length ∧ ¬ r.passed with
    | some r => do
      let v := T.views n r.asked; let a := attemptAt v r.asked
      let o ← T.opens C (.ofNat 16 r.asked) v; let c := decide (Short (o.2.2 + e a))
      mirror C Q { T with keys := update T.keys a (o.2.1 c) } (invFun residues o.1, if c then some o.2.2 else none) (.ask n) none
    | none => mirror C Q T (0, none) (.ask n) none
  | .inr (.reclaim j n i), T => do
    match (T.book.lists j n).filter fun o => attemptAt o.view i ∈ T.book.passed with
    | some o => let _ ← play (.inr (.show j n i (T.keys (attemptAt o.view i) j)))
    | none => pure ()
    mirror C Q T (0, none) (.reclaim j n i) ()
  | .inr (.step j n toss more), T => do
    let r ← relay' (.step j n toss more); let o ← mirror C Q (T.add j r.2) (0, none) (.step j n toss more) r.1
    pure (o.1, match r.2 with | some ⟨.step v, _⟩ => o.2.noteView C v | _ => o.2)
  | .inr (.list j l), T => do let r ← relay' (.list j l); mirror C Q (T.add j r.2) (0, none) (.list j l) r.1
  | .inr x, T => do let r ← relay' x; mirror C Q T (0, none) x r.1
/-- The part of `coordinate` after the stock. -/
def afterStock (v : Choices p) (k : Public) (sums : List Sums) (msg msg' : Bytes) : Adversary p Outcome := do
  let some r ← serveList C k sums (v.from k.1.2 sums v.signers msg 0 0) v.plan | pure { sums }
  pure ⟨sums, r, ← serveList C k sums (v.from k.1.2 sums v.signers' msg' 1 (r.position + 1)) [v.stock - (r.position + 1)]⟩
/-- The coordinator `coordinate` on messages. -/
def onMessages (R : Rings p) (v : Choices p) (msg msg' : Bytes) : Player R Outcome := do
  let (some k, T) ← (ask .key).serve (clerk C Q 0) {} | pure {}
  let (sums, T) ← (stock C v k).serve (clerk C Q 0) T
  Prod.fst <$> (afterStock C v k sums msg msg').serve (clerk C Q fun a => (sums.getD a 0).1) T

/-- A run of the game on messages under a key, before its last test. -/
def played {α : Type} (key : Key) (A : Player R α) : With R Bytes (fun _ => Out) (α × Desk R × Vault p) :=
  A.serve (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s) ({}, {})
/-- The functions `H` and `g` as oracles. -/
def oracles (H : Bytes → Out) (g : (z : Table R) → z.Val) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z
  | .inl x => H x | .inr z => g z
/-- The run on messages under fixed oracles. -/
def wireRun (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (key : Key) (msg msg' : Bytes) : PMF (Outcome × Desk R × Vault p) :=
  fixed (oracles H g) (played C C' Q key (onMessages C Q R v msg msg'))
/-- The hidden values of an attempt under `g`. -/
def hiddenAt (g : (z : Table R) → z.Val) (a : Name) : Hidden R := (g (.keys a), g (.deltas (R.batch a)))
/-- What the accept bundles give under the reject seeds. -/
def wrong (g : (z : Table R) → z.Val) (a : Name) (l : p.Party) : Bunch R := fun k =>
  let s := hiddenAt g a; let h (b : Bool) : Bunch R := g (.hash (.bundle a k true (Named.seedAt C' {} s k b)))
  if k ∈ R.garblers a \ C then Named.rho C C' {} s k l true + h true l - h false l else 0
/-- On each view in the book and each position whose body it holds, the reject seeds do not open a lock: what they leave at the lanes has a place of size
`2^21` or more. -/
def Wide (g : (z : Table R) → z.Val) (B : Book p) : Prop := ∀ l, ∀ v ∈ B.called l, ∀ i : Fin 16, Released v i → #v.list.signers = p.T →
  let a := attemptAt v i; let lock (j k) : Vec 5 Fq := g (.hash (.lock v i j k))
  2 ^ 21 ≤ size (centred (decode (R := R) C v.list.signers fun j =>
    lock j (Named.bunch C C' {} (hiddenAt g a) a j true) - lock j (wrong C C' g a j)))
/-- The first part of the noise of each attempt, with that of corrupt parties, is under `2^20 - 196`, about twice the bound of the verifier. -/
def Tame (sums : List Sums) (V : Vault p) : Prop := ∀ a, size (centred ((sums.getD a 0).1 + (V.attempts a).mask)) < 2 ^ 20 - 196
/-- The premises on rings and points: `C ⊆ C⁺`, panels of preparers, the points that zero points of `C⁺` give, and a short key. -/
def Wired (ε : ℝ) (v : Choices p) (key : Key) : Prop := R.Ok ε ∧ C ⊆ C' ∧ #C' = p.f ∧
  (∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ (∀ i, p.narrow a i ⊆ p.preparers) ∧ R.panel a ⊆ p.preparers ∧
    v.points a = Named.split (R := R) C' {} a) ∧ size key.2.1 ≤ 4
/-- The run on messages from key generation on, beside random oracles: both lists give a signature that the stock verifier accepts. -/
def signsTwice (R : Rings p) (v : Choices p) (msg msg' : Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← aside Table.law (played C C' Q key (onMessages C Q R v msg msg'))
  match r.1.first.bind (·.sig), r.1.second.bind (·.sig) with
  | some σ, some σ' => do pure ((← accepts call 55 key.pub.pk msg σ) ∧ (← accepts call 55 key.pub.pk msg' σ'))
  | _, _ => pure False
end Clerk
open Common Common.KeyOnly Finset Clerk
open MoulinCores (commitment)

/-- **Messages serve as the ideal steps do.** An event on the outcome, the signed messages and the vault, at ends with short noise and shut locks, has one chance in both
runs. In the run on the ideal steps nobody reclaims before a pass. -/
def AsOftenOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out)
  (g : (z : Table R) → z.Val) (key : Key) (msg msg' : Bytes) (E : Outcome → List Bytes → Vault p → Prop), p.Ok → Wired (R := R) C C' ε v key →
  (honestRun C ∅ Q v H key msg msg').toOuterMeasure {r | (Tame r.1.1.sums r.2 ∧ Wide C C' g r.1.2) ∧ E r.1.1 r.1.2.signed r.2} =
    (wireRun C C' Q H g v key msg msg').toOuterMeasure {r | (Tame r.1.sums r.2.2 ∧ Wide C C' g r.2.1.book) ∧ E r.1 r.2.1.book.signed r.2.2}
/-- **Lists sign on messages.** The claim `SignsWhen` at each end with short noise and shut locks. -/
def SignsOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out)
  (g : (z : Table R) → z.Val) (key : Key) (msg msg' : Bytes), Runs C Q v key → Wired (R := R) C C' ε v key →
  ∀ r ∈ (wireRun C C' Q H g v key msg msg').support, let o := r.1; let err := digitError v.digits p.T₂
    Tame o.sums r.2.2 → Wide C C' g r.2.1.book → Serves H key r.2.2 (v.from key.1.2 o.sums v.signers msg 0 0) err o.sums r.2.1.book o.first ∧
      ∀ x ∈ o.first, x.position + 1 < v.stock → AllPicked H key r.2.2.masks (v.from key.1.2 o.sums v.signers msg 0 0) →
        Serves H key r.2.2 (v.from key.1.2 o.sums v.signers' msg' 1 (x.position + 1)) err o.sums r.2.1.book o.second
/-- **All tests can pass together on messages.** The claim `MaySign`, under some functions for the further oracles, at an end with short noise and shut locks. -/
def MaySignOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out)
  (key : Key) (msg msg' : Bytes) (i : ℕ), Runs C Q v key → Wired (R := R) C C' ε v key →
  p.rank = Moulin.ranked → 11 ≤ v.digits → p.T₂ ≤ 25 → size key.2.2 ≤ 4 →
  (∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) → i + 1 < v.stock →
  ∃ g : (z : Table R) → z.Val, ∃ r ∈ (wireRun C C' Q H g v key msg msg').support, let o := r.1; let err := digitError v.digits p.T₂
    (Tame o.sums r.2.2 ∧ Wide C C' g r.2.1.book) ∧ ∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2.2 (v.from key.1.2 o.sums v.signers msg 0 0) err o.sums x ∧
      Met H key r.2.2 (v.from key.1.2 o.sums v.signers' msg' 1 (i + 1)) err o.sums x'

end MoulinTables.Two.Wire
