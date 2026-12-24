import MoulinTables.Statement.Wire.Game
import MoulinTables.Statement.Honest

/-! # Frazil on messages: honest parties sign

The *clerk* runs a coordinator of the ideal steps on messages. It keeps a copy of the book, makes the move that stands for each call, and reads the
answers of the ideal steps from the sums of the messages. The adversary names zero as each point, key and seed of `C⁺`, so the terms of its signers are
zero. This holds for the honest members of `C⁺` too, also with no corrupt party, and no other values of `C⁺` are played. As in proofs/frazil.md, a position
counts as a pass if the response under the summed seeds is short.

The claims are for fixed functions in place of all oracles but `H₊`. They need short noise (`Tame`) and locks that a reject seed does not open (`Wide`), since
the clerk reads a verdict from the size of the response. Both are tests on the end of a run, and `Wide` reads only the views that were sent. No chance is
claimed for them. As in `coordinate`, `w*` is formed from the true sum with the
terms of `Choices`, and not from the digits of the terms that were sent. -/
noncomputable section
namespace MoulinTables.Wire
namespace Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal Valid commitment)
variable {p : Profile} {R : Rings p}

def play (x : Bytes ⊕ Move R) : Player R (Two (fun _ => Out) Move.Reply x) := call (R := Two (fun _ => Out) Move.Reply) x
/-- A call of the game, with zero points. -/
def relay' (x : Call p) : Player R (x.Reply × Option (Message R)) := play (.inr (.call x fun _ => {}))
variable (R) in
/-- The copy of the book, the messages, the summed keys `ξ` and `ξ'` up to each view, the view that released a position, and the summed seeds. -/
structure Tally where
  book : Book p := {}
  msg : (l : Label p) → p.Party → l.Msg R × (Fin 16 → Vec 5 Fq) := fun _ _ => 0
  (gate : View p → p.Party → R.K := 0) (guards : View p → List (p.Party → R.L) := fun _ => [])
  released : Name → ℕ → Option (View p) := fun _ _ => none
  seed : Name → ℕ → p.Party → R.K := 0
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The values at the lanes, from the points `Z` of the signers `S` outside `C`. -/
def decode (S : Finset p.Party) (Z : p.Party → Vec 5 Fq) : Vec 5 Fq := fun i =>
  ∑ s with s.val = i.val % (p.T - p.f), ∑ j ∈ S \ C, R.ptsQ.weight (R.lanes.x s) S j * Z j ⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩
def IsShort (z : Vec 5 Fq) : Prop := size (centred z) < 2 ^ 20
namespace Tally
variable (T : Tally R)
def add (j : p.Party) : Option (Message R) → Tally R
  | some ⟨l, m⟩ => { T with msg := update T.msg l (update (T.msg l) j m) }
  | none => T
def sum (l : Label p) (S : Finset p.Party) : l.Msg R := ∑ j ∈ S \ C, (T.msg l j).1
/-- Notes the keys that a complete step shows. -/
def keys (v : View p) : Tally R :=
  let n := v.list.coin; let m : Terms R := T.sum C (.step v) v.list.signers; let u := { v with steps := v.steps.dropLast }
  { T with
    gate := update T.gate v (if sent v = 0 ∧ 0 < done v then m.1 else T.gate u)
    guards := update T.guards v (if sent v < done v then T.guards u ++ [m.2.2.1] else T.guards u)
    released := update T.released n fun i => if Released v i then some v else T.released n i }
/-- Opens the bodies of position `i`. It gives the summed seeds and the values at the lanes under them. -/
def opens (i : Fin 16) (v : View p) : Player R ((p.Party → R.K) × Vec 5 Fq) := do
  let S := v.list.signers; let m (j : p.Party) : Terms R × (Fin 16 → Vec 5 Fq) := T.msg (.step v) j
  let b : p.Party → (p.Party → R.K) × Vec 5 Fq ← each p.N fun j => play (.inr (.hash (.body v i j
    (T.gate v j, if j ∈ keepers S then (T.guards v).map (· j) else [], (List.range i).map fun k => T.seed v.list.coin k j))))
  let total (g : p.Party) := ∑ j ∈ S \ C, ((m j).1.2.2.2 i g - (b j).1 g)
  let lock : p.Party → Vec 5 Fq ← each p.N fun j => play (.inr (.hash (.lock v i j (total j))))
  pure (total, decode (R := R) C S fun j => (m j).2 i - (b j).2 - lock j)
end Tally
/-- The answers of the vault to the copy of the book: the reply `r` of the move, sums of messages, and the verdict `z`. -/
def told (T : Tally R) (v : Option (View p)) (z : Option (Vec 5 Fq)) : (x : Call p) → x.Reply → (y : Ask p) → y.Reply
  | .key, r, .key => r
  | .nonce .., r, .nonce .. | .kit .., r, .kit .. | .commit .., r, .commit .. => r.getD 0
  | _, _, .complete l => invFun R.enc (T.sum C (.list l) l.signers)
  | _, _, .mask _ κ _ => v.elim 0 fun v => let m : Terms R := T.sum C (.step v) v.list.signers
      ∑ i ∈ univ.filter fun i : Fin 16 => Masked v i ∧ (position v i).kit = κ, m.2.1 i
  | _, _, .verdict .. => z
  | _, _, y => blank y
/-- The copy calls `H` and `H₊` through the game. -/
def hears (ans : (y : Ask p) → y.Reply) : (y : Bytes ⊕ Ask p) → Player R (Two (fun _ => Out) Ask.Reply y)
  | .inl y => play (.inl y) | .inr (.plus κ l i) => Prod.fst <$> relay' (.plus κ l i) | .inr y => pure (ans y)
/-- The step of the copy. -/
def mirror (T : Tally R) (v : Option (View p)) (z : Option (Vec 5 Fq)) (x : Call p) (r : x.Reply) : Player R (x.Reply × Tally R) :=
  (fun o => (o.1, { T with book := o.2 })) <$> (Book.step C C' Q x T.book).via (hears (told C T v z x r))
/-- The clerk. The coordinator keeps the sums `e` of Commit. -/
def clerk (e : Name → Vec 5 Fq) : (x : Bytes ⊕ Call p) → Tally R → Player R (Two (fun _ => Out) Call.Reply x × Tally R)
  | .inl z, T => (·, T) <$> play (.inl z)
  | .inr (.commit a s), T => do
    let m ← (p.preparers \ C).toList.mapM fun j => (fun | some ⟨.commit _, u⟩ => u.1 | _ => (0 : Vec 5 Fq × Vec 6 Fq)) <$> play (.inr (.commit j a))
    mirror C C' Q T none none (.commit a s) (some m.sum)
  | .inr (.ask n), T => match (T.book.records n).bind fun r => (T.released n r.asked).map (r, ·) with
    | some (r, v) => do
      let o ← T.opens C (.ofNat 16 r.asked) v
      mirror C C' Q { T with seed := update T.seed n (update (T.seed n) r.asked o.1) } none
        (if IsShort (o.2 + e (position v r.asked).attempt) then some o.2 else none) (.ask n) none
    | none => mirror C C' Q T none none (.ask n) none
  | .inr (.reclaim j n i), T => do
    if j ∈ C' ∨ ∃ o ∈ T.book.lists j n, ∃ r ∈ T.book.records n, r.list = o.view.list ∧ r.passed = some i then
      let _ ← play (.inr (.show j n i (if j ∈ C' then 0 else T.seed n i j)))
    mirror C C' Q T none none (.reclaim j n i) ()
  | .inr (.step j n toss D more), T => do
    let r ← relay' (.step j n toss D more); let T := T.add j r.2
    let v := r.2.bind fun | ⟨.step v, _⟩ => some v | _ => none
    let o ← mirror C C' Q T v none (.step j n toss D more) r.1
    pure (o.1, match v, o.1 with | some v, some (some _) => o.2.keys C v | _, _ => o.2)
  | .inr (.list j l), T => do let r ← relay' (.list j l); mirror C C' Q (T.add j r.2) none none (.list j l) r.1
  | .inr x, T => do let r ← relay' x; mirror C C' Q T none none x r.1
/-- The part of `coordinate` after the stock. -/
def afterStock (v : Choices p) (k : Public) (sums : List Sums) (msg msg' : Bytes) : Adversary p Outcome := do
  let some r ← serveList C k sums (v.first k.1.2 sums msg) v.plan | pure { sums }
  let l := v.second k.1.2 sums r msg'
  pure ⟨sums, r, ← serveList C k sums l (cut l.positions.length v.plan')⟩
/-- The coordinator `coordinate` on messages. -/
def onMessages (R : Rings p) (v : Choices p) (msg msg' : Bytes) : Player R Outcome := do
  let (some k, T) ← (ask .key).serve (clerk C C' Q 0) {} | pure {}
  let (sums, T) ← (stock C v k).serve (clerk C C' Q 0) T
  Prod.fst <$> (afterStock C v k sums msg msg').serve (clerk C C' Q fun a => (sums.getD a 0).1) T

/-- A run of the game on messages under a key, before its last test. -/
def played {α : Type} (key : Key) (A : Player R α) : With R Bytes (fun _ => Out) (α × Desk R × Vault p) :=
  A.serve (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s) ({}, {})
/-- The functions `H` and `g` as oracles. -/
def oracles (H : Bytes → Out) (g : (z : Table R) → z.Val) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z
  | .inl x => H x | .inr z => g z
/-- The run on messages under fixed oracles. -/
def wireRun (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (key : Key) (msg msg' : Bytes) : PMF (Outcome × Desk R × Vault p) :=
  fixed (oracles H g) (played C C' Q key (onMessages C C' Q R v msg msg'))
/-- On each view in the book and each position whose body it holds, the reject seeds do not open a lock: what they leave at the lanes has a place of size
`2^21` or more. -/
def Wide (g : (z : Table R) → z.Val) (B : Book p) : Prop := ∀ l, ∀ v ∈ B.called l, ∀ i : Fin 16, Released v i → #v.list.signers = p.T →
  let s : KitKeys R := g (.kitKeys (position v i).kit); let lock (j k) : Vec 5 Fq := g (.hash (.lock v i j k))
  2 ^ 21 ≤ size (centred (decode (R := R) C v.list.signers fun j =>
    lock j (Named.accept C' {} s j) - lock j (Named.seeds C' {} s j).1))
/-- The first part of the noise of each attempt, with that of corrupt parties, is under `2^20 - 196`, about twice the bound of the verifier. -/
def Tame (sums : List Sums) (V : Vault p) : Prop := ∀ a, size (centred ((sums.getD a 0).1 + (V.nonces a).mask)) < 2 ^ 20 - 196
/-- The premises on rings and points: `C ⊆ C⁺`, panels of preparers, the points that zero points of `C⁺` give, and a short key. -/
def Wired (ε : ℝ) (v : Choices p) (key : Key) : Prop := R.Ok ε ∧ C ⊆ C' ∧ #C' = p.f ∧
  (∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ (∀ i, p.narrow a i ⊆ p.preparers) ∧ v.points a = Named.split (R := R) C' {} a) ∧ size key.2.1 ≤ 4
/-- The run on messages from key generation on, beside random oracles: both lists give a signature that the stock verifier accepts. -/
def signsTwice (R : Rings p) (v : Choices p) (msg msg' : Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← aside Table.law (played C C' Q key (onMessages C C' Q R v msg msg'))
  match r.1.first.bind (·.sig), r.1.second.bind (·.sig) with
  | some σ, some σ' => do pure ((← accepts call 55 key.pub.pk msg σ) ∧ (← accepts call 55 key.pub.pk msg' σ'))
  | _, _ => pure False
end Clerk
open Common Common.KeyOnly Finset Clerk
open MoulinCores (commitment)

/-- **Messages serve as the ideal steps do.** An event on the outcome, the signed messages and the vault, at ends with short noise and shut locks, has one chance in both runs. -/
def AsOftenOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (g : (z : Table R) → z.Val)
  (key : Key) (msg msg' : Bytes) (E : Outcome → List Bytes → Vault p → Prop), p.Ok → Wired (R := R) C C' ε v key →
  (honestRun C C' Q v H key msg msg').toOuterMeasure {r | (Tame r.1.1.sums r.2 ∧ Wide C C' g r.1.2) ∧ E r.1.1 r.1.2.signed r.2} =
    (wireRun C C' Q H g v key msg msg').toOuterMeasure {r | (Tame r.1.sums r.2.2 ∧ Wide C C' g r.2.1.book) ∧ E r.1 r.2.1.book.signed r.2.2}
/-- **Lists sign on messages.** The claim `SignsWhen` at each end with short noise and shut locks. -/
def SignsOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (g : (z : Table R) → z.Val)
  (key : Key) (msg msg' : Bytes), Runs C Q v key → Wired (R := R) C C' ε v key →
  ∀ r ∈ (wireRun C C' Q H g v key msg msg').support, let o := r.1; let err := digitError v.digits p.T₂
    Tame o.sums r.2.2 → Wide C C' g r.2.1.book → Serves H key r.2.2 (v.first key.1.2 o.sums msg) err o.sums r.2.1.book o.first ∧ ∀ x ∈ o.first, x.position + 1 < v.stock →
      AllPicked H key r.2.2 (v.first key.1.2 o.sums msg) → Serves H key r.2.2 (v.second key.1.2 o.sums x msg') err o.sums r.2.1.book o.second
/-- **All tests can pass together on messages.** The claim `MaySign`, under some functions for the further oracles, at an end with short noise and shut locks. -/
def MaySignOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out)
  (key : Key) (msg msg' : Bytes) (i : ℕ), Runs C Q v key → Wired (R := R) C C' ε v key → p.rank = Moulin.ranked → 11 ≤ v.digits → p.T₂ ≤ 25 →
  size key.2.2 ≤ 4 → (∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) → i + 1 < v.stock →
  ∃ g : (z : Table R) → z.Val, ∃ r ∈ (wireRun C C' Q H g v key msg msg').support, let o := r.1; let err := digitError v.digits p.T₂
    (Tame o.sums r.2.2 ∧ Wide C C' g r.2.1.book) ∧ ∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2.2 (v.first key.1.2 o.sums msg) err o.sums x ∧
      Met H key r.2.2 (v.second key.1.2 o.sums x msg') err o.sums x'

end MoulinTables.Wire
