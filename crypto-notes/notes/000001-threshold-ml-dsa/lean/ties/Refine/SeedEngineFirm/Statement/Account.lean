import Refine.SeedEngineFirm.Statement.Certificate
import Refine.SeedEngineFirm.Statement.Sheet
/-! # Accounts

The algorithm of the account in section 4 of specs/exact-robust.md, on the six rings of section 3 of specs/frazil-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check
open seed_engine.firm.account.prover (Account)
open Prove (Book Rows overTwo)
open _root_.SeedEngine (Meets)

/-! ## Six rings -/
/-- Steps that may refuse. They give nothing where no claim is made, as on a stream with too few good strings. -/
abbrev Tried := ExceptT Abort Option
/-- Runs f in each ring in turn, with its number. -/
def inTurn {M : Type → Type} [Monad M] {β γ : Type → Type} (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → M (γ R)) (x : Prove.Six β) :
    M (Prove.Six γ) := do
  return ⟨← f checkK 0 x.k, ← f checkF 1 x.f, ← f checkP 2 x.p, ← f (overTwo 17).toChecks 3 x.a, ← f (overTwo 22).toChecks 4 x.b, ← f checkLarge 5 x.g⟩
def asList {α : Type} (x : Prove.Six fun _ => α) : List α := [x.k, x.f, x.p, x.a, x.b, x.g]
/-- One vector for each ring, read as lists, and the bytes of what f gives in each ring. -/
def sixOf (v : ℕ → Vec) : Prove.Six List := ⟨(v 0).ks, (v 1).fs, (v 2).ts, (v 3).ls 17, (v 4).ls 22, (v 5).large6s⟩
def bytesOf {β : Type → Type} (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → List R) (x : Prove.Six β) : Bytes :=
  (asList (inTurn (M := Id) (γ := fun _ => Bytes) (fun C i y => encode 2 C.whole (C.wrap (f C i y))) x)).flatten

/-! ## The form of an account -/
/-- The inputs modulo p and in each ring, the blocks of the levels, and the rings that have rows. -/
structure Shape where
  inputs : List ℕ
  blocks : List (List ℕ)
  rings : List ℕ
def shapeOf (y : Book) : Option Shape := let rings := (List.range 6).filter fun i => 0 < (y.sizes[i]!)[0]!
  if rings ≠ [] ∧ (y.sizes.map fun s => s[0]! + s[1]!).sum ≤ 2 ^ 18 then some ⟨y.shorts :: y.sizes.map (·[2]!), y.blocks, rings⟩ else none
def inputRings : List Ring := .Short :: accountRings
namespace Shape
variable (s : Shape)
def levels : ℕ := (s.blocks.map List.length).foldr max 0
/-- The first mask of level l in ring i. After the last level stands x₀. -/
def at' (i l : ℕ) : ℕ := s.inputs[1 + i]! + ((s.blocks[i]!.take l).map (2 * · - 2)).sum
def asks : List (Ring × ℕ) := (.Short, s.inputs[0]!) :: (List.range 6).map fun i =>
  (accountRings[i]!, s.at' i s.blocks[i]!.length + if s.blocks[i]! = [] then 0 else 1)
/-- The counts of the parts of a message: the inputs, each level, and the values x. -/
def parts : List (List ℕ) := s.inputs :: (List.range (s.levels + 1)).map fun l => 0 :: s.blocks.map fun b =>
  if l < b.length then 2 * b[l]! - 2 else if l = s.levels ∧ b ≠ [] then 1 else 0
def head (j : ℕ) : Bytes := le 1 j ++ le 1 s.levels ++ le 1 (s.rings.map (2 ^ ·)).sum
def tail : ℕ := 131 + 64 * (s.levels + 2) + (s.rings.map fun i => ringBytes accountRings[i]! 1 * if s.blocks[i]! = [] then 1 else 2).sum
/-- The masks of level l, and x₀, among the masks μ. -/
def kept (μ : ℕ → Vec) (l i : ℕ) : Vec := lanesOf (s.at' i l) (2 * (s.blocks[i]!)[l]! - 2) (μ (1 + i))
def last (μ : ℕ → Vec) (i : ℕ) : Vec := if s.blocks[i]! = [] then .none else lanesOf (s.at' i s.blocks[i]!.length) 1 (μ (1 + i))
end Shape
def partBytes (c : List ℕ) : ℕ := (List.zipWith ringBytes inputRings c).sum
/-- Vectors of these rings and counts, one after another. -/
def vectorsIn : List (Ring × ℕ) → Bytes → Option (List Vec)
  | [], _ => some []
  | a :: l, b => (decode a.1 a.2 (b.take (ringBytes a.1 a.2))).bind fun v => (vectorsIn l (b.drop (ringBytes a.1 a.2))).map (v :: ·)
/-- The bytes of these parts, one after another. -/
def cutParts : List (List ℕ) → Bytes → List Bytes
  | [], _ => []
  | c :: l, b => b.take (partBytes c) :: cutParts l (b.drop (partBytes c))

/-! ## Digests -/
/-- All values of the rows, ring by ring. Points modulo 2^17 go plane by plane. -/
def constantBytes (y : Book) : Bytes :=
  let rows {R : Type} (C : Checks R) (r : Rows R) := encode 2 C.whole (C.wrap (r.lin ++ r.left ++ r.right))
  rows checkK y.k ++ rows checkF y.f ++ rows checkP y.p ++ (y.grids.flatMap fun g => encode 2 .Short (.ten (g.lin ++ g.left ++ g.right))) ++
    rows (overTwo 17).toChecks y.a ++ rows (overTwo 22).toChecks y.b ++ rows checkLarge y.g ++ y.stars.flatMap fun s =>
      pack 17 ((s.lin :: s.lefts.map (·.2.2) ++ s.rights).flatMap fun l => (List.range s.m).flatMap fun c => l.map fun a => (coordsZ s.m 17 a)[c]!)
def rowsName (p : Page) : Bytes := digest "seed-engine/firm-rows" p.named
/-- st, the next digest of the chain, its coins, and sm. -/
def statementOf (kid case : Bytes) (p : Page) : Bytes :=
  digest "seed-engine/firm-statement" (kid ++ le 1 p.j ++ rowsName p ++ le 4 case.length ++ case ++ constantBytes p.book)
def nextDigest (h part : Bytes) : Bytes := digest "seed-engine/firm-account" (h ++ part)
def coinsAfter (h : Bytes) : Tape := oracle "seed-engine/firm-account-coins" h
def summaryOf (kid case tail : Bytes) : Bytes := digest "seed-engine/firm-summary" (kid ++ le 4 case.length ++ case ++ tail)

/-! ## The steps -/
/-- The first claims. -/
def weighed (y : Book) (h : Bytes) (x₀ : ℕ → Vec) : Tried (Prove.Six Check.Parts) :=
  .lift ((y.weigh (coinsAfter h) 0 (sixOf x₀)).map (·.1))
/-- Folds all rings that have level l on these kept values. A coin that is a node refuses. -/
def folded (s : Shape) (l : ℕ) (kept : ℕ → Vec) (h : Bytes) (c : Prove.Six Check.Parts) : Tried (Prove.Six Check.Parts) :=
  (inTurn (M := StateT ℕ Tried) (fun C i p => if l < s.blocks[i]!.length then do
    let z ← (C.draw (coinsAfter h) 1 (← get) : Option _)
    set z.2
    if Meets C.nodes (z.1.getD 0 0) then throw .Test else pure (p.next C (s.blocks[i]!)[l]! false (C.values (kept i)) (z.1.getD 0 0))
  else pure p) c).run' 0
/-- For each ring with rows, what f makes of the term of Δ on the value x. -/
def deltas (s : Shape) (x : ℕ → Vec) (shadow : Bool) (h : Bytes) (f : ℕ → Vec → Bytes) (c : Prove.Six Check.Parts) : Tried Bytes :=
  (List.flatten ∘ asList) <$> (inTurn (M := StateT ℕ Tried) (γ := fun _ => Bytes) (fun C i p => if i ∈ s.rings then do
    let y ← (Prove.delta C p ((C.values (x i)).getD 0 0) shadow (coinsAfter h) (← get) : Option _)
    set y.2
    pure (f i (C.wrap [y.1])) else pure []) c).run' 0
/-- The tail with no signature, from a shadow and the parts of a message. -/
def tailOf (kid case : Bytes) (p : Page) (s : Shape) (message : Bytes) : Tried Bytes := do
  let st := statementOf kid case p
  let parts := cutParts s.parts message
  let h := (parts.scanl nextDigest st).tail
  let all ← (orElse .Malformed ((s.parts.zip parts).mapM fun a => vectorsIn (inputRings.zip a.1) a.2) : Except Abort _)
  let v (l i : ℕ) := (all[l]!)[1 + i]!
  let first ← weighed (p.book.enter ((all[0]!)[0]!).ss (sixOf (v 0))) h[0]! fun i => .zero accountRings[i]! 1
  let c ← (List.range s.levels).foldlM (fun c l => folded s l (v (1 + l)) h[1 + l]! c) first
  let ends ← deltas s (v (s.levels + 1)) true h[s.levels + 1]!
    (fun i y => encode 2 accountRings[i]! (v (s.levels + 1) i) ++ encode 2 accountRings[i]! y) c
  pure (s.head p.j ++ rowsName p ++ st ++ h.flatten ++ ends)
/-- The message of the prover with no signature, and sm. -/
def proved (aes : Cipher) (k : keys.Keys) (kid case : Bytes) (own shadow : Page) : Tried (Bytes × Bytes) := do
  let s ← (orElse .Order ((shapeOf own.book).filter fun _ => own.owner = ownerOf (some k) ∧ own.j = k.me.val ∧ shadow.j = own.j ∧
    shadow.owner = none ∧ own.book.shape = shadow.book.shape ∧ own.named = shadow.named ∧ case.length ≤ 2 ^ 18) : Except Abort _)
  let st := statementOf kid case shadow
  let μ := maskOf aes k own.j st s.asks
  let y := own.book.add shadow.book
  let less {R : Type} [CommRing R] (C : Checks R) (a : List R) (b : Vec) := List.zipWith (· - ·) a (C.values b)
  let inputs := encode 2 .Short (.ten (List.zipWith (· - ·) y.shortInner (μ 0).ss)) ++ bytesOf (fun C i e => less C e (μ (1 + i))) y.inner
  let y' := y.enter y.shortInner y.inner
  if ¬ y'.Zero then throw .Test
  let first ← weighed y' (nextDigest st inputs) (s.last μ)
  let (c, _, out) ← (List.range s.levels).foldlM (init := (first, nextDigest st inputs, inputs)) fun (c, h, out) l => do
    let values {R : Type} [CommRing R] (C : Checks R) (i : ℕ) (p : Check.Parts R) := if l < s.blocks[i]!.length then p.values C (s.blocks[i]!)[l]! else []
    let part := bytesOf (fun C i p => less C (values C i p) (s.kept μ l i)) c
    let kept := asList (inTurn (M := Id) (γ := fun _ => Vec) (fun C i p => C.wrap (values C i p)) c)
    return (← folded s l (kept[·]!) (nextDigest h part) c, nextDigest h part, out ++ part)
  let out := out ++ bytesOf (fun _ i p => if s.blocks[i]! = [] then [] else [p.xw.getD 0 0]) c
  return (out, summaryOf kid case (← tailOf kid case shadow s out))
/-- What the coordinator holds: the prover, the rings, sm and the tail with its signature. -/
def accountIn (a : Account) : ℕ × List Ring × Bytes × Bytes := (a.j.val, a.rings.val, bytes a.summary.val, bytes a.tail.val)
/-- It names the sender of a malformed message, and counts it late if its signature fails or a coin is a node. -/
def summarized (b : Board) (kid case : Bytes) (p : Page) (message : Bytes) : Option (Except firm.Fault (ℕ × List Ring × Bytes × Bytes)) :=
  let one := Build.set (2 ^ p.j)
  ((shapeOf p.book).filter fun _ => p.owner = none ∧ case.length ≤ 2 ^ 18).elim (some (.error .Order)) fun s => let len := (s.parts.map partBytes).sum
    if message.length = len + 4627 then (tailOf kid case p s message).run.map fun
      | .ok tail => let sm := summaryOf kid case tail
        if Signs b .Summary p.j sm [] (message.drop len) then .ok (p.j, s.rings.map (accountRings[·]!), sm, tail ++ message.drop len)
        else .error (.Late one)
      | .error e => .error (if e = .Malformed then .Named one else .Late one)
    else some (.error (.Named one))
/-- The prover that a tail names, and sm, if its signature holds. -/
def signedBy (b : Board) (kid case tail : Bytes) : Except Abort (ℕ × Bytes) :=
  let j := (tail.getD 0 0).val; let len := tail.length - 4627; let sm := summaryOf kid case (tail.take len)
  if tail.length < 131 + 4627 ∨ 2 ^ 18 < case.length then throw .Malformed
  else if Signs b .Summary j sm [] (tail.drop len) then pure (j, sm) else throw .Test
/-- The values of a holder: its term of Δ, the public term and its point of the veil. -/
def answered (aes : Cipher) (b : Board) (k : keys.Keys) (kid case tail : Bytes) (p : Page) : Tried Bytes := do
  let s ← (orElse .Order ((shapeOf p.book).filter fun _ => p.owner = ownerOf (some k)) : Except Abort _)
  if tail.length ≠ s.tail + 4627 ∨ (tail.drop 1).take 2 ≠ (s.head 0).drop 1 then throw .Malformed
  let (j, sm) ← signedBy b kid case tail
  if j ≠ p.j ∨ p.j = k.me.val ∨ (tail.drop 3).take 64 ≠ rowsName p then throw .Order
  let h (i : ℕ) := (tail.drop (67 + 64 * i)).take 64
  let listed ← (orElse .Malformed (vectorsIn (s.rings.flatMap fun i => [(accountRings[i]!, if s.blocks[i]! = [] then 0 else 1), (accountRings[i]!, 1)])
    (tail.drop (67 + 64 * (s.levels + 3)))) : Except Abort _)
  let μ := maskOf aes k p.j (h 0) s.asks
  let veil := veilOf aes k p.j sm (s.rings.map (accountRings[·]!))
  let first ← weighed (p.book.enter (μ 0).ss (sixOf fun i => μ (1 + i))) (h 1) (s.last μ)
  let c ← (List.range s.levels).foldlM (fun c l => folded s l (s.kept μ l) (h (2 + l)) c) first
  deltas s (fun i => listed[2 * s.rings.idxOf i]!) false (h (s.levels + 2))
    (fun i y => encode 2 accountRings[i]! ((y.add listed[2 * s.rings.idxOf i + 1]!).add (veil (s.rings.idxOf i)))) c
/-- Whether the prover j is cleared, if 2f + 1 values fit in each ring, and the named holders. Only the first answer of a holder counts, and the
value of j is zero. -/
def decided (t : keys.Terms) (j : ℕ) (rings : List Ring) (answers : List (ℕ × Bytes)) : Option Bool × ℕ :=
  let said (l : ℕ) := (answers.find? (·.1 = l)).map fun a => if a.2.length = eachBytes rings then eachOf rings a.2 else none
  let set (p : Option (List Vec) → Prop) := ∑ l ∈ Finset.range t.n.val with l ≠ j ∧ ∃ v ∈ said l, p v, 2 ^ l
  let H := set (·.isSome) + 2 ^ j; let bad := set (· = none)
  let fits := (List.range rings.length).mapM fun i => agreed t rings[i]! 1 H fun l => if l = j then .zero rings[i]! 1 else ((said l).join.getD [])[i]!
  fits.elim (none, bad) fun l => let off := l.foldl (fun U S => U ||| (H - S)) 0; (some (!off.testBit j), bad ||| off)

/-! ## Claims -/
/-- The sheet lies on the terms of the keys. -/
def OnKeys (k : keys.Keys) (p : Page) : Prop := Seeded k ∧ p.terms = k.terms ∧ p.Room 0

/-- **The prover** sends nothing if its sheets or case are refused, a row is not zero or a coin is a node, and else signs its summary. -/
def Proves : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → ∀ sg pen k (kid : Array U8 64#usize) (case : Slice U8) a b own shadow y,
  IsSigner sg pen → IsSheet a own → IsSheet b shadow → OnKeys k own → OnKeys k shadow →
  (proved aes k (bytes kid.val) (bytes case.val) own shadow).run = some y → match y with
    | .error e => firm.account.prover.prove sg k kid case a b ⦃ r sg' => r = .Err e ∧ sg' = sg ⦄
    | .ok z => ∀ n sig, pen.Gives (claimText (bytes kid.val) .Summary pen.me z.2 []) n sig → firm.account.prover.prove sg k kid case a b ⦃ r sg' =>
        (∃ v, r = .Ok v ∧ bytes v.val = z.1 ++ sig) ∧ IsSigner sg' { pen with uses := n } ⦄

/-- **The coordinator and the holders** return on all messages and tails, if the coins hold enough good strings. -/
def Summaries : Prop := Words64 → ∀ r b (kid : Array U8 64#usize) (case x : Slice U8), IsRoster r b →
  (∀ s p y, IsSheet s p → p.Room 0 → p.j < 32 → summarized b (bytes kid.val) (bytes case.val) p (bytes x.val) = some y →
    firm.account.prover.summarize r kid case s x ⦃ z => match z, y with
      | .Ok a, .ok v => accountIn a = v
      | .Err e, .error e' => e = e'
      | _, _ => False ⦄) ∧
  firm.account.prover.signed r kid case x ⦃ z => Matches (fun a v => (a.1.val, bytes a.2.val) = v) z (signedBy b (bytes kid.val) (bytes case.val) (bytes x.val)) ⦄ ∧
  firm.account.prover.rings x ⦃ z => let mark := ((bytes x.val).getD 2 0).val
    Matches (·.val = ·) z (if 131 ≤ x.val.length ∧ mark ≠ 0 ∧ mark < 64 then .ok (markedBy mark) else .error .Malformed) ⦄ ∧
  ∀ (X : Ext) aes, Aes X aes → ∀ k s p y, IsSheet s p → OnKeys k p → p.j < 32 →
    (answered aes b k (bytes kid.val) (bytes case.val) (bytes x.val) p).run = some y →
    firm.account.holder.answer r k kid case x s ⦃ z => Matches (fun a v => bytes a.val = v) z y ⦄

/-- Premise: the streams of coins hold enough good strings for each draw. -/
def Coined : Prop := ∀ label x n i, let t := oracle label x
  (checkF.draw t n i).isSome ∧ (checkP.draw t n i).isSome ∧ (checkLarge.draw t n i).isSome
/-- **On such coins these specifications give a result,** so the calls return on all messages and tails. -/
def Total : Prop := Coined → ∀ aes b k kid case x own shadow, (proved aes k kid case own shadow).run.isSome ∧
  (summarized b kid case shadow x).isSome ∧ (answered aes b k kid case x own).run.isSome

/-- **The decision,** among 3f + 1 holders, on all answers. -/
def Decides : Prop := Words64 → ∀ t (a : Account) (answers : Slice (Usize × alloc.vec.Vec U8)), Valid t → t.n.val ≤ 3 * t.f.val + 1 →
  a.j.val < t.n.val → a.rings.val ≠ [] → a.rings.val.Sublist accountRings → firm.account.holder.decide t a answers ⦃ d =>
    (d.cleared, d.named.val) = decided t a.j.val a.rings.val (answers.val.map fun x => (x.1.val, bytes x.2.val)) ⦄

end Refine.SeedEngineFirm
