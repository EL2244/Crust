import Refine.FrazilRobust.Statement.List
/-! # The steps on a held list

(Z1), (Z2), the dispute and (D3) in section 6 of specs/frazil-robust.md. The caller has tested the showing, or closed the list. Accounts and
signatures are calls of the engine, which are taken as they return. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open seed_engine.firm.claims (Signer)

/-- A reply or a refusal with the state after it, where the engine returns. -/
abbrev Move (α σ : Type) := Result (Except Abort α × σ)
/-- Runs a script, and goes on with its value. A refusal leaves the state s. -/
def Calling.andThen {α β σ : Type} (x : Calling α) (s : σ) (f : α → Move β σ) : Move β σ :=
  Bind.bind (m := Result) x.run fun | .ok a => f a | .error e => .ok (.error e, s)
/-- f of the value of a call. -/
def thenMap {α β : Type} (x : Result α) (f : α → β) : Result β := f <$> x

namespace Opened
variable (aes : Cipher) (h : Holder) (o : Opened)
/-- The sums W_s at position i on the bytes v. -/
def sums (i : ℕ) (d v : Bytes) : Option (List F) := (chi h.share.group.profile d i v).map (laneSums h.share.group.profile · o.bodies[i]!.places)
/-- (Z1), twice at most for a position. -/
def lanesOn (i : ℕ) (v : Bytes) : Try (Bytes × Opened) := do
  let d ← must .Order (o.tale.sentUnder i)
  sure (need (o.bodies[i]!.asked.length ≠ 2) .Used)
  let w ← drawn (o.sums h i d v)
  pure (w.flatMap fBytes, { o with bodies := o.bodies.modify i fun b => { b with asked := b.asked ++ [v], proved := false } })
/-- The open elements at a height. -/
def elements (height : ℕ) : Both := let z := o.tale.sheaves h.share.group.profile height
  (z.mapIdx fun i b => let a := (((z.take i).filter (·.kind = b.kind)).map (·.count)).sum
    if b.kind = 3 then ⟨o.bodies[b.position]!.terms, []⟩ else ⟨o.sent[b.kind]!.k, (o.sent[b.kind]!.p.drop a).take b.count⟩).foldl (· ++ ·) ⟨[], []⟩
/-- The sketches ψ with all other signers, in ring 1 only if it has an element. -/
def sketches (x : Feud) : Option Both := do
  let j := h.keys.me.val; let z := o.tale.sheaves h.share.group.profile x.height; let σ := ofBatch aes h.keys x.masks
  let w ← x.weights (countsOf z)
  let all ← (o.others h).mapM fun l => (padsOn (layer h l) (bytes h.share.group.kid.val) z j l).map fun π =>
    ((π.under w).1 + σ.ownK (maskWish j l 0).1 (maskWish j l 0).2.2, (π.under w).2 - σ.ownSix (maskWish j l 1).1 (maskWish j l 1).2.2)
  pure ⟨all.map (·.1), if 0 < (countsOf z).2 then all.map (·.2) else []⟩
def sketchAt (ψ : Both) (ring rank : ℕ) : Bytes := if ring = 0 then kBytes (ψ.k.getD rank 0) else sixBytes (ψ.p.getD rank 0)

variable [X : Ext]
/-- The account on the last sums of position i, once for each (Z1). -/
def account (i : ℕ) : Move Bytes (Opened × Holder) :=
  Calling.andThen (do
    test (∃ b ∈ o.bodies[i]?, b.asked ≠ []) .Order
    let d ← plainly (orElse .Order (o.tale.sentUnder i))
    test (¬ o.bodies[i]!.proved) .Used
    let v := o.bodies[i]!.asked.getLast!
    let w ← rich (o.sums h i d v)
    lanesShadow h.share.group h.keys.terms h.keys.me.val o.tale i v w) (o, h) fun c =>
  thenMap (ownAccount aes h c.1 [] c.2 none) fun x => (x.1, { o with bodies := o.bodies.modify i ({ · with proved := true }) }, x.2)
/-- (D1) and (D2), once: the sketches and the account. -/
def dispute (b : Bytes) : Move Bytes (Opened × Holder) :=
  let height := (b.getD 0 0).val; let x : Feud := ⟨o.tale.d, height, (b.drop 1).take 64⟩
  Calling.andThen (do
    test (b.length = if height = 0 then 65 else 129) .Malformed
    test (height ≤ o.bodies.length ∧ o.quarrel = none) .Order
    test (0 < height → o.bodies[height - 1]!.chain = b.drop 65) .Test
    let ψ ← rich (o.sketches aes h x)
    (ψ, ·) <$> disputeShadow h.share.group h.keys.terms h.keys.me.val o.tale x (o.elements h height) ψ) (o, h) fun c =>
  Bind.bind (m := Result) (ownAccount aes h c.2.1 [] c.2.2 none) fun y => match y.1 with
    | .ok a => Calling.andThen (demand (a.length < 2 ^ 50)) (o, h) fun _ => .ok (.ok (c.1.bytes ++ a), { o with quarrel := some (x, c.1), signed := 0 }, y.2)
    | .error e => .ok (.error e, o, y.2)
/-- The signature on a sketch that was sent, once, if the seeds give it again. -/
def sign (l ring : ℕ) : Move Bytes (Opened × Holder) :=
  let j := h.keys.me.val; let kid := h.share.group.kid
  Calling.andThen (do
    let (x, ψ) ← plainly (orElse .Order o.quarrel)
    test (l ∈ o.others h ∧ ring ≤ 1 ∧ (ring = 1 → ψ.p ≠ [])) .Order
    test (¬ o.signed.testBit (2 * l + ring)) .Used
    let again ← rich (o.sketches aes h x)
    let rank := (o.others h).idxOf l; let n := countsOf (o.tale.sheaves h.share.group.profile x.height)
    test (sketchAt ψ ring rank = sketchAt again ring rank) .Test
    pure (x.signedOn (bytes kid.val) (min j l) (max j l) ring (if ring = 0 then n.1 else n.2), sketchAt ψ ring rank)) (o, h) fun c =>
  thenMap (Signer.sign h.signer kid .Sketch (digestOf c.1) (sliceOf (bytesOf c.2))) fun y =>
    (.ok (bytes y.1.val), { o with signed := o.signed ||| 2 ^ (2 * l + ring) }, { h with signer := y.2 })
end Opened

variable [X : Ext]
/-- The code gives this reply, list and holder. -/
def Moved (g : Group) (j : ℕ) (x : Except Abort Bytes × Opened × Holder) (r : Res (alloc.vec.Vec U8)) (l : list.List) (h : Holder) : Prop :=
  Matches (bytes ·.val = ·) r x.1 ∧ IsList l x.2.1 ∧ h = x.2.2 ∧ FitList g j x.2.1

/-- **(Z1) and (Z2)** at a position whose body was sent. A refusal changes nothing. -/
def Showings : Prop := ∀ aes, Sound aes → ∀ h, FitHolder h → ∀ l o (i : Usize), let g := h.share.group; let j := h.keys.me.val
  IsList l o → FitList g j o → i.val < o.bodies.length → list.List.places l i ⦃ r => bytes r.val = pack 23 o.bodies[i.val]!.places ⦄ ∧
  ∀ (v : Slice U8) x, v.val.length = 32 → o.lanesOn h i.val (bytes v.val) = some x → list.List.lanes l h i v ⦃ r l' => match x with
    | .ok y => (∃ a, r = .Ok a ∧ bytes a.val = y.1) ∧ IsList l' y.2 ∧ FitList g j y.2
    | .error e => r = .Err e ∧ l' = l ⦄

/-- **Accounts, disputes and signed sketches,** on all bytes. Disputes run on held lists. -/
def Disputes : Prop := ∀ aes, Sound aes → ∀ h, FitHolder h → ∀ l o x, let g := h.share.group; let j := h.keys.me.val
  IsList l o → FitList g j o →
  (∀ i : Usize, o.account aes h i.val = .ok x → list.List.account l h i ⦃ r l' h' => Moved g j x r l' h' ⦄) ∧
  (∀ b : Slice U8, o.held → o.dispute aes h (bytes b.val) = .ok x → list.List.dispute l h b ⦃ r l' h' => Moved g j x r l' h' ⦄) ∧
  ∀ k ring : Usize, o.sign aes h k.val ring.val = .ok x → list.List.sign l h k ring ⦃ r l' h' => Moved g j x r l' h' ⦄

end Refine.FrazilRobust
