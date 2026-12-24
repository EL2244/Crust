import Refine.OutsideTables.Statement.Hand
import Rust.OutsideTables.Funs.List
/-! # One list at a signer

Section 5 of specs/outside-tables.md. A step has no value if a stream runs dry. The state holds no share: each step names the shares
that it reads, and IsList says which of them the code keeps. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp unpackP)
open Refine.Frazil (Chosen Try must drawn HasTable Sized residues signed chunk)

/-- What a signer keeps for the life of the key. -/
structure FitLasting (s : Lasting) : Prop where
  record : FitRecord s.record
  table : HasTable s.table s.record.group
  layer : s.layer.val.val.length = parties s.record.profile
  me : s.record.profile.m.val ≤ s.me.val ∧ s.me.val < parties s.record.profile
/-- A position: its attempt and kit with the turns of their batches, what was taken for the attempt, the last step, the value of a
showing, the pick, and the digest under Mask, which Open replaces by its own and later steps keep. -/
structure Place where
  (attempt kit : Item)
  turns : ℕ × ℕ
  took : Attempt
  step : Step := .Listed
  shown : Option ℕ := none
  pick : Option Chosen := none
  view : Bytes := zeros 64
/-- An open list for the set S. seeds holds kid, the name of the coin and the told seeds. -/
structure Opened where
  coin : Item
  turn : ℕ
  sealed : Bytes
  S : ℕ
  (mu first : Bytes)
  seeds : Option Bytes := none
  places : List Place

section
variable (s : Lasting)
def layerAt : List Bytes := keyList s.layer.val
def kidAt : Bytes := bytes s.record.kid.val
/-- The shares of the key, of the wires and products of a kit, and of û and λ û. -/
def keyAt (S : ℕ) : Option Keyed := keyShare s.record.profile (layerAt s) s.me.val (kidAt s) S
def wiresOf (x : Place) : Option Vals := let p := s.record.profile; let b := x.kit.index / slots p
  share p (layerAt s) s.me.val (.hand { x.kit with index := b }) (0, 1) (sendersOf p x.turns.2 b) (x.kit.index % slots p) (wireLens p).1
def productsOf (x : Place) : Option Vals := let p := s.record.profile
  share p (layerAt s) s.me.val (.hand { x.kit with index := x.kit.index / slots p }) (2, 3) (everyone p) (x.kit.index % slots p) (productLens p).1
def secondOf (x : Place) : Option (ℕ → Fp) :=
  roundShare s.record.profile (layerAt s) s.me.val x.attempt (sendersOf s.record.profile x.turns.1 x.attempt.index) 1
def lockedOf (x : Place) : Option (ℕ → Fp) := roundShare s.record.profile (layerAt s) s.me.val x.attempt (everyone s.record.profile) 4
/-- The keepers of the attempt of a position. -/
def keepersAt (x : Place) : List ℕ := keepersOf s.record.profile x.turns.1 x.attempt.index
end
/-- A pad, read on through residues modulo P, elements of K and residues modulo q. -/
def padOf (t : Tape) (l : Lens) (long : ℕ) : Option (Vals × (ℕ → Fq)) := do
  let a ← drawP t l.1 0
  let c ← drawQ t long (a.2 + 32 * l.2)
  pure ((a.1, drawK t a.2), c.1)

namespace Opened
variable (s : Lasting) (o : Opened)
/-- The pads with the other signers, under the digest d. They add modulo P and q if the signer has the lower number. -/
def pads (d : Bytes) (kind i : ℕ) (l : Lens) (long : ℕ) : Option (Vals × (ℕ → Fq)) :=
  total ((numbers s.record.profile o.S).filter (· ≠ s.me.val)) fun k => (padOf
    (prf (layerAt s)[k]! "frazil-outside/pad" (d ++ le 1 kind ++ le 1 i ++ ends s.me.val k)) l long).map (signed (s.me.val < k))
/-- The message for the values x, with its pads. -/
def sent (d : Bytes) (kind i : ℕ) (l : Lens) (x : Vals) : Option Bytes := (o.pads s d kind i l 0).map fun r => valBytes l (x + r.1)
def put (i : ℕ) (x : Place) : Opened := { o with places := o.places.set i x }
def coinKeepers : List ℕ := keepersOf s.record.profile o.turn o.coin.index
/-- The answer to List. -/
def listed : Option Bytes := o.sent s o.first 0 0 (0, keepers s.record.profile)
  (0, fun k => let a := (o.coinKeepers s)[k]!; drawK (stream (layerAt s)[a]! (.hand o.coin) 10 a s.me.val) 0 0)
def seeded (told : Bytes) : Try Opened := do
  need (o.seeds = none) .Order
  need (∀ k < keepers s.record.profile, commitTo (kidAt s) o.coin (o.coinKeepers s)[k]! (chunk 32 told k) = chunk 64 o.sealed k) .Test
  pure { o with seeds := some (kidAt s ++ o.coin.title ++ told) }
variable (i : ℕ) (x : Place)
def mask : Try (Opened × Bytes) := do
  let seeds ← must .Order o.seeds
  need (x.step = .Listed ∧ (i = 0 ∨ ∀ y ∈ o.places[i - 1]?, y.step ≠ .Listed)) .Order
  let c ← must .Test (← drawn (pickAt s.record.group o.mu seeds o.first i fun k => (nats x.took.w.val)[k.val]!))
  let d := maskDigest o.first i c
  let v := maskForm c.pick.c (← drawn (keyAt s o.S)) (← drawn (secondOf s x)) (← drawn (wiresOf s x))
  pure (o.put i { x with step := .Masked, pick := some c, view := d }, ← drawn (o.sent s d 2 i (1, 0) (fun _ => v, 0)))
def opens (told : Bytes) : Try (Opened × Bytes) := do
  let D ← must .Malformed (unpackP 1 told)
  let c ← must .Order x.pick
  need (x.step = .Masked) .Order
  let d := toldDigest 3 x.view told
  let v := openForm s.record.profile c.pick.c (← drawn (keyAt s o.S)) D[0]! (← drawn (lockedOf s x)) (← drawn (wiresOf s x)) (← drawn (productsOf s x))
  pure (o.put i { x with step := .Opened, view := d }, ← drawn (o.sent s d 3 i (4, 1) v))
/-- The parts of the tokens at each place, and in K the streams for the wraps from all keepers. -/
def tokens : Option Vals := total (keepersAt s x).zipIdx fun a => (tokenOf (layerAt s)[a.1]! x.attempt a.1 s.me.val).map fun κ =>
  (fun c => if c / 6 = a.2 then κ.1 (c % 6) else 0,
    fun c => (if c / 2 = a.2 then κ.2 (c % 2) else 0) + drawK (stream (layerAt s)[a.1]! (.hand x.attempt) 9 a.1 s.me.val) 0 c)
def answer (told : Bytes) : Try (Opened × Bytes) := do
  let n := keepers s.record.profile
  let e ← must .Malformed (readVals (4, 1) told)
  need (x.step = .Opened ∧ (i = 0 ∨ ∀ y ∈ o.places[i - 1]?, y.shown = some 0)) .Order
  let v := answerForm e (← drawn (wiresOf s x)) (← drawn (productsOf s x)) + (← drawn (tokens s x))
  pure (o.put i { x with step := .Answered }, ← drawn (o.sent s (toldDigest 4 x.view told) 4 i (6 * n, 2 * n) v))
def respond : Try Bytes := do
  let c ← must .Order x.pick
  need (x.step = .Answered) .Order
  let hidden ← drawn (total (keepersAt s x) fun a => longOf (layerAt s)[a]! (.hand x.attempt) a s.me.val)
  let pads ← drawn (o.pads s x.view 5 i (0, 0) 1280)
  pure (pack 23 (residues 1280 (scaledBy c.pick.c (← drawn (keyAt s o.S)).s₁ + hidden + pads.2)))
def shows (told : Bytes) : Try Opened := do
  let b := (told.getD 0 0).val
  need (x.step = .Answered ∧ x.shown = none ∧ b ≤ 1) .Order
  need (∀ k < keepers s.record.profile, showing (kidAt s) x.attempt (keepersAt s x)[k]! b (kOf (chunk 32 told.tail k)) =
    chunk 32 (bytes x.took.shown.val) (2 * k + b)) .Test
  pure (o.put i { x with shown := some b })
end Opened

/-! ## Readings -/
/-- The code keeps the shares of the wires from Mask and those of the products from Open, until Answer. -/
structure IsPlace (s : Lasting) (x : list.Position) (y : Place) : Prop where
  names : x.names.val.map item = [y.attempt, y.kit] ∧ nats x.turns.val = [y.turns.1, y.turns.2]
  same : x.attempt = y.took ∧ x.step = y.step ∧ x.shown.map (·.val) = y.shown ∧ bytes x.view.val = y.view
  pick : Option.Rel Picked x.pick y.pick
  kit : ∃ a b, x.kit.val = [a, b] ∧
    (if y.step = .Masked ∨ y.step = .Opened then ∃ v ∈ wiresOf s y, Has (wireLens s.record.profile) a v else Has (0, 0) a 0) ∧
    if y.step = .Opened then ∃ v ∈ productsOf s y, Has (productLens s.record.profile) b v else Has (0, 0) b 0
structure IsList (s : Lasting) (l : list.List) (o : Opened) : Prop where
  coin : item l.coin = o.coin ∧ l.turn.val = o.turn ∧ bytes l.commitments.val = o.sealed
  view : nats l.signers.val = numbers s.record.profile o.S ∧ bytes l.mu.val = o.mu ∧ bytes l.first.val = o.first ∧
    l.seeds.map (bytes ·.val) = o.seeds
  key : ∃ v ∈ keyAt s o.S, HasKey l.key v
  places : List.Forall₂ (IsPlace s) l.positions.val o.places
/-- Lengths and ranges. A position has a pick from Mask on. -/
def FitAttempt (p : Profile) (a : Attempt) : Prop := Sized 1536 (2 ^ 14) a.w.val ∧ a.shown.val.length = 64 * keepers p
structure FitPlace (p : Profile) (x : Place) : Prop where
  small : x.attempt.index < 128 ∧ x.kit.index < 512 ∧ x.turns.1 < p.m.val ∧ x.turns.2 < p.m.val
  took : FitAttempt p x.took
  pick : x.pick.isSome ↔ x.step ≠ .Listed
structure FitList (p : Profile) (o : Opened) : Prop where
  coin : o.coin.index < 128 ∧ o.turn < p.m.val ∧ o.sealed.length = 64 * keepers p
  places : 1 ≤ o.places.length ∧ o.places.length ≤ 16 ∧ ∀ x ∈ o.places, FitPlace p x

/-! ## Claims -/
variable [X : Ext]
/-- A refusal that changes nothing, or a list that reads as the result with the answer appended. -/
def Stepped (s : Lasting) (l : list.List) (out : alloc.vec.Vec U8) (r : Outcome Unit) (l' : list.List) (out' : alloc.vec.Vec U8) :
    Except Abort (Opened × Bytes) → Prop
  | .ok (o, b) => r = .Ok () ∧ IsList s l' o ∧ FitList s.record.profile o ∧ bytes out'.val = bytes out.val ++ b
  | .error e => r = .Err e ∧ l' = l ∧ out' = out

/-- **The steps of a list** return on all told values of their lengths, where no stream runs dry. -/
def ListSteps : Prop := ∀ aes, Standard X aes → ∀ s l o (out : alloc.vec.Vec U8) (told : Slice U8), let n := keepers s.record.profile
  FitLasting s → IsList s l o → FitList s.record.profile o → out.val.length < 2 ^ 40 → let b := bytes told.val
  (∀ y ∈ o.listed s, list.List.start l s out ⦃ r => bytes r.val = bytes out.val ++ y ⦄) ∧
  (b.length = 32 * n → ∀ y ∈ (o.seeded s b).run, list.List.impl.seeds l s told ⦃ r l' => Stepped s l out r l' out (y.map (·, [])) ⦄) ∧
  ∀ (i : Usize) x, o.places[i.val]? = some x →
    (∀ y ∈ (o.mask s i.val x).run, list.List.mask l s i out ⦃ r l' out' => Stepped s l out r l' out' y ⦄) ∧
    (∀ y ∈ (o.opens s i.val x b).run, list.List.open l s i told out ⦃ r l' out' => Stepped s l out r l' out' y ⦄) ∧
    (∀ y ∈ (o.answer s i.val x b).run, list.List.answer l s i told out ⦃ r l' out' => Stepped s l out r l' out' y ⦄) ∧
    (∀ y ∈ (o.respond s i.val x).run, list.List.respond l s i out ⦃ r out' => Stepped s l out r l out' (y.map (o, ·)) ⦄) ∧
    (b.length = 1 + 32 * n → ∀ y ∈ (o.shows s i.val x b).run, list.List.show l s i told ⦃ r l' => Stepped s l out r l' out (y.map (·, [])) ⦄)

end Refine.OutsideTables
