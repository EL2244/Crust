import Refine.OutsideTables.Statement.Batch
import Refine.OutsideTables.Statement.Forms
import Refine.Frazil.Statement.Commit
import Rust.OutsideTables.Funs.Hand
/-! # Enrolment and the hand-off: what a helper sends and what a signer expands

Sections 3 and 4 of specs/outside-tables.md. The vectors have the numbers of that file: 0 and 1 for wires, 2 and 3 for products, 4 for y
and s₁, 5 for d, 9 for a wrap and 10 for a seed. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Share)
open outside_tables.batch (Made)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (residues deg ringBits places scaleOf slotAt ceilDiv chainTo spreadOf rounding matrix signed)

/-! ## A signer's shares, from its layer keys -/
section
variable (p : Profile) (layer : List Bytes) (j : ℕ)
/-- Σ L_(a,s) r_aj over the senders O, for a vector with n residues. -/
def share (z : Home) (v : ℕ × ℕ) (O : List ℕ) (s n : ℕ) : Option Vals := total O fun a => (pairOf layer[a]! z v a j n).map (· * weightAt p O a s)
/-- A row of a, weighed for values with w coordinates that go round the slots: value k lies in slot k mod κ, at row k / κ. -/
def spread (O : List ℕ) (a w : ℕ) (row : ℕ → Fp) (i : ℕ) : Fp :=
  row (w * (i / w / slots p) + i % w) * (weightAt p O a (i / w % slots p)).1 0
/-- The shares of û (w = 1, vector 0) or of λ û (w = 4, vector 2). -/
def roundShare (x : Item) (O : List ℕ) (w : ℕ) : Option (ℕ → Fp) :=
  total O fun a => (drawP (stream layer[a]! (.hand x) (if w = 1 then 0 else 2) a j) (w * rows p) 0).map fun y => spread p O a w y.1
/-- The shares of the key for S. The first h + 1 senders hold s₁ and the wires, with the weights of s₁ at the point -1. -/
def keyShare (kid : Bytes) (S : ℕ) : Option Keyed := do
  let z := Home.enrol kid S; let first := (enrollers p S).take (keepers p)
  let wires ← share p layer j z (0, 1) first 0 132
  let products ← share p layer j z (2, 3) (enrollers p S) 0 512
  let s₁ ← total first fun a => (longOf layer[a]! z a j).map (· * fun _ => weight pointQ (-1) (setOf first) a)
  pure ⟨s₁, wires, products⟩
end

/-! ## A helper's messages toward the signers O' -/
section
variable (sh : Share) (layer : List Bytes) (O' : List ℕ)
abbrev pro : Profile := sh.record.profile
def kidOf : Bytes := bytes sh.record.kid.val
/-- The points of λ and λ' in slot s. -/
def lock (s : ℕ) : Vals := (sh.locks.val.map vals).getD s 0
/-- A row: the values less the streams toward all signers. -/
def row (z : Home) (v : ℕ × ℕ) (l : Lens) (x : Vals) : Option Bytes :=
  (total O' fun j => pairOf layer[j]! z v sh.me.val j l.1).map fun r => valBytes l (x - r)
/-- Σ_j r_aj(4). -/
def hidden (z : Home) : Option (ℕ → Fq) := total O' fun j => longOf layer[j]! z sh.me.val j
/-- The pads of a maker with the other makers in O, for n residues under the vector v. -/
def makerPad (x : Item) (v n : ℕ) (O : List ℕ) : Option (ℕ → Fq) := total (O.filter (· ≠ sh.me.val)) fun l =>
  (drawQ (prf layer[l]! "frazil-outside/makers" (x.title ++ le 1 v ++ ends sh.me.val l)) n 0).map fun y => signed (sh.me.val < l) y.1
/-- The chain of part a, for T_a - h honest makers. -/
def chainOf (p : Profile) (a : ℕ) : ℕ × ℕ := chainTo (ceilDiv (spreadOf p.inner a) (17424 * (makers p a - p.h.val)))
/-- Value i of the noise of part a, which reads stream i mod 4 of the part. -/
def noiseAt (p : Profile) (seed : Bytes) (a i : ℕ) : ℤ :=
  Refine.Moulin.Draw.gaOf (fun l => oracle "moulin-core/seed" ([seed, [], le 8 (4 * a + l)].flatMap Fips204.Keccak.encodeString))
    (Moulin.Sampler.weights (chainOf p a).1 (chainOf p a).2) i
/-- pr(L_a k x(a)) at place i, for the makers O and the points x in a slot. -/
def ringShare (x : List U64) (slot a : ℕ) (O : List ℕ) (i : ℕ) : ℕ :=
  let p := (pro sh).inner; let m := deg p; let n := ringBits p a
  prG m n (weight (pointG m n) (inG m n (slotAt p slot)) (setOf O) sh.me.val * (scaleOf p a : GR m n) * laneG m n (places a) x i)

variable (m : Made) (fresh : Bytes)
def itemOf (kind y : ℕ) : Item := ⟨bytes m.rid.val, kind, y⟩
/-- y_a (part 0) or y'_a (part 1) of attempt y. -/
def noise (y a : ℕ) : ℕ → Fq := fun i =>
  let seed := digest "frazil-outside/noise" (fresh ++ bytes sh.own.val ++ le 1 sh.me.val ++ bytes m.digest.val ++ (itemOf m 0 y).title)
  let x := ((m.x.val.map fun x => (x.val[a]!).val).getD y [])
  rounding (ringBits (pro sh).inner a) (ringShare sh x (y % slots (pro sh)) a (makersOf (pro sh) a m.order.turn.val y) i) (noiseAt (pro sh) seed a i)
/-- A y. -/
def image (y : ℕ → Fq) (i : ℕ) : Fq := if h : i < 6 * 256 then (matrix sh.record.group).app (fun k => y k) ⟨i, h⟩ else 0
/-- The digits of d_a from R₂, and then y_a under its pad from R₁, less the streams and the cover on the tokens κ at a keeper. -/
def makerBytes (y : ℕ) (κ : Vals) : Option Bytes := do
  let p := pro sh; let x := itemOf m 0 y; let τ := m.order.turn.val; let r := p.digits.val
  let wide := sh.me.val ∈ makersOf p 0 τ y
  let d := noise sh m fresh y 1 + (if wide then image sh (noise sh m fresh y 0) else 0) + (← makerPad sh layer x 5 1536 (makersOf p 1 τ y))
  let digits := pack r ((residues 1536 d).map fun d => 2 ^ r * d / q)
  if wide then
    let pad ← makerPad sh layer x 4 1280 (makersOf p 0 τ y)
    let off ← if sh.me.val ∈ keepersOf p τ y then do
        pure ((← hidden sh layer O' (.hand x)) + (← coverOf (kidOf sh) x sh.me.val κ.1 (κ.2 1))) else pure 0
    pure (digits ++ pack 23 (residues 1280 (noise sh m fresh y 0 + pad - off)))
  else pure digits
/-- The first sums of the rows of û and λ û: row t packs the coefficients κ t + s under 256. -/
def secondAtRow (y s t : ℕ) : Fp := let i := slots (pro sh) * t + s
  if i < 256 then cast ((m.u.val.map (nats ·.val)).getD y []) i else 0
def packedSecond (y : ℕ) : Vals := ∑ s ∈ Finset.range (slots (pro sh)), indicator (pro sh) s sh.me.val * (secondAtRow sh m y s, 0)
def packedLocked (y : ℕ) : Vals := ∑ s ∈ Finset.range (slots (pro sh)),
  indicator (pro sh) s sh.me.val * (fun i => secondAtRow sh m y s (i / 4) * (lock sh s).1 (i % 4), 0)
/-- All that is sent for attempt y, and the two commitments of a keeper. -/
def attemptBytes (y : ℕ) : Option (Bytes × Bytes) := do
  let p := pro sh; let x := itemOf m 0 y; let τ := m.order.turn.val; let a := sh.me.val; let keeps := a ∈ keepersOf p τ y
  let κ ← total (if keeps then O' else []) fun j => tokenOf layer[j]! x a j
  let terms ← if a ∈ makersOf p 1 τ y then makerBytes sh layer O' m fresh y κ else pure []
  let wires ← if a ∈ sendersOf p τ y then row sh layer O' (.hand x) (0, 1) (rows p, 0) (packedSecond sh m y) else pure []
  let products ← row sh layer O' (.hand x) (2, 3) (4 * rows p, 0) (packedLocked sh m y)
  let wrap ← if keeps then row sh layer O' (.hand x) (9, 9) (0, 2 * keepers p) (0, drawK (wrapTape (kidOf sh) x a κ.1) 0) else pure []
  pure (terms ++ wires ++ products ++ wrap, if keeps then showing (kidOf sh) x a 0 (κ.2 0) ++ showing (kidOf sh) x a 1 (κ.2 1) else [])
/-- The products of a kit with n places: λ r̂ and each f^P ∘ a^P, and in K each f⁰ (a² + λ') and f¹ a², and then each λ' b_j. -/
def kitProducts (n : ℕ) (lock w : Vals) (bit : ℕ → K) : Vals :=
  (fun i => if i < 4 then lock.1 i * w.1 0 else circ (fun k => w.1 (5 + 8 * ((i - 4) / 6) + k)) (fun k => w.1 (1 + k)) ((i - 4) % 6),
    fun i => if i < 2 * n then w.2 (1 + i) * (w.2 0 + if i % 2 = 0 then lock.2 0 else 0) else lock.2 0 * bit (i - 2 * n))
def kitWires (y : ℕ) : Vals := (m.wires.val.map vals).getD y 0
def kitBits (y j : ℕ) : K := inE (deg (pro sh).inner) ((m.bits.val.map (nats ·.val)).getD y [])[j]!
/-- The first sums of the rows of bundle b, and these rows. -/
def packedWires (b : ℕ) : Vals := let κ := slots (pro sh); ∑ s ∈ Finset.range κ, indicator (pro sh) s sh.me.val * kitWires m (κ * b + s)
def packedProducts (b : ℕ) : Vals := let κ := slots (pro sh); ∑ s ∈ Finset.range κ,
  indicator (pro sh) s sh.me.val * kitProducts (keepers (pro sh)) (lock sh s) (kitWires m (κ * b + s)) (kitBits sh m (κ * b + s))
def bundleBytes (b : ℕ) : Option Bytes := do
  let p := pro sh; let z := Home.hand (itemOf m 1 b)
  let wires ← if sh.me.val ∈ sendersOf p m.order.turn.val b then row sh layer O' z (0, 1) (wireLens p) (packedWires sh m b) else pure []
  let products ← row sh layer O' z (2, 3) (productLens p) (packedProducts sh m b)
  pure (wires ++ products)
/-- The commitment of a keeper to its seed for coin i. -/
def coinBytes (i : ℕ) : Bytes := let x := itemOf m 2 i
  if sh.me.val ∈ keepersOf (pro sh) m.order.turn.val i then
    commitTo (kidOf sh) x sh.me.val (kBytes (O'.map fun j => drawK (stream layer[j]! (.hand x) 10 sh.me.val j) 0 0).sum)
  else []
end
/-- The MAC of helper a toward j on its commitments. -/
def verdictMac (key rid shown : Bytes) (a j : ℕ) : Bytes := mac key "frazil-outside/verdict" (rid ++ digest "frazil-outside/shown" shown) a j
/-- The hand-off. -/
def handOff (sh : Share) (layer : List Bytes) (m : Made) (fresh : Bytes) : Option Bytes := do
  let p := pro sh; let O' := numbers p m.order.signers.val
  let attempts ← (List.range (count m.order 0)).mapM (attemptBytes sh layer O' m fresh)
  let bundles ← (List.range (count m.order 1 / slots p)).mapM (bundleBytes sh layer O' m)
  let shown := attempts.flatMap (·.2) ++ (List.range (count m.order 2)).flatMap (coinBytes sh layer O' m)
  pure (attempts.flatMap (·.1) ++ bundles.flatten ++ shown ++ O'.flatMap fun j => verdictMac layer[j]! (bytes m.rid.val) shown sh.me.val j)
/-- The points of the wires and of the products of an enrolment. -/
def keyWires (sh : Share) : Vals := (fun i => if i < 128 then cast (nats sh.gamma.val) i else (lock sh 0).1 (i - 128), (lock sh 0).2)
def keyProducts (sh : Share) : Vals := (fun i => cast (nats sh.gamma.val) (i / 4) * (lock sh 0).1 (i % 4), 0)
/-- The rows of an enrolment. -/
def enrolment (sh : Share) (layer : List Bytes) (S : ℕ) : Option Bytes := do
  let p := pro sh; let O' := numbers p S; let z := Home.enrol (kidOf sh) S
  let first ← if sh.me.val ∈ (enrollers p S).take (keepers p) then do
      let s₁ := cast (nats sh.s1.val) - (← hidden sh layer O' z)
      let wires ← row sh layer O' z (0, 1) (132, 1) (keyWires sh)
      pure (pack 23 (residues 1280 s₁) ++ wires)
    else pure []
  let products ← if sh.me.val ∈ enrollers p S then row sh layer O' z (2, 3) (512, 0) (keyProducts sh) else pure []
  pure (first ++ products)

/-! ## Claims -/
variable [X : Ext]
abbrev Layer := Slice (Array U8 32#usize)
def keysOf (layer : Layer) : List Bytes := layer.val.map (bytes ·.val)
omit X in
/-- **Byte forms** of vectors under 2^32 places. take returns on all bytes. -/
def Packs : Prop := Words64 → ∀ (a : Array Usize 2#usize) l, IsLens a l → l.1 < 2 ^ 32 → l.2 < 2 ^ 32 → hand.bytes a ⦃ r => r.val = valLen l ⦄ ∧
  (∀ x v (out : alloc.vec.Vec U8), Has l x v → out.val.length < 2 ^ 50 → hand.put x out ⦃ r => bytes r.val = bytes out.val ++ valBytes l v ⦄) ∧
  (∀ b : Slice U8, hand.take b a ⦃ r => Matches (Has l) r (orElse .Malformed (readVals l (bytes b.val))) ⦄) ∧
  ∀ v, (valBytes l v).length = valLen l ∧ ∃ w ∈ readVals l (valBytes l v), (∀ i < l.1, w.1 i = v.1 i) ∧ ∀ i < l.2, w.2 i = v.2 i

omit X in
/-- **A signer's shares,** for lists of distinct helpers. -/
def Expands : Prop := Words64 → ∀ p (layer : Layer) (j : Usize), Row p → layer.val.length = parties p →
  (∀ O : Slice Usize, (nats O.val).Nodup → (∀ a ∈ nats O.val, a < p.m.val) →
    (∀ z (v : Array U8 2#usize) w (s : Usize) a l y, nats v.val = [w.1, w.2] → s.val < slots p → IsLens a l → l.1 < 2 ^ 32 → l.2 < 2 ^ 32 →
      share p (keysOf layer) j.val (home z) w (nats O.val) s.val l.1 = some y → hand.shares p (layer, j) (z, v) O s a ⦃ (Has l · y) ⦄) ∧
    ∀ x (w : Usize) y, w.val = 1 ∨ w.val = 4 → roundShare p (keysOf layer) j.val (item x) (nats O.val) w.val = some y →
      hand.round p (layer, j) x O w ⦃ r => Holds (256 * w.val) r.val.val y ⦄) ∧
  ∀ (kid : Digest) (S : U64) y, keyShare p (keysOf layer) j.val (bytes kid.val) S.val = some y → hand.keyed p (layer, j) kid S ⦃ (HasKey · y) ⦄

/-- **A helper's messages.** -/
def Hands : Prop := ∀ aes, Standard X aes → ∀ sh (layer : Layer), FitShare sh → layer.val.length = parties (pro sh) →
  (∀ (S : U64) b, enrolment sh (keysOf layer) S.val = some b → hand.enrol sh layer S ⦃ r => bytes r.val = b ⦄) ∧
  (∀ m (fresh : Array U8 48#usize) without b, FitMade (pro sh) m → handOff sh (keysOf layer) m (bytes fresh.val) = some b →
    hand.send sh layer m fresh without ⦃ r => bytes r.val = b ⦄) ∧
  ∀ (key : Array U8 32#usize) (rid : Digest) (shown : Slice U8) (a j : Usize) without, hand.verdict key rid shown (a, j) without ⦃ r =>
    bytes r.val = verdictMac (bytes key.val) (bytes rid.val) (bytes shown.val) a.val j.val ⦄

end Refine.OutsideTables
