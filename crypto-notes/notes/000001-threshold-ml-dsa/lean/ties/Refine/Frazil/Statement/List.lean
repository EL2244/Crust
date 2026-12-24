import Refine.Frazil.Statement.Forms
import Refine.Frazil.Statement.Garble
import Refine.Frazil.Statement.Stock
import MoulinTables.Statement.Wire.Rings
import Rust.Frazil.Funs.List
/-! # An open list at a signer

Sections 6, 7 and 10 to 12 of specs/frazil.md, with section 3 of specs/moulin-on-coverings.md: the entries List and Step, after the tests on items. A step gives an answer or a
refusal. It has no value if a stream holds too few good strings. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.list (Signer)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP)
open _root_.MoulinCores (Chal)
open _root_.MoulinTables.Two (weigh)

/-! ## What a signer keeps -/
/-- The points of s₁ in lane l. -/
def lanePoints (sh : key.Share) (l : ℕ) : Vec 5 Fq := fun i => (nats (sh.lanes.val[l]!).val)[i.val]!
/-- For each lane and polynomial, minus and then plus its points times the weight of the lane. -/
def Turned (sh : key.Share) (v : List U32) : Prop := v.length = 2560 * lanes sh.group.profile ∧
  ∀ l < lanes sh.group.profile, ∀ i : Fin (5 * 256),
    let x := laneWeight sh.group.profile l sh.me.val * lanePoints sh l i
    let n := 2560 * l + 512 * (i.val / 256) + i.val % 256
    IsQ v[n]! (-x) ∧ IsQ v[n + 256]! x
/-- The keys whose seeds a signer reads after the message, and its share with the vectors that it reads then. With fixed signers
these are the second keys and the vectors of the move. -/
def seedKeys (s : Signer) : seed_engine.keys.Keys := s.second.elim s.keys (·.1)
def working (s : Signer) : key.Share :=
  { s.share with lanes := s.second.elim s.share.lanes (·.2.lanes), gamma := s.second.elim s.share.gamma (·.2.gamma) }
/-- Second keys and a move stand at a fixed signer, and at no holder of another row. This asks for shapes alone, and does not say that
the keys come from the second set-up. -/
def Second (sh : key.Share) : Option (seed_engine.keys.Keys × fixed.Moved) → Prop
  | none => ¬ Fixed sh.group.profile
  | some (k, m) => let p := sh.group.profile
    Fixed p ∧ Seeded k ∧ Serves k.terms p ∧ (m.lanes.val.length = lanes p ∧ ∀ v ∈ m.lanes.val, Sized 1280 q v.val) ∧
      (Three p → Sized 128 P m.gamma.val)
structure SignerOn (R : Profile → Prop) (K : seed_engine.keys.Keys → Prop) (s : Signer) : Prop where
  share : ShareOn R s.share
  keys : K s.keys ∧ MadeOn s.share s.keys
  layer : keyList s.layer.val = layerKeys s.keys (bytes s.share.group.kid.val)
  table : HasTable s.table s.share.group
  turns : Turned (working s) s.turns.val.val
  second : Second s.share s.second
  own : s.sealed.map ownBytes = ownOf s.share s.keys
abbrev FitSigner := SignerOn Listed Fit
abbrev ServedSigner := SignerOn Served Seeded

/-- What a list keeps of a pick: the number of the offset, the high bits, c̃, c and c c*. -/
structure Taken where (offset : ℕ) (w₁ : List ℕ) (ct : Bytes) (c cc : List ℤ)
def taken (r : moulin_core.pick.Pick) : Taken := ⟨r.offset.val, nats r.w1.val, bytes r.ctilde.val, ints r.c.val, ints r.cc.val⟩
def Chosen.taken (x : Chosen) : Taken := ⟨x.pick.offset.val, List.ofFn fun i => (x.w₁ i).val, x.pick.ct, List.ofFn x.pick.c,
  List.ofFn (Common.Negacyclic.mul x.pick.c (Common.Negacyclic.conj x.pick.c))⟩
/-- An open list. points holds those of the coin, and then those of ξ and λ of each signer. numbers holds the point of T(c) plus the mask
for each pick, and accept the own accept key, filled to 64 bytes, for each body that was sent. waits says that it started on an
announcement and lacks its approval. own is the own key of the coin until the terms for keys leave, index says that the index goes
first, and rests holds what each body then keeps back. -/
structure Opened where
  coin : Ident
  positions : List (Ident × Ident)
  signers : ℕ
  (mu first d : Bytes)
  steps : ℕ
  chain : Bytes
  points : List K
  shown : Bytes
  picks : List Taken
  numbers : List ℕ
  accept : List Bytes
  waits : Bool
  own : K
  index : Bool
  rests : List Bytes
def opened (l : list.List) : Opened :=
  ⟨ident l.coin, l.positions.val.map fun x => (ident x.1, ident x.2), l.signers.val, bytes l.mu.val, bytes l.first.val, bytes l.d.val,
    l.steps.val, bytes l.chain.val, elsK l.points.val, bytes l.shown.val, l.picks.val.map taken, nats l.numbers.val,
    l.accept.val.map (bytes ·.val), l.unapproved, elK l.own, l.index, owned l.rests.val⟩
/-- S holds T holders, and j among them. With fixed signers it is their set. -/
def Signs (p : Profile) (j S : ℕ) : Prop := (rising S).length = p.t.val ∧ S < 2 ^ p.n.val ∧ S.testBit j ∧ (Fixed p → S = p.signers.val)
/-- The lengths and ranges of a list at holder j. -/
structure FitList (p : Profile) (j : ℕ) (o : Opened) : Prop where
  signers : Signs p j o.signers
  points : o.points.length = 2 + 3 * p.t.val
  picks : o.picks.length ≤ o.positions.length ∧ o.positions.length ≤ 16 ∧
    ∀ y ∈ o.picks, ∃ x : Chosen, y = x.taken ∧ MoulinTables.Fit x.pick.c
  numbers : o.numbers.length = o.picks.length ∧ ∀ v ∈ o.numbers, v < m₀ p
  accept : if Three p then o.accept.length ≤ o.picks.length else o.accept.length = o.picks.length
  steps : o.steps ≤ o.picks.length + o.accept.length ∧ if o.steps = 0 then o.picks = [] else o.shown.length = 64
  rests : (o.index → Pulls p 4) ∧ o.rests.length = if o.index then o.accept.length else 0
/-- Each listed attempt that is held has its commitment. -/
def Committed (m : Store) (o : Opened) : Prop := ∀ x ∈ o.positions, m.attemptMark x.1 ≠ some .Sent

/-! ## The number and the response -/
/-- The point v(j) of T(c) plus the mask, from the points u of û, g of g₀Γ or Γ̂, and r of r̂, modulo m. -/
def maskedPoint (m : ℕ) (c : Chal) (u g : List ℕ) (r : ℕ) : ℕ :=
  (weigh (R := ZMod m) c (fun i => u[i.val]!) (fun i => g[i.val]!) + r).val
/-- Z_t, for κ lanes with the weights ℓ, the points s of s₁ in each lane and the packed points μ. -/
def respond (κ : ℕ) (ℓ : ℕ → Fq) (s : ℕ → Vec 5 Fq) (μ : ℕ → Fq) (c : Chal) (t : ℕ) : Fq :=
  μ t + ∑ i : Fin (5 * 256) with i.val / κ = t, ℓ (i.val % κ) * Common.scale c (s (i.val % κ)) i

/-! ## Pads -/
def signed {R : Type} [CommRing R] (plus : Bool) (x : R) : R := if plus then x else -x
/-- Terms over K with the next elements of all streams. -/
def paddedK (pads : List (Tape × Bool)) (terms : List K) : Bytes :=
  terms.zipIdx.flatMap fun x => kBytes (x.1 + (pads.map fun t => kOf (read t.1 (32 * x.2) 32)).sum)
/-- The sum of the pads of one term modulo P. -/
def padP (pads : List (Tape × Bool)) : Option Fp :=
  (pads.mapM fun t => (Large.belowP t.1 0).map fun y => signed t.2 (y.1 : Fp)).map List.sum
/-- The sums of the pads of n terms in the field of P^6 elements. -/
def padSix (pads : List (Tape × Bool)) (n : ℕ) : Option (ℕ → Six) :=
  (pads.mapM fun t => (Large.manyBelowP t.1 (6 * n) 0).map fun y => (y.1, t.2)).map fun l g =>
    (l.map fun y => signed y.2 (sixFrom (y.1.drop (6 * g)))).sum

/-- An answer or a refusal, if the streams hold enough good strings. -/
abbrev Try := ExceptT Abort Option
def must {α : Type} (e : Abort) (x : Option α) : Try α := some (orElse e x)
def drawn {α : Type} (x : Option α) : Try α := x.map .ok
/-- A masked position that waits for its body: its kit, the streams of the batch of the kit, its index, and the reported number. -/
structure Waiting where (kit : items.Kit) (σ : Source) (index told : ℕ)

namespace Opened
variable (aes : Cipher) (s : Signer) (m : Store) (o : Opened)
/-- The challenge at position i. -/
def challenge (i : ℕ) : Chal := fun k => ((o.picks[i]?.map (·.c)).getD [])[k.val]!
/-- The names of the attempt and of the kit at position i. -/
def attemptAt (i : ℕ) : Ident := (o.positions.map (·.1))[i]!
def kitAt (i : ℕ) : Ident := (o.positions.map (·.2))[i]!
/-- The streams of pads for a use and a position toward all other signers, each with whether it is added. -/
def pads (use i : ℕ) : List (Tape × Bool) :=
  let j := s.share.me.val
  let kid := bytes s.share.group.kid.val
  ((rising o.signers).filter (· ≠ j)).map fun l => (prf (layerKeys s.keys kid)[l]! "frazil/pad"
    (kid ++ o.d ++ le 1 use ++ le 1 i ++ le 1 (min j l) ++ le 1 (max j l)), decide (j < l))
/-- L_j over the signers, in K at a slot and modulo P at 0. -/
def weightK (slot : ℕ) : K := weight (pointE (deg s.share.group.profile)) (slotK s.share.group.profile slot) o.signers s.share.me.val
def weightP : Fp := weight pointP 0 o.signers s.share.me.val

/-- Pick at position i, and the number. -/
def pickAt (i : ℕ) : Try (Opened × Bytes) := do
  let p := s.share.group.profile
  let a ← must .Used (m.attempt (o.attemptAt i))
  let y ← drawn (shiftOf o.shown o.first i)
  let x ← must .Test (chosen (matrix s.share.group) o.mu (fun k => (nats a.1.w.val)[k.val]!) y)
  let kit ← must .Used (a.1.kit <|> (m.kit (o.kitAt i)).map (·.1.1))
  let v := maskedPoint (m₀ p) x.pick.c (nats a.1.data.u.val) (nats (if Three p then (working s).gamma else a.1.data.gamma).val) kit.mask.val
  pure ({ o with picks := o.picks ++ [x.taken], numbers := o.numbers ++ [v] }, challengeBytes x.pick)
/-- The tag from a toward b on the newest digest, of whom one is the signer itself. -/
def tag (a b : ℕ) : K :=
  let kid := bytes s.share.group.kid.val
  tagOf (layerKeys s.keys kid)[if a = s.share.me.val then b else a]! kid o.d a b
/-- The terms for the keys of the coin. A sealed key adds its tag toward each other signer. -/
def coinKeys : Bytes :=
  let j := s.share.me.val
  let x i := o.points.getD i 0
  let gap b := x b + kOf ((o.shown.drop (32 * b)).take 32)
  paddedK (o.pads s 1 0) ((List.range s.share.group.profile.t.val).map fun l =>
    (x (2 + 3 * l) + (x (3 + 3 * l) * gap 0 + x (4 + 3 * l) * gap 1)) * o.weightK s 0 +
      if Guarded s.share.group.profile ∧ (rising o.signers)[l]! ≠ j then o.tag s j (rising o.signers)[l]! else 0)
/-- The own key is erased. A sealed key first starts its chain on it, plus the tags of all others. -/
def tagged : Opened :=
  let j := s.share.me.val
  { o with own := 0, chain := if Guarded s.share.group.profile then
      chainStart o.d j (kBytes (o.own + (((rising o.signers).erase j).map (o.tag s · j)).sum)) else o.chain }
/-- The body of the next position from its terms and both keys. The chain moves, and the accept key is kept. If the index goes first,
eight zero bytes stand ahead of the response, and all behind them is kept back. -/
def sealed (a : items.Attempt) (terms reject accept : Bytes) : Opened × Bytes :=
  let p := s.share.group.profile
  let j := s.share.me.val
  let i := o.accept.length
  let Z := respond (lanes p) (laneWeight p · j) (lanePoints (working s)) ((nats a.packed.val)[·]!) (o.challenge i)
  let body := wrapped o.d i o.chain (terms ++ locked o.d i j (lockKey (Guarded p) (o.kitAt i) accept)
    ((if o.index then List.replicate 8 0 else []) ++ pack 23 ((List.range (bundles p)).map fun t => (Z t).val)))
  ({ o with chain := chainRejected o.chain reject, accept := o.accept ++ [accept ++ List.replicate (64 - accept.length) 0]
            rests := if o.index then o.rests ++ [body.drop (terms.length + 8)] else o.rests },
    if o.index then body.take (terms.length + 8) else body)
/-- The next body in two rounds. -/
def bodyTwo : Try (Opened × Bytes) := do
  let p := s.share.group.profile
  let i := o.accept.length
  let a ← must .Used (m.attempt (o.attemptAt i))
  let terms ← drawn (bodyTerms p s.share.me.val o.signers (garblers p a.2.turn.val (o.attemptAt i).2) o.numbers[i]!
    (nats a.1.data.labels.val) (nats a.2.steps.val.val) (o.pads s 3 i))
  pure (o.sealed s a.1.data terms (bytes (a.1.keys.val[0]!).val) (bytes (a.1.keys.val[1]!).val))
/-- The positions that wait, if all their kits are held. -/
def waiting (told : List ℕ) : Option (List Waiting) := told.zipIdx.mapM fun x =>
  let y := o.kitAt (o.accept.length + x.2)
  (m.kit y).map fun k => ⟨k.1.1, ofBatch aes (seedKeys s) (bytes k.2.rid.val), y.2, x.1⟩
/-- The terms for the keys of the keepers, which the first kit w gives. A keeper moves its chain. -/
def keepers (w : Waiting) (l : List Waiting) : Try (Opened × Bytes) := do
  let j := s.share.me.val
  let G := (rising o.signers).take (late s.share.group.profile + 1)
  let pad ← drawn (padSix (o.pads s 2 o.accept.length) G.length)
  let term g := w.σ.pointSix (keeperKeyAt w.index g) (2 ^ g) + (l.zipIdx.map fun x =>
    x.1.σ.pointSix (keeperBlindAt x.1.index g) 0 * inSix ((o.numbers[o.accept.length + x.2]! : Fp) - x.1.told)).sum
  pure (if j ∈ G then { o with chain := chainKept o.chain (sixBytes (w.σ.ownSix (keeperKeyAt w.index j) (2 ^ j))) } else o,
    G.zipIdx.flatMap fun g => sixBytes (term g.1 * inSix (o.weightP s) + pad g.2))
/-- The next body in three rounds. -/
def bodyThree (w : Waiting) : Try (Opened × Bytes) := do
  let p := s.share.group.profile
  let j := s.share.me.val
  let i := o.accept.length
  let a ← must .Used (m.attempt (o.attemptAt i))
  let b := inE (deg p) (nats w.kit.bits.val)[firstCell p w.told]!
  let seed l n := w.σ.pointK (seedAt w.index l + 2 * n) w.kit.slot.val (2 ^ l)
  let own n := w.σ.ownK (seedAt w.index j + 2 * n) (2 ^ j)
  let terms := (rising o.signers).map fun l => (seed l 0 + b * seed l 1) * o.weightK s w.kit.slot.val
  pure (o.sealed s a.1.data (paddedK (o.pads s 3 i) terms) (kBytes (own 0)) (kBytes (own 0 + own 1)))
/-- Runs steps in turn and joins their bytes. -/
def inTurn {α : Type} (f : Opened → α → Try (Opened × Bytes)) (l : List α) : Try (Opened × Bytes) :=
  l.foldlM (init := (o, [])) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2)
/-- Release: the terms for the keepers and the bodies, for the reported numbers. -/
def release (told : List ℕ) : Try (Opened × Bytes) := do
  match ← must .Used (o.waiting aes s m told) with
  | [] => pure (o, [])
  | w :: l =>
    let a ← o.keepers s w (w :: l)
    let b ← a.1.inTurn (bodyThree s m) (w :: l)
    pure (b.1, a.2 ++ b.2)
/-- Mask: the masked terms of c positions from position i on. -/
def masks (i c : ℕ) : Option Bytes :=
  ((List.range' i c).mapM fun n => (padP (o.pads s 4 n)).map fun x => o.weightP s * (o.numbers[n]! : ℕ) + x).map pBytes
/-- The kits of these positions are marked as masked. -/
def marked (i c : ℕ) : Store := ((o.positions.drop i).take c).foldl (fun m x => m.markKit x.2 (some .Masked)) m

/-- **Step** on c positions and a reply: the answer, the list and the memory. -/
def step (c : ℕ) (reply : Bytes) : Try (Bytes × Opened × Store) := do
  let p := s.share.group.profile
  let named := o.picks.length
  let masked := named - o.accept.length
  if (o.steps = 0 ∧ reply.length ≠ 64) ∨ o.positions.length < named + c ∨ c + masked = 0 then throw .Malformed
  let told ← if o.steps = 0 then pure [] else must .Malformed (unpackP masked reply)
  let a ← inTurn { o with shown := if o.steps = 0 then reply else o.shown } (pickAt s m) (List.range' named c)
  let o' := { a.1 with d := stepDigest o.d c a.2 reply, steps := o.steps + 1 }
  let first := o.accept = [] ∧ 0 < (if Three p then masked else c)
  let keys := if first then o'.coinKeys s else []
  let o' := if first then o'.tagged s else o'
  if Three p then
    let b ← o'.release aes s m told
    let x ← drawn (o'.masks s named c)
    pure (keys ++ b.2 ++ x, b.1, o.marked m named c)
  else
    let b ← o'.inTurn (fun o _ => o.bodyTwo s m) (List.range c)
    pure (keys ++ b.2, b.1, m)

/-- The bodies that are due at a Step on c positions. -/
def due (p : Profile) (c : ℕ) : ℕ := if Three p then o.picks.length - o.accept.length else c
/-- The list waits, and a body is due. -/
def HoldsBack (p : Profile) (c : ℕ) : Prop := o.waits ∧ 0 < o.due p c
/-- The tests on lengths, on c and on the range of the reported numbers pass. -/
def Tested (c : ℕ) (reply : Bytes) : Prop := let masked := o.picks.length - o.accept.length
  o.picks.length + c ≤ o.positions.length ∧ 0 < c + masked ∧ if o.steps = 0 then reply.length = 64 else (unpackP masked reply).isSome
/-- The list waits, and has this d₁, S and μ. -/
def Lacks (d : Bytes) (S : ℕ) (μ : Bytes) : Prop := o.waits ∧ o.first = d ∧ o.signers = S ∧ o.mu = μ
end Opened

/-- **List**, for signers S, μ, a coin of the batch rid, the positions, and d_a with the kit of each: the list and the answer. On an
announcement the list waits. A sealed key starts no chain on its own key here. -/
def starts (aes : Cipher) (s : Signer) (S : ℕ) (μ : Bytes) (coin : Ident) (rid : Bytes) (positions : List (Ident × Ident))
    (digests : List (Bytes × Ident)) (waits : Bool := false) (index : Bool := false) : Opened × Bytes :=
  let σ := ofBatch aes (seedKeys s) rid
  let j := s.share.me.val
  let d₁ := withForm s.share.group.profile (listDigest s.share.group S μ coin digests) index
  let own := σ.ownK (coinKeyAt coin.2 j) (2 ^ j)
  let κ b := σ.pointK (coinAt coin.2 + 2 * b) 0 0
  let gate l := [σ.pointK (coinKeyAt coin.2 l) 0 (2 ^ l), σ.pointK (coinKeyAt coin.2 l + 2) 0 0, σ.pointK (coinKeyAt coin.2 l + 4) 0 0]
  let o : Opened := ⟨coin, positions, S, μ, d₁, d₁, 0, chainStart d₁ j (if Guarded s.share.group.profile then [] else kBytes own),
    [κ 0, κ 1] ++ (rising S).flatMap gate, [], [], [], [], waits, own, index, []⟩
  (o, paddedK (o.pads s 0 0) [κ 0 * o.weightK s 0, κ 1 * o.weightK s 0])

/-! ## Claims -/
variable [X : Ext]
/-- **A signer** from a share and the keys on which it was made. The reading of a list loses nothing. -/
def Signers : Prop := Function.Injective opened ∧ ∀ aes, Real X aes → ∀ (R : Profile → Prop) (K : seed_engine.keys.Keys → Prop) on sh k x,
  (∀ p, R p → Served p) → ShareOn R sh → EitherBy on k → K k → MadeOn sh k → Second sh x →
  Signer.new sh k x ⦃ s => SignerOn R K s ∧ s.share = sh ∧ s.keys = k ∧ s.second = x ∧ s.without = (0#u64, 0#u64) ⦄ ∧
  ∀ (s : Signer) rule, Signer.holds s rule ⦃ r => r = true ⦄

/-- **List** appends 64 bytes. -/
def Starts : Prop := ∀ aes, Real X aes → ∀ s, ServedSigner s → ∀ (S : U32) (μ rid : Digest) (coin : view.Name) positions
  (digests : Slice (Digest × view.Name)) (out : alloc.vec.Vec U8) waits (index : Bool), Signs s.share.group.profile s.share.me.val S.val →
  (index → Pulls s.share.group.profile 4) →
  coin.index.val < 128 → positions.val.length ≤ 16 → digests.val.length ≤ 16 → out.val.length < 2 ^ 40 →
  let x := starts aes s S.val (bytes μ.val) (ident coin) (bytes rid.val) (positions.val.map fun x => (ident x.1, ident x.2))
    (digests.val.map fun x => (bytes x.1.val, ident x.2)) waits index
  list.List.start s (S, μ, waits) (coin, rid) positions digests out index ⦃ l r =>
    opened l = x.1 ∧ bytes r.val = bytes out.val ++ x.2 ∧ x.2.length = 64 ∧ FitList s.share.group.profile s.share.me.val x.1 ⦄

/-- The bytes of the answer to a Step on c positions, while w positions wait for their bodies: the terms for the keys of the coin in
the first answer that has a body, in three rounds the terms for the keepers and the masked numbers, and the bodies or their first parts. -/
def answerLength (p : Profile) (first : Bool) (w c : ℕ) (index : Bool := false) : ℕ :=
  let bodies := if Three p then w else c
  (if first ∧ 0 < bodies then 32 * p.t.val else 0) + (if Three p ∧ 0 < w then 37 * (late p + 1) else 0) +
    (if index then headBytes p else bodyBytes p) * bodies + if Three p then (c * 49 + 7) / 8 else 0

/-- **Step** returns on all replies and counts of one byte, wherever the step of the specification has a value, that is, where the
streams of pads and of shifts hold enough good strings. An answer has under 2^17 bytes, and after a pass memory keeps its shape and each
listed attempt its commitment. A refusal leaves the memory, the coin and the positions, and the caller closes the list. The bytes that the
code has appended to out before a refusal are not fixed here: Holder.Signing shows that the party sends nothing then. -/
def Steps : Prop := ∀ aes, Real X aes → ∀ s, ServedSigner s → ∀ (l : list.List) (st : stock.Stock) (c : Usize) (reply : Slice U8)
  (out : alloc.vec.Vec U8), let p := s.share.group.profile
  FitList p s.share.me.val (opened l) → FitStock p st.val → Committed st.val (opened l) → c.val < 256 → out.val.length < 2 ^ 40 →
  ∀ x, (opened l).step aes s st.val c.val (bytes reply.val) = some x → list.List.step l s st c reply out ⦃ r l' st' out' =>
    match r, x with
    | .Ok (), .ok y => bytes out'.val = bytes out.val ++ y.1 ∧ y.1.length < 2 ^ 17 ∧ opened l' = y.2.1 ∧ st'.val = y.2.2 ∧
        FitList p s.share.me.val y.2.1 ∧ FitStock p y.2.2 ∧ Committed y.2.2 y.2.1
    | .Err e, .error e' => e = e' ∧ st' = st ∧ l'.coin = l.coin ∧ l'.positions = l.positions
    | _, _ => False ⦄

/-- **What a step keeps.** A pass names the next c positions of the same list and marks their kits alone. Earlier picks and numbers stay,
and so do μ, d₁, the wait, the points of the coin and, after the first step, the coin κ*. A body goes out once for each position, in order, and in
three rounds only for a position that an earlier step masked. On Served rows the answer has the length that answerLength counts. -/
def Keeps : Prop := ∀ aes s m (o : Opened) c reply y, FitList s.share.group.profile s.share.me.val o →
  o.step aes s m c reply = some (.ok y) → let o' := y.2.1
  o'.coin = o.coin ∧ o'.positions = o.positions ∧ o'.signers = o.signers ∧ o'.picks.length = o.picks.length + c ∧
  o'.picks.length ≤ o.positions.length ∧ o.accept <+: o'.accept ∧
  (if Three s.share.group.profile then y.2.2 = o.marked m o.picks.length c ∧ o'.accept.length = o.picks.length
  else y.2.2 = m ∧ o'.accept.length = o'.picks.length) ∧
  o.picks <+: o'.picks ∧ o.numbers <+: o'.numbers ∧ o'.mu = o.mu ∧ o'.first = o.first ∧ o'.points = o.points ∧ o'.steps = o.steps + 1 ∧
  (o.steps ≠ 0 → o'.shown = o.shown) ∧
  (Served s.share.group.profile → y.1.length = answerLength s.share.group.profile (decide (o.accept = [])) (o.picks.length - o.accept.length) c o.index) ∧
  o'.waits = o.waits ∧ o'.index = o.index ∧ o.rests <+: o'.rests

/-- **The wait changes no message.** The answer to List and each step are the same with the wait and without it. -/
def Unmoved : Prop := ∀ aes s w, (∀ S μ coin rid l ds index, let x := starts aes s S μ coin rid l ds false index
    starts aes s S μ coin rid l ds w index = ({ x.1 with waits := w }, x.2)) ∧
  ∀ m (o : Opened) c r, Opened.step aes s m { o with waits := w } c r = (fun y => (y.1, { y.2.1 with waits := w }, y.2.2)) <$> o.step aes s m c r

/-- What the caller reads of a list that waits: d₁, μ, S and the coin. -/
def waitingNames (w : list.Waiting) : Bytes × Bytes × ℕ × Ident := (bytes w.list.val, bytes w.mu.val, w.signers.val, ident w.coin)
/-- **The wait.** An approval ends it only if it names d₁, S and μ. A Step that fails the tests is refused as Malformed. -/
def Waits : Prop := Words64 → ∀ (s : Signer) (l : list.List), let o := opened l; let p := s.share.group.profile
  list.List.waiting l ⦃ r => r.map waitingNames = if o.waits then some (o.first, o.mu, o.signers, o.coin) else none ⦄ ∧
  (∀ d, list.List.named l d ⦃ r => (r = true ↔ o.first = bytes d.val) ⦄ ∧ ∀ S μ, list.List.approve l s d S μ ⦃ r l' =>
    (r = true ↔ o.Lacks (bytes d.val) S.val (bytes μ.val)) ∧ opened l' = { o with waits := o.waits && !r } ⦄) ∧
  ∀ (c : Usize) (reply : Slice U8), FitList p s.share.me.val o → c.val < 256 → list.List.holds_back l s c ⦃ r => (r = true ↔ o.HoldsBack p c.val) ⦄ ∧
    list.List.fits l c reply ⦃ r => (r = true ↔ o.Tested c.val (bytes reply.val)) ⦄ ∧
    (¬ o.Tested c.val (bytes reply.val) → ∀ aes m, o.step aes s m c.val (bytes reply.val) = some (.error .Malformed))

/-- **A rest moves out once.** The call gives the rest of a position, or nothing, and leaves nothing in its place. -/
def Rests : Prop := ∀ (l : list.List) (i : Usize), list.levers.List.take_rest l i ⦃ r l' =>
  bytes r.val.val = ((opened l).rests[i.val]?).getD [] ∧ opened l' = { opened l with rests := (opened l).rests.set i.val [] } ⦄

open _root_.MoulinTables in
/-- **These are the formulas of the model,** in three rounds. If its points are residues modulo P, and those of g₀Γ at X^i and X^(256 - i) have
opposite signs, its masked point is maskedPoint. Its response is Z, for lanes at -1, -2 and on and μ packed by the weights of the lanes.
Its keepers are the first f + 1 signers. -/
def ListJoined : Prop := ∀ (π : MoulinTables.Profile) (R : Wire.Rings π) (C : Finset π.Party) (k a n : Wire.Named R) c (j : π.Party),
  (∀ g u r, let G i := R.ptsL.fill 0 C (R.up (g i)) (k.gram i) j
    (∀ i : Fin 256, 0 < i.val → i.val < 128 → G (-i) = -G i) → ∀ (u' g' : List ℕ) (r' : ℕ),
    (∀ i, R.ptsL.fill 0 C (R.up (u i)) (a.second i) j = u'[i.val]!) → (∀ i : Fin 256, i.val < 128 → G i = g'[i.val]!) →
    R.ptsL.fill 0 C (R.up r) n.mask j = r' → Wire.masked C k a n g u r c j = maskedPoint P c u' g' r') ∧
  (∀ p s₁ μ (x : ℕ → Vec 5 Fq) (t : Fin (5 * 256)), lanes p = π.T - π.f → 0 < lanes p → R.ptsQ.x j = pointQ j →
    (∀ l, R.lanes.x l = -(l.val + 1 : ℕ) ∧ x l = fun i => R.ptsQ.fill (R.lanes.x l) C (s₁ i) (k.s₁ l · i) j) →
    Wire.response C k a s₁ μ c j t = respond (lanes p) (laneWeight p · j) x (fun t => ∑ i : Fin (5 * 256) with i.val / lanes p = t,
      laneWeight p (i.val % lanes p) j * R.ptsQ.fill (-(i.val % lanes p + 1 : ℕ)) C (μ i) (a.μ · i) j) c t) ∧
  ∀ S < 2 ^ π.N, π.N ≤ 32 → (j ∈ Wire.keepers (among π.N S) ↔ j.val ∈ (rising S).take (π.f + 1))

end Refine.Frazil
