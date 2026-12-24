import Refine.FrazilRobust.Statement.Case
import Rust.FrazilRobust.Funs.List
/-! # A list at a signer

List, Step and held lists in section 6 of specs/frazil-robust.md, after the tests on items. A step has no value if a stream holds too few
good strings. -/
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
open _root_.MoulinCores (Chal)

/-! ## What a signer keeps -/
/-- What a list keeps of a pick: the number of the offset, the high bits, c̃, c and c c*. -/
structure Taken where (offset : ℕ) (w₁ : List ℕ) (ct : Bytes) (c cc : List ℤ)
def taken (r : moulin_core.pick.Pick) : Taken := ⟨r.offset.val, nats r.w1.val, bytes r.ctilde.val, ints r.c.val, ints r.cc.val⟩
def takenOf (x : Chosen) : Taken := ⟨x.pick.offset.val, List.ofFn fun i => (x.w₁ i).val, x.pick.ct, List.ofFn x.pick.c,
  List.ofFn (Common.Negacyclic.mul x.pick.c (Common.Negacyclic.conj x.pick.c))⟩
/-- A body that was sent: the chain over it, the accept key, its padded terms, the points of the response, the bytes of each (Z1), and whether
the account on the last one was given. -/
structure Sealed where
  (chain accept : Bytes)
  terms : List K
  places : List ℕ
  asked : List Bytes
  proved : Bool
deriving Inhabited
/-- A list, open or held. sent holds the elements that went out in the clear, by kind. -/
structure Opened where
  coin : Ident
  positions : List (Ident × Ident)
  held : Bool
  born : ℕ
  tale : Tale
  (mu chain : Bytes)
  points : List K
  picks : List Taken
  numbers : List ℕ
  bodies : List Sealed
  sent : List Both
  quarrel : Option (Feud × Both)
  signed : ℕ
/-- A held list is read without its chain, points, numbers and picks, and without the reply to a first Step that it has refused. -/
def Opened.shut (o : Opened) : Opened :=
  { o with held := true, chain := zeros 64, points := [], numbers := [], picks := [], tale.shown := if o.tale.steps = [] then [] else o.tale.shown }
def opened (l : list.List) : Opened :=
  let o : Opened := ⟨ident l.coin, Desk.pairs l.positions.val, l.held, l.born.val, tale l.story, bytes l.mu.val, bytes l.chain.val, elsK l.points.val,
    l.picks.val.map taken, nats l.numbers.val, l.bodies.val.map fun b =>
      ⟨bytes b.chain.val, bytes b.accept.val, elsK b.terms.val, nats b.places.val.val, b.asked.val.map (bytes ·.val), b.proved⟩,
    l.sent.val.map both, l.quarrel.map fun x => (feud x.1, both x.2), l.signed.val⟩
  if o.held then o.shut else o
/-- The code holds the list o, with all words modulo P reduced. -/
def IsList (l : list.List) (o : Opened) : Prop := opened l = o ∧ (∀ x ∈ l.sent.val, RedSix x.p.val) ∧ ∀ x ∈ l.quarrel, RedSix x.2.p.val
/-- The lengths and ranges of a list at holder j. -/
structure FitList (g : Group) (j : ℕ) (o : Opened) : Prop where
  tale : o.tale.Public g 0 ∧ o.tale.signers.testBit j ∧ o.tale.coin.2 = o.coin.2 ∧ (o.tale.steps ≠ [] → o.tale.shown.length = 64)
  seats : o.tale.seats.length = o.positions.length ∧ o.positions.length ≤ 16
  work : ¬ o.held → o.points.length = 2 + 3 * g.profile.t.val ∧ Bounded o.tale.masked P o.numbers ∧ o.picks.length = o.tale.masked ∧
    (∀ y ∈ o.picks, ∃ x : Chosen, y = takenOf x ∧ MoulinTables.Fit x.pick.c) ∧ o.quarrel = none
  bodies : o.bodies.length = o.tale.released ∧ ∀ b ∈ o.bodies, b.terms.length = g.profile.t.val ∧ Bounded 1280 q b.places ∧ b.asked.length ≤ 2
  sent : o.sent.map (fun x => (x.k.length, x.p.length)) = (List.range 5).map fun kind =>
    countsOf ((o.tale.sheaves g.profile 0).filter (·.kind = kind))
  quarrel : ∀ x ∈ o.quarrel, x.1.height ≤ o.tale.released ∧ x.1.d.length = 64 ∧ x.1.dl.length = 64 ∧ x.2.k.length = g.profile.t.val - 1 ∧
    x.2.p.length = if 0 < (countsOf (o.tale.sheaves g.profile x.1.height)).2 then g.profile.t.val - 1 else 0
/-- Each listed attempt that is held has its commitment. -/
def Committed (m : Shelf) (o : Opened) : Prop := ∀ x ∈ o.positions, m.attemptMark x.1 ≠ some .Sent

namespace Opened
variable (aes : Cipher) (h : Holder) (m : Shelf) (o : Opened)
def others : List ℕ := (rising o.tale.signers).erase h.keys.me.val
def layer (l : ℕ) : Bytes := (layersOf h.keys (bytes h.share.group.kid.val))[l]!
/-- The stream of pads with signer l, for a kind and a position, under the digest of the last message. -/
def pads (kind i l : ℕ) : Tape := padsOf (layer h l) (bytes h.share.group.kid.val) o.tale.d kind i h.keys.me.val l
/-- Terms with the pads of all other signers. Modulo P the lower end adds and the higher one subtracts. -/
def padded (kind i : ℕ) (x : Both) : Option Both := (o.others h).foldlM (init := x) fun x l =>
  (drawnAs (o.pads h kind i l) kind (x.k.length + x.p.length)).map fun y =>
    ⟨.zipWith (· + ·) x.k y.k, .zipWith (fun a b => if h.keys.me.val < l then a + b else a - b) x.p y.p⟩
/-- L_j over the signers, in K at a slot and modulo P at 0. -/
def weightK (slot : ℕ) : K := weight (pointE (degreeOf h.keys.terms)) (slotE h.keys.terms slot) o.tale.signers h.keys.me.val
def weightP : Fp := weight pointP 0 o.tale.signers h.keys.me.val
/-- Elements go out in the clear, and are kept. -/
def show' (kind : ℕ) (x : Both) : Opened × Bytes := ({ o with sent := o.sent.modify kind (· ++ x) }, x.bytes)
/-- Runs steps in turn and joins their bytes. -/
def inTurn {α : Type} (f : Opened → α → Try (Opened × Bytes)) (l : List α) : Try (Opened × Bytes) :=
  l.foldlM (init := (o, [])) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2)

/-- Pick at position i, and the point of T(c) plus the mask. -/
def pickAt (i : ℕ) : Try (Opened × Bytes) := do
  let a ← must .Used (m.attempt o.positions[i]!.1)
  let kit ← must .Used (m.kit o.positions[i]!.2)
  let y ← drawn (shiftOf o.tale.shown o.tale.first i)
  let x ← must .Test (chosen (matrix h.share.group) o.mu (fun k => (nats a.1.w.val)[k.val]!) y)
  let v := formOn x.pick.c ((nats a.1.data.u.val)[·]!) ((nats h.share.gamma.val)[·]!) + kit.1.1.mask.val
  pure ({ o with picks := o.picks ++ [takenOf x], numbers := o.numbers ++ [v.val] }, challengeBytes x.pick)
/-- The terms for the keys of the coin. -/
def coinKeys : Try (Opened × Bytes) := do
  let x i := o.points.getD i 0
  let gap b := x b + kOf ((o.tale.shown.drop (32 * b)).take 32)
  o.show' 1 <$> drawn (o.padded h 1 0 ⟨(List.range h.share.group.profile.t.val).map fun l =>
    (x (2 + 3 * l) + (x (3 + 3 * l) * gap 0 + x (4 + 3 * l) * gap 1)) * o.weightK h 0, []⟩)
/-- The terms for the keys of the keepers, which the first waiting kit gives, and the tag on the chain. A keeper moves its chain first. -/
def keepers : Try (Opened × Bytes) := do
  let j := h.keys.me.val; let y := o.tale; let a := o.bodies.length; let G := (rising y.signers).take (h.share.group.profile.f.val + 1)
  let term g := y.keeperKey aes h.keys a g +
    ((List.range' a (y.numbers.length - a)).map fun i => y.keeperBlind aes h.keys i g * inSix ((o.numbers[i]! : Fp) - y.numbers[i]!)).sum
  let x ← drawn (o.padded h 2 a ⟨[], G.map (term · * inSix (o.weightP h))⟩)
  let own := onSource aes h.keys y.sources y.seats[a]!.kit.1 (·.ownSix (keeperKeyAt y.seats[a]!.kit.2 j) (2 ^ j))
  let chain := if j ∈ G then chainKept o.chain (sixBytes own) else o.chain
  pure ({ (o.show' 2 x).1 with chain }, x.bytes ++ tagOf y.d a j 2 chain)
/-- The point of the response, bundle by bundle. -/
def bundled (p : Profile) (j : ℕ) (z : List ℕ) : List ℕ := residues (bundles p) fun t =>
  ∑ s ∈ Finset.range (lanes p) with lanes p * t + s < 1280, laneWeight p s j * ((z[lanes p * t + s]! : ℕ) : Fq)
/-- The tags and the body of the next position. The chain moves, and the body is kept. -/
def body : Try (Opened × Bytes) := do
  let p := h.share.group.profile; let j := h.keys.me.val; let y := o.tale; let i := o.bodies.length
  let a ← must .Used (m.attempt o.positions[i]!.1)
  let kit ← must .Used (m.kit o.positions[i]!.2)
  let b := inE (deg p) (nats kit.1.1.bits.val)[y.cell p i]!
  let z := asList (placeOf (lanes p) (keyLane h.share) (asVec (nats a.1.data.lanes.val)) (asChal (o.picks[i]?.elim [] (·.c))))
  let x ← drawn (o.padded h 3 i ⟨(rising y.signers).map fun l => (y.seed aes h.keys i l 0 + b * y.seed aes h.keys i l 1) * o.weightK h (y.slot i), []⟩)
  let own n := onSource aes h.keys y.sources y.seats[i]!.kit.1 (·.ownK (seedAt y.seats[i]!.kit.2 j + 2 * n) (2 ^ j))
  let reject := kBytes (own 0); let accept := kBytes (own 0 + own 1)
  pure ({ o with chain := chainRejected o.chain reject, bodies := o.bodies ++ [⟨o.chain, accept, x.k, z, [], false⟩] },
    tagOf y.d i j 0 reject ++ tagOf y.d i j 1 accept ++ wrapped y.d i o.chain (x.bytes ++ locked y.d i j accept (pack 23 (bundled p j z))))
/-- The masked terms of c positions from position i on. -/
def masks (i c : ℕ) : Try (Opened × Bytes) := do
  let x ← (List.range' i c).mapM fun n => drawn (o.padded h 4 n ⟨[], [inSix (o.weightP h * (o.numbers[n]! : ℕ))]⟩)
  let all := x.flatMap (·.p)
  pure ((o.show' 4 ⟨[], all⟩).1, pack 49 (all.map fun y => (sixCoeffs y)[0]!))
/-- The kits of these positions are marked as masked. -/
def marked (i c : ℕ) : Shelf := ((o.positions.drop i).take c).foldl (fun m x => m.markKit x.2 (some .Masked)) m

/-- **Step** on c positions and a reply: the answer, the list and the memory. -/
def step (c : ℕ) (reply : Bytes) : Try (Bytes × Opened × Shelf) := do
  let named := o.picks.length; let sent := o.bodies.length; let w := named - sent; let first := o.tale.steps = []
  sure (need (reply.length = (if first then 64 else (w * 49 + 7) / 8) ∧ named + c ≤ o.positions.length ∧ 0 < c + w) .Malformed)
  let told ← if first then pure [] else must .Malformed (unpackP w reply)
  let a ← inTurn { o with tale.shown := if first then reply else o.tale.shown } (pickAt h m) (List.range' named c)
  sure (need (∀ x ∈ (o.positions.drop sent).take told.length, (m.attempt x.1).isSome ∧ (m.kit x.2).isSome) .Used)
  let y := a.1.tale
  let o' : Opened := { a.1 with tale := { y with
    steps := y.steps ++ [Stride.mk (stepDigest y.d c a.2 reply) c told.length]
    hashes := y.hashes ++ (a.1.picks.drop named).map Taken.ct, numbers := y.numbers ++ told } }
  let u ← if sent = 0 ∧ told ≠ [] then o'.coinKeys h else pure (o', [])
  let v ← if told ≠ [] then u.1.keepers aes h else pure (u.1, [])
  let b ← v.1.inTurn (fun o _ => o.body aes h m) told
  let x ← b.1.masks h named c
  pure (u.2 ++ v.2 ++ b.2 ++ x.2, x.1, o.marked m named c)
end Opened

/-- **List,** on the view y with d₁, μ, the coin, the positions and the number of the list: the list and the answer. -/
def starts (aes : Cipher) (h : Holder) (y : Tale) (μ : Bytes) (coin : Ident) (positions : List (Ident × Ident)) (born : ℕ) : Option (Opened × Bytes) :=
  let j := h.keys.me.val; let κ := y.kappa aes h.keys
  let gate l := (List.range 3).map fun n => y.ofCoin aes h.keys (coinKeyAt y.coin.2 l + 2 * n) (if n = 0 then 2 ^ l else 0)
  let own := onSource aes h.keys y.sources y.coin.1 (·.ownK (coinKeyAt y.coin.2 j) (2 ^ j))
  let o : Opened := ⟨coin, positions, false, born, y, μ, chainStart y.first j (kBytes own), [κ 0, κ 1] ++ (rising y.signers).flatMap gate, [], [], [],
    .replicate 5 ⟨[], []⟩, none, 0⟩
  (o.padded h 0 0 ⟨[κ 0 * o.weightK h 0, κ 1 * o.weightK h 0], []⟩).map (o.show' 0)

/-! ## Claims -/
variable [X : Ext]
/-- **List** appends 64 bytes, and shut marks the list as held. -/
def Lists : Prop := ∀ aes, Sound aes → ∀ h, FitHolder h → let g := h.share.group; let j := h.keys.me.val
  (∀ l o, IsList l o → list.List.shut l ⦃ l' => IsList l' o.shut ⦄ ∧ list.List.released l ⦃ r => r.val = o.bodies.length ⦄ ∧
    (FitList g j o → FitList g j o.shut) ∧ ∀ (i : Usize) (key : Slice U8),
      list.List.accepts l i key ⦃ r => (r = true ↔ ∃ a ∈ o.bodies[i.val]?, a.accept = bytes key.val) ⦄) ∧
  ∀ s (μ : Digest) coin positions born (out : alloc.vec.Vec U8), let y := tale s
    y.Public g 0 → y.steps = [] → y.signers.testBit j → y.coin.2 = coin.index.val → y.seats.length = positions.val.length → positions.val.length ≤ 16 →
    out.val.length < 2 ^ 40 → ∃ x ∈ starts aes h y (bytes μ.val) (ident coin) (Desk.pairs positions.val) born.val,
      list.List.start h (s, μ) (coin, positions, born) out ⦃ l r =>
        IsList l x.1 ∧ bytes r.val = bytes out.val ++ x.2 ∧ x.2.length = 64 ∧ FitList g j x.1 ⦄

/-- **Step** returns on all replies and counts of one byte, wherever the step of the specification has a value. A refusal leaves the memory and all
that is read of a held list, and the caller closes the list. -/
def Steps : Prop := ∀ aes, Sound aes → ∀ h, FitHolder h → ∀ l o (st : stock.Stock) (c : Usize) (reply : Slice U8) (out : alloc.vec.Vec U8),
  let g := h.share.group; let j := h.keys.me.val
  IsList l o → ¬ o.held → FitList g j o → FitShelf g st.val → Committed st.val o → c.val < 256 → out.val.length < 2 ^ 40 →
  ∀ x, o.step aes h st.val c.val (bytes reply.val) = some x → list.List.step l h st c reply out ⦃ r l' st' out' =>
    match r, x with
    | .Ok (), .ok y => bytes out'.val = bytes out.val ++ y.1 ∧ y.1.length < 2 ^ 17 ∧ IsList l' y.2.1 ∧ st'.val = y.2.2 ∧
        FitList g j y.2.1 ∧ FitShelf g y.2.2 ∧ Committed y.2.2 y.2.1
    | .Err e, .error e' => e = e' ∧ st' = st ∧ out' = out ∧ ∃ o', IsList l' o' ∧ ¬ o'.held ∧ o'.shut = o.shut
    | _, _ => False ⦄

omit X in
/-- **What a step keeps.** A pass masks the next c positions of the same list and marks their kits alone. A body goes out once for each position, in
order, and only for a position that an earlier step masked. -/
def Keeps : Prop := ∀ aes h m (o : Opened) c reply y, FitList h.share.group h.keys.me.val o → ¬ o.held →
  o.step aes h m c reply = some (.ok y) → let o' := y.2.1
  (o'.coin, o'.positions, o'.born, o'.mu, o'.points, o'.tale.first, o'.tale.signers) = (o.coin, o.positions, o.born, o.mu, o.points, o.tale.first, o.tale.signers) ∧
  o'.picks.length = o.picks.length + c ∧ o.picks <+: o'.picks ∧ o.bodies <+: o'.bodies ∧ o'.bodies.length = o.picks.length ∧
  y.2.2 = o.marked m o.picks.length c ∧ ¬ o'.held

end Refine.FrazilRobust
