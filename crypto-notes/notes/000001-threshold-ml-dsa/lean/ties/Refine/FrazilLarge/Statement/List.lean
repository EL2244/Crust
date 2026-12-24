import Refine.FrazilLarge.Statement.Stock
import Rust.FrazilLarge.Funs.List
/-! # An open list at a signer

Sections 5 and 7 of specs/frazil-large.md: List, Number, Release and Next, after the tests on items. A step gives an answer or a
refusal. It has no value if a stream holds too few good strings. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.Frazil (Ident Chosen challengeBytes)

/-! ## What a signer keeps -/
/-- A signer with few loads, each in shape. -/
structure FitSigner (s : Signer) : Prop where
  share : FitShare s.share ∧ s.share.group.profile.few = false
  keys : LargeEngine.Fit s.keys ∧ MadeOn s.share s.keys
  layer : keyList s.layer.val = LargeEngine.layerKeys s.keys (bytes s.share.group.kid.val)
  table : HasTable s.table s.share.group
  readers : AreElems .Wide s.readers.val ((List.range 5).map theta)
  loads : s.loads.val.length ≤ 8 ∧ ∀ x ∈ s.loads.val, FitLoad s.share.group.profile x
/-- The first load whose digest begins with these bytes. -/
def loadAt (l : List Load) (first : Bytes) : Option ℕ := l.findIdx? fun x => first <+: bytes x.digest.val

/-- What a list keeps of a pick: the shift plus the offset, the number of the offset, the high bits, c̃, c and c c*. -/
structure Taken where (shift : List ℕ) (offset : ℕ) (w₁ : List ℕ) (ct : Bytes) (c cc : List ℤ)
def taken (r : view.Picked) : Taken := ⟨nats r.shift.val, r.pick.offset.val, nats r.pick.w1.val, bytes r.pick.ctilde.val, ints r.pick.c.val, ints r.pick.cc.val⟩
def takenOf (x : Chosen) : Taken := ⟨List.ofFn fun i => (x.shift i).val, x.pick.offset.val, List.ofFn fun i => (x.w₁ i).val, x.pick.ct,
  List.ofFn x.pick.c, List.ofFn (Common.Negacyclic.mul x.pick.c (Common.Negacyclic.conj x.pick.c))⟩
def Taken.bytes (y : Taken) : Bytes := y.ct ++ le 4 y.offset
def Taken.Fit (y : Taken) : Prop := ∃ x : Chosen, y = takenOf x ∧ MoulinTables.Fit x.pick.c
/-- An open list. points holds the own points of the numbers, told the reported numbers, wrap the key of Number, and keys the key for the lock
of each body that was sent. -/
structure Opened where
  label : Ident
  coin : K
  positions : List Position
  signers : List ℕ
  rank : ℕ
  weight : K
  (mu d : Bytes)
  picks : List Taken
  (points told chain wrap : Bytes)
  keys : List Bytes
def opened (l : list.List) : Opened :=
  ⟨ident l.«name», elK l.coin.val, l.positions.val, nats l.signers.val, l.rank.val, elK l.weight, bytes l.mu.val, bytes l.d.val,
    l.picks.val.map taken, bytes l.points.val, bytes l.told.val, bytes l.chain.val, bytes l.wrap.val, keyList l.keys⟩
/-- S holds T holders, rising, and j among them. -/
def Signs (p : Profile) (j : ℕ) (S : List ℕ) : Prop := Rising p.terms.n.val S ∧ S.length = p.t.val ∧ j ∈ S
def FitPosition (k : Profile) (x : Position) : Prop := FitAttempt k x.attempt ∧ x.attempt.w.val ≠ [] ∧ x.kit.lane.val < 4
structure FitList (p : Profile) (j : ℕ) (o : Opened) : Prop where
  signers : Signs p j o.signers ∧ o.rank = o.signers.idxOf j
  positions : 1 ≤ o.positions.length ∧ o.positions.length ≤ 16 ∧ ∀ x ∈ o.positions, FitPosition p x
  picks : (o.picks = [] ∨ o.picks.length = o.positions.length) ∧ (∀ y ∈ o.picks, y.Fit) ∧ o.points.length = 64 * o.picks.length
  told : o.told = [] ∧ o.keys = [] ∨ o.picks ≠ [] ∧ o.told.length = 8 * o.positions.length ∧ o.keys.length ≤ o.positions.length

/-! ## The number and the response -/
/-- z + θ_b ρ + 2^47 Σ θ_(k mod 4) c_k u_(k / 4) + g' θ_* ((c c*)₀ Γ₀ + 2 Σ (c c*)_k Γ_k). -/
def numberPoint (gamma : Grid) (c cc : List ℤ) (a : Attempt) (k : Kit) : Pt .Wide :=
  let u (w : ℕ) : Pt .Wide := elem .Wide fun i => (nats a.u.val).getD (64 * i + w) 0
  pointIn k.cover + theta k.lane.val * pointIn k.rho + 2 ^ 47 * ∑ i ∈ Finset.range 256, theta (i % 4) * (c.getD i 0 : ℤ) * u (i / 4) +
    2132919163 * theta 4 * ∑ i ∈ Finset.range 128, ((if i = 0 then 1 else 2) * cc.getD i 0 : ℤ) * gamma.point .Wide 0 i
/-- The points of the bundles of μ + c s₁. With n bundles to a polynomial, X^e s₁ is turn e mod κ_z moved by e / κ_z bundles, and the
negated run that stands before each run of v serves the bundles that wrap. -/
def respond (c : List ℤ) (μ v : List U32) : List ℕ :=
  let n := μ.length / 5
  (List.range μ.length).map fun i => (res μ[i]! + ∑ e ∈ Finset.range 256,
    (c.getD e 0 : Fq) * res v[2 * n * (5 * (e % (256 / n)) + i / n) + n + i % n - e / (256 / n)]!).val
/-- An element of the field of points, in K. -/
def intoK (y : Pt .Bit) : K := ∑ c ∈ Finset.range 8, (coord .Bit y c : K) * zeta 8 ^ c
/-- The point number i in a string of points. -/
def pointNo (b : Bytes) (i : ℕ) : Pt .Wide := pointOf (b.drop (64 * i))
/-- The sum of strings of 32 bytes. -/
def xorAll (l : List Bytes) : Bytes := l.foldl xorBytes (zeros 32)

namespace Opened
variable (s : Signer) (o : Opened)
/-- Terms with their pads toward all other signers, 32 bytes for each owner in turn. -/
def padded (use i : ℕ) (terms : List K) : Bytes :=
  let j := s.share.me.val
  let kid := bytes s.share.group.kid.val
  let pads := (o.signers.filter (· ≠ j)).map fun l =>
    prf (LargeEngine.layerKeys s.keys kid)[l]! "frazil-large/pad" (kid ++ o.d ++ le 1 use ++ le 1 i ++ le 1 (min j l) ++ le 1 (max j l))
  terms.zipIdx.flatMap fun x => kBytes (x.1 + (pads.map fun t => kOf (read t (32 * x.2) 32)).sum)
/-- The own key for a use, and the MAC on points from a toward b, of whom one is this signer. -/
def key (use i : ℕ) : Bytes :=
  short (bytes s.share.own.val) "frazil-large/key" (bytes s.share.group.kid.val ++ o.d ++ le 1 use ++ le 1 i ++ le 1 s.share.me.val)
def mac (a b : ℕ) (points : Bytes) : Bytes :=
  let kid := bytes s.share.group.kid.val
  short (LargeEngine.layerKeys s.keys kid)[a + b - s.share.me.val]! "frazil-large/mac" (kid ++ o.d ++ le 1 a ++ le 1 b ++ points)
/-- The terms on φ, on the blinds of attempt i. -/
def terms (use i : ℕ) (φ : K) : Bytes :=
  o.padded s use i (((o.positions[i]?.map (elsK ·.attempt.blinds.val)).getD []).mapIdx fun l b =>
    b * (φ * o.weight) + if l = o.rank then kOf (o.key s use i) else 0)

/-- **Number.** -/
def number (κ : Bytes) : Try (Opened × Bytes) := do
  let g := s.share.group
  let j := s.share.me.val
  need (κ.length = 32 ∧ o.picks = []) .Malformed
  let picks ← o.positions.zipIdx.mapM fun x => do
    takenOf <$> must .Test (← drawn (pickAt g o.mu κ o.d x.2 (nats x.1.attempt.w.val)))
  let points := (o.positions.zip picks).flatMap fun x =>
    pointBytes (numberPoint (seen .Wide s.share.vectors.gamma) x.2.c x.2.cc x.1.attempt x.1.kit)
  let o := { o with picks, points, d := numberDigest o.d κ (picks.flatMap Taken.bytes) }
  let keepers := if g.profile.absent then [] else (o.signers.take (g.profile.terms.f.val + 1)).filter (· ≠ j)
  let ξ := o.key s 1 0
  pure ({ o with chain := chainStart o.d j ξ, wrap := ξ },
    o.terms s 1 0 (o.coin + kOf κ) ++ wrapped o.d j ξ (points ++ keepers.flatMap (o.mac s j · points)))

/-- The test of a keeper, on the numbers and on b, which holds the points of the other keepers and the sum of MACs. -/
def Agrees (told b : Bytes) : Prop :=
  let p := s.share.group.profile
  let j := s.share.me.val
  let f := p.terms.f.val
  let n := o.positions.length
  let others := (givenTo p o.rank).map (o.signers[·]!)
  let given (k : ℕ) := (b.drop (64 * n * k)).take (64 * n)
  let value (i : ℕ) := through ((j :: others).map (pointAt p.terms .Wide)) (pointNo o.points i :: (List.range f).map fun k => pointNo (given k) i)
  let rest (l : ℕ) := (List.range n).flatMap fun i => pointBytes (value i (pointAt p.terms .Wide l))
  xorAll ((others.mapIdx fun k l => o.mac s l j (given k)) ++ (o.signers.drop (f + 1)).map fun l => o.mac s l j (rest l)) = b.drop (64 * n * f) ∧
    (List.range n).flatMap (fun i => le 8 (traceOf (value i (slotAt .Wide 0)))) = told
/-- The test of a signer with absent holders, on the key and the values of the polynomials. -/
def Meets (ξ values : Bytes) : Prop :=
  let t := s.share.group.profile.terms
  let nodes := slotAt .Wide 0 :: (o.signers.take t.f.val).map (pointAt t .Wide)
  ξ = o.wrap ∧ o.points = (List.range o.positions.length).flatMap fun i =>
    pointBytes (through nodes ((List.range nodes.length).map fun k => pointNo values (nodes.length * i + k)) (pointAt t .Wide s.share.me.val))
/-- The next body. -/
def body : Try (Opened × Bytes) := do
  let j := s.share.me.val
  let i := o.keys.length
  let x ← must .Used o.positions[i]?
  let load ← must .Used ((loadAt s.loads.val (bytes x.attempt.load.val)).bind (s.loads.val[·]?))
  let b := verdict x.kit (firstCell (Rust.number ((o.told.drop (8 * i)).take 8)))
  let z := locked o.d i j (o.key s 2 i) (pack 23 (respond ((o.picks[i]?.map (·.c)).getD []) x.attempt.mu.val load.turns.val.val))
  let o' := { o with keys := o.keys ++ [o.key s 2 i] }
  pure (if s.share.group.profile.chain then
    ({ o' with chain := chainNext o.chain (o.key s 3 i) }, hidden o.d i j o.chain (o.terms s 2 i (1 + b) ++ o.terms s 3 i b ++ z))
    else (o', o.terms s 2 i (1 + b) ++ z))
/-- The next c bodies, under a digest that reads these bytes. -/
def bodies (c : ℕ) (read : Bytes) : Try (Opened × Bytes) := do
  need (c ≠ 0 ∧ o.keys.length + c ≤ o.positions.length) .Malformed
  (List.range c).foldlM (init := ({ o with d := releaseDigest o.d c read }, [])) fun a _ => do
    let b ← a.1.body s
    pure (b.1, a.2 ++ b.2)

/-- **Release.** -/
def release (b : Bytes) : Try (Opened × Bytes) := do
  let p := s.share.group.profile
  let f := p.terms.f.val
  let n := o.positions.length
  let rest := b.drop p.chain.toNat
  let c := if p.chain then byteAt b 0 else 1
  let size := if p.absent then 32 + 64 * (f + 1) * n else 8 * n + if o.rank ≤ f then 64 * n * f + 32 else 0
  need (o.picks ≠ [] ∧ o.told = [] ∧ b.length = p.chain.toNat + size) .Malformed
  if p.absent then
    need (o.Meets s (rest.take 32) (rest.drop 32)) .Test
    let told := (List.range n).flatMap fun i => le 8 (traceOf (pointNo (rest.drop 32) ((f + 1) * i)))
    bodies s { o with told } c (rest.drop 32)
  else
    need (o.rank ≤ f → o.Agrees s (rest.take (8 * n)) (rest.drop (8 * n))) .Test
    bodies s { o with told := rest.take (8 * n) } c (rest.take (8 * n))
/-- **Next.** -/
def next (b : Bytes) : Try (Opened × Bytes) := do
  need (b.length = 1 ∧ o.told ≠ []) .Malformed
  o.bodies s (byteAt b 0) []
end Opened

/-- The names of the attempt and of the kit of a position. -/
def attemptName (x : Position) : Ident := (x.names.val.map ident)[0]!
def kitName (x : Position) : Ident := (x.names.val.map ident)[1]!
/-- **List,** for signers S, μ, a coin and the positions: the list and the answer. -/
def starts (s : Signer) (S : List ℕ) (μ : Bytes) (label : Ident) (coin : K) (positions : List Position) : Opened × Bytes :=
  let g := s.share.group
  let j := s.share.me.val
  let d₁ := listDigest g (setBytes g.profile S) μ label (positions.map fun x => (bytes x.attempt.d.val, kitName x))
  let o : Opened := ⟨label, coin, positions, S, S.idxOf j, intoK (weightOver .Bit g.profile.terms S j 0), μ, d₁, [], [], [], zeros 64, zeros 32, []⟩
  (o, o.padded s 0 0 [coin * o.weight])

/-! ## Claims -/
variable [X : frazil.Ext]
/-- **A signer** from a share and the keys on which it was made. With all holders preparing, its one load holds the wires of the share. The reading of
a list loses nothing. -/
def Signers : Prop := Function.Injective opened ∧ (∀ (s : Signer) rule, Signer.holds s rule = .ok true) ∧ (Real X →
  (∀ sh k, FitShare sh → sh.group.profile.few = false → LargeEngine.Fit k → MadeOn sh k → Signer.new sh k ⦃ s => FitSigner s ∧ s.share = sh ∧ s.keys = k ∧
    s.without = (0#u64, 0#u64) ∧ if sh.group.profile.absent then s.loads.val = [] else ∃ x, s.loads.val = [x] ∧ bytes x.digest.val = zeros 64 ∧
      x.profile = sh.group.profile ∧ x.ring = sh.vectors.ring ∧ Laid (256 / turnsOf x.profile) sh.vectors.turns.data.val x.turns.val.val ⦄) ∧
  ∀ s : Signer, (∀ b : Slice U8, b.val.length ≤ 64 → Signer.load s b ⦃ r => r.map (·.val) = loadAt s.loads.val (bytes b.val) ⦄) ∧
    ∀ (r : view.Picked) a (k : Kit), FitSigner s → (taken r).Fit → a.u.val.length = 512 → k.lane.val < 4 →
      Signer.number s r.pick a k ⦃ y => pointIn y = numberPoint (seen .Wide s.share.vectors.gamma) (taken r).c (taken r).cc a k ⦄)

/-- **List** appends 32 bytes. -/
def Starts : Prop := Real X → ∀ s, FitSigner s → ∀ (S : alloc.vec.Vec Usize) (μ : Digest) x₀ coin (l : alloc.vec.Vec Position)
  (out : alloc.vec.Vec U8), let p := s.share.group.profile
  Signs p s.share.me.val (nats S.val) → 1 ≤ l.val.length → l.val.length ≤ 16 → (∀ x ∈ l.val, FitPosition p x) → out.val.length < 2 ^ 40 →
  let x := starts s (nats S.val) (bytes μ.val) (ident x₀) (elK coin.val) l.val
  list.List.start s (S, μ) (x₀, coin) l out ⦃ r v =>
    opened r = x.1 ∧ bytes v.val = bytes out.val ++ x.2 ∧ x.2.length = 32 ∧ FitList p s.share.me.val x.1 ⦄

/-- A step of the code against one of the specification. After a refusal the caller drops the list and the bytes. -/
def Answers (s : Signer) (out : alloc.vec.Vec U8) (r : Result (core.result.Result Unit Abort × list.List × alloc.vec.Vec U8))
    (x : Try (Opened × Bytes)) : Prop := ∀ y, x.run = some y → r ⦃ e l v => match e, y with
  | .Ok (), .ok y => opened l = y.1 ∧ bytes v.val = bytes out.val ++ y.2 ∧ y.2.length < 2 ^ 20 ∧ FitList s.share.group.profile s.share.me.val y.1
  | .Err e, .error e' => e = e'
  | _, _ => False ⦄
/-- **Number, Release and Next** return on all bytes. -/
def Numbers : Prop := Real X → ∀ s l (b : Slice U8) (out : alloc.vec.Vec U8), FitSigner s → FitList s.share.group.profile s.share.me.val (opened l) →
  out.val.length < 2 ^ 40 → Answers s out (list.List.number l s b out) ((opened l).number s (bytes b.val))
def Releases : Prop := Real X → ∀ s l (b : Slice U8) (out : alloc.vec.Vec U8), FitSigner s → FitList s.share.group.profile s.share.me.val (opened l) →
  out.val.length < 2 ^ 40 → Answers s out (list.List.release l s b out) ((opened l).release s (bytes b.val)) ∧
    Answers s out (list.List.next l s b out) ((opened l).next s (bytes b.val)) ∧
    ∀ i : Usize, list.List.shown l s i b ⦃ r => (r = true ↔ (opened l).keys[i.val]? = some (bytes b.val)) ⦄

omit X in
/-- **How respond reads a load.** On words that are laid out from the bundles x, with n to a polynomial, the word that respond reads for bundle a of
polynomial l, turn τ and a move by d is bundle a - d of this turn, or minus bundle a + n - d. A new load is laid out so. No claim says that the load
which a body finds by its digest has the slots of the attempt. -/
def Turns : Prop := ∀ s ≤ 4, ∀ x v, let n := 256 / 2 ^ s; Laid n x v → ∀ τ < 2 ^ s, ∀ l < 5, ∀ a < n, ∀ d < n,
  res v[2 * n * (5 * τ + l) + n + a - d]! = if d ≤ a then res x[n * (5 * τ + l) + a - d]! else -res x[n * (5 * τ + l) + a + n - d]!

end Refine.FrazilLarge
