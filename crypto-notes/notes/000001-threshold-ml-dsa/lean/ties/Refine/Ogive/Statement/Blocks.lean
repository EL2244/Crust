import Refine.Ogive.Statement.Values
/-! # The keeper and its blocks (section 8) -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)

/-! ## Pools, lists and blocks as a whole -/
/-- The list names the pool or holds one of its attempts. -/
def Listing.Reads (l : Listing) (id : Bytes) : Prop := l.pool = id ∨ ∃ a ∈ l.attempts, a.pool = id
namespace Keeper
def new (s : Signer) : Keeper := ⟨s, [], [], [], [], []⟩
variable (K : Keeper)
/-- A keeper keeps a pool of its gid and party whose name is new, within the caps. -/
def keep (a : Pool) : Keeper × Step Unit :=
  if a.gid = K.s.g.gid ∧ a.i = K.s.i ∧ a.id ∉ K.named ∧ K.pools.length < 16 ∧ K.named.length < 2 ^ 16 then
    ({ K with pools := K.pools ++ [a], named := K.named ++ [a.id] }, .ok ()) else (K, .error .refused)
/-- To end a pool. -/
def forget (id : Bytes) : Keeper :=
  { K with pools := K.pools.eraseP (·.id = id), blocks := K.blocks.filter (·.pool ≠ id), free := K.free.filter (·.pool ≠ id)
           lists := K.lists.filter (¬ ·.Reads id) }
def close (id : Bytes) : Keeper := { K with lists := K.lists.eraseP (·.id = id) }
def dropBlocks : Keeper := { K with blocks := [] }
end Keeper

/-! ## Commit -/
variable (φ : Fns)
/-- The 64 words of Stream(G, "accept", [le(j)]). -/
def coins (G : Link) (j : ℕ) : Fin 64 → Rime.B 8 := fun m => fix 8 (read (G.flow φ "accept" [le 2 j]) (8 * m.val) 8)
/-- Step 4 for one group: what it draws for attempt j, with the value of the nonce. -/
def draw (g : Group) (G : Link) (toss : Bytes) (j : ℕ) : Option (Drawn × (ℕ → ℕ)) := do
  let x ← nonce φ g.τ.row g.A G toss j
  if g.τ.form = .three then
    let e ← noise φ G toss j
    pure (⟨x.y, e, 0⟩, x.w)
  else pure (⟨x.y, ⟨0, 0, 0⟩, coins φ G j⟩, x.w)
/-- Steps 4 and 5 for attempt j: the draws of the own groups, and the part under its pad. -/
def attempt (g : Group) (x : Pool) (j : ℕ) (pad : List ℕ) : Option (List Drawn × Bytes) := do
  let y ← x.links.mapM (draw φ g · x.toss j)
  pure (y.map (·.1), g.τ.row.enc (plus g.τ.row.m (g.τ.row.partAt g.τ.form x.p y.head!.2 y.getLast!.2) pad))
/-- The mate of the own place, and F(kappa_(i,mate), LINK, sender, pid). -/
def Pool.mate (x : Pool) : ℕ := x.places[x.p ^^^ 2]!
def linkPad (s : Signer) (x : Pool) (sender : ℕ) : Bytes := φ.F (s.key x.mate) LINK sender x.pid 32
/-- The name of the pool, a and K in the head of a request. -/
def readHead (b : Bytes) : Bytes × ℕ × ℕ := (b.take 16, num b 16 2, num b 18 1)
namespace Keeper
variable (K : Keeper)
/-- (B0), with the caps on blocks and attempts: the place of the pool. -/
def admits (b : Bytes) : Step ℕ := do
  let (id, a, k) := readHead b
  need (b.length = 19) .malformed
  let n ← K.pool id
  need (1 ≤ k ∧ k ≤ 64 ∧ K.pools[n]!.next ≤ a ∧ a + k ≤ K.pools[n]!.J ∧ K.blocks.length < 16 ∧ K.load + k ≤ 1024) .refused
  pure n
/-- Commit. After (B0) next has moved, whatever follows. Each reply among two pairs ends in the link string for the mate. -/
def commit (b : Bytes) : Keeper × Step Bytes :=
  match K.admits b with
  | .error w => (K, .error w)
  | .ok n =>
    let (id, a, k) := readHead b; let g := K.s.g; let i := K.s.i
    let x := { K.pools[n]! with next := a + k }
    let moved := { K with pools := K.pools.set n x }
    let sd := φ.F (K.s.key i) TAG 0 (φ.H g.τ.form "token" [g.gid, x.pid, le 2 a, le 2 k, le 2 i]) 48
    let (cm, pads) := commitment φ g x.pid a k i sd
    match pads with
    | none => (moved, .error .nobody)
    | some pads => match (List.range k).mapM fun m => attempt φ g x (a + m) pads[m]! with
      | none => (moved.forget id, .error .nobody)
      | some y =>
        ({ moved with blocks := K.blocks ++ [⟨id, a, k, sd, cm, y.map (·.1), none⟩] },
          .ok (cm ++ y.flatMap (·.2) ++
            if g.τ.form = .three then [] else xor (linkPad φ K.s x i) (x.links.head!.H φ "link" [le 2 x.mate] 32)))

/-! ## Open and Take -/
/-- Both steps take the block of (pool, a) out of the keeper, so a failed step spends it. The step gets the place of the pool. -/
def onBlock {α : Type} (b : Bytes) (step : Keeper → Block → ℕ → Step (Keeper × α)) : Keeper × Step α :=
  if b.length < 19 then (K, .error .malformed) else
  match takeOut K.blocks fun y => y.pool = (readHead b).1 ∧ y.first = (readHead b).2.1 with
  | none => (K, .error .refused)
  | some (y, rest) =>
    let left := { K with blocks := rest }
    match left.pool (readHead b).1 >>= step left y with
    | .ok (K', r) => (K', .ok r)
    | .error w => (left, .error w)
/-- gate(giver, ..) under the key that the party shares with l. -/
def gate (l giver : ℕ) (ct : Bytes) : Bytes := φ.F (K.s.key l) GATE giver ct 48
/-- Open. Among two pairs the first one that passes takes the link key, and later ones refuse another string. -/
def «open» (b : Bytes) : Keeper × Step Bytes := K.onBlock b fun K y n => do
  let g := K.s.g; let x := K.pools[n]!; let k := (readHead b).2.2
  need (k = y.count ∧ y.opened = none) .refused
  let takes := g.τ.form ≠ .three ∧ x.link = none
  let c := 64 * x.places.length; let u := 2 * k * g.τ.row.h
  need (b.length = 19 + c + u + if g.τ.form = .three then 0 else 32) .malformed
  let cms := part b 19 c; let sum := part b (19 + c) u; let link := b.drop (19 + c + u)
  need (part cms (64 * x.p) 64 = y.cm) .coordinator
  need (g.τ.form = .three ∨ takes ∨ link = x.taken) .refused
  let values ← readSums g sum k
  let ct := content φ g x.pid x.set y.first k cms sum
  let others := (partners g.τ.form x.p).map (x.places[·]!)
  pure ({ K with
      pools := if takes then K.pools.set n { x with link := some (xor (linkPad φ K.s x x.mate) link), taken := link } else K.pools
      blocks := K.blocks ++ [{ y with opened := some (cms, values, ct) }] },
    others.foldl (fun z l => xor z (K.gate φ l l ct)) y.sd ++ others.flatMap fun l => K.gate φ l K.s.i ct)
/-- Take. -/
def take (b : Bytes) : Keeper × Step Unit := K.onBlock b fun K y n => do
  let x := K.pools[n]!; let k := (readHead b).2.2
  let (cms, sums, ct) ← must .refused y.opened
  need (k = y.count) .refused
  need (b.length = 19 + 48 * x.places.length) .malformed
  let w ← openedSums φ K.s.g x.pid x.places y.first k cms sums (b.drop 19)
  pure ({ K with free := K.free ++ upTo k fun m => ⟨y.pool, x.set, y.first + m, ct, w[m]!, y.drawn[m]!⟩ }, ())
end Keeper

/-! ## The claims -/
variable [ogive.Ext]
/-- The calls of a keeper on pools and blocks, for the relation R. One gid has one set of terms. -/
structure BlockClaims (R : keeper.Keeper → Keeper → Prop) : Prop where
  new : ∀ x s, IsSigner x s → keeper.Keeper.new x ⦃ y => R y (.new s) ⦄
  shows : ∀ x K, R x K → keeper.Keeper.signer x ⦃ y => IsSigner y K.s ⦄ ∧ keeper.Keeper.impl.free x ⦃ n => n.val = K.free.length ⦄ ∧
    keeper.Keeper.impl.lists x ⦃ v => v.val.map (bytes ·.val) = K.lists.map (·.id) ⦄
  keep : ∀ x K τ y a, R x K → IsPool τ y a → (a.gid = K.s.g.gid → τ = K.s.g.τ) →
    keeper.Keeper.keep x y ⦃ r x' => Moves R (fun _ _ => True) (K.keep a) r x' ⦄
  forget : ∀ x K id, R x K → keeper.Keeper.forget x id ⦃ x' => R x' (K.forget (bytes id.val)) ⦄
  close : ∀ x K id, R x K → keeper.Keeper.close x id ⦃ x' => R x' (K.close (bytes id.val)) ⦄
  dropBlocks : ∀ x K, R x K → keeper.Keeper.drop_blocks x ⦃ x' => R x' K.dropBlocks ⦄
  commit : ∀ x K (b : Slice U8), R x K → block.Keeper.commit x b ⦃ r x' => Moves R Same (K.commit φ (bytes b.val)) r x' ⦄
  «open» : ∀ x K (b : Slice U8), R x K → block.Keeper.open x b ⦃ r x' => Moves R Same (K.open φ (bytes b.val)) r x' ⦄
  take : ∀ x K (b : Slice U8), R x K → block.Keeper.take x b ⦃ r x' => Moves R (fun _ _ => True) (K.take φ (bytes b.val)) r x' ⦄
end Refine.Ogive
