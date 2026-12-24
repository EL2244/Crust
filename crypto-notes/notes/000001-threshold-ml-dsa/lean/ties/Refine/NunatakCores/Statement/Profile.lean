import Refine.SeedEngine.Statement.Plan
import Rust.NunatakCores.Funs.Profile
/-! # Profiles, chains, ranges, slots and roles

Sections 1, 8 and 9 of specs/nunatak-cores.md. The specification reads the fields of a profile as numbers. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Common (Bytes)
open Refine.SeedEngine.Batch (listed)

/-! ## Rows -/
/-- Table 1 and the table on slots, by form, slots or none, and f: b, b', b₂, r, W, I, W' and I'. -/
def table : Form → Bool → ℕ → Option (List ℕ)
  | .Exact, false, 1 => some [18, 15, 14, 0, 288, 1, 18, 1]
  | .Exact, false, 2 => some [19, 15, 14, 0, 288, 1, 18, 1]
  | .Exact, false, 3 => some [19, 14, 14, 0, 180, 1, 27, 1]
  | .Exact, false, 4 => some [20, 15, 13, 0, 180, 1, 27, 1]
  | .Exact, false, 6 => some [20, 15, 13, 0, 126, 1, 18, 2]
  | .Exact, false, 8 => some [20, 16, 14, 0, 72, 4, 9, 2]
  | .Coarse, false, 1 | .Coarse, false, 2 => some [18, 16, 5, 10, 0, 0, 0, 0]
  | .Coarse, false, 3 | .Coarse, false, 4 => some [19, 17, 5, 10, 0, 0, 0, 0]
  | .Coarse, false, 6 => some [20, 18, 6, 10, 0, 0, 0, 0]
  | .Coarse, false, 8 => some [20, 18, 5, 11, 0, 0, 0, 0]
  | .Exact, true, 2 => some [20, 15, 14, 0, 288, 1, 18, 1]
  | .Exact, true, 3 => some [20, 15, 14, 0, 144, 2, 18, 1]
  | .Exact, true, 4 => some [20, 16, 14, 0, 144, 2, 9, 2]
  | .Exact, true, 8 => some [20, 17, 16, 0, 72, 4, 9, 2]
  | .Coarse, true, 2 => some [19, 17, 5, 10, 0, 0, 0, 0]
  | .Coarse, true, 3 | .Coarse, true, 4 => some [20, 18, 6, 10, 0, 0, 0, 0]
  | .Coarse, true, 8 => some [20, 19, 6, 11, 0, 0, 0, 0]
  | _, _, _ => none
/-- The constants that a profile holds, in the order of the table. -/
def constants (p : Profile) : List ℕ :=
  [p.nonce_digits.val, p.block_digits.val, p.middle.val, p.cell_bits.val] ++ nats p.masks.val
/-- The profiles that a party accepts, each in the plain and in the sealed form. -/
structure Row (p : Profile) : Prop where
  row : table p.form (1 < p.slots.val) p.f.val = some (constants p)
  holders : 2 * p.f.val < p.n.val ∧ p.n.val ≤ 31 ∧ (p.n.val - 1).choose p.f.val ≤ 2 ^ 22
  stages : p.stages.val = 1 ∨ p.stages.val = 3 ∨ p.stages.val = 6
  slots : p.slots.val = 1 ∨ p.slots.val = p.f.val + 1 ∧ p.n.val = 3 * p.f.val + 1
  approvers : p.approvers.val + p.f.val < p.n.val
/-- The profiles under which another signer (specs/serac.md) takes blocks from this crate. They are no rows: they have no nonce,
no masks and no approvers. The list holds N, f, the slots, b', b₂ and r. -/
structure Wide (p : Profile) : Prop where
  form : p.form = .Coarse
  bare : p.nonce_digits.val = 0 ∧ nats p.masks.val = [0, 0, 0, 0] ∧ p.approvers.val = 0
  stages : 1 ≤ p.stages.val ∧ p.stages.val ≤ 3
  row : [p.n.val, p.f.val, p.slots.val, p.block_digits.val, p.middle.val, p.cell_bits.val] ∈ [[3, 1, 1, 18, 5, 10], [5, 2, 1, 18, 5, 10],
    [5, 2, 1, 18, 6, 10], [9, 4, 1, 18, 6, 10], [4, 1, 2, 18, 5, 10], [7, 2, 3, 18, 6, 10], [10, 3, 4, 18, 6, 10], [13, 4, 5, 18, 6, 10],
    [25, 8, 9, 19, 6, 11]]
/-- The profiles on which chains and slots are computed. -/
def Cores (p : Profile) : Prop := Row p ∨ Wide p
/-- The four bytes of a profile. The highest bit of the first byte names the sealed form. -/
def profileBytes (p : Profile) : Bytes :=
  le 1 ((if p.form = .Exact then 0 else 1) + 2 * p.approvers.val + if p.sealed then 128 else 0) ++ le 1 (p.f.val + 32) ++
  le 1 p.n.val ++ le 1 (p.stages.val + 8 * (p.slots.val - 1))
/-- T, the places of a block, the preparers of a batch, and the widths W, I, W', I' by number. -/
def T (p : Profile) : ℕ := p.f.val + 1
def block (p : Profile) : ℕ := 1536 / p.stages.val
def preparing (p : Profile) : ℕ := if p.slots.val = 1 then 2 * p.f.val + 1 else p.n.val
def width (p : Profile) (i : ℕ) : ℕ := (nats p.masks.val)[i]!
/-- The degree of E, and slot s in E. -/
def deg (p : Profile) : ℕ := degree (p.n.val + p.slots.val - 1)
def slotE (p : Profile) (s : ℕ) : K := if s = 0 then 0 else inE (deg p) (p.n.val + s)
/-- A set-up has the count of holders, the degree and the slots of the profile. Its long streams come from AES or Keccak, since this build
has no other form. -/
def Serves (t : seed_engine.keys.Terms) (p : Profile) : Prop := t.n = p.n ∧ t.f = p.f ∧ t.slots = p.slots
/-- The release runs modulo 2 to this power, or modulo q if there is none. -/
def releaseBits (p : Profile) : Option ℕ :=
  if 1 < width p 1 then none else some (Nat.clog 2 (if p.form = .Coarse then 72 * T p else 8 * T p * width p 0))
/-- The shared bits of the joint parts. -/
def jointBits (p : Profile) (nonces cores : ℕ) : ℕ :=
  if p.form = .Coarse then 0 else Nat.log 2 (width p 1) * nonces + Nat.log 2 (width p 3) * cores
/-- Γ, and what the first signer adds at each place in the coarse form. -/
def cell (p : Profile) : ℕ := (q - 1) / 2 ^ p.cell_bits.val
def lean (p : Profile) : ℤ := ((T p % 2 : ℕ) - if p.middle.val + 4 < p.cell_bits.val then 1 else 0) * (cell p / 2 : ℕ)
/-- The place in the order of the first dealer of slot s. -/
def firstDealer (p : Profile) (s : ℕ) : ℕ :=
  if p.form = .Coarse ∧ 0 < p.approvers.val ∧ 1 < p.slots.val ∧ (p.f.val = 3 ∨ p.f.val = 4) ∧ s = 0 then p.f.val else 0

/-! ## Chains and ranges -/
/-- D, the inner additions and the lines. The term w adds word w, and -w subtracts it. -/
structure Adds where
  D : ℕ
  inner : List (List ℤ)
  lines : List (List ℤ)
/-- The chains, by f, slots or none, and approvers or none. -/
def chainOf : ℕ → Bool → Bool → Adds
  | 4, false, _ => ⟨9, [[1, 2], [4, 5], [7, 8]], [[10, 6, 11], [9, 3, -10], [0, -9, 11]]⟩
  | 6, false, _ => ⟨13, [[4, 5], [6, 7], [8, 9], [10, 11], [12, 16], [3, 13]],
      [[14, 15, 17], [2, 17, 18], [1, 13, 15, -16], [0, 14, -10, 18]]⟩
  | 8, false, _ => ⟨17, [[0, 1], [2, 3], [5, 6, 7], [8, 9], [14, 15, 16], [20, 13], [12, 22], [17, -10]],
      [[10, 11, 21, 23], [4, 19, -20, 21], [18, 23, 24], [19, 22, -24]]⟩
  | 2, true, false => ⟨4, [], [[1, 2, 3], [0, -1, 3]]⟩
  | 3, true, false => ⟨6, [[0, 1], [2, 3], [4, 5]], [[7, 8], [6, -7]]⟩
  | 4, true, false => ⟨7, [[0, 1], [2, 3], [4, 5]], [[8, 9, 6], [7, -8, 6]]⟩
  | 8, true, _ => ⟨14, [[1, 2, 3], [5, 6], [7, 8], [9, 10], [11, 12], [18, 13], [15, 16]],
      [[17, 19, 20], [14, 4, 13, -20], [0, -14, -15, 19]]⟩
  | f, _, _ => ⟨f + 1, [], [(List.range (f + 1)).map (↑)]⟩
/-- The chains of profiles with no nonce, by f. -/
def wideChain : ℕ → Adds
  | 3 => chainOf 3 true false
  | 8 => ⟨20, [[2, 3], [4, 5], [6, 7, 8], [9, 10], [11, 12], [13, 14], [17, 18, 19], [21, -24], [16, 26], [25, 15], [0, 27]],
      [[24, 28, 29], [22, 23, 27], [20, -21, -25, 28], [1, 26, 30], [23, -29, -30]]⟩
  | f => chainOf f false false
def chain (p : Profile) : Adds :=
  if p.nonce_digits.val = 0 then wideChain p.f.val else chainOf p.f.val (1 < p.slots.val) (0 < p.approvers.val)
/-- k', the number of lines. -/
def lines (p : Profile) : ℕ := (chain p).lines.length
/-- A term as the number of its word and a factor. -/
def term (w : ℤ) : ℕ × ℤ := (w.natAbs, if w < 0 then -1 else 1)
def terms (v : alloc.vec.Vec (Usize × I32)) : List (ℕ × ℤ) := v.val.map fun t => (t.1.val, t.2.val)
def IsChain (c : profile.Chain) (a : Adds) : Prop :=
  c.summands.val = a.D ∧ c.inner.val.map terms = a.inner.map (·.map term) ∧ c.lines.val.map terms = a.lines.map (·.map term)
/-- One addition on whole numbers. A subtracted word x is complemented, which gives -x - 1. -/
def addUp (x : List ℤ) (a : List ℤ) : ℤ := (a.map fun w : ℤ => if w < 0 then -x[w.natAbs]! - 1 else x[w.natAbs]!).sum
/-- The output of line r on the words x of the summands. -/
def Adds.out (c : Adds) (x : List ℤ) (r : ℕ) : ℤ := addUp (c.inner.foldl (fun w a => w ++ [addUp w a]) x) c.lines[r]!
/-- n_c, minus the output on words of zeros, and row r of the matrix E. -/
def Adds.lost (c : Adds) (r : ℕ) : ℤ := -c.out (List.replicate c.D 0) r
def Adds.row (c : Adds) (r : ℕ) : List ℤ := (List.range c.D).map fun i => c.out ((List.replicate c.D 0).set i 1) r + c.lost r
/-- κ⁻ and κ⁺ of line r at b digits, as in Lemma 3 on cores. -/
def Adds.kappas (c : Adds) (r b : ℕ) : ℤ × ℤ :=
  let plus : ℤ := ((c.row r).map (max · 0)).sum
  let minus : ℤ := ((c.row r).map fun x => max (-x) 0).sum
  (⌈(plus + minus * 2 ^ (23 - b) - c.lost r * q / 2 ^ b : ℚ)⌉, ⌈(plus * 2 ^ (23 - b) + minus + (c.lost r - 1) * q / 2 ^ b : ℚ)⌉)
/-- R at i = 0 and R' at i = 2. -/
def maskSum (p : Profile) (i : ℕ) : ℤ := (T p * (width p i - 1) + width p i * (width p (i + 1) - 1) : ℕ)
/-- κ⁻ and κ⁺ of a nonce, κ'⁻ and κ'⁺ of a block, and c₀ and c'₀. -/
@[ext] structure Ranges where
  nonce : ℤ × ℤ
  block : ℤ × ℤ
  centres : ℤ × ℤ
def onLine (p : Profile) (r : ℕ) : Ranges :=
  let κ := (chain p).kappas r p.nonce_digits.val
  let κ' := (chain p).kappas r p.block_digits.val
  if p.form = .Coarse then ⟨κ, (κ'.1 + 16, κ'.2), (0, 0)⟩
  else ⟨κ, κ', ((8 * maskSum p 0 + 7 * T p - κ.2 + κ.1) / 16, (16 * maskSum p 2 + 15 * T p - κ'.2 + κ'.1) / 32)⟩
def ranges (x : profile.Range) : Ranges :=
  ⟨(x.nonce.1.val, x.nonce.2.val), (x.block.1.val, x.block.2.val), (x.centres.1.val, x.centres.2.val)⟩

/-! ## Places and slots -/
/-- The groups of an item with n places. Place l is line l / groups of group l mod groups. -/
def groups (p : Profile) (n : ℕ) : ℕ := (n + lines p - 1) / lines p
def atNonce (p : Profile) (l : ℕ) : Ranges := onLine p (l / groups p 1280)
def atCore (p : Profile) (l : ℕ) : Ranges := onLine p (l % block p / groups p (block p))
/-- The groups of one slot, the slot of place l, and the places of slot s in rising order. -/
def each (p : Profile) (n : ℕ) : ℕ := (groups p n + p.slots.val - 1) / p.slots.val
def slotOf (p : Profile) (n l : ℕ) : ℕ := l % groups p n / each p n
def inSlot (p : Profile) (n s : ℕ) : List ℕ := (List.range n).filter fun l => slotOf p n l = s
/-- The same places as one run for each line: the first place and the count. -/
def runs (p : Profile) (n s : ℕ) : List (ℕ × ℕ) := (List.range (lines p)).map fun r =>
  let first := r * groups p n + s * each p n
  (first, min (r * groups p n + min ((s + 1) * each p n) (groups p n)) n - first)
def pairs (v : alloc.vec.Vec (Usize × Usize)) : List (ℕ × ℕ) := v.val.map fun x => (x.1.val, x.2.val)
def spread (runs : List (ℕ × ℕ)) : List ℕ := runs.flatMap fun x => List.range' x.1 x.2
/-- An item is a nonce or a block. -/
def Sized (p : Profile) (n : ℕ) : Prop := n = 1280 ∨ n = block p
/-- The first element of slot s in a tag key over K. The bits of W in a slot fill whole elements. -/
def words (p : Profile) (s : ℕ) : ℕ := ∑ i ∈ Finset.range s, (4 * (p.stages.val * (inSlot p (block p) i).length) + 255) / 256

/-! ## Roles -/
/-- T signers lie among the preparers, which are holders. -/
def Admitted (p : Profile) (S P : ℕ) : Prop :=
  (members S).card = T p ∧ (members P).card = preparing p ∧ members S ⊆ members P ∧ P < 2 ^ p.n.val
/-- The order lists the helpers and then the signers. -/
def order (S P : ℕ) : List ℕ := (listed P).filter (!S.testBit ·) ++ listed S
def IsRoles (p : Profile) (r : Roles) : Prop :=
  Admitted p r.signers.val r.preparers.val ∧ nats r.order.val = order r.signers.val r.preparers.val
/-- The helpers with signer number i modulo T. -/
def narrow (S P i : ℕ) : Finset ℕ := insert (listed S)[i % (members S).card]! (members P \ members S)
/-- A panel of this size: the helpers first, then the signers from number i on. -/
def panel (S P size i : ℕ) : Finset ℕ :=
  let h := (members P \ members S).card
  (Finset.range size).image fun k => (order S P)[if k < h then k else h + (k - h + i) % (members S).card]!
/-- The same for any order o whose last t places hold the signers. -/
def panelIn (o : List ℕ) (t size i : ℕ) : Finset ℕ :=
  (Finset.range size).image fun k => o[if k < o.length - t then k else o.length - t + (k - (o.length - t) + i) % t]!
/-- The approvers have the number of the profile, and are holders outside the signers. -/
def Approve (p : Profile) (S A : ℕ) : Prop := (members A).card = p.approvers.val ∧ Disjoint (members A) (members S) ∧ A < 2 ^ p.n.val

/-! ## Claims -/
/-- **Rows.** valid returns on all profiles. row and packed give the one plain row with these numbers and no approver, or none if there is
no such row. The four bytes fix a row, and with_seals sets the sealed form alone. -/
def Rows : Prop := Words64 →
  (∀ p, Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄) ∧
  (∀ form f n stages, Profile.row form f n stages ⦃ r => ∀ p, r = some p ↔
    Row p ∧ p.form = form ∧ p.f = f ∧ p.n = n ∧ p.stages = stages ∧ p.slots.val = 1 ∧ p.approvers.val = 0 ∧ p.sealed = false ⦄) ∧
  (∀ form f stages, Profile.packed form f stages ⦃ r => ∀ p, r = some p ↔
    Row p ∧ p.form = form ∧ p.f = f ∧ p.stages = stages ∧ 1 < p.slots.val ∧ p.approvers.val = 0 ∧ p.sealed = false ⦄) ∧
  (∀ p a, Profile.approved_by p a ⦃ r => r = if Row { p with approvers := a } then some { p with approvers := a } else none ⦄) ∧
  (∀ p, Row p → Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄) ∧
  (∀ p p', Row p → Row p' → profileBytes p = profileBytes p' → p = p') ∧
  ∀ p, Profile.with_seals p = .ok { p with sealed := true }

/-- **The numbers of a row.** -/
def Numbers : Prop := Words64 → ∀ p, Cores p →
  Profile.t p ⦃ r => r.val = T p ⦄ ∧ Profile.block p ⦃ r => r.val = block p ⦄ ∧ Profile.preparers p ⦃ r => r.val = preparing p ⦄ ∧
  Profile.small p ⦃ e => IsSmall e (deg p) ⦄ ∧ (∀ t, Profile.fits p t ⦃ r => (r = true ↔ Serves t p) ⦄) ∧
  (∀ s : Usize, s.val < p.slots.val → Profile.slot p s ⦃ r => IsE (deg p) r (slotE p s.val) ⦄) ∧
  (∀ s : Usize, Profile.first_dealer p s ⦃ r => r.val = firstDealer p s.val ⦄) ∧
  (Row p → Profile.release_bits p ⦃ r => r.map (·.val) = releaseBits p ⦄ ∧ Profile.centre p ⦃ r => IsQ r (lean p) ⦄ ∧
  (p.form = .Exact → Profile.mask_sums p ⦃ a b => a.val = maskSum p 0 ∧ b.val = maskSum p 2 ⦄) ∧
  ∀ a b : Usize, a.val < 2 ^ 32 → b.val < 2 ^ 32 → Profile.joint_bits p a b ⦃ r => r.val = jointBits p a.val b.val ⦄)

/-- **Chains and ranges.** -/
def Chains : Prop := Words64 → ∀ p, Cores p →
  Profile.chain p ⦃ c => IsChain c (chain p) ⦄ ∧
  (∀ c, IsChain c (chain p) → profile.Chain.matrix c ⦃ m n => m.val.map (ints ·.val) = (List.range (lines p)).map (chain p).row ∧
    ints n.val = (List.range (lines p)).map (chain p).lost ⦄) ∧
  Profile.ranges p ⦃ r => r.val.map ranges = (List.range (lines p)).map (onLine p) ⦄ ∧
  Profile.places p ⦃ a b => a.val.map ranges = (List.range 1280).map (atNonce p) ∧ b.val.map ranges = (List.range 1536).map (atCore p) ⦄

/-- **Slots.** The runs of a slot list its places, and each place has a slot. -/
def Slots : Prop := Words64 → ∀ p, Cores p →
  (∀ n : Usize, Profile.groups p n ⦃ r => r.val = groups p n.val ⦄) ∧
  (∀ n s : Usize, Sized p n.val → s.val < p.slots.val → Profile.runs p n s ⦃ r => pairs r = runs p n.val s.val ⦄) ∧
  (∀ n, Sized p n → (∀ s < p.slots.val, spread (runs p n s) = inSlot p n s) ∧ ∀ l, slotOf p n l < p.slots.val) ∧
  Profile.words p ⦃ r => nats r.val = (List.range (p.slots.val + 1)).map (words p) ⦄

/-- **Roles.** new and admits return on all sets. -/
def OnRoles : Prop := Words64 → ∀ p, Row p →
  (∀ S P : U32, Roles.new p S P ⦃ r => match r with
    | some x => IsRoles p x ∧ x.signers = S ∧ x.preparers = P
    | none => ¬ Admitted p S.val P.val ⦄) ∧
  (∀ S A : U32, Profile.admits p S A ⦃ r => (r = true ↔ Approve p S.val A.val) ⦄) ∧
  ∀ x, IsRoles p x → ∀ i : Usize, Roles.narrow x i ⦃ r => members r.val = narrow x.signers.val x.preparers.val i.val ⦄ ∧
    ∀ size : Usize, size.val < 2 ^ 32 → i.val < 2 ^ 32 →
      Roles.panel x size i ⦃ r => members r.val = panel x.signers.val x.preparers.val size.val i.val ⦄

/-- **Panels on any order** of numbers under 32 with a place for each signer. -/
def Panels : Prop := Words64 → ∀ (x : Roles) (size i : Usize), let t := (members x.signers.val).card
  0 < t → t ≤ x.order.val.length → x.order.val.length < 2 ^ 32 → (∀ j ∈ x.order.val, j.val < 32) → size.val < 2 ^ 32 → i.val < 2 ^ 32 →
  Roles.panel x size i ⦃ r => members r.val = panelIn (nats x.order.val) t size.val i.val ⦄

end Refine.NunatakCores
