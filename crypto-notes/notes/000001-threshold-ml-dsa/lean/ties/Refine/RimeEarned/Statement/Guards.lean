import Refine.RimeEarned.Statement.Signer
import Refine.RimeEarned.Statement.Pieces
import Refine.RimeEarned.Statement.GroupsDeal
import Rust.RimeEarnedGroups.Funs
/-! # The tests on values in memory, two forms of a rest, and how shares add up

The claims on tests hold for values with the stated lengths, with no relation to a load. They bind the call that forms a new
rest. The calls own and pair run no test, and Kept holds the test on a rest that a process has kept. The layout of the parts of held is the crate's
own. No digest reads the samplers, which are public. The guard of a run on small groups reads no description, row, class, list of holders or dealers, link of round 1,
sum or number of the round, and only the low 16 bits of the party's number. No claim shows the tests on memory at the end of a load. No claim here sums rests or names t. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned
open Fips204 (Bytes)
namespace Refine.RimeEarned
open RimeCapped
open RimeCappedAny (Parties holding whole)

/-! ## Tests in memory -/
/-- The parts of held on replicated pieces: the names, the salt, both kinds of keys, the seeds, the kept vectors, the lists, and
the record of the row. -/
def piecesHeld (x : pieces.shares.Shares) (gid : Bytes) (kept : List (Array I32 256#usize)) (row : Bytes) : List Bytes :=
  [gid, le 2 x.i.val, bytes x.salt.val, bytes x.own.val, bytes x.pairs.val, bytes x.seeds.val,
    (List.range (256 * kept.length)).flatMap fun p => le 4 (((kept[p / 256]!).val[p % 256]!).val % 2 ^ 32).toNat,
    le 8 x.held.val ++ (List.range x.sets.length).flatMap fun a => le 8 (x.sets.val[a]!).val ++ le 8 (x.places.val[a]!).val, row]
/-- The parts of held on small groups: the names, the salt, the own key, the record c of the row of the class with all alpha and all weights,
and the record r of the row of the group. -/
def groupsHeld (x : groups.store.Store) (c r : Bytes) : List Bytes := let k := x.source.class
  [bytes x.gid.val, le 2 x.i.val, bytes x.source.sid.val, bytes x.source.salt.val, bytes x.own.val,
    c ++ ((List.range 9).flatMap (fun z => le 8 (k.alpha.val[z]!).val) ++
      (List.range 54).flatMap fun z => le 8 ((((k.weights.val[z / 27]!).val[z / 3 % 9]!).val[z % 3]!).val % 2 ^ 64).toNat), r]
/-- The integers of a row in memory, in the order of its record. -/
def kindWord : params.Kind → ℕ | .Fixed => 1 | .Pieces => 2 | .Groups => 3
def formatWord : mldsa.params.Set → ℕ | .MlDsa44 => 44 | .MlDsa65 => 65 | .MlDsa87 => 87
def rowWords (x : params.Row) : List ℕ :=
  [x.number.val, kindWord x.kind, formatWord x.set, x.t.val, x.n.val, x.h.val, x.b1.val, x.bw.val, x.ba.val,
    x.bb.val, x.l0.val, x.l.val, x.ratio.val, x.fine.val, x.m.val, x.hw.val, x.ha.val, x.hb.val, x.cw.val, x.ca.val, x.cb.val, x.d0.val,
    x.cap.val, x.s0.val, x.ng.val, x.nk.val, x.listed.val, x.peak.val, x.squares.val, x.k.val, x.price.val, x.ceiling.val, x.lm.val,
    x.x1.val, x.x2.val, x.p1.val, x.p2.val, x.gam.val, x.nb1.val, x.nb2.val, x.chi.val, x.a1.val, x.a2.val, x.nr.val, x.fm.val, x.fe.val,
    x.nc.val, x.lv.val, x.dl.val, x.counts.length] ++ x.counts.val.map (·.val) ++
    x.sizes.val.flatMap fun s => s.k.val :: s.v.val :: s.w.val.map fun w => (w.val % 2 ^ 64).toNat
/-- The parts of the guard of a run: the roots, the seeds, the share, the number, the seeds of the run and of both keys, the hedge,
the own digest, sid, the salt, rho, the last list, the opening and Drawn. -/
def runGuarded (x : groups.run.KeyGen) : List Bytes :=
  [x.roots.val.flatMap (bytes ·.val), bytes x.seeds.own.val, x.seeds.shared.val.flatMap (bytes ·.val),
    (List.range (256 * x.share.length)).flatMap fun p => le 4 ((x.share.val[p / 256]!).val[p % 256]!).val,
    le 2 (x.i.val % 2 ^ 16), bytes x.run.val, bytes x.kem.val, bytes x.identity.val, bytes x.hedge.val, bytes x.own.val, bytes x.sid.val,
    bytes x.salt.val, bytes x.rho.val, bytes x.listed.val, bytes x.opening.val, bytes x.drawn.val]
/-- The bytes under the tag of a store: the pair keys but for the own place, the seeds, the share and Drawn. -/
def bodyBytes (v : groups.store.Body) (i : ℕ) : Bytes :=
  (v.pairs.val.eraseIdx i).flatMap (bytes ·.val) ++ bytes v.seeds.own.val ++ v.seeds.shared.val.flatMap (bytes ·.val) ++
    packed 20 7 (fun p => ((v.share.val[p / 256]!).val[p % 256]!).val) ++ bytes v.drawn.val
/-- Each polynomial of the share has values below p' and is not zero, and the keys at all places of pairs differ. -/
def BodyFit (v : groups.store.Body) : Prop :=
  (∀ x ∈ v.share.val, (∀ c ∈ x.val, c.val < prime) ∧ ∃ c ∈ x.val, c.val ≠ 0) ∧ v.pairs.val.Nodup
/-- The value at place p of a list of polynomials, and seven polynomials with values below p'. -/
def valueAt (v : List (Array U32 256#usize)) (p : ℕ) : ℕ := ((v[p / 256]!).val[p % 256]!).val
def Reduced (v : List (Array U32 256#usize)) : Prop := v.length = 7 ∧ ∀ p < 1792, valueAt v p < prime
/-- On replicated pieces and small groups (FixedHeld has the fixed set) a new rest is refused if a test fails, or if the number of the signer, or on small groups the name of its group, is not the one
that held reads. A run on small groups ends with a fault at each reply if its guard differs, and each digest reads the
listed parts, with the records of rows that the call record gives. The bytes under the tag exist for all values of a share.
At the T and N of a row on small groups, the test of the dealer is K4, step 5, on any residues. Its two parts that interpolate the first T shares always pass on
the shares of a deal, so no claim
shows that Deal runs these two. -/
structure GuardClaims [rime_earned.Ext] (φ : Fns) : Prop where
  piecesRefuse : ∀ x (g : group.Group) j set k, pieces.shares.Shares.impl.held x g (alloc.vec.Vec.deref x.kept) = ok k → k ≠ x.seal →
    pieces.shares.Shares.form x g j set = ok (.Err .Nobody) ∧ signer.Signer.form ⟨g, j, .Pieces x⟩ set = ok (.Err .Nobody)
  piecesRead : ∀ (x : pieces.shares.Shares) (g : group.Group) (kept : Slice _) r, x.places.length = x.sets.length →
    x.sets.length ≤ 2 ^ 16 → x.pairs.length ≤ 2 ^ 10 → x.seeds.length ≤ 2 ^ 21 → kept.length ≤ 2 ^ 11 → g.row.record = ok r →
    r.length ≤ 2 ^ 10 → pieces.shares.Shares.impl.held x g kept
      ⦃ (bytes ·.val = φ.H "held" (piecesHeld x (bytes g.gid.val) kept.val (bytes r.val)) 32) ⦄
  groupsRefuse : ∀ (x : groups.store.Store) (g : group.Group) j set b t k, groups.store.Body.bytes x.body x.source.class x.i = ok b →
    groups.store.tag x.name x.i (alloc.vec.Vec.deref b) = ok t → groups.store.Store.held x g.row = ok k →
    t ≠ x.tag ∨ k ≠ x.seal ∨ ¬ BodyFit x.body →
    groups.store.Store.form x g j set = ok (.Err .Nobody) ∧ signer.Signer.form ⟨g, j, .Groups x⟩ set = ok (.Err .Nobody)
  piecesNamed : ∀ (x : pieces.shares.Shares) (g : group.Group) j set, j ≠ x.i → signer.Signer.form ⟨g, j, .Pieces x⟩ set = ok (.Err .Nobody)
  groupsNamed : ∀ (x : groups.store.Store) (g : group.Group) (j : U16) set, j.val ≠ x.i.val ∨ g.gid ≠ x.gid →
    signer.Signer.form ⟨g, j, .Groups x⟩ set = ok (.Err .Nobody)
  groupsRead : ∀ (x : groups.store.Store) (row : params.Row) c r, x.i.val < 32 → x.source.class.row.record = ok c → row.record = ok r →
    c.length ≤ 2 ^ 10 → r.length ≤ 2 ^ 10 →
    groups.store.Store.held x row ⦃ (bytes ·.val = φ.H "held" (groupsHeld x (bytes c.val) (bytes r.val)) 32) ⦄
  rowRead : ∀ x : params.Row, x.counts.length ≤ 25 → x.sizes.length ≤ 6 → (∀ s ∈ x.sizes.val, s.w.length ≤ 6) →
    x.record ⦃ r => bytes r.val = (rowWords x).flatMap (le 8) ∧ r.length ≤ 2 ^ 10 ⦄
  runRefuses : ∀ (x : groups.run.KeyGen) b k, x.waiting = ok k → k ≠ x.guard → x.reply b = ok (.Err .Fault)
  runReads : ∀ x : groups.run.KeyGen, x.share.length ≤ 15 → x.waiting ⦃ (bytes ·.val = first (Groups.Hk "guard" (runGuarded x)) 32) ⦄
  tagRead : ∀ id (i : Usize) (b : Slice U8), i.val < 32 → b.length ≤ 2 ^ 20 → groups.store.tag id i b
    ⦃ (bytes ·.val = first (Groups.Hx "store" [bytes id.val, le 2 i.val, bytes b.val]) 32) ⦄
  bodyRead : ∀ (v : groups.store.Body) c (i n : Usize), groups.store.size c = ok n → groups.class.Class.l c = ok 7#usize →
    v.share.length = 7 → v.pairs.length + v.seeds.shared.length ≤ 2 ^ 14 → groups.store.Body.bytes v c i
    ⦃ r => r.length ≤ 2 ^ 20 ∧ ((∀ p < 1792, valueAt v.share.val p < 2 ^ 20) → Same r (bodyBytes v i.val)) ⦄
  dealTests : ∀ ρ ∈ rows, ρ.kind = .groups → ∀ (t : Usize) (v : Slice groups.store.Body) (s : Slice _),
    t.val = ρ.T → v.length = ρ.N → (∀ x ∈ v.val, Reduced x.share.val) → Reduced s.val → groups.deal.adds_up t v s
    ⦃ (· = true ↔ Groups.AddsUp ρ (valueAt s.val ·) fun i p => valueAt (v.val.map (·.share.val))[i]! p) ⦄

/-! ## Rests and shares -/
namespace Pieces.Shares
variable (ρ : Row) (s : Shares) (i : ℕ) (S : Parties)
/-- Estimate and Rest(i, S), as section 4 of specs/rime-capped-any.md writes them. -/
def estimate (n p : ℕ) : ℤ := s.noise n p + ((holding ρ.holders ρ.groups[n]!).map (s.piece · p)).sum
def restByGroups (p : ℕ) : ℤ :=
  ((ρ.held i).map fun m => (ρ.den / (ρ.holders[m]! ∩ S).length : ℕ) * s.piece m p).sum -
    ρ.odd * ((ρ.own i).map fun n => ρ.w ρ.groups[n]!.length (ρ.groups[n]! ∩ S).length * s.estimate ρ n p).sum
end Pieces.Shares
/-- On replicated pieces, the rest that is written by the weight of each vector is Rest(i, S). -/
def RestsAgree : Prop := ∀ ρ ∈ rows, ρ.kind = .pieces → ∀ (s : Pieces.Shares) i, ∀ S ∈ ρ.sets ρ.T, i ∈ S →
  ∀ p, s.rest ρ i S p = s.restByGroups ρ i S p
/-- Let the signers of a set draw from one list of seeds. Then they agree on the keys of their pairs, and their shares add up to
the sum of Whole over all pieces. This is also the sum, over all parties, of Whole on the pieces that each deals. -/
def PiecesAdd : Prop := ∀ φ, ∀ ρ ∈ rows, ρ.kind = .pieces → ∀ S ∈ ρ.sets ρ.T, ∀ gid salt (seed : ℕ → Bytes) (s : ℕ → Pieces.Shares),
  (∀ m, (seed m).length = 32) → (∀ i ∈ S, Pieces.shares φ ρ gid salt i ((ρ.held i).flatMap seed) = .ok (s i)) →
  (∀ i ∈ S, ∀ l ∈ S, (s i).pair l = (s l).pair i) ∧ ∃ x : ℕ → ℕ → ℤ,
    (∀ m < ρ.holders.length, Pieces.piece φ ρ (seed m) salt m = some (x m)) ∧
    ∀ p, let key := ∑ m ∈ Finset.range ρ.holders.length, whole (x m) p
      (S.map fun i => (s i).answer ρ i S p).sum = key ∧ ((List.range' 1 ρ.N).map fun j =>
        (((ρ.held j).filter fun m => ρ.holders[m]!.head? = some j).map fun m => whole (x m) p).sum).sum = key
/-- On small groups, let the stored shares of the signers of a set lie on polynomials f of degree below their number, one for
each place. Then their shares for the set add up to f(0) modulo p'. -/
def GroupsAdd : Prop := ∀ (S : ℕ) (k : ℕ → Groups.Seeds) (share : ℕ → ℕ → ℤ) (z : ℕ → Formed) (f : ℕ → Polynomial (ZMod prime)) p,
  (f p).degree < Groups.size S →
  (∀ i ∈ Groups.members S, (k i).i = i ∧ (k i).form (share i) S = some (z i) ∧ (share i p : ZMod prime) = (f p).eval (i + 1 : ZMod prime)) →
  ((((Groups.members S).map fun i => (z i).Z p).sum : ℤ) : ZMod prime) = (f p).eval 0
/-- At each place, the shares of a deal lie on one polynomial of degree below T whose value at 0 is the first part of the key s.
So GroupsAdd applies to each set of T signers that hold them and form their rests. No witness forms such a rest. -/
def DealtAdd : Prop := ∀ ρ ∈ rows, ρ.kind = .groups → ∀ key s p, ∃ f : Polynomial (ZMod prime),
  f.degree < ρ.T ∧ f.eval 0 = s p ∧ ∀ i : ℕ, Groups.shared ρ key s i p = f.eval (i + 1 : ZMod prime)

/-- The tests on values in memory, two forms of a rest, and the sums of shares. -/
def Guards : Prop := (∀ [rime_earned.Ext] φ, Computes φ → GuardClaims φ) ∧ RestsAgree ∧ PiecesAdd ∧ GroupsAdd ∧ DealtAdd
end Refine.RimeEarned
