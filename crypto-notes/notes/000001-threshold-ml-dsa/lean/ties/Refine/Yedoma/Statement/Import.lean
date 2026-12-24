import Refine.Yedoma.Statement.Key
/-! # The import of a key

Section 8 of specs/yedoma.md, with the test of terms from section 7 of specs/seed-engine.md: the owner splits the stored form of a secret key, and each holder takes its string. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Keys keys.Origin Abort)
open Refine.SeedEngine (Matches Words64 Either pack digest ended oracle Tape manyBelowQ manyBelowP)
open Refine.SeedEngine.Seal (delta)
open Refine.Mldsa (used matrixOf read)
open Fips204 (ml65 real Rq skDecode modq centre norm ntt intt matrixVectorNTT power2Round)
open Common (Bytes q)

namespace Import
/-- The name of an imported key: the digest of its owner, of the names of the set-up and of the split, and of the group with zeros
for kid. -/
def kid (owner setup : Tag) (split : Bytes) (G : Group) : Tag :=
  tagOf (digest "yedoma/import" (bytes owner.val ++ bytes setup.val ++ split ++ { G with kid := tagOf [] }.bytes))
/-- The coefficients of some polynomials as residues. -/
def listed {n : ℕ} (v : Vector Rq n) : List ℕ := v.toList.flatMap (·.toList.map ZMod.val)
/-- The group of a secret key, with zeros for kid, unless a coefficient lies outside [-4, 4], ExpandA passes its bound, or t₀ or tr
does not fit. -/
def checked (p : Profile) (holders : Tag) (sk : Bytes) : Except Abort Group :=
  let s := skDecode ml65 sk
  let t := Fips204.add ((matrixVectorNTT (matrixOf ml65 real used s.rho) ((modq s.s1).map ntt)).map intt) (modq s.s2)
  let G : Group := ⟨p, holders, tagOf [], s.rho, listed t⟩
  if norm (centre (modq s.s1)) ≤ 4 ∧ norm (centre (modq s.s2)) ≤ 4 ∧ G.Expands ∧
    modq (t.map (·.map fun x => (power2Round x).2)) = modq s.t0 ∧ G.tr = s.tr then .ok G else .error .Malformed
/-- The coefficients of s₁ and s₂ modulo q, and modulo p. -/
def long (sk : Bytes) : List ℕ := listed (modq (skDecode ml65 sk).s1) ++ listed (modq (skDecode ml65 sk).s2)
def short (sk : Bytes) : List ℕ := (long sk).map fun x : ℕ => (Fips204.modpm x q : ZMod 1021).val
/-- The stream of a split. -/
def stream (owner setup : Tag) (G : Group) (sk fresh : Bytes) : Tape :=
  oracle "yedoma/split" (fresh ++ bytes owner.val ++ bytes setup.val ++ G.bytes ++ sk)
/-- k vectors of 2,816 residues from a stream, modulo p or modulo q, and the next place. -/
def draws (t : Tape) (short : Bool) : ℕ → ℕ → Option (List (List ℕ) × ℕ)
  | 0, i => some ([], i)
  | k + 1, i => ((if short then manyBelowP else manyBelowQ) t 2816 i).bind fun a => (draws t short k a.2).map fun b => (a.1 :: b.1, b.2)
/-- The points at x of the polynomials with these vectors of coefficients, the highest first, modulo m. -/
def points (m x : ℕ) (rows : List (List ℕ)) : List ℕ :=
  (List.range 2816).map fun i => (rows.foldl (fun sum r => sum * x + r[i]!) 0) % m
/-- The vectors of coefficients of each sharing: modulo q at slot 0, and modulo p at each slot. The values come last, so a sharing at slot
s is a polynomial of degree f in X + s that has them at -s. -/
def sharings (p : Profile) (t : Tape) (long short : List ℕ) : Option (List (List (List ℕ))) := do
  let (first, i) ← draws t false p.f 64
  let (rest, _) ← (List.range p.slots).foldlM (init := ([], i)) fun (all, i) _ => do
    let (rows, i) ← draws t true p.f i
    pure (all ++ [rows ++ [short]], i)
  pure ((first ++ [long]) :: rest)
/-- The share of holder j, whose point is j + 1. -/
def share (G : Group) (all : List (List (List ℕ))) (j : ℕ) : Share :=
  ⟨G, j, points q (j + 1) all.headI, all.tail.zipIdx.map fun x => points 1021 (j + 1 + x.2) x.1, .Run, tagOf []⟩
/-- The owner's split: one string for each holder, which ends with its digest. Order on a profile that is not valid and on given terms that do not fit it
and the holders of these ML-KEM keys, and Malformed on a key of another length or one that checked refuses. It is none if the stream holds too few good strings. -/
def split (p : Profile) (terms : seed_engine.keys.Terms) (kems : List Bytes) (owner setup : Tag) (sk fresh : Bytes) : Option (Except Abort (List Bytes)) :=
  if ¬ p.Valid then some (.error .Order) else if ¬ (p.Fits terms ∧ Serve terms kems) then some (.error .Order) else
  if sk.length ≠ 4032 then some (.error .Malformed) else
  match checked p terms.holders sk with
  | .error e => some (.error e)
  | .ok G =>
    let t := stream owner setup G sk fresh
    let G := { G with kid := kid owner setup (read t 0 64) G }
    (sharings p t (long sk) (short sk)).map fun all =>
      .ok ((List.range p.n).map fun j => ended "yedoma/string" (G.bytes ++ le 1 j ++ read t 0 64 ++ (share G all j).vectors))
/-- The same on the stored form of the key, which ends with its digest. Another end is refused after the tests on profile and terms. -/
def splitKept (p : Profile) (terms : seed_engine.keys.Terms) (kems : List Bytes) (owner setup : Tag) (b fresh : Bytes) : Option (Except Abort (List Bytes)) :=
  if b = ended "yedoma/kept" (b.take (b.length - 64)) then split p terms kems owner setup (b.take (b.length - 64)) fresh
  else some (.error (if p.Valid ∧ p.Fits terms ∧ Serve terms kems then .Malformed else .Order))
/-- The share comes from the owner, and admits the keys k. -/
def admit (owner : Tag) (k : keys.Keys) (s : Share) : Share := s.bind (.Dealt owner) (delta k)
/-- A holder takes its string. The caller gives the profile, the owner, the names of its stored keys, its keys with the key of the dealer that it
trusts (none for a run) and the holders' ML-KEM keys, whose digest keys and string must hold, and the public key. The keys give the own number and the name of the set-up, lie on no family, and are sealed just if the profile is. -/
def taken (p : Profile) (owner : Tag) (stored : List Tag) (k : keys.Keys) (dealer : Option Bytes) (kems : List Bytes) (pk b : Bytes) : Except Abort Share :=
  if b.length < 4649 then .error .Malformed else do
    let G ← Group.decode (b.take 4584)
    if G.profile = p ∧ G.holders = k.terms.holders ∧ G.pk = pk ∧ p.Fits k.terms ∧ b[4584]!.val = k.me.val ∧ Recorded k dealer kems ∧
        p.Kind k ∧ k.tag.digest.val = [] ∧ G.kid = kid owner k.name ((b.drop 4585).take 64) G then
      if G.kid ∈ stored then .error .Used else admit owner k <$> Share.ofVectors G k.me.val (b.drop 4649)
    else .error .Order
/-- A string that does not end with its digest is refused first. -/
def take (p : Profile) (owner : Tag) (stored : List Tag) (k : keys.Keys) (dealer : Option Bytes) (kems : List Bytes) (pk b : Bytes) : Except Abort Share :=
  if b = ended "yedoma/string" (b.take (b.length - 64)) then taken p owner stored k dealer kems pk (b.take (b.length - 64)) else .error .Malformed
end Import

/-- **The calls of the import.** take returns on all bytes, on plain and sealed keys on all sets and on keys that name a family, and split on all keys if the stream holds enough good strings. Both name the owner by its key, and take a list within FewKeys. -/
def OnImports : Prop := Words64 → ∀ (c : profile.Profile) (owner : Slice U8),
  (∀ (stored : Slice Tag) k dealer kems (pk b : Slice U8), Either k ∨ k.tag.digest.val ≠ [] → FewKeys kems →
    yedoma.import.take c (owner, stored) (k, dealer, kems) pk b ⦃ r =>
      Matches IsShare r (Import.take (.of c) (keyName (bytes owner.val)) stored.val k (keyBytes dealer) (owned kems.val) (bytes pk.val) (bytes b.val)) ⦄) ∧
  ∀ terms kems (setup : Tag) (kept : Slice U8) (fresh : Tag), FewKeys kems → Tells (yedoma.import.split c terms (kems, owner, setup) kept fresh)
    (Import.splitKept (.of c) terms (owned kems.val) (keyName (bytes owner.val)) setup (bytes kept.val) (bytes fresh.val)) (Matches fun a l => a.val.map (bytes ·.val.val) = l)

open Import in
/-- **Each holder of the named set-up takes its share of the key.** The group is that of the secret key, each sharing has degree f and
holds the key, and the share comes from the owner and admits the keys of its holder, if the caller names the dealer of these keys (none for a run) and the holders of the split, unless it has
stored a key of this name. -/
def ImportCompletes : Prop := ∀ p terms kems owner setup sk fresh l, split p terms kems owner setup sk fresh = some (.ok l) →
  ∃ G all, checked p terms.holders sk = .ok G ∧ sharings p (stream owner setup G sk fresh) (long sk) (short sk) = some all ∧ l.length = p.n ∧
    all.length = 1 + p.slots ∧ (∀ rows ∈ all, rows.length = p.f + 1) ∧ all.headI.getLast? = some (long sk) ∧
    (∀ rows ∈ all.tail, rows.getLast? = some (short sk)) ∧
    ∀ (k : keys.Keys) dealer stored, p.Fits k.terms → Recorded k dealer kems → k.name = setup → k.me.val < p.n → k.tag.digest.val = [] → p.Kind k →
      let s := admit owner k (share { G with kid := kid owner setup (read (stream owner setup G sk fresh) 0 64) G } all k.me.val)
      s.Formed ∧ s.Fits k ∧ s.origin = .Dealt owner ∧ take p owner stored k dealer kems G.pk l[k.me.val]! = if s.group.kid ∈ stored then .error .Used else .ok s

end Refine.Yedoma
