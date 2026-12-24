import Refine.FrazilLarge.Statement.Model
/-! # The messages of a list hold the terms of the model

Statement.Model writes the formulas of the terms out again. Here they are read from the steps. If a list holds the coin, blinds and verdict bits
that a party of the model LargeTables holds, then the answers to List, Number and each body are the model's terms with the own key added, under the pads of
the specification, and under the wrap, the lock and the cover follow the points of the number and of the response that Masked joins to the model. Pads, keys, MACs and streams stay hashes of digests, and no bound is carried. -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer)
open Common (Bytes)
open _root_.LargeTables.Wire (Rings Mine position keepers)

variable {π : LargeTables.Profile} {R : Rings π} (ρ : Reading R) (m : Mine R) (j : π.Party) (v : LargeTables.View π) (s : Signer) (o : Opened)
/-- The list o at holder j is on the signers of the view v, and holds the coin, the blinds and the bits of m. -/
structure Mirrors : Prop where
  signers : s.share.me.val = j.val ∧ j ∈ v.list.signers ∧ v.list.signers.card = π.T ∧ o.signers = listed v.list.signers
  weight : o.rank = o.signers.idxOf j.val ∧ o.weight = intoK (weightOver .Bit s.share.group.profile.terms o.signers j 0)
  coin : o.coin = ρ.k (m.coin v.list.coin)
  items : ∀ i, ∀ x ∈ o.positions[i]?, elsK x.attempt.blinds.val = List.ofFn (fun b => ρ.k ((m.attempt (position v i).attempt).blind b)) ∧
    ∀ c : Fin 128, verdict x.kit c = ρ.k ((m.kit (position v i).kit).bit c)
/-- The terms t for all owners in turn, with the own key added, under pads. -/
def sealed (use i : ℕ) (t : π.Party → R.K) : Bytes :=
  o.padded s use i ((v.list.signers.sort (· ≤ ·)).map fun l => ρ.k (t l) + if l = j then kOf (o.key s use i) else 0)

/-- **The answers to List, Number and each body.** -/
def Messages : Prop := ∀ π (R : Rings π) (ρ : Reading R) (m : Mine R) (j : π.Party) (v : LargeTables.View π) (s : Signer) A y,
  let p := s.share.group.profile; let O := v.list.signers
  Listed p → Reads ρ p →
  (∀ μ coin l, s.share.me.val = j.val → j ∈ O → let x := starts s (listed O) μ coin (ρ.k (m.coin v.list.coin)) l
    x.2 = x.1.padded s 0 0 [ρ.k (m.term j A y (.list v.list) O)]) ∧
  ∀ o, Mirrors ρ m j v s o →
    (∀ κ z, ∀ t ∈ v.toss, kOf κ = ρ.k (R.enc t) → o.positions ≠ [] → (o.number s κ).run = some (.ok z) → Mirrors ρ m j v s z.1 ∧
      z.1.points = (o.positions.zip z.1.picks).flatMap (fun x => pointBytes (numberPoint (seen .Wide s.share.vectors.gamma) x.2.c x.2.cc x.1.attempt x.1.kit)) ∧
      z.2 = sealed ρ j v s z.1 1 0 (m.term j A y (.number v) O) ++ wrapped z.1.d j (z.1.key s 1 0)
        (z.1.points ++ (if p.absent then [] else (o.signers.take (p.terms.f.val + 1)).filter (· ≠ j.val)).flatMap (z.1.mac s j · z.1.points))) ∧
    ∀ (i : Fin 16) z, o.keys.length = i → Rust.number ((o.told.drop (8 * i)).take 8) = (v.numbers.getD i 0).val → (o.body s).run = some (.ok z) →
      Mirrors ρ m j v s z.1 ∧ ∃ x ∈ o.positions[i.val]?, ∃ load ∈ (loadAt s.loads.val (bytes x.attempt.load.val)).bind (s.loads.val[·]?), let t := m.term j A y (.release v) O i
        let shut := locked o.d i j (o.key s 2 i) (pack 23 (respond ((o.picks[i.val]?.map (·.c)).getD []) x.attempt.mu.val load.turns.val.val))
        z.2 = if p.chain then hidden o.d i j o.chain (sealed ρ j v s o 2 i t.1 ++ sealed ρ j v s o 3 i t.2 ++ shut) else sealed ρ j v s o 2 i t.1 ++ shut

/-- **The premise can be met:** for each single list that List forms some party of the model holds its values, if the reading of K is onto and each attempt has T blinds. -/
def MirrorsMet : Prop := ∀ π (R : Rings π) (ρ : Reading R) (j : π.Party) (O : Finset π.Party) (s : Signer) μ coin κ (l : List list.Position),
  Function.Surjective ρ.k → s.share.me.val = j.val → j ∈ O → O.card = π.T → (∀ x ∈ l, x.attempt.blinds.val.length = π.T) →
  ∃ m v, v.list.signers = O ∧ v.list.positions.length = l.length ∧ Mirrors ρ m j v s (starts s (listed O) μ coin κ l).1

/-- What a keeper is given in the bytes b, as the model reads it: the points of the other keepers. -/
def givenIn (b : Bytes) : LargeTables.Wire.Proof R := let (p, n) := (s.share.group.profile, o.positions.length)
  ⟨(keepers v.list.signers).erase j, fun l i => ρ.long (pointNo ((b.drop (64 * n * (givenTo p o.rank).idxOf (o.signers.idxOf l.val))).take (64 * n)) i), 0⟩
/-- **The test of a keeper reads the polynomials of the model,** through its own points and those of the other keepers. The told numbers are their traces in
slot 0, and the sum holds the MACs of the other keepers on the given points and of all further signers on the points of these polynomials. -/
def Keeper : Prop := ∀ π (R : Rings π) (ρ : Reading R) (m : Mine R) (j : π.Party) (v : LargeTables.View π) (s : Signer) o told b,
  let p := s.share.group.profile; let f := p.terms.f.val; let n := o.positions.length
  let at' (z : R.long.P) (i : ℕ) := (givenIn ρ j v s o b).at j (fun i => ρ.long (pointNo o.points i)) z (.ofNat 16 i)
  Listed p → Reads ρ p → Mirrors ρ m j v s o → f < π.T → o.rank ≤ f → n ≤ 16 → o.Agrees s told b →
  told = (List.range n).flatMap (fun i => le 8 (R.long.tr (at' (R.long.slots.a R.base) i)).val) ∧
  ∃ point : ℕ → ℕ → Pt .Wide, (∀ l : π.Party, ∀ i < n, ρ.long (point l i) = at' (R.long.pts.x l) i) ∧
    xorAll (((givenTo p o.rank).mapIdx fun k r => o.mac s o.signers[r]! j ((b.drop (64 * n * k)).take (64 * n))) ++
      (o.signers.drop (f + 1)).map fun l => o.mac s l j ((List.range n).flatMap fun i => pointBytes (point l i))) = b.drop (64 * n * f)

/-- The steps against the terms and the test of the model. -/
def Sent : Prop := Messages ∧ MirrorsMet ∧ Keeper

end Refine.FrazilLarge.Model
