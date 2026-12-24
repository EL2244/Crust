import Refine.SeedEngine.Statement.Keys
/-! # Families of sets

Section 1 of specs/moulin-on-coverings.md, the paragraph on families. Sets are numbers, with one bit for each holder. -/
noncomputable section
namespace Refine.SeedEngine.Kin
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical

/-- **A covering** is taken if its sizes fit, its members rise and have d holders each, and each set of f holders lies in a member. -/
def Coverings : Prop := Words64 → ∀ (n f d : Usize) (l : Slice U32), family.Family.covering n f d l ⦃ r =>
  let good := n.val ≤ 26 ∧ 1 ≤ f.val ∧ f.val ≤ d.val ∧ 2 * d.val < n.val ∧ l.val.length ≤ 2 ^ 22 ∧ (nats l.val).Pairwise (· < ·) ∧
    (∀ V ∈ nats l.val, V < 2 ^ n.val ∧ (members V).card = d.val) ∧
    ∀ U < 2 ^ n.val, (members U).card = f.val → ∃ V ∈ nats l.val, members U ⊆ members V
  match r with
  | some F => good ∧ Ok F ∧ F.n = n ∧ F.f = f ∧ F.size = d ∧ F.signers.val = 0 ∧ F.sets.val = l.val
  | none => ¬ good ⦄

/-! ## The family for t signers, by ranks -/
/-- The set with these members. -/
def ofMembers (l : List ℕ) : ℕ := (l.map (2 ^ ·)).sum
/-- The lowest c members under n that pass a test. -/
def lowest (n c : ℕ) (p : ℕ → Bool) : ℕ := ofMembers (((List.range n).filter p).take c)
/-- Each set of f signers with its helpers. -/
def picked (n t size f : ℕ) : List ℕ :=
  let H := sets (n - t) (min (size - f) (n - t)) 0
  (sets t f 0).map fun A =>
    let x := (A + 1) * 0x9e3779b97f4a7c15 % 2 ^ 64
    let y := (x ^^^ x / 2 ^ 32) * 0xd6e8feb86659fd93 % 2 ^ 64
    A + 2 ^ t * H[y / 2 ^ 32 % H.length]!
/-- The signers in V. -/
def signersIn (t V : ℕ) : ℕ := V % 2 ^ t
/-- The member that a set U gives: more helpers, and then more signers. -/
def grown (n t size f U : ℕ) : ℕ :=
  let V := U + lowest n (size - f) fun j => t ≤ j && !U.testBit j
  V + lowest t (min (size - (members V).card) (f - (members (signersIn t V)).card)) fun j => !V.testBit j
/-- All members, in the order of the rule. -/
def byRank (n t size f : ℕ) : List ℕ := (sets n f 0).foldl
  (fun all U => if ∃ V ∈ all, members U ⊆ members V then all else all ++ [grown n t size f U]) (picked n t size f)
/-- V_S, filled up to f by the lowest signers. -/
def signedBy (t f V : ℕ) : ℕ := signersIn t V + lowest t (f - (members (signersIn t V)).card) fun j => !V.testBit j
/-- From ranks to holders: first the signers, then the others. -/
def unranked (n S V : ℕ) : ℕ :=
  let order := (List.range n).filter S.testBit ++ (List.range n).filter fun j => !S.testBit j
  ofMembers (((List.range n).filter V.testBit).map (order[·]!))

/-- **The family for signers** follows its rule. Each V_S has f signers and holds the signers of V. -/
def ForSigners : Prop := Words64 → ∀ (n f d : Usize) (S : U32), family.Family.for_signers n f d S ⦃ r =>
  let t := (members S.val).card
  let good := n.val ≤ 26 ∧ 1 ≤ f.val ∧ f.val < d.val ∧ 2 * d.val < n.val ∧ S.val < 2 ^ n.val ∧ 2 * f.val < t ∧ t ≤ 2 * d.val
  match r with
  | some F => good ∧ Ok F ∧ F.n = n ∧ F.f = f ∧ F.size.val = span n.val d.val ∧ F.signers = S ∧
      ((nats F.sets.val).zip (nats F.signed.val)).Perm ((byRank n.val t (span n.val d.val) f.val).map fun V =>
        (unranked n.val S.val V, unranked n.val S.val (signedBy t f.val V))) ∧
      ∀ x ∈ (nats F.sets.val).zip (nats F.signed.val),
        (members x.2).card = f.val ∧ members x.1 ∩ members S.val ⊆ members x.2 ∧ members x.2 ⊆ members S.val
  | none => ¬ good ⦄

/-- The other calls on a family. -/
def OnFamily : Prop := Words64 → (∀ n d : Usize, d.val < n.val → n.val ≤ 32 → family.wide n d ⦃ r => r.val = span n.val d.val ⦄) ∧ ∀ F, Ok F →
  family.Family.impl.sets F ⦃ r => r.val = F.sets.val ⦄ ∧ family.Family.cheaters F = .ok F.f ∧ family.Family.impl.size F = .ok F.size ∧
  family.Family.impl.signers F = .ok F.signers ∧ family.Family.impl.digest F = .ok F.digest ∧
  ∀ t, family.Family.fits F t ⦃ r => (r = true ↔ Serves t (some F)) ⦄ ∧
    (Serves t (some F) → family.Family.covers F t ⦃ r => nats r.val = crewsOn t (some F) ⦄)

/-- On a covering with two or more slots, each set U within the bound on cheaters misses an anchor A, and A has a key for covers with
each other holder. -/
def MissesOn : Prop := ∀ t F, Ok F → Serves t (some F) → F.signers.val = 0 → 2 ≤ t.slots.val → ∀ U, (members U).card ≤ F.f.val →
  ∃ A < 2 ^ t.n.val, Anchor { t with f := F.f } (members A) ∧ A &&& U = 0 ∧ ∀ j < t.n.val, j ∉ members A → A + 2 ^ j ∈ crewsOn t (some F)
/-- The premises can be met: keys on a covering with a bound under the degree, and keys on a family for signers with the same terms and bound. -/
def Met : Prop := Words64 → ∃ F G k k', FitOn F k ∧ F.signers.val = 0 ∧ F.f.val < k.terms.f.val ∧ 2 ≤ k.terms.slots.val ∧
  FitOn G k' ∧ G.signers.val ≠ 0 ∧ k'.terms = k.terms ∧ G.f = k.tag.cheaters

end Refine.SeedEngine.Kin
