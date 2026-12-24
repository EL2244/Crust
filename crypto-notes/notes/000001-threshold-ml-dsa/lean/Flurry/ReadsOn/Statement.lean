import Flurry.Statement.Setup
import Fips204.ReadsOn.Statement
/-! # Flurry where SampleInBall reads on

The bounds hold for each run that agrees with the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
open Common
namespace Flurry.ReadsOn
open Classical Setup Strong _root_.ReadsOn
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ}

/-- The program whose chance is `Setup.chance`. -/
def game (S : Strings G K) (𝒜 : Adversary G I K w) : P Prop := do
  let id ← each G.N fun _ => I.keygen; let kem ← each G.N fun _ => K.keygen; let own ← sample (unif _)
  run call (keyed (fun i => (id i).2) fun i => (kem i).2) (front S False (fun i => (kem i).1) own (fun i => (id i).1) 𝒜) Wins
/-- All calls of H in a run with q hash calls, qS other moves and w signatures, where each algorithm of the two schemes makes at most qI. -/
def calls (G : Setting) (qI w q qS : ℕ) : ℕ := q + 4 * qS + 7 * w + 2 * qI * G.N ^ 2 * (qS + 2)
/-- The step, for a classical adversary. -/
def Step : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) (qI w q qS qD v : ℕ)
  (𝒜 : Adversary G I K w), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD v → (∀ i, Law.Calls Move.isHash (𝒜 i) q) →
  chance S 𝒜 = Pr (game S 𝒜) ∧ Within alone (game S 𝒜) (chance S 𝒜 + calls G qI w q qS / 2 ^ 425)
/-- The bound of `Setup.Unforgeable`, for a classical adversary with q hash calls. -/
def Lead : Prop := ∀ (G : Setting) eS a1 a2, G.Fit eS → G.Keeps a1 a2 →
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w : ℕ) (𝒜 : Adversary G I K w) (qS qD v q : ℕ), Moves 𝒜 qS qD v → (∀ i, Law.Calls Move.isHash (𝒜 i) q) →
  Within alone (game S 𝒜) (bound S eS a1 a2 qI 𝒜 qS qD v (.counted q) + calls G qI w q qS / 2 ^ 425)

/-- The oracles H and G, and the place of H. -/
def laws : (z : Bytes ⊕ GIn G) → PMF (Low G z) | .inl _ => unif Out | .inr z => z.law
def hash : HashAt (laws (G := G)) := ⟨Sum.isLeft, fun | .inl _, o => o | .inr _, _ => 0, fun | .inl _, _ => PMF.map_id _ | .inr _, e => nomatch e⟩
/-- A program on H, beside the oracle G. -/
def onH {α : Type} (p : P α) : Prog (Bytes ⊕ GIn G) (Low G) α := p.via fun y => call (Sum.inl y)
/-- What the game draws first: the matrix, the identity keys, the KEM keys and each party's own pair key. -/
abbrev Drawn (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) :=
  (Rho × Mat) × (Party G → I.PK × I.SK) × (Party G → K.EK × K.DK) × (Party G → PairKey)
/-- The parties' code and the steps with lasting keys, as in `Setup.run`. -/
def parties (k : Drawn G I K) : (x : Call G ⊕ Ext G K) → Mem G × Secrets G → Prog (Bytes ⊕ GIn G) (Low G) (Below G I K x × Mem G × Secrets G)
  | .inl x, s => (step (real k.1.2) k.1.1 k.1.2 x).run s
  | .inr x, s => (·, s) <$> (onH (keyed (fun i => (k.2.1 i).2) (fun i => (k.2.2.1 i).2) x) >>= x.hashed fun s h i j => call (Sum.inr (keyAt s h i j)))
/-- The game in three parts, on H and G. -/
def parts (S : Strings G K) (w : ℕ) : Game ((Rho × Mat) × (Party G → I.PK) × (Party G → K.EK)) (Move.Reply (G := G) (I := I) (K := K)) (Output G I w) :=
  .on (σ := Drawn G I K × Desk G I K × Mem G × Secrets G) laws
    (do let id ← onH (each G.N fun _ => I.keygen); let kem ← onH (each G.N fun _ => K.keygen); let own ← sample (unif _)
        let a ← sample (unif (Rho × Mat))
        pure ((a, fun i => (id i).1, fun i => (kem i).1), (a, id, kem, own), ⟨none, fun i => (id i).1, fun _ _ => none, ∅, [], []⟩,
          .empty, ⟨Mem.named, 0, 0, 0⟩))
    (fun x s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> ((host S False (fun i => (s.1.2.2.1 i).1) s.1.2.2.2 x).run s.2.1).serve (parties s.1) s.2.2)
    fun o s => do
      let (c, t) ← ((certified S o).run s.2.1).serve (parties s.1) s.2.2
      let (r, t') ← readingAll (real s.1.1.2) s.1.1.2 (fun _ ok _ m _ => Wins (o.f, c.1.isSome, c.2) ok m) s.1.1.1 o.f t.2
      pure (decide (r t.1 t'))
/-- The step for each adversary with gains v, and the bound of `Setup.Unforgeable` under any rules, which quantum adversaries meet (`Hop.RulesMeet`). -/
def Quantum : Prop :=
  (∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) (qI w qS qD u : ℕ)
    (𝒜 : Adversary G I K w) (v : Gains), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD u → v.Bounds Move.isHash 𝒜 →
    (parts S w).chance 𝒜 = chance S 𝒜 ∧
    WithinGames (parts S w) hash Move.isHash 𝒜 (chance S 𝒜 + max 0 (v.search 1 (calls G qI w 0 qS) (1 / 2 ^ 425)))) ∧
  ∀ (G : Setting) eS a1 a2, G.Fit eS → G.Keeps a1 a2 →
    ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
    S.Apart → Bounded I K qI → ∀ (w : ℕ) (𝒜 : Adversary G I K w) qS qD v (r : Rules), Moves 𝒜 qS qD v → r.Bounds Move.isHash 𝒜 →
    WithinGames (parts S w) hash Move.isHash 𝒜
      (bound S eS a1 a2 qI 𝒜 qS qD v r + max 0 (r.search 1 (calls G qI w 0 qS) (1 / 2 ^ 425)))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (G : Setting) y o, o ∈ (hash (G := G)).short (.inl y) ↔ o ∈ Fips204.LongBall.short
end Flurry.ReadsOn
