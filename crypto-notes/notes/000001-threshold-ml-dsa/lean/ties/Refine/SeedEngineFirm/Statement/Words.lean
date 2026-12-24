import Refine.SeedEngineFirm.Statement.Sweep
import RobustTools.Statement.Words
/-! # Words from seeds

Words in section 2 of specs/exact-robust.md. A holder computes its point on the word of each prover, which is the word itself at the prover. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical Finset
open seed_engine.firm.words (Ask)
open Common (Bytes)

deriving instance Inhabited for firm.pads.Class, Ask
/-- The name of the stream of words of round r after the digest g. -/
def wordLabel (nm : Bytes) (r : ℕ) (g : Bytes) : Bytes := digest "seed-engine/firm-word-name" (nm ++ le 2 r ++ g)
/-- The ring of the words of an ask, the units of one of its rows, and the number of its slots. -/
def askRing (a : Ask) : Ring := unitRing (classNo a.«class»)
def askUnits (m : ℕ) (a : Ask) : ℕ := rowUnits m (askRing a) a.count.val true
def askSpan (a : Ask) : ℕ := a.slots.2.val
/-- The units of the asks of the class of ask i that meet a test. -/
def unitsOf (m : ℕ) (asks : List Ask) (i : ℕ) (p : ℕ → Prop) : ℕ :=
  ∑ e ∈ range asks.length with asks[e]!.«class» = asks[i]!.«class» ∧ p e, askUnits m asks[e]!
/-- The first unit of coefficient d of ask i among size senders, for a set with t of them. The lowest coefficients of all asks of a class
come first. Asks go by their number of slots, and then in their order. -/
def wordUnit (m : ℕ) (asks : List Ask) (size t i d : ℕ) : ℕ :=
  let c := classNo asks[i]!.«class»
  perBlock c * c * classRange + ∑ x ∈ Ico t (t + d), unitsOf m asks i (fun e => askSpan asks[e]! + x < size) +
    unitsOf m asks i fun e => askSpan asks[e]! < askSpan asks[i]! ∨ askSpan asks[e]! = askSpan asks[i]! ∧ e < i
/-- φ_U at holder l for the slot x_j, times z_U(x_j) x_j^d, where z_U is zero on the slots σ and on the members of U in P. -/
def wordWeight (t : keys.Terms) (P : ℕ) (σ : ℕ × ℕ) (j l U d : ℕ) : Weights :=
  let x := holderAt (degreeOf t)
  prodOn (members U) (fun u => (x l - x u) * (x j - x u)⁻¹) *
    (prodOn (Ico σ.1 (σ.1 + σ.2)) (fun s => x j - slotAt t s) * prodOn (members (U &&& P)) fun u => x j - x u) * x j ^ d
/-- The point of the holder of k on the word of j for ask i, among the senders P. -/
def wordOf (aes : Cipher) (k : keys.Keys) (label : Bytes) (P : ℕ) (asks : List Ask) (i j : ℕ) : Vec :=
  let m := degreeOf k.terms; let a := asks[i]!; let size := (members P).card
  combine (askRing a) a.count.val ((range k.sets.val.length ×ˢ range size).filter fun r => askSpan a + meetsAt k P r.1 + r.2 < size)
    (fun r => wordWeight k.terms P (a.slots.1.val, askSpan a) j k.me.val (nats k.sets.val)[r.1]! r.2) fun r =>
      rowOf m (askRing a) a.count.val true fun u => unitAt aes k.terms.long (streamKey "seed-engine/firm-word" k label r.1)
        (classNo a.«class») (wordUnit m asks size (meetsAt k P r.1) i r.2 + u)
/-- The asks lie on slots that the senders pass by 2f or more, and under the cap. -/
def AsksOk (t : keys.Terms) (P : ℕ) (asks : List Ask) : Prop := P < 2 ^ t.n.val ∧ (asks.map fun a => a.count.val + 8).sum < cap ∧
  ∀ a ∈ asks, a.«class» ≠ .Large ∧ 1 ≤ askSpan a ∧ a.slots.1.val + askSpan a ≤ t.slots.val ∧ 2 * t.f.val + askSpan a ≤ (members P).card
/-- The vectors are the words of j that are wanted and not empty, and absent else. -/
def AreWords (aes : Cipher) (k : keys.Keys) (label : Bytes) (P : ℕ) (asks : List Ask) (wanted : List Bool) (j : ℕ) (d : List store.Data) : Prop :=
  d.length = asks.length ∧ ∀ i (h : i < d.length), IsVec (degreeOf k.terms) (degreeOf k.terms) (askRing asks[i]!) asks[i]!.count.val d[i]
    (if wanted[i]! = true ∧ 0 < asks[i]!.count.val then wordOf aes k label P asks i j else .none)

/-- **The calls give these words,** for one prover or for several in one pass. -/
def WordCalls : Prop := Words64 →
  (∀ (nm g : Array U8 64#usize) (r : Usize), firm.words.label nm r g ⦃ x => bytes x.val = wordLabel (bytes nm.val) r.val (bytes g.val) ⦄) ∧
  ∀ (X : Ext) aes, Aes X aes → ∀ k (label : Array U8 64#usize) (P : U32) (asks : Slice Ask) (wanted : Slice Bool),
    Seeded k → AsksOk k.terms P.val asks.val → 1 ≤ (members P.val).card → asks.val.length ≤ wanted.val.length →
    (∀ j : Usize, j.val < k.terms.n.val →
      firm.words.words k label P asks wanted j ⦃ r => AreWords aes k (bytes label.val) P.val asks.val wanted.val j.val r.val ⦄) ∧
    ∀ Q : U32, Q.val < 2 ^ k.terms.n.val → firm.words.of_all k label P asks wanted Q ⦃ r =>
      List.Forall₂ (fun d j => AreWords aes k (bytes label.val) P.val asks.val wanted.val j d.val) r.val (listed Q.val) ⦄

/-- **These weights give the points of the model,** in each ring with unit differences that a map ρ reads from the weights. -/
def WordsJoined : Prop := ∀ (k : keys.Keys), Seeded k → ∀ (R : Type) [CommRing R] (ρ : Weights → R) (π : SeedEngine.Points (Fin k.terms.n.val) R)
  (T : SeedEngine.Slots π (Fin k.terms.slots.val)), (∀ a b, ρ (a * b) = ρ a * ρ b ∧ ρ (a - b) = ρ a - ρ b ∧ ρ a⁻¹ = Ring.inverse (ρ a)) →
  (∀ a d, ρ (a ^ d) = ρ a ^ d) → (∀ U f, ρ (prodOn U f) = ∏ u ∈ U, ρ (f u)) → (∀ j, π.x j = ρ (holderAt (degreeOf k.terms) j)) →
  (∀ s, T.a s = ρ (slotAt k.terms s)) → ∀ P < 2 ^ k.terms.n.val, ∀ a b, a + b ≤ k.terms.slots.val → ∀ (r : ℕ → ℕ → R) (j l : Fin k.terms.n.val),
    l.val = k.me.val → let size := (members P).card
    ∑ x ∈ range k.sets.val.length ×ˢ range size with b + meetsAt k P x.1 + x.2 < size,
      ρ (wordWeight k.terms P (a, b) j l (nats k.sets.val)[x.1]! x.2) * r (nats k.sets.val)[x.1]! x.2 =
    RobustTools.wordPoint (f := k.terms.f.val) T (among _ P) (univ.filter fun s => a ≤ s.val ∧ s.val < a + b)
      (fun U i => r (∑ u ∈ U.1, 2 ^ u.val) i.val) j l

end Refine.SeedEngineFirm
