import Refine.SeedEngineFirm.Statement.Probe
import Refine.SeedEngineFirm.Statement.Spot
import Refine.SeedEngineFirm.Statement.Words
import Refine.SeedEngine.Statement.Honest
/-! # Points of honest holders

These claims read no code. A is a set of holders that follow the specification on keys of one set-up. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open Common (Bytes)

/-- The holders in A have the keys k of one set-up on the terms t, whose seeds depend on their set alone. -/
def OneSetup (t : keys.Terms) (setup : Bytes) (seed : ℕ → Bytes) (A : ℕ) (k : ℕ → keys.Keys) : Prop := A < 2 ^ t.n.val ∧ ∀ j ∈ members A,
  Seeded (k j) ∧ (k j).terms = t ∧ (k j).me.val = j ∧ bytes (k j).«name».val = setup ∧ keyList (k j).seeds = (nats (k j).sets.val).map seed
/-- At most f of the holders H lie outside A. -/
def Most (t : keys.Terms) (H A : ℕ) : Prop := (members H \ members A).card ≤ t.f.val
/-- The set S holds all members of A among H. -/
def Holds (S H A : ℕ) : Prop := members H ∩ members A ⊆ members S

/-- **Keys that agree are such keys** for each set of holders. Agrees gives keys that agree for a dealer and for an honest set-up on the plain digest of the holders. An honest set-up on firm terms ends in Seal.Agreed, and no claim leads from there to Agree. -/
def SetupsAgree : Prop := ∀ t setup seed k, Agree t setup seed k → ∀ A < 2 ^ t.n.val, OneSetup t setup seed A k

/-- **A fit keeps all honest points.** Let the points of A fit, with at most f of the holders H outside A. Then the greatest set that fits
holds all members of A among H and gives their values at each point. It exists if 2f + 1 members of A are among 3f + 1 holders or fewer. -/
def FitKeeps : Prop := ∀ t ring count H A y, Fitting t ring count H → A < 2 ^ t.n.val → Most t H A → Lie t ring count A y →
  (∀ S ∈ agreed t ring count H y, Holds S H A ∧ ∀ a, through t ring count S y a = through t ring count A y a) ∧
  ((members H).card ≤ 3 * t.f.val + 1 → 2 * t.f.val < (members H ∩ members A).card → (agreed t ring count H y).isSome)

/-- The key of B from the seeds of all sets that miss B. -/
def wholeKey (t : keys.Terms) (setup kid : Bytes) (seed : ℕ → Bytes) (B : ℕ) : K :=
  ((sets t.n.val t.f.val B).map fun U => keyPiece setup kid (seed U) U B).sum
/-- **Points of a key share it** in slot 0 with degree f, and each member holds it. -/
def KeysShared : Prop := ∀ t setup seed A k kid, OneSetup t setup seed A k → ∀ B < 2 ^ t.n.val,
  Batch.OnCurve (pointE (degreeOf t)) 0 A t.f.val (fun l => keyPoint (k l) kid B) (wholeKey t setup kid seed B) ∧
  ∀ l ∈ members A, B.testBit l → setKey (k l) kid B = kBytes (wholeKey t setup kid seed B)

/-- **Words cancel.** The points on the word of each holder fit. If all senders P lie in A, their words give zero in each slot of the ask. -/
def WordsCancel : Prop := ∀ aes t setup seed A k label P asks, Valid t → OneSetup t setup seed A k → AsksOk t P asks → ∀ i < asks.length,
  let a := asks[i]!; let word (l j : ℕ) := wordOf aes (k l) label P asks i j
  (∀ j < t.n.val, Lie t (askRing a) a.count.val A (word · j)) ∧
  (members P ⊆ members A → ∀ s, a.slots.1.val ≤ s → s < a.slots.1.val + askSpan a →
    combine (askRing a) a.count.val (members P) (weightsAt t P · s) (fun j => word j j) = .zero (askRing a) a.count.val)

/-- **Masks fit, and a veil fits with zero at its prover.** -/
def VeilsFit : Prop := ∀ aes t setup seed A k, Valid t → OneSetup t setup seed A k → ∀ j < t.n.val, ∀ g,
  (∀ asks : List (Ring × ℕ), ∀ i < asks.length, Served asks[i]!.1 →
    Lie t (widened asks[i]!.1) asks[i]!.2 A fun l => maskOf aes (k l) j g asks i) ∧
  ∀ rings : List Ring, ∀ i < rings.length, Served rings[i]! → Lie t (widened rings[i]!) 1 (A ||| 2 ^ j) fun l =>
    if l = j then .zero (widened rings[i]!) 1 else veilOf aes (k l) j g rings i

end Refine.SeedEngineFirm.Honest
