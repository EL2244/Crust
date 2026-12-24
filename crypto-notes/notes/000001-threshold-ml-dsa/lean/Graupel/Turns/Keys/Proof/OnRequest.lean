import Graupel.Proof.IdealKeygen.Corollaries
import Graupel.Proof.Release.Clear
import Graupel.Proof.Tamper.Corollaries
import Graupel.Turns.Keys.Proof.Agrees
import Graupel.Turns.Keys.Proof.Counts
import Graupel.Turns.Keys.Proof.Relay
/-! # After key generation: the bounds for Graupel with stages, and for Graupel on request -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {o : Origin} {C : Finset Party} {ε : ℝ} {qH M q d h : ℕ}
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}

theorem bound_count (c : Count) (n a b k : ℝ) : Graupel.bound n ε a b k + (c.error ε - ε) = Graupel.bound n (c.error ε) a b k := by
  unfold Graupel.bound; ring
theorem quantum_count (c : Count) (a b k : ℝ) (v : 0 ≤ ε) : let n := d * q + calls (q + h) M
    quantumBound n ε a b k + (c.error ε - ε) ≤ quantumBound n (c.error ε) a b k := by
  cases c
  iterate 2 exact le_of_eq (by simp [Count.error])
  exact le_of_eq_of_le (by simp only [Count.error]; ring) (Release.quantum_step _ ε a b k (by unfold calls; positivity) v)
variable (u : x ∈ generatorTerms) (a : T ≤ N) (b : N ≤ 128) (c : #C < T) (e : 0 ≤ ε) (r : o.Correct E ε)
include u a b c e r
/-- The classical bound for Graupel with stages, at a true release. -/
theorem forge_le (v : y ∈ classicalTerms) {A : Forger F T N o} (w : Bounded o A qH M) : let A' := earlier F T N o A
    forge F T N o C Opens A ≤ Graupel.bound (calls qH M) ε (outer F T N C o A') (machinery F T N C x o A') (core F T N C y o A') := by
  cases o
  · have one : Tamper.UnforgeableWith x y := v.elim (fun v => ((Tamper.fromStandard x u).1 y v).1)
      fun ⟨n, pre, S, low, high, v⟩ => v ▸ (Tamper.fromStandard x u).2 n pre S low high
    exact (agrees_dealer ..).trans_le (one .released E F T N C ε _ qH M a b c e r ((agrees E F T N C Opens).2.2.2.1 A qH M w))
  · have one : IdealKeygen.UnforgeableWith x y := v.elim (fun v => ((IdealKeygen.fromStandard x u).1 y v).1)
      fun ⟨n, pre, S, low, high, v⟩ => v ▸ (IdealKeygen.fromStandard x u).2 n pre S low high
    exact (agrees_ideal ..).trans_le (one E F T N C ε A qH M a b c e r w)
/-- The quantum bound for Graupel with stages, at a true release. -/
theorem quantum_le (v : y ∈ keyTerms) {B : Attacker F T N o} (caps : B.Caps (isOracle o) 1 q d h)
    (w : ∀ i, Law.Calls (!isOracle o ·) (B.shadow i) M) : let A' := shadow F T N o B
    forge F T N o C Opens B.shadow ≤
      quantumBound (d * q + calls (q + h) M) ε (outer F T N C o A') (machinery F T N C x o A') (core F T N C y o A') := by
  cases o
  · have same := (reveal_passes F T N).alike caps
    exact ((agrees_dealer ..).trans (Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (same _)) _ _) _) _)).trans_le
      (((Tamper.fromStandard x u).1 y v).2 .released E F T N C ε _ q d h M a b c e r ((reveal_passes F T N).caps caps)
        fun i => ((same i).calls_iff M).1 (reveal_sends F T N w i))
  · exact (agrees_ideal ..).trans_le (((IdealKeygen.fromStandard x u).1 y v).2 E F T N C ε B q d h M a b c e r caps w)
omit u a b c e r

theorem OnRequest.unforgeable_of (counts : Counts) : OnRequest.Unforgeable := fun o k _ u _ v E F T N C ε A _ _ a b c e r w =>
  ((OnRequest.relays E F T N o C A).1 _).trans_le ((counts E F T N o C k ε _ e r).trans
    ((add_le_add (forge_le u a b c e r v w.relay) le_rfl).trans_eq (bound_count ..)))
theorem OnRequest.quantumUnforgeable_of (counts : Counts) : OnRequest.QuantumUnforgeable := by
  intro o k _ u _ v E F T N C ε B q d h M a b c e r caps w B' A'
  have pass := relay_passes (K := graupel F T N C) (o := o) (W := Graupel.OnRequest.rule F T N) (α := Forgery types)
  have same := pass.alike caps
  have one : forge F T N o C k.test B.shadow = Keys.forge F T N o C k.test B'.shadow :=
    ((OnRequest.relays E F T N o C _).1 _).trans (Dealt.chance_alike _ _ _ _ _ _ same)
  have two := quantum_le u a b c e r v (pass.caps caps) fun i => ((same i).calls_iff M).1 (relay_sends w i)
  exact ⟨⟨pass.caps caps, fun i => ((same i).calls_iff M).1 (relay_sends w i)⟩, one.trans_le ((counts E F T N o C k ε _ e r).trans ((add_le_add two le_rfl).trans (quantum_count k _ _ _ e)))⟩
end Graupel.Turns.Keys
