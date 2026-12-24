import Graupel.Adaptive.Quantum.Proof.CoinTop
import Graupel.Adaptive.Quantum.Proof.CountAll
import Graupel.Adaptive.Quantum.Proof.FetchStrings
import Graupel.Adaptive.Quantum.Proof.Gates
import Graupel.Adaptive.Quantum.Proof.JoinTop
import Graupel.Adaptive.Quantum.Proof.Keys
import Graupel.Adaptive.Quantum.Proof.Mirror
import Graupel.Adaptive.Quantum.Proof.Numbers
import Graupel.Adaptive.Quantum.Proof.Outer
import Graupel.Adaptive.Quantum.Proof.Pads
import Graupel.Adaptive.Quantum.Proof.Seals
import Graupel.Adaptive.Quantum.Proof.SignChain
import Graupel.Adaptive.Quantum.Proof.Solvers
import Graupel.Adaptive.Quantum.Proof.Spare
import Graupel.Adaptive.Quantum.Proof.WaitAll
import Graupel.Adaptive.Quantum.Statement.Seeded
import Graupel.Adaptive.Whole.Proof.NumAll
import Graupel.KeySeed.Quantum
/-! # Adaptive corruption with calls in superposition: all hops, and the claims -/
noncomputable section
namespace Graupel.Falls.Steady
open Common Common.Threshold Graupel.Adaptive Graupel.Proof
theorem hops : Hops := ⟨outer, mirrors, profiles, fronted, imitated, paid, hinted, Wide.Steady.keys, Wide.Steady.gates, Wide.Steady.seals',
  Wide.Steady.tossed Wide.Steady.waits Toss.Steady.bound Wide.Steady.claimed, Wide.Steady.padding, Wide.Steady.joins, Wide.Steady.spares,
  Sums.Steady.fetches, Signer.Steady.chain⟩
theorem limited (rel : Bool) : Adaptive.Steady.Always fun _ F T N B ε q d h M =>
    forging F T N rel B.shadow ≤ Adaptive.Steady.limit F T N B.shadow rel ε q d h M := fun E F T N B ε q d h M t l l' e r caps sends => by
  obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d h caps
  exact joined hops E F T N _ rel ε q d h M t l l' e r (Hop.under_mono gains fun _ => le_max_left ..)
    (fun k n => (parts (max k 1) (n + k * 0)).mono (le_max_left ..) (Nat.le_add_right ..) le_rfl le_rfl le_rfl) sends
theorem unforgeable : Adaptive.QuantumUnforgeable := limited false
theorem atRelease : Adaptive.QuantumUnforgeableAtRelease := limited true
theorem atLastMessage : Adaptive.QuantumUnforgeableAtLastMessage := fun E F T N B ε q d h M t l l' e r caps sends =>
  (later E F T N _).trans (atRelease E F T N B ε q d h M t l l' e r caps sends)
theorem seeded : Adaptive.Steady.Seeded := fun E F T N => by
  obtain ⟨rest, starts, same⟩ := (KeySeed.models.1 E F T N).2.2
  refine ⟨rest, starts, fun B ε q d h M D t l l' e r caps sends => ?_⟩
  obtain ⟨gains, parts⟩ := KeySeed.apart_meets caps
  let G (m : Moment) := KeySeed.ofModel (Adaptive.model F T N) Query.law (fun z => call (R := Query.Ans) (.inl z)) rest ∅
    ((Adaptive.model F T N).forged 4 (Adaptive.Unsigned F T N m))
  have main (rel) := joined hops E F T N _ rel ε q d h M t l l' e r gains parts
    fun i => (KeySeed.transfer _ _ _ _ _ _ (G .opened) B.shadow).2 _ M i (sends i)
  have step (m : Moment) {p} (u : Adaptive.forge F T N m (KeySeed.unseeded B.shadow) ≤ p) : (G m).seeded D B.shadow ≤ KeySeed.raised q d h D p := by
    refine (KeySeed.quantumTransfer _ _ _ _ _ _ (G m) Move.isOracle B q d h D (fun x s u => ?_) caps).trans
      (KeySeed.raised_mono ((same _ ∅ _ _).trans_le u))
    rcases x with z | _ | _ | _ <;> cases u
    exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  exact ⟨step _ (main false), step _ ((later E F T N _).trans (main true))⟩
end Graupel.Falls.Steady
