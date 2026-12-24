import Refine.MoulinMajorityFull.Solvers.Coordinator.Proof.Idle
import Refine.MoulinMajorityFull.Solvers.Proof.Circuits
import Refine.MoulinMajorityFull.Main.Coordinator
/-! # The three bounds -/
namespace Refine.MoulinMajorityFull.Blame
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys MoulinMajority.UniformRelay Common Solvers Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Level
open moulin_majority_full.ring (HeldLaws heldExt_tables heldExt_laws)
theorem on_code {claim : Claim} (h : ∀ (G : Setup) (k : Kit G) (E : Tables → MoulinMajority.Rust.Ext) j₀ n M r, k.Ok → Caps k M →
    System.Platform.numBits = 64 → (∀ g, (E g).toTables = g) → (∀ g, HeldLaws (E g)) → claim k (fun g => code (X := E g) j₀) n M r) :
    OnCode claim := fun G k j₀ n M r ok caps hw =>
  ⟨fun E => h G k E j₀ n M r ok caps hw, fun K => h G k _ j₀ n M r ok caps hw (heldExt_tables K) (heldExt_laws K)⟩
set_option maxHeartbeats 1600000 in
theorem asks (G : Setup) (k : Kit G) (level n : ℕ) (ok : k.Ok) : Approved.Asks Play.isOra (Approved.kemOnce k level n).run (2 ^ 38) := by
  have e : (fun A => (toMany k).run ((safe k false).run ((probed k level).run (front k n A)))) = (Approved.kemOnce k level n).run :=
    funext (Approved.kemLinear G k level n ok).1
  have v : Approved.KemQueries := Approved.kemQueries
  obtain ⟨-, -, w⟩ := v G k ok
  exact Eq.mp (congrArg (fun F => Approved.Asks Play.isOra F (2 ^ 38)) e) (w level n)
theorem asks_run {G : Setup} {k : Kit G} (level n : ℕ) (ok : k.Ok) (A : CombinedAdversary G) {M : ℕ} (hs : Sends Play.isOra A M) :
    Sends (fun _ => false) ((Approved.kemOnce k level n).run A) (2 ^ 38 * (M + 2)) := asks G k level n ok A M hs
theorem at_circuits (level : ℕ) : OnCode (AtCircuits level) := on_code fun G k E j₀ n M r ok caps hw hE laws => by
  intro A q d h hA hq hd hh hs
  have : Nonempty (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) := ⟨([], 0, 0)⟩
  obtain ⟨e, t, u⟩ := Approved.kemLinear G k level n ok
  have sm := Approved.claims.1 G
  have c := circuit_of (Algorithms.of_counted (Hop.small_of_kinds _ sm.1 sm.2.2) Algorithms.unmarked u t) hA hs
  have c₁ (κ) := circuit_of ((Algorithms.capped_data G k κ ok).2.2.2.2.1.2.2 n) hA hs
  have c₂ (κ) := circuit_of ((Algorithms.capped_data G k κ ok).2.2.2.2.2.2.2 n) hA hs
  have l := Algorithms.light_in_front.2 G k n ok
  obtain ⟨s₁, s₃, -, -, s₂⟩ := Algorithms.same_advantage
  refine ⟨asks_run level n ok A.shadow hs, ⟨c.1, fun κ => ⟨(c₁ κ).1, (c₂ κ).1⟩⟩, fun D D₁ D₂ =>
    ⟨c.2 D, fun κ => ⟨(c₁ κ).2 _, (c₂ κ).2 _⟩, fun Y Z hZ hY =>
    (coordinator_claims.bound level G k E j₀ n M r ok caps hw hE laws).1 A q d h hA hq hd hh hs Y Z (le_of_eq_of_le ?_ hZ)
      fun κ a => le_of_eq_of_le (congrArg₂ _ ?_ ?_) (hY κ a)⟩⟩
  · have t (own) := s₂ _ _ _ _ (ManyKeys.game k.K (Hosts k) k.m own) _ _ (c.2 D).2
    rw [advantage, e, cca, cca, t, t]
  · exact s₁ _ _ fun i σ g s u => ((l κ).1.1 A.shadow i σ g s).trans (((c₁ κ).2 _).2 i σ g s u)
  · exact s₃ _ _ fun i σ g s u => ((l κ).2.1 A.shadow i σ g s).trans (((c₂ κ).2 _).2 i σ g s u)
theorem at_kem_circuit (level : ℕ) : OnCode (AtKemCircuit level) := on_code fun G k E j₀ n M r ok caps hw hE laws => by
  intro A q d h hA hq hd hh hs
  obtain ⟨e, t, u⟩ := Approved.kemLinear G k level n ok
  have hs' : Sends Play.isOra (muted A).shadow M := muted_shadow A ▸ fun i => Law.calls_map.2 (hs i)
  have sm := Approved.claims.1 G
  have c := circuit_of (Algorithms.of_counted (Hop.small_of_kinds _ sm.1 sm.2.2) Algorithms.unmarked u t) (muted_caps hA) hs'
  refine ⟨asks_run level n ok _ hs', c.1, fun D => ⟨c.2 D, ?_⟩⟩
  rw [← chance_blind k level n _ r fun _ => noWin, ← muted_shadow]
  refine (coordinator_claims.bound level G k E j₀ n M r ok caps hw hE laws).1 (muted A) q d h (muted_caps hA) hq hd hh hs' 0 _
    (le_of_eq ?_) fun κ _ => le_of_eq ?_
  · have t (own) := Algorithms.same_advantage.2.2.2.2 _ _ _ _ (ManyKeys.game k.K (Hosts k) k.m own) _ _ (c.2 D).2
    rw [advantage, e, cca, cca, t, t]
  · rw [muted_shadow]
    exact lattice_zero k n κ _
theorem own_run {G : Setup} {k : Kit G} (level n : ℕ) (ok : k.Ok) (A : CombinedAdversary G) {M : ℕ} (hs : Sends Play.isOra A M) :
    (Approved.kemOnce k level n).Own Play.isOra (Sum.elim (fun _ => false) fun _ => true) A (2 ^ 47 * (M + 2)) :=
  own_of (Approved.kemLinear G k level n ok).2.1 A M hs
theorem at_kem_run (level : ℕ) : OnCode (AtKemRun level) := on_code fun G k E j₀ n M r ok caps hw hE laws => by
  intro A h hA hh hs
  have hs' : Sends Play.isOra (fun i => (fun _ => noWin) <$> A i) M := fun i => Law.calls_map.2 (hs i)
  refine ⟨own_run level n ok _ hs', asks_run level n ok _ hs', ?_⟩
  rw [← chance_blind k level n _ r fun _ => noWin]
  exact (coordinator_claims.bound level G k E j₀ n M r ok caps hw hE laws).2 _ h (fun i => Law.calls_map.2 (hA i)) hh hs' 0 _
    (le_of_eq (by rw [advantage, (Approved.kemLinear G k level n ok).1])) fun κ _ => (lattice_zero k n κ A).le
theorem from_kem (level : ℕ) : OnCode (FromKem level) := fun G k j₀ n M r ok caps hw =>
  have a := at_kem_circuit level G k j₀ n M r ok caps hw
  have b := at_kem_run level G k j₀ n M r ok caps hw
  ⟨fun E hE laws => ⟨a.1 E hE laws, b.1 E hE laws⟩, fun K => ⟨a.2 K, b.2 K⟩⟩
theorem within_stop (level : ℕ) : OnCode (WithinStop level) := on_code fun G k E j₀ n M r ok _ hw hE laws A v hv hs =>
  ((boundOn_le k ok level n (fun g => code (X := E g) j₀) (fun g log => ∃ z ∈ log, Bad g z)
    (fun _ _ _ s ⟨z, hz, hb⟩ => ⟨z, s hz, hb⟩) r (coded_at codedOnCode k ok E j₀ hw hE laws r) A).trans
    (add_le_add (one_le_whole k level (met k n A)) le_rfl)).trans
    (add_le_add le_rfl (stopOn_le k modelPace_value ok level n M r A v hv hs))
end Refine.MoulinMajorityFull.Blame
