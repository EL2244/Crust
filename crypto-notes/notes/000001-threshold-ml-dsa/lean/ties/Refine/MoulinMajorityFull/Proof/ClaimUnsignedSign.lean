import Refine.MoulinMajorityFull.Proof.ClaimKeepsFirst
import Refine.MoulinMajorityFull.Proof.ClaimStep
import Refine.MoulinMajorityFull.Proof.ClaimUnsigned
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreBase
import MoulinMajority.Proof.PostPlan
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem unsigned_same {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g} (k : Kit G) (o : Out G)
    (hs : World.Same w v) : Unsigned k g o w ↔ Unsigned k g o v := by
  cases o <;> simp only [Unsigned, World.SignedOn, World.HoldsShare, World.ledger, World.SignsIn, hs.disk, hs.log, hs.committees]

def _root_.MoulinMajority.Transcript.Opens (dd : Transcript G) (m : Bytes) : Prop := ∃ c ∈ dd.past.head?, c.request.1 ≠ [] ∧ c.request.2 = m

structure SignTie (X : Tables) (w : World (partyQ (G := G) pq) X) (t : Beside k N fin out last) : Prop where
  tagged : ∀ τ ∈ t.state.tags, τ.1 ∉ G.corrupt → ∀ m, τ.2.1.Opens m → ∃ x ∈ w.ledger.sessions, x.1 = k.host τ.1 ∧ x.2.2.2 = m ∧
    ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w.ledger.runs ∧ (∀ i, w.SignsIn dd i ↔ i ∈ τ.2.1.task.parties) ∧
      ∃ a' rec, w.HoldsShare k x.1 a' rec ∧ (∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) ∧
        ∀ S key K, τ.2.1.task = .batch S key K → ∃ z ∈ t.state.stored, z.2.1.rho = rec.rho ∧ z.2.1.t = rec.t ∧ z.2.1.keyNo = key.keyNo
  phases : ∀ y ∈ t.state.sessions, y.2.1.Opens y.2.2.1 ∧ ∃ S key K, y.2.1.task = .batch S key K ∧ key.keyNo = y.1
  clean : WaitsClean t.state

theorem sign_first (d : Drawn) : ∀ s, ∀ t ∈ ((fedQ k N fin out last).first (Tables.of k r d) s).support,
    SignTie k N fin out last pq (Tables.of k r d) ({ pk := fun j => (k.K.gen (s j)).1, seeds := s } : World (partyQ pq) _) t.1 := by
  obtain ⟨A, B, hA, hB, hF⟩ := first_form k N fin out last
  intro s t ht
  have e : ((fedQ k N fin out last).first (Tables.of k r d) s).map (·.1) = PMF.pure ((({ pk := fun h => (k.K.gen (s h)).1 } : St G),
      (({ pk := fun h => (k.K.gen (s h)).1 } : Hosts G), ((A s, ((), (GameState.init : GameState G))), B s))) :
        (beside k (relayPlain k N fin) out last).σ) := by
    show (tracedAt (Tables.of k r d).pt ((besideProg k (relayPlain k N fin) out last).first s)).map (·.1) = _
    rw [tracedAt_fst]
    show fixed _ ((fun r => r.1.2) <$> (popFeed (Party G → Dig) (Hop.raise ((beside k (relayPlain k N fin) out last).first ())) [s]).via
      (toPoint k (relayPlain k N fin) out last)) = _
    rw [hF, popFeed_pop ⟨rfl, HEq.rfl⟩, cast_eq]
    rfl
  have ht1 : t.1 ∈ (((fedQ k N fin out last).first (Tables.of k r d) s).map (·.1)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨t, ht, rfl⟩
  rw [e] at ht1
  rw [(PMF.mem_support_pure_iff _ _).1 ht1]
  exact ⟨fun τ h => by simp [Beside.state, Beside.below, GameState.init] at h, fun y h => by simp [Beside.state, Beside.below, GameState.init] at h,
    waitsClean_init⟩

end Refine.MoulinMajorityFull
