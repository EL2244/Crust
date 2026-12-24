import MoulinHelped.Witness.PackedCoordinator.LoadPass
import MoulinHelped.Witness.PackedCoordinator.LoadStep
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

theorem walk_afterH (g : Oracles) (x : OnlineMove G) (w : World G) (s s' : State G) (y : x.Reply)
    (h : fixed g (State.answer realHooks x s) = PMF.pure (y, s')) :
    Walk g (host (μR (G := G)) (.online x) (w, s)) (y, (w, s')) :=
  (step_walk g (after_mem g w s false x y s' h) rfl).2

theorem ldIdx_inj (t : Task G) (key : KeyInfo) (s₀ : State G) : Set.InjOn (ldIdx t key s₀) (hon (ta t key)) := by
  intro i hi j hj e
  simp only [ldIdx, Nat.add_left_cancel_iff] at e
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have : i ∈ More.below (ta t key) j := by simp only [More.below, mem_filter]; exact ⟨hi, h⟩
    have := below_card_lt this; omega
  · have : j ∈ More.below (ta t key) i := by simp only [More.below, mem_filter]; exact ⟨hj, h⟩
    have := below_card_lt this; omega

variable {g : Oracles} (u : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch)) (d : Party G → ℕ)

theorem gather_lateH (hC : G.corrupt = ∅) (hS : hon u = S) (hdi : Set.InjOn d S) {n : ℕ} (hn : n < 2)
    (hcalm : LCalm g u S own q₀ 2) (hK : S ⊆ D₀.task.signers) {s : State G} (hs : LHalf g u S own no D₀ q₀ d n ∅ s)
    (xs : List (Move G))
    (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅) (v : View G)
    (hv : v.broadcast = (lateView u S own (lq g u S own q₀ n)).broadcast ∧ ∀ j, v.priv j = (lateView u S own (lq g u S own q₀ n)).priv j)
    (c : Party G → ℕ) (hc : ∀ j ∈ S, c j = d j) (w₀ : World G) (m : CoordRuns G) :
    ∃ w at' m' s', More.Goes g (More.listed xs A) (gather u v false fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) m
      ((e + 1 : ℕ), (w₀, s)) (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧
      LHalf g u S own no D₀ q₀ d (n + 1) ∅ s' ∧
      (∀ j ∈ S, (∀ f k, lq g u S own q₀ (n + 1) j = .send f k → w j = .sent (f.body (own j))) ∧
        (∀ b, lq g u S own q₀ (n + 1) j = .done b → w j = .quiet)) ∧ (∀ j ∉ S, j ∉ G.corrupt → w j = .quiet) ∧
      (∀ x ∈ s.reports, x ∈ s'.reports) := by
  obtain ⟨w, a, m', z', hg, -, hQ, hq, ⟨hz1, hz2, hz3⟩⟩ := More.Goes.gather2 (g := g) xs A e hA u v false
    (fun j => move (.online (.next (c j) v.broadcast (v.priv j))))
    (fun k z => z.1 = w₀ ∧ LHalf g u S own no D₀ q₀ d n (More.below u k) z.2 ∧ ∀ x ∈ s.reports, x ∈ z.2.reports)
    (fun j y _ => (∀ f k, lq g u S own q₀ (n + 1) j = .send f k → y = .sent (f.body (own j))) ∧
      (∀ b, lq g u S own q₀ (n + 1) j = .done b → y = .quiet))
    (fun j hj z ⟨h1, h2, h3⟩ => by
      have hjS : j ∈ S := hS ▸ hj
      obtain ⟨said, s', hfix, hs', hfly, hdone, hrep⟩ := late_halfA g u S own no D₀ q₀ hC d hdi hn hcalm hK h2 hjS
        (More.not_below u j)
      refine ⟨said, (z.1, s'), fun m σ => More.Goes.move _ m σ ?_, ⟨hfly, hdone⟩,
        ⟨h1, by rwa [More.below_in u hj], fun x hx => hrep x (h3 x hx)⟩⟩
      rw [hc j hjS, hv.1, hv.2 j]
      exact walk_afterH g _ z.1 z.2 s' said hfix)
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, by rwa [More.below_out u hj], h3⟩) m (w₀, s) ⟨rfl, by rwa [More.below_zero], fun x hx => hx⟩
  rw [More.below_all, hS] at hz2
  obtain ⟨w₁, s₁⟩ := z'
  simp only at hz1 hz2 hz3; subst hz1
  exact ⟨w, a, m', s₁, hg, LHalf.next g u S own no D₀ q₀ hz2, fun j hj => hQ j (hS ▸ hj),
    fun j hj hjC => hq j (by rw [hS]; exact hj) hjC, hz3⟩
end MoulinHelped.Packed.CoordinatorWitness.Run
