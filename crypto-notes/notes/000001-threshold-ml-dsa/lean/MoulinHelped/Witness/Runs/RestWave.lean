import MoulinHelped.Proof.Simulation.ShapeLin
import MoulinHelped.Witness.Runs.BatchNfRun
import MoulinHelped.Witness.Runs.RestPlan
import MoulinHelped.Witness.Runs.RestWavePick
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (p : Party G → ReadyBatch)
  (mu : Party G → Bytes) (m : Bytes)

theorem wave_fits (hH : ∀ y, g (Ora.h y) = Chain.full) (hS : t.parties ⊆ S) (hinj : Set.InjOn G.point t.parties)
    (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) (hf : t.f + 1 ≤ #t.parties) {A : Mat} (hA : ∀ j, (p j).A = A) {X C : ℕ → Vals}
    (hX : ∀ j ∈ t.parties, own j (.nonce 0) = curve t.f X (G.point j)) (hC : ∀ j ∈ t.parties, own j (.noise 0) = curve t.f C (G.point j))
    (h0 : (C 0 0).1 = ((2 ^ 41 : ℕ) : Fp)) (hhot : ∀ j, (C 0 (1 + j)).1 = hotOf 0 j)
    (q₀ : Party G → PostCommit G (Option ReadyBatch)) (hq : ∀ j, q₀ j = waveQ t j (p j) [0] m (mu j)) (j : Party G) :
    ∃ c1 c2 c3 c4 : ℕ → Vals, fit G.point t.parties t.f (heardAtW g t S own q₀ 1 j).2 = some c1 ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 2 j).2 = some c2 ∧ liveW g t (p j) [0] (mu j) c2 ≠ [] ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 3 j).2 = some c3 ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 4 j).2 = some c4 ∧ takenW g t (p j) [0] (mu j) c2 c4 ≠ [] := by
  have hw : ∀ n i, lqW g t S own q₀ n i =
      (walkLogW g (waveQ t i (p i) [0] m (mu i)) ((List.range n).map fun k => heardAtW g t S own q₀ k i)).2 :=
    fun n i => by rw [lqW_walk, hq]
  have hlive : ∀ i c, liveW g t (p i) [0] (mu i) c ≠ [] := fun i c => by rw [liveW_zero t hH]; simp
  have hW : ∀ i ∈ t.parties, signW A [0] (own i) = curve t.f (fun k => signW A [0] (Pi.single (.nonce 0) (X k))) (G.point i) :=
    fun i hi => lin_on_curve (lin_signW A [0]) (.nonce 0) (signW_reads A) (hX i hi)
  generalize (fun k => signW A [0] (Pi.single (.nonce 0) (X k))) = W at hW
  have e1 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 1 j).2 i =
      codeword t.f (cut (0, 1536 * 1) (curve t.f W (G.point i))) (G.point j) := fun j i hi => by
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_two g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i)
    rw [heardW_spread g t S own q₀ (hS hi) ((hw 1 i).trans hfk) hs j, hb, hA, hW i hi]; rfl
  have f1 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 1 j).2 = some c := fun j =>
    fit_of_curve fun i hi => by rw [e1 j i hi, symbols_curve]
  choose c1 h1 using f1
  have v1 : ∀ j, c1 j 0 = codeword t.f (cut (0, 1536 * 1) (W 0)) (G.point j) := fun j =>
    spread_own hinj h128 (h1 j) subset_rfl hf _ W _ (e1 j)
  have e2 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 2 j).2 i =
      cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (c1 i 0) 0 := fun j i hi =>
    heardW_list g t S own q₀ (E := fun i => cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (c1 i 0) 0) (fun i => by
      obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_three g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ (h1 i)
      exact ⟨f, k, (hw 2 i).trans hfk, hs, hb _⟩) j hi
  have f2 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 2 j).2 = some c := fun j =>
    fit_of_curve (c := fun k => cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (groups t.f (cut (0, 1536 * 1) (W 0)) k)
      ((fun _ => (0 : Vals)) k)) fun i hi => by rw [e2 j i hi, v1, ← cat_curve, ← symbols_eq, curve_zero_vals]
  choose c2 h2 using f2
  have e3 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 3 j).2 i =
      curve t.f (fun k => gvOne (Pi.single (.noise 0) (C k))) (G.point i) := fun j i hi => by
    rw [← lin_on_curve lin_gvOne (.noise 0) gvOne_reads (hC i hi)]
    refine heardW_list g t S own q₀ (E := fun i => gvOne (own i)) (fun i => ?_) j hi
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_four g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ _ (h1 i) (h2 i)
      (hlive i _)
    refine ⟨f, k, (hw 3 i).trans hfk, hs, fun j => ?_⟩
    rw [hb, liveW_zero t hH, gvPoints_one t _ (chalW_zero t hH _ _ _)]
  have f3 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 3 j).2 = some c := fun j => fit_of_curve (e3 j)
  choose c3 h3 using f3
  have v3 : ∀ j, c3 j 0 = gvOne (Pi.single (.noise 0) (C 0)) := fun j =>
    fit_unique hinj h128 hf (h3 j) (e3 j) 0 (Nat.zero_le _)
  generalize hV : gvOne (Pi.single (.noise 0) (C 0)) = V at v3
  have hV0 : (V 0).1 = ((2 ^ 41 : ℕ) : Fp) := by
    rw [← hV, ← h0]; simp only [gvOne, ofP, if_true, Pi.single_eq_same]
  have e4 : ∀ i ∈ t.parties, (heardAtW g t S own q₀ 4 j).2 i =
      curve t.f (fun k => accPoints t [0] (gvOf [0] V) (Pi.single (.noise 0) (C k))) (G.point i) := fun i hi => by
    rw [← lin_on_curve (lin_accPoints t [0] (gvOf [0] V)) (.noise 0) (accPoints_reads t _) (hC i hi)]
    refine heardW_list g t S own q₀ (E := fun i => accPoints t [0] (gvOf [0] V) (own i)) (fun i => ?_) j hi
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_five g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ _ _ (h1 i) (h2 i)
      (hlive i _) (h3 i)
    refine ⟨f, k, (hw 4 i).trans hfk, hs, fun j => ?_⟩
    rw [hb, liveW_zero t hH, v3]
  obtain ⟨c4, h4⟩ := fit_of_curve e4
  have v4 : (c4 0 0).1 = 1 := by
    rw [fit_unique hinj h128 hf h4 e4 0 (Nat.zero_le _)]; exact acc_one t V (C 0) hV0 hhot
  refine ⟨c1 j, c2 j, c3 j, c4, h1 j, h2 j, hlive j _, h3 j, h4, ?_⟩
  unfold takenW
  rw [liveW_zero t hH, List.filter_cons_of_pos (by simpa using v4)]
  exact List.cons_ne_nil _ _

theorem wave_goes : WaveGoes := by
  intro g key own p D₀ A m hH ht hA ⟨Y, C, hX, hC, h0, hhot⟩ j
  have hold : D₀.task.parties = univ := by rw [ht]; rfl
  have hf : D₀.task.f = 1 := by rw [ht]; exact tb_f key
  exact wave_fits D₀.task univ (fun j => (own j).2) p (fun j => muAt g (p j) m) m hH (subset_univ _)
    (by rw [hold]; exact trio_point_inj) (fun a _ => trio_point_le a)
    (by rw [hold, hf, Finset.card_fin]; simp [trio]) hA (fun j _ => by rw [hf]; exact hX j)
    (fun j _ => by rw [hf]; exact hC j) h0 hhot (waveQ₀ g p D₀ [0] m) (fun _ => rfl) j
end MoulinHelped.Witness
