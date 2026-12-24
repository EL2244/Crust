import MoulinMajority.WithoutKeyFile.Proof.Combined.Join
open MoulinMajority.WithoutKeyFile.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Gains)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000

def Lasts : Prop := ∀ G : Setup, (∀ level (o : LayerOutput G (End G)) s, Drawless (lost level o s)) ∧
  (∀ bad (o : LayerOutput G (End G)) s, Drawless (told bad o s)) ∧
  (∀ level g (o : LayerOutput G (End G)) s, true ∈ (fixed g (lost level o s)).support →
    true ∈ (fixed g (lost 0 o s)).support ∨ true ∈ (fixed g (told (BlameFails level) o s)).support) ∧
  ∀ level g (o : LayerOutput G (End G)) s, true ∈ (fixed g (told (BlameFails level) o s)).support →
    true ∈ (fixed g (told (BlameFails 1) o s)).support ∨ true ∈ (fixed g (told (fun y => ∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) o s)).support

theorem keys_low (keys : LowKeys) {G : Setup} {k : Kit G} {n M M' : ℕ} {A : CombinedAdversary G} {v : Gains} {q d h Y : ℝ} (ok : k.Ok) (caps : Caps k M')
    (hM : M + 2 ≤ 2 ^ 80 + 2 ^ 9) (hv : v.Bounds Approvals.isOra (met k n A)) (hs : Sends Approvals.isOra (met k n A) M)
    (fine : Fine (v.under id (2 ^ 5 * (M + 2))) q d h) (hY : Solved k (fun i => (·.2.1.2) <$> front k n A i) Y) :
    (Linking.shut k).chance ((above k (lost 0)).run (front k n A)) ≤ lattice G Y + 3 / 2 ^ 89 := by
  have hnb : G.maxRuns ≤ 2 ^ 64 := by unfold Caps at caps; tauto
  have hR : G.maxKeys ≤ 2 ^ 23 := by unfold Caps at caps; tauto
  have c := (big_le hM).2
  have f := fine.forging (M := M + 2) hnb hR (by unfold Caps at caps; tauto) (by unfold Caps at caps; tauto) (by omega) hY
  have l := keys G k 4096 (met k n A) v M ok (by norm_num) (by norm_num) hv hs
  have s := fine.slack c
  have e := (le_max_right ..).trans (fine.collide _ c)
  refine l.trans ?_
  unfold slack
  have num : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 100 + (1 / 2 ^ 89 + 1 / 2 ^ 123) + 1 / 2 ^ 100 + 1 / 2 ^ 99 ≤ 3 / 2 ^ 89 := by norm_num
  exact (add_le_add (add_le_add (add_le_add f (add_le_add (floor_le hnb) (keys_le hR))) e) s).trans (by linarith)

theorem low_zero (keys : LowKeys) : Low 0 := fun _ _ _ _ _ _ _ _ _ _ _ ok caps hM hv hs fine hY =>
  (keys_low keys ok caps hM hv hs fine hY).trans (by
    rw [if_pos (by norm_num)]; linarith [show (3 : ℝ) / 2 ^ 89 ≤ 1 / 2 ^ 85 by norm_num])

theorem low_all (small : ∀ G, Approvals.Small (G := G) fun o : End G => tested o.1) (union : Union) (lasts : Lasts) (keys : LowKeys)
    (names : LowNames) (finds : LowFinds) (level : ℕ) : Low level := by
  intro G k n M M' A v q d h Y ok caps hM hv hs fine hY
  obtain ⟨d1, d2, s1, s2⟩ := lasts G
  obtain ⟨a, b⟩ := Join.gate_counts k _ _ (small G) _ _ hv hs
  have hnb : G.maxRuns ≤ 2 ^ 64 := by unfold Caps at caps; tauto
  have hR : G.maxKeys ≤ 2 ^ 23 := by unfold Caps at caps; tauto
  have c := (big_le hM).2
  have k0 := keys_low keys ok caps hM hv hs fine hY
  have u := (union G k _ (front k n A)).2 _ _ _ (s1 level) fun o s => ⟨d1 _ o s, d1 _ o s, d2 _ o s⟩
  have u' := (union G k _ (front k n A)).2 _ _ _ (s2 level) fun o s => ⟨d2 _ o s, d2 _ o s, d2 _ o s⟩
  have n1 := names G k n _ A _ ok a b
  have n2 := finds G k n _ A _ ok a b
  have s := fine.slack c
  have e := fine.search _ c
  have r := rare_le hnb hR
  unfold slack at n1 n2
  have num : (3 : ℝ) / 2 ^ 89 + 2 * (1 / 2 ^ 87 + 1 / 2 ^ 99) + 1 / 2 ^ 290 ≤ 1 / 2 ^ 85 := by norm_num
  have pos : (0 : ℝ) ≤ 1 / 2 ^ 87 + 1 / 2 ^ 99 + 1 / 2 ^ 290 := by positivity
  rcases level with _ | _ | level
  · exact low_zero keys G k n M M' A v q d h Y ok caps hM hv hs fine hY
  · rw [if_pos (by norm_num)]; simp only [zero_add] at u ⊢; linarith
  · rw [if_neg (by omega)]; linarith
end MoulinMajority.WithoutKeyFile.OnBytes
