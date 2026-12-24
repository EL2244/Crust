import MoulinMajority.Proof.AllKeys.HeldLow
import MoulinMajority.Proof.Combined.Parts
import MoulinMajority.Proof.Combined.Watch
import MoulinMajority.Proof.GateAll
import MoulinMajority.Proof.GateNames
open Common MoulinMajority.AllKeys MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Pool
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals MoulinMajority.Linking
open MoulinMajority.AllKeys (Slight term)
open Common (Gains)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G} {level n M M' : ℕ} {A : CombinedAdversary G} {v : Gains} {q d h x Y Z : ℝ}

theorem keys_low (bound : AllKeys.Bound) (pooled : AllKeys.Pooled) (ok : k.Ok) (caps : Caps k M') (hM : M + 2 ≤ 2 ^ 80 + 2 ^ 9)
    (hv : v.Bounds Approvals.isOra (met k n A)) (hs : Common.Sends Approvals.isOra (met k n A) M)
    (fine : Fine (v.under id (2 ^ 5 * (M + 2))) q d h) (slight : Slight (v.under id (2 ^ 5 * (M + 2))))
    (hY : gain k (fun i => (·.2.1.2) <$> front k n A i) ≤ Y) :
    (shut k).chance ((above k (lost 0)).run (front k n A)) ≤ term Y + 3 / 2 ^ 89 := by
  have c := (big_le hM).2
  obtain ⟨a, b⟩ := Join.gate_counts k _ _ small_tested v M hv hs
  obtain ⟨a', b'⟩ := Join.counts_map _ (·.2.1.2) _ _ a b
  have l := low_keys ok hv hs (reduced_le bound pooled ok caps (by omega) a' b' fine slight hY)
  have s := fine.slack c
  have e := (le_max_right ..).trans (fine.collide _ c)
  refine l.trans ?_
  unfold slack
  have num : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 100 + (1 / 2 ^ 89 + 1 / 2 ^ 123) + 1 / 2 ^ 100 + 1 / 2 ^ 99 ≤ 3 / 2 ^ 89 := by norm_num
  exact (add_le_add (add_le_add (add_le_add le_rfl (add_le_add (floor_le caps.1) (keys_le caps.2.2.2.1))) e) s).trans (by linarith)

theorem low_all (ok : k.Ok) (caps : Caps k M') (hM : M + 2 ≤ 2 ^ 80 + 2 ^ 9) (hv : v.Bounds Approvals.isOra (met k n A))
    (hs : Common.Sends Approvals.isOra (met k n A) M) (fine : Fine (v.under id (2 ^ 5 * (M + 2))) q d h)
    (k0 : (shut k).chance ((above k (lost 0)).run (front k n A)) ≤ x + 3 / 2 ^ 89) :
    (shut k).chance ((above k (lost level)).run (front k n A)) ≤
      x + (if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)) + 1 / 2 ^ 85 := by
  obtain ⟨d1, d2, s1, s2⟩ := lasts G
  obtain ⟨a, b⟩ := Join.gate_counts k _ _ small_tested _ _ hv hs
  have c := (big_le hM).2
  have u := (union G k _ (front k n A)).2 _ _ _ (s1 level) fun o s => ⟨d1 _ o s, d1 _ o s, d2 _ o s⟩
  have u' := (union G k _ (front k n A)).2 _ _ _ (s2 level) fun o s => ⟨d2 _ o s, d2 _ o s, d2 _ o s⟩
  have n1 := lowNames G k n _ A _ ok a b
  have n2 := lowFinds G k n _ A _ ok a b
  have s := fine.slack c
  have e := fine.search _ c
  have r := rare_le caps.1 caps.2.2.2.1
  unfold slack at n1 n2
  have num : (3 : ℝ) / 2 ^ 89 + 2 * (1 / 2 ^ 87 + 1 / 2 ^ 99) + 1 / 2 ^ 290 ≤ 1 / 2 ^ 85 := by norm_num
  have pos : (0 : ℝ) ≤ 1 / 2 ^ 87 + 1 / 2 ^ 99 + 1 / 2 ^ 290 := by positivity
  rcases level with _ | _ | level
  · rw [if_pos (by norm_num)]; linarith [show (3 : ℝ) / 2 ^ 89 ≤ 1 / 2 ^ 85 by norm_num]
  · rw [if_pos (by norm_num)]; simp only [zero_add] at u ⊢; linarith
  · rw [if_neg (by omega)]; linarith

theorem figure_eq (G : Setup) (q d h e Y Z : ℝ) :
    OnBytes.bound q d h G.maxKeys (term Y + e - lattice G Y) Y Z = concrete q d h e Y Z := by
  have s : Z + h / 2 ^ 254 + 1 / 2 ^ 82 + (term Y + e - lattice G Y) + lattice G Y =
      Z + h / 2 ^ 254 + 1 / 2 ^ 82 + 1 / 2 ^ 87 + e + (term Y - 1 / 2 ^ 87) := by ring
  rw [term, add_sub_cancel_left] at s
  exact congrArg (fun y => (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 + √y) ^ 2) s

theorem whole_le (bound : AllKeys.Bound) (pooled : AllKeys.Pooled) (ok : k.Ok) (caps : Caps k M) (hv : v.Bounds Play.isOra A)
    (hs : Common.Sends Play.isOra A M) (top : Fine v q d h)
    (fine : ∀ s t, s + t ≤ 2 ^ 161 → Fine ((v.under id s).under id t) q d h ∧ Slight ((v.under id s).under id t))
    (hZ : ManyKeys.advantage k ((safe k false).run ((probed k level).run (front k n A))) ≤ Z)
    (hY : gain k (fun i => (·.2.1.2) <$> front k n A i) ≤ Y) :
    (whole k level).chance (met k n A) ≤ concrete q d h (if level < 2 then 0 else n / 2 ^ (22.88 : ℝ)) Y Z := by
  have hM : M ≤ 2 ^ 73 := caps.2.2.2.2.1
  obtain ⟨s1, g1, -⟩ := met_holds G k n M A ok hs
  obtain ⟨a, b⟩ := Join.gate_counts k _ _ (small_tested (G := G)) _ _ (g1 v hv) s1
  obtain ⟨f, t⟩ := fine (2 ^ 22 * (M + 2)) (2 ^ 5 * (2 ^ 7 * (M + 2) + 2)) (by omega)
  have o := top.odd (calls (2 ^ 10 * (M + 2))) (by unfold calls; omega)
  have low := low_all (level := level) ok caps (by omega) (g1 v hv) s1 f
    (keys_low bound pooled ok caps (by omega) (g1 v hv) s1 f t hY)
  rw [← figure_eq G]
  exact figure_of split counted union probeLow ok a b caps (by omega) f hZ (low.trans_eq (by rw [add_sub_cancel]))
    (Hop.chance_nonneg ..) ((watched G k level n M A v ok hv hs).trans (add_le_add le_rfl (by
      linarith [show (2 : ℝ) * (1 / 2 ^ 93) = 1 / 2 ^ 92 by norm_num])))
end MoulinMajority.OnBytes.Pool
