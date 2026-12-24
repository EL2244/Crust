import Rime.Estimates.Proof.Guarded.Small
import Rime.Estimates.Repair.Proof.Bound.Small
import Rime.Estimates.Repair.Proof.Bound.SmallIdle
import Rime.Estimates.Repair.Proof.Guarded.SmallSpec
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
variable [Caps]
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
open Rime.Estimates.Num (root_le exp_le rpow_near)
open Rime.Bound (root_at exists_scale)
open Rime.Estimates.Bound (hop_le low_quantum search_le over_le square_le row_caps work_small chosen few chosen_ok row_sizes Capped)
variable {v : Gains} {κ : ℝ}
theorem masked_less (hκ : 1 ≤ κ) (L : Bound.Low v (2 ^ 138) (2 ^ 141)) {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} (cap : Capped W)
    {C' : PieceSet (Masked.setting ρ W)} (few : #W.C < ρ.t) {weak B N} (hN : N ≤ 2 ^ 94)
    (box : HardBox (Rest.Core.Many.frame ρ W 512) weak ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run B)) (κ * (1 / 2 ^ 73))) :
    masked C' chosen weak B v N ≤ κ * (7074 / 100 / 2 ^ 76) := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨n10, -, -, k⟩ := row_caps ρ hl
  have n : Rest.Share.mine ρ N ≤ 2 ^ 111 := (Nat.mul_le_mul (work_small hl) (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  obtain ⟨y₀, y⟩ := Num.many_le hκ (B := 2 ^ 137) (L.under (c := (max · 2)) (n₀ := Rest.Share.mine ρ N) (fun _ h => max_le h (by norm_num))
    (by omega)).mild (by norm_num) hl hq few box.1 box.2
  have o : 1 ≤ 8 := by norm_num
  have b : Rest.Share.mine ρ N ≤ 2 ^ 138 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le ht (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num)
    hop_le L (by norm_num) o b 141 u.1 u.2
  have a₁ := square_le ho (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₂ := square_le ht (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d : (Rest.Share.drawn ρ W : ℝ) ≤ 2 ^ 68 * 1000 * 10 := by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul ht k) n10
  have e : exp (1280 * Rest.Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1 / (1 - 12 / 1000) :=
    exp_le ((show _ ≤ 1280 * (2 ^ 68 * 1000 * 10) * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116 by gcongr).trans (by norm_num)) (by norm_num) (by norm_num)
  have r := rpow_near (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) y₀ y (by linarith only [hκ]) (by norm_num) (by norm_num)
  have c := L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)
  have t := root_at hκ (A := 841 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add
    (mul_le_mul e r (rpow_nonneg y₀ _) (by norm_num)) (L.factor 1 o _ b (2 ^ 512))) c) e₁).trans (by push_cast; linarith only [hκ])) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add c a₁) a₂) t).trans (by linarith only [hκ])
export Rime.Estimates.Strict (rooted)
theorem rooted_le (L : Bound.Low v (2 ^ 139) (2 ^ 141)) {w N : ℕ} (hw : w ≤ 2 ^ 16) (hN : N ≤ 2 ^ 94) : rooted v w N ≤ 1 / 100 / 2 ^ 76 := by
  have n : 2 * w * (N + 2) ≤ 2 ^ 139 := (Nat.mul_le_mul (show 2 * w ≤ 2 ^ 17 by omega) (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  obtain ⟨x, y, e⟩ := hop_le L (by norm_num) (show 1 ≤ 8 by norm_num) n (μ := 1 / 2 ^ 384) 192 (by norm_num) (by norm_num)
  have t := root_le (A := 1 / 2 ^ 121) (by norm_num) (e.trans (by norm_num)) x y
  have m : (N : ℝ) * (2 / 2 ^ 384) ≤ 2 ^ 94 * (2 / 2 ^ 384) := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by norm_num)
  exact (add_le_add (add_le_add (L.collide 1 (by norm_num) _ n _ (by norm_num)) (max_le (by norm_num) t)) m).trans (by norm_num)
theorem sized {p : Route} (hp : ∀ G, Few G → p.width G ≤ 8) (toll : Cheap p.S) (Q : Quantum p) : Sized p := fun _ hδ => by
  obtain ⟨κ, hκ, rfl⟩ := exists_scale hδ
  rw [show κ * (1 / 2 ^ 73) / 2 ^ 29 = κ * (1 / 2 ^ 102) by ring]
  intro ρ hl W C' ld A q d h N f cap mv ⟨w, a, s⟩ c H
  obtain ⟨n10, t8, parts, k⟩ := row_caps ρ hl
  have hN := w.2.2.2.2
  have l := few hl f
  have g : Few (Masked.setting ρ W) := ⟨n10, show #W.C ≤ 7 by omega, parts⟩
  have u := Q ρ hl W C' ld chosen f chosen_ok A q d h N a s
  have b : termsFlags p C' chosen c ld A.shadow (Gains.quantum q d h) N ≤ κ * (302 / 2 ^ 76) :=
    whole_small hκ (rest := fun weak B v N => masked C' chosen weak ((Shown.toShown C').run ((laxFlags ρ W).run B))
        (v.under (max · 1) (8 * (N + 2))) N + rooted v (Rest.Share.work ρ) N)
      (low_quantum w (by norm_num)) (low_quantum w (by norm_num)) (exact_quantum w) g (hp _ g) toll cap mv (cover_small hl f)
      (work_small hl) hN H.1 fun r hr v' L =>
      (add_le_add (masked_less hκ (L.under (fun _ h => max_le h (by norm_num)) (by omega)) hl cap l (by omega) (H.2 r hr))
        (rooted_le L (work_small hl) (by omega))).trans (by linarith only [hκ])
  have z := search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 14 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  exact ⟨(u.1 c).trans (b.trans (by linarith only [hκ])), fun e => by
    subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by linarith only [hκ]))⟩
open Rime.Estimates.Bound.Idle (run_quiet Any) in
theorem idle {p : Route} (q : Idle.Quiet p) : Idle p := fun ρ hl => by
  obtain ⟨t, n, -⟩ := row_sizes ρ hl
  obtain ⟨C, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := Masked.setting ρ (Idle.world ρ.n C h)) t n.le ⟨C, c⟩
  exact ⟨Idle.world ρ.n C h, ⟨C, c⟩, ld,
    Idle.still (Idle.junk _ (0, [], [])), c, ⟨hh, subset_rfl, e, by show 2 ^ 24 ≤ _; norm_num,
    fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Idle.keeps _, fun c =>
    And.intro (Idle.hardKey (T := Masked.signer ρ _) _ ld _ q (fun _ _ => rfl) c) fun r _ => Idle.box_zero _
      (fun i => run_quiet (laxFlags ρ _) Any i trivial (Idle.dealt_only (T := Masked.signer ρ _) _ ld r _ q)
        fun _ _ _ _ => trivial) _⟩
end Rime.Estimates.Repair.Strict
