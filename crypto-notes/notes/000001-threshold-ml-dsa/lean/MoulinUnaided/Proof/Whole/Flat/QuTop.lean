import MoulinUnaided.Proof.Shared.QuMoreKem
import MoulinUnaided.Proof.Shared.QuRosterTop
import MoulinUnaided.Proof.Whole.Coins.DrawTop
import MoulinUnaided.Proof.Whole.Coins.RealFourHost
import MoulinUnaided.Proof.Whole.Coins.TwiceHop
import MoulinUnaided.Proof.Whole.Flat.OneNum
import MoulinUnaided.Witness.WholePremises
open MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Lines
noncomputable section
namespace MoulinUnaided.Whole.Real.BothHops
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Moulin.Engine (Task)
open Common.Gains (quantum)
open Common (Gains Sends)
open Shared.Gauss (joint Tabled)
open MoulinUnaided.Whole.Parts.Wide (small_terms)
open MoulinUnaided.Whole.Committees (first_le tabled_le)
open MoulinUnaided.Whole.Setting (own_le hidden_front middle_mixed)
open MoulinUnaided.Whole.Draws (hidden_eq joined_le joined one_call one_weigh no_call no_weigh)
open MoulinUnaided.Whole.Marking (onClaim onLeak)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → X Bool} {n d h M : ℕ}
  {idle : Fin 128 → Party G × Moulin.Engine.Task (eng G)} {name : (ℕ → ℕ) → α → α}

theorem profile (host : Host) : (game l k last).Profile (mark l k last) (fun _ => false) fun _ => 1 := fun x t hx => by
  obtain ⟨a, b, c, d, e, i, f, g, -⟩ := host G l k α last t
  rcases x with (_ | (_ | _ | _ | y | _ | _)) | x | p <;> try cases hx
  · by_cases fr : (net l k last).free y
    · rcases y with _ | _ | (((⟨⟨⟨y, j⟩⟩ | _ | _⟩ | y) | _ | _ | _ | _ | _ | _) | p) | _ <;> try cases fr
      · cases y <;> try cases fr
        next z =>
        cases z with
        | h y => exact ⟨_, (c y).trans (one_call ..), fun _ => one_weigh ..⟩
        | a rho => exact ⟨_, (f rho).trans (no_call ..), fun _ => no_weigh ..⟩
        | tie rid ω => exact ⟨_, (d rid ω).trans (one_call ..), fun _ => one_weigh ..⟩
      · have e := i y
        generalize values t.2.2.2.2.1 y = v at e
        cases v
        exacts [⟨_, e.trans (one_call ..), fun _ => one_weigh ..⟩, ⟨_, e.trans (no_call ..), fun _ => no_weigh ..⟩]
      · exact ⟨_, (e p).trans (one_call ..), fun _ => one_weigh ..⟩
    · exact ⟨_, (g y fr).trans (no_call ..), fun _ => no_weigh ..⟩
  · exact ⟨_, (b x).trans (one_call ..), fun _ => one_weigh ..⟩
  · exact ⟨_, (a p).trans (one_call ..), fun _ => one_weigh ..⟩
attribute [local irreducible] Layer.run Game.chance
theorem inner_mixed : inner ((joint n d h).under (max · 1) 0) M k = inner (mixed n d h (Draws.joined n d h)) M k := by
  simp only [inner, split, middle_mixed]
theorem within_mixed {A : Player l k last} {y} (w : Within idle name A ((joint n d h).under (max · 1) 0) M y) :
    Within idle name A (quantum n d h) M y := by
  have : Within idle name A (mixed n d h (Draws.joined n d h)) M y := by
    simp only [Within, total, side, split, middle_mixed, hidden_front, hidden_eq] at w ⊢; exact w
  exact this
theorem signing_mixed (A : Player l k last) (a out x) :
    signing idle name A ((joint n d h).under (max · 1) 0) M a out x = signing idle name A (quantum n d h) M a out x := by
  unfold signing; rw [inner_mixed]; rfl
theorem twice_le (t : Tabled n d h) (hM : M ≤ 2 ^ 76) (w : own k M ≤ 2 ^ 90) :
    0 ≤ twice ((joint n d h).under (max · 1) 0) M k ∧ 1.002 * twice ((joint n d h).under (max · 1) 0) M k ≤ 1 / 2 ^ 111 := by
  rw [twice, inner_mixed, collide_eq]
  exact joined_le t (by omega)
theorem figure_of (host : Host) (z : Parts.Sizes.Sized G k) {e : ℝ} (e0 : 0 ≤ e) {P} {y : Player l k last → Gains → ℕ → Fin 128 → ℝ}
    (b : ∀ A v M, v.Bounds (mark l k last) A → Sends (mark l k last) A M → Within idle name A v M (y A v M))
    (u : ∀ A T n d h M, P A T → Tabled n d h → M ≤ 2 ^ 76 → own k M ≤ 2 ^ 90 → ∃ c, 0.744 / 2 ^ 66 + 1.001 * c ≤ 0.83 / 2 ^ 65 + e ∧
      ∀ x ∈ lines l, let a := y A ((joint n d h).under (max · 1) 0) M x; 0 ≤ a ∧ a ≤ c + T x ∧ 0 ≤ T x) :
    Figure l k last idle name e P := fun S F T caps hP => by
  obtain ⟨hR, hh, hb, ho, hc, hnb, hu, hk⟩ := z
  obtain ⟨-, -, w0, w1⟩ := small_terms hc hR hh hb hnb
  obtain ⟨f0, f1⟩ := first_le l.val
  have n0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  have x0 : 0 ≤ (l.val + 1) * e := by positivity
  obtain ⟨_, -, T0⟩ := u _ T 0 0 0 0 hP ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (own_le hu hk (by norm_num))
  refine S.under_of Draws.hashed Draws.passing (profile host) caps f0 f1 (add_nonneg (add_nonneg x0 (add_nonneg
    (add_nonneg (links_nonneg _) (chains_nonneg _)) (sum_nonneg fun x _ => named_nonneg _ _ _ x))) (sum_nonneg fun x hx => (T0 x hx).2.2))
    fun n d h M t hM bv bs ι L m g => ?_
  have w := own_le (k := k) hu hk hM
  obtain ⟨c, hc', hy⟩ := u _ T n d h M hP t hM w
  have := within_le (tabled_le t) hM hnb w hc w0 w1 hc' hy (within_mixed (b _ _ M bv bs)) ι L m g
  rw [mul_add (l.val + 1 : ℝ)] at this
  linarith
theorem sourced_of (c : Claims) : Sourced := fun G l k idle ok hk hi z => by
  obtain ⟨bnd, sec, sil, host, -⟩ := c
  obtain ⟨hR, hh, hb, ho, hc, hnb, hu, hk'⟩ := id z
  obtain ⟨c0, c1⟩ := Committees.Solvers.Wide.checks_le hR hh hb ho
  obtain ⟨i0, i1, -⟩ := small_terms hc hR hh hb hnb
  have sign {α : Type} {last : α → State G → X Bool} {name out} {A : Player l k last} {T n d h M} (p : Forged idle name out A T)
      (t : Tabled n d h) (hM : M ≤ 2 ^ 76) (w : own k M ≤ 2 ^ 90) (x) (hx : x ∈ lines l) :
      let y := signing idle name A ((joint n d h).under (max · 1) 0) M 4096 out x
      0 ≤ y ∧ y ≤ checks G + 2 * Parts.hides G + T x ∧ 0 ≤ T x := by
    obtain ⟨Y, hY, rfl⟩ := p
    obtain ⟨y, y0, y1, y2⟩ := signing_le (tabled_le t) hh hb ho hM w (hY x hx)
    rw [signing_mixed, y2]
    exact ⟨by linarith, by linarith, y0.trans y1⟩
  have add {y T : Fin 128 → ℝ} {c a : ℝ} (a0 : 0 ≤ a) (p : ∀ x ∈ lines l, 0 ≤ y x ∧ y x ≤ c + T x ∧ 0 ≤ T x) (x) (hx : x ∈ lines l) :
      0 ≤ y x + a ∧ y x + a ≤ c + a + T x ∧ 0 ≤ T x := ⟨add_nonneg (p x hx).1 a0, by linarith [(p x hx).2.1], (p x hx).2.2⟩
  have mute {α : Type} {last : α → State G → X Bool} {name out} {A : Player l k last} {T}
      (u : ∀ x r, targeted idle name A out x r = 0) (p : Learned idle name out A T) : Forged idle name out A T :=
    let ⟨Y, hY, e⟩ := p; ⟨Y, fun x hx r hr => by rw [u, add_zero]; exact hY x hx r hr, e⟩
  have t : (1 : ℝ) / q ^ 1280 ≤ 1 / 2 ^ 200 :=
    Moulin.Proof.Part.share_le.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have t0 : (0 : ℝ) ≤ 1 / q ^ 1280 := by positivity
  have b1 := bnd G l k idle ok hk hi 4096 (by norm_num) (by norm_num)
  have b2 := sec G l k idle ok hk hi 4096 (by norm_num) (by norm_num)
  generalize (1 : ℝ) / q ^ 1280 = j at t t0 b2
  exact ⟨figure_of host z le_rfl b1.1.1 fun A T n d h M p t hM w => ⟨_, by linarith, sign p t hM w⟩,
    figure_of host z (by positivity) b1.2.1 fun A T n d h M p t hM w =>
      ⟨_, by linarith [(twice_le t hM w).1, (twice_le t hM w).2], add (twice_le t hM w).1 (sign p t hM w)⟩,
    figure_of host z le_rfl b2.1 fun A T n d h M p u hM w =>
      ⟨_, by linarith, add t0 (sign (mute (fun x r => (sil G l k idle x r).1 A) p) u hM w)⟩⟩
theorem numbers : Numbers := fun l => by
  have : (l.val : ℝ) ≤ 126 := by exact_mod_cast Nat.le_of_lt_succ l.2
  constructor <;> linarith
end MoulinUnaided.Whole.Real.BothHops
