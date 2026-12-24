import Block.Requests.Joined.Proof.Translates
import Block.Requests.Joined.Proof.Toss
import Block.Requests.Joined.Proof.Counts
import Block.Requests.Proof.Top
import Block.Joined.Main
/-! # The engine's theorem for the functionality with a written draw, and the claims that follow from it -/
noncomputable section
namespace Block.Listed
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol' forgery' unlist)
open Common Common.Threshold Moulin Classical Function
open MoulinBlock.Engine (Face After Consistent Draw Rest prior honestPart factor soundnessError)
open Block.Joined.Layout (coinOf)
attribute [local irreducible] Prog.Same layout handed redrawn MoulinBlock.Engine.crs

variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem draw_same (hG : Gives) (ok : Z.Ok C) {v a u out coins} (hc : Consistent layout coins a u out) (w) :
    (draw Q false Z C R v a u out w).Same
      (sample (given prior (a.Agrees u)) >>= fun u' => (rest Q Z C R).enter v (honestPart (a.entry u' out)) w) := by
  by_cases h : Takes Q false C w.1.shared.1.1 v.sid (taskOf v.key (coinOf out.told) a.t)
  · have law : redrawn v a u out = (given prior (a.Agrees u)).bind fun u' => handed v (honestPart (a.entry u' out)) := by
      unfold redrawn; exact (hG Z C R v coins a u out 0 ok hc).symm
    rw [draw, if_pos h, law, ← bind_pure_comp]
    exact (Prog.Same.sample_bind ..).trans (Prog.Same.right _ fun u' => .of_eq (if_pos h).symm)
  · rw [draw, if_neg h]
    exact (Prog.Same.sample_const ..).symm.trans (Prog.Same.right _ fun u' => .of_eq (if_neg h).symm)
theorem draw_right (hG : Gives) (ok : Z.Ok C) : (draw Q false Z C R).Right layout := fun v a u out coins w T _ hc => by
  have := draw_same (Q := Q) (v := v) hG ok hc w
  unfold Prog.Same at this
  simp only [MoulinUnaided.Joined.lazyT_eq]
  exact this _ _ T
omit p in
theorem right (hG : Gives) : Right := fun _ _ _ _ ok => draw_right hG ok
theorem drawn_same (hG : Gives) (ok : Z.Ok C) (x w) : ((drawn Q false Z C R).answer x w).Same ((after Q Z C R).answer x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  show Prog.Same ((draw Q false Z C R).functionality layout (.inr (some v, .final a u out)) w)
    ((rest Q Z C R).functionality layout (.inr (some v, .final a u out)) w)
  simp only [Draw.functionality, Rest.functionality]
  split_ifs with h
  · refine ((draw_same hG ok h.2 w.1).map _).trans (.of_eq ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun u' => (if_pos trivial).symm)
  · exact .refl _
theorem total_mono {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : total Q n A x ≤ total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
omit p
theorem toScheme (hG : Gives) (hF : Layout.LayoutsFit) (hX : Tosses) (hT : Translates) : ToScheme := fun Q Z C R n A ok => by
  have := MoulinBlock.Engine.claimDrawn _ _ _ (draw Q false Z C R) (rules n) (admitted A) (setup_ok ok) (rules_ok hF n) (draw_right hG ok)
  exact ((real_eq (after Q Z C R) _ (drawn_same hG ok) ..).symm.trans_le this).trans
    (total_mono ((hX Q Z C R n A).trans (hT Q Z C R _)))
theorem secure (hS : ToScheme) [Params] {N l} (hC : Requests.Secure N l) : Secure N l :=
  fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 h6 h7 h8 => by
  have c := counted Q Z C R n A k M h6 h7
  have s := hC Q h1 h2 C (reduce Q n A) α k M h3 h4 h5 c.1 c.2 h8
  exact ⟨(hS Q Z C R n A ok).trans (total_mono s.1), (hS Q Z C R n A ok).trans (total_mono s.2)⟩
theorem lines (hS : ToScheme) : Lines :=
  ⟨⟨@secure hS .small _ _ Requests.lines.1.1, @secure hS .small _ _ Requests.lines.1.2⟩,
    @secure hS .large _ _ Requests.lines.2.1, @secure hS .large _ _ Requests.lines.2.2⟩
attribute [local irreducible] reduce Law.Calls
theorem inNumbers (hS : ToScheme) [Params] {N a E : ℕ} {c κ e : ℝ} (H : Requests.Secure N ⟨a, c, 1 / 2 ^ E⟩) (hN : N ≤ 2 ^ 64) (a1 : 1 ≤ a) (c1 : 1 ≤ c)
    (hE : E ≤ 131) (hE' : 128 ≤ E) (hk : 1.0175 * (1.0001 * c) ≤ κ) (p0 : 0 ≤ e) (hp : e ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) : InNumbers N κ e := by
  intro Q Z C R n A k M ok hn hr hb ha h1 h2 h3 few K B Y hY
  have c := counted Q Z C R n A k M h2 h3
  obtain ⟨y0, s⟩ := Requests.figured H rfl hN a1 c1 hE hk p0 hp Q C (reduce Q n A) k M hr hb ha h1 c.1 c.2 few Y hY
  have h0 : 0 ≤ K.hidingTerms (rules n) (admitted A) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  exact sum_le Joined.small.2 hn hE' h0 (mul_nonneg (le_trans (by positivity) hk) (Real.rpow_nonneg y0 _)) le_rfl ((hS Q Z C R n A ok).trans (total_mono s))
theorem figure (hS : ToScheme) : Figure :=
  ⟨⟨@inNumbers hS .small _ _ _ _ _ _ Requests.lines.1.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers hS .small _ _ _ _ _ _ Requests.lines.1.2 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    @inNumbers hS .large _ _ _ _ _ _ Requests.lines.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers hS .large _ _ _ _ _ _ Requests.lines.2.2 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
end Block.Listed
