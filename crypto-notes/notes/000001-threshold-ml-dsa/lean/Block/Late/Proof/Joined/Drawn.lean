import Block.Late.Proof.Joined.Top
import Block.Late.Proof.Joined.Toss
import Block.Late.Proof.Sets
import Block.Joined.Proof.Game.Figure
/-! # The engine's theorem under late notes, and the claims that follow from it -/
noncomputable section
namespace Block.Late.Joined
open Common Common.Threshold Moulin Classical Function
open MoulinBlock.Engine (After Rest Draw factor soundnessError realizes honestPart_congr)
open Block.Joined
attribute [local irreducible] Prog.Same layout handed redrawn MoulinBlock.Engine.crs
section
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

theorem lawful (hG : Gives) (ok : Z.Ok C) : (drawn Q false Z C R).IdealRules layout := by
  let K := rest Q Z C R
  have st {β : Type} := K.law_step (β := β) layout
  have call' (x) (z : K.St) (T) : MoulinBlock.Engine.distM 0 ((Coin.Prog.ask (.inr x) .ret).serve (drawn Q false Z C R).upper.answer (z, T)) =
      K.law (K.functionality layout (.inr x) z) T :=
    (congrArg _ (bind_pure ((drawn Q false Z C R).upper.answer (.inr x) (z, T)))).trans ((st _ _).trans
      (congrArg (PMF.map _) (Draw.law_eq (draw_right hG ok) (.inr x) z T)))
  refine ⟨(·.2), fun w c => (w.1, c), fun t w => K.takes t w.1, ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩,
    fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (K.handOver_coins v e w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => (st _ _).trans (K.law_no w.1 w.2 v e h), fun h r hr => K.law_some w.1 w.2 v e h r (st _ _ ▸ hr)⟩,
    fun ρ v w => (call' (none, .toss ρ v) w.1 w.2).trans (K.law_coin layout w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (call' (some v, .final a u out) w.1 w.2).trans
      ((K.law_gate layout w.1 w.2 v a u out ⟨h1, h2, h3, h4, h5, h6⟩).trans
        (congrArg _ (funext fun u' => (st (K.handOver v (a.entry u' out) w.1) w.2).symm))),
    fun v a u out w h => (call' (some v, .final a u out) w.1 w.2).trans (K.law_refused layout w.1 w.2 v a u out h),
    fun v w e e' h1 h2 h3 h4 => congrArg ((K.after layout).step · w.2)
      (K.handOver_congr w.1 v h1 (honestPart_congr h1 h2 h3 h4))⟩, fun _ _ _ => rfl⟩
  rintro (x | x) w c h
  · exact (st _ _).trans ((K.law_coins (p := (drawn Q false Z C R).answer (.inl x) w.1) (Functor.map_map ..).symm _).trans
      (congrArg _ (st _ _)).symm)
  · exact absurd h (by simp)
theorem total_mono {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : total Q n A x ≤ total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem late_calls (x : Move (Block.scheme Q)) : Law.Calls Move.isOracle (toLate Q x) x.isOracle.toNat ∧
    Law.Calls (!Move.isOracle ·) (toLate Q x) (!x.isOracle).toNat := by
  cases x <;> first | exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩ | exact ⟨trivial, trivial⟩
end
theorem toScheme (hG : Gives) (hF : Layout.LayoutsFit) : ToScheme := fun Q Z C R n A ok => by
  have := realizes _ _ _ (drawn Q false Z C R) (rules n) (admitted A) (setup_ok ok) (rules_ok hF n) (lawful hG ok)
  have e (x w) : ((drawn Q false Z C R).answer x w).Same ((later Q (after Q Z C R).answer).answer x w) := by
    rcases x with x | x
    exacts [.refl _, drawn_same hG ok (.inr x) w]
  exact ((real_eq (later Q (after Q Z C R).answer) _ e ..).symm.trans_le this).trans
    (total_mono ((tosses Q Z C R n A).trans (translates Q Z C R _)))
attribute [local irreducible] Law.Calls Block.Joined.translate in
theorem counted : Counted := fun Q Z C R n A k M h1 h2 =>
  have c := Block.Joined.counted Q Z C R n A k M h1 h2
  ⟨fun i => MoulinUnaided.Joined.via_calls (fun x => (late_calls x).1) (c.1 i), fun i => MoulinUnaided.Joined.via_calls (fun x => (late_calls x).2) (c.2 i)⟩
attribute [local irreducible] reduce Law.Calls
theorem secure (hS : ToScheme) {d N l} (hC : Late.Secure d N l) : Secure d N l := by
  letI := d.params
  intro Q Z C R n A α k M ok h1 h2 h3 h4 h5 h6 h7 h8
  have c := counted Q Z C R n A k M h6 h7
  have s := hC Q C (reduce Q n A) α k M h1 h2 ⟨h3, h4, h5, c.1, c.2, h8⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_mono s.1), (hS Q Z C R n A ok).trans (total_mono s.2)⟩
theorem lines (hS : ToScheme) : Lines :=
  ⟨⟨secure hS Late.lines.1.1, secure hS Late.lines.1.2⟩, secure hS Late.lines.2.1, secure hS Late.lines.2.2⟩
theorem inNumbers (hS : ToScheme) {d : Digit} {N E r f : ℕ} {κ e q : ℝ} (hq : Below r q f) (hN : N ≤ 2 ^ 64) (hE : 128 ≤ E) (hκ : 0 ≤ κ)
    (h : Late.InNumbers d N κ e E) : InNumbers d N κ e r q f := by
  letI := d.params
  intro Q Z C R n A k M ok hn hr hb ha h1 h2 h3 hk K Y hY
  have c := counted Q Z C R n A k M h2 h3
  obtain ⟨y, s⟩ := h Q C (reduce Q n A) k M hr hb ha ⟨h1, by norm_num, by norm_num, c.1, c.2, by omega⟩ hk Y hY
  have h0 : 0 ≤ (drawn Q false Z C R).hidingTerms (rules n) (admitted A) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  exact sum_le hq hn hE h0 (mul_nonneg hκ (Real.rpow_nonneg y _)) (extra_le Q k M h1 hr (hb.trans hN) ha hk)
    ((hS Q Z C R n A ok).trans (total_mono s))
theorem figure (hS : ToScheme) : Figure :=
  ⟨⟨inNumbers hS Block.Joined.small.1 (by norm_num) (by norm_num) (by norm_num) Late.figure.1.1,
    inNumbers hS Block.Joined.small.2 le_rfl (by norm_num) (by norm_num) Late.figure.1.2⟩,
    inNumbers hS Block.Joined.small.1 (by norm_num) le_rfl (by norm_num) Late.figure.2.1,
    inNumbers hS Block.Joined.small.2 le_rfl (by norm_num) (by norm_num) Late.figure.2.2⟩
end Block.Late.Joined
