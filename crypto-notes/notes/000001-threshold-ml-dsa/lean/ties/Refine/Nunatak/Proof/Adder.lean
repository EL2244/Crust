import Refine.Nunatak.Proof.AdderSteps
/-! # The whole adder on the code -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Draw Shares Evaluator)

section Exchange
variable {side : Side} {words : ℕ} (L₁ L₂ : ℕ → Local (shape side).n) (r : ℕ → ℕ)
/-- The shares of the carry, and what each evaluator sends, in the model's run on coordinate c. -/
abbrev carryOf (c p : ℕ) : Bit × Bit := shares (shape side) (bit (r c)) (L₁ c) (L₂ c) p
abbrev sent₁ (c p : ℕ) : Bit := (L₁ c).sends (bit (r c)) (shape side) p (carryOf L₁ L₂ r c p).1
abbrev sent₂ (c p : ℕ) : Bit := (L₂ c).sends (bit (r c)) (shape side) p (carryOf L₁ L₂ r c p).2

theorem carry_succ (c p : ℕ) (hp : 3 ≤ p) : carryOf L₁ L₂ r c (p + 1) =
    (nextCarry (shape side) (L₁ c) (bit (r c)) p (sent₁ L₁ L₂ r c p + sent₂ L₁ L₂ r c p) (carryOf L₁ L₂ r c p).1,
     nextCarry (shape side) (L₂ c) (bit (r c)) p (sent₁ L₁ L₂ r c p + sent₂ L₁ L₂ r c p) (carryOf L₁ L₂ r c p).2) := by
  have bd := shape_bounds side
  by_cases h : p < (shape side).b
  · simp only [nextCarry, Local.sends, if_pos h, if_pos (show (shape side).w ≤ p ∧ p < _ from ⟨by omega, h⟩)]
    exact shares_step _ _ _ _ (by omega) h
  · simp only [nextCarry, Local.sends, if_neg h, if_neg (show ¬ ((shape side).w ≤ p ∧ p < _) from fun c => h c.2),
      if_pos (show (shape side).b ≤ p by omega)]
    exact shares_top _ _ _ _ (by omega) (by omega)

/-- Both evaluators stand after d openings of the model's run. -/
structure Both (words d : ℕ) (e₁ e₂ : Evaluator) : Prop where
  (at₁ : At side words L₁ r e₁) (at₂ : At side words L₂ r e₂) (done₁ : e₁.done.val = d) (done₂ : e₂.done.val = d)
  carry : ∀ c < 64 * words, (laneAt e₁.carry.val c, laneAt e₂.carry.val c) = carryOf L₁ L₂ r c (3 + d)
  opened : ∀ c < 64 * words, ∀ j < d, bitAt e₁.opened j c = sent₁ L₁ L₂ r c (3 + j) + sent₂ L₁ L₂ r c (3 + j) ∧
    bitAt e₂.opened j c = sent₁ L₁ L₂ r c (3 + j) + sent₂ L₁ L₂ r c (3 + j)

theorem exchange_spec (k : ℕ) : ∀ d e₁ e₂, Both L₁ L₂ r words d e₁ e₂ → d + k ≤ (shape side).n - 3 →
    exchange k e₁ e₂ ⦃ y => Both L₁ L₂ r words (d + k) y.1.1 y.1.2 ∧ y.2.length = k ∧ ∀ j < k, ∀ c < 64 * words,
      laneAt (y.2[j]!).1 c = sent₁ L₁ L₂ r c (3 + d + j) ∧ laneAt (y.2[j]!).2 c = sent₂ L₁ L₂ r c (3 + d + j) ⦄ := by
  induction k with
  | zero => exact fun d e₁ e₂ h _ => (spec_ok _).2 ⟨h, rfl, by simp⟩
  | succ k ih =>
    intro d e₁ e₂ ⟨a₁, a₂, d₁, d₂, hc, ho⟩ hd
    unfold exchange
    refine spec_bind (evaluator_share_spec _ _ _ _ _ a₁ (by omega)) fun h₁ ⟨l₁, s₁⟩ => ?_
    refine spec_bind (evaluator_share_spec _ _ _ _ _ a₂ (by omega)) fun h₂ ⟨l₂, s₂⟩ => ?_
    have v₁ : h₁.deref.val = h₁.val := by simp
    have v₂ : h₂.deref.val = h₂.val := by simp
    refine spec_bind (evaluator_open_spec _ _ _ _ _ h₂.deref a₁) fun ⟨_, f₁⟩ g₁ => ?_
    replace g₁ := (if_pos ⟨v₂ ▸ l₂, by omega⟩).mp g₁
    obtain ⟨-, b₁, -, -, -, n₁, g₁⟩ := g₁
    refine spec_bind (evaluator_open_spec _ _ _ _ _ h₁.deref a₂) fun ⟨_, f₂⟩ g₂ => ?_
    replace g₂ := (if_pos ⟨v₁ ▸ l₁, by omega⟩).mp g₂
    obtain ⟨-, b₂, -, -, -, n₂, g₂⟩ := g₂
    have c₁ (c) (h : c < 64 * words) : laneAt e₁.carry.val c = (carryOf L₁ L₂ r c (3 + d)).1 := congrArg Prod.fst (hc c h)
    have c₂ (c) (h : c < 64 * words) : laneAt e₂.carry.val c = (carryOf L₁ L₂ r c (3 + d)).2 := congrArg Prod.snd (hc c h)
    have t₁ (c) (h : c < 64 * words) : laneAt h₁.val c = sent₁ L₁ L₂ r c (3 + d) := by rw [s₁ c h, d₁, c₁ c h]
    have t₂ (c) (h : c < 64 * words) : laneAt h₂.val c = sent₂ L₁ L₂ r c (3 + d) := by rw [s₂ c h, d₂, c₂ c h]
    have hB : Both L₁ L₂ r words (d + 1) f₁ f₂ := by
      refine ⟨b₁, b₂, by omega, by omega, fun c h => ?_, fun c h j hj => ?_⟩
      · rw [(g₁ c h).1, (g₂ c h).1, ← add_assoc, carry_succ _ _ _ _ _ (by omega), v₁, v₂, d₁, d₂, t₁ c h, t₂ c h, c₁ c h, c₂ c h,
          add_comm (sent₂ L₁ L₂ r c (3 + d))]
      · rw [(g₁ c h).2 j (by omega), (g₂ c h).2 j (by omega), v₁, v₂, d₁, d₂, t₁ c h, t₂ c h, c₁ c h, c₂ c h]
        split_ifs with e
        · rw [e]; exact ⟨rfl, add_comm _ _⟩
        · exact ho c h j (by omega)
    refine spec_bind (ih _ _ _ hB (by omega)) fun ⟨e, l⟩ ⟨h, ll, hl⟩ => (spec_ok _).2 ⟨?_, by simpa using ll, fun j hj c hc => ?_⟩
    · rwa [add_assoc, add_comm 1 k] at h
    · cases j with
      | zero => exact ⟨t₁ c hc, t₂ c hc⟩
      | succ j =>
        have := hl j (by omega) c hc
        rwa [show 3 + (d + 1) + j = 3 + d + (j + 1) by omega] at this
end Exchange

theorem value_sum (S : Shape) (h : S.b ≤ S.n) (ρ : Run S.n) (o : ℕ → Bit) (e : ∀ p : Fin S.n, S.b ≤ p.val → ρ.out p = o p.val) :
    ρ.value S = ∑ j ∈ Finset.range (S.n - S.b), (o (S.b + j)).val * 2 ^ j := by
  have : ρ.value S = ∑ p : Fin S.n, if S.b ≤ p.val then (o p.val).val * 2 ^ (p.val - S.b) else 0 :=
    Finset.sum_congr rfl fun p _ => by split_ifs with c; exacts [by rw [e p c], rfl]
  rw [this, Fin.sum_univ_eq_sum_range (fun p => if S.b ≤ p then (o p).val * 2 ^ (p - S.b) else 0),
    show S.n = S.b + (S.n - S.b) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun p hp => if_neg (by simp at hp; omega)), zero_add, Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left]

theorem runs_spec (side : Side) (words : ℕ) (iA iB iC : ℕ → ℕ) (ia ib r : Planes) (d : Draw) (m : Planes)
    (h : Inputs side words iA iB iC ia ib r d m) : whole side ia ib r d m ⦃ y =>
    let ρ (c : ℕ) := run (shape side) (iA c) (iB c) (iC c) (seedA d c) (seedB m c)
    y.2.1.length = (shape side).n - 3 ∧ Outputs words y.2.2.1 y.2.2.2 (fun c => (ρ c).value (shape side)) ∧
    ∀ c < 64 * words, dealtAt y.1 c = (ρ c).dealer ∧ ∀ p : Fin (shape side).n, 3 ≤ p.val →
      laneAt (y.2.1[p.val - 3]!).1 c = (ρ c).fromE₁ p ∧ laneAt (y.2.1[p.val - 3]!).2 c = (ρ c).fromE₂ p ⦄ := by
  have bd := shape_bounds side
  obtain ⟨h0, hw, ha, hb, hr, hd, hm⟩ := h
  unfold whole
  refine spec_bind (deal_spec _ _ _ _ _ _ _ _ hw ha hb hd hm) fun x ⟨hx, ex⟩ => ?_
  refine spec_bind (shares_first_spec _ _ _ _ _ hw ha hd) fun s₁ ⟨h₁, _⟩ => ?_
  refine spec_bind (shares_second_spec _ _ _ _ _ _ hw hb hx hm) fun s₂ ⟨h₂, _⟩ => ?_
  refine spec_bind (evaluator_new_spec _ _ _ _ true _ _ hw (fun _ => rfl) h₁ hr) fun e₁ ⟨a₁, _, _, _, d₁, _, c₁⟩ => ?_
  refine spec_bind (evaluator_new_spec _ _ _ _ false _ _ hw (fun _ => rfl) h₂ hr) fun e₂ ⟨a₂, _, _, _, d₂, _, c₂⟩ => ?_
  refine spec_bind (exchange_spec _ _ _ _ 0 e₁ e₂ ⟨a₁, a₂, d₁, d₂, fun c hc => ?_, by simp⟩ (by omega))
    fun ⟨e, l⟩ ⟨hB, ll, hl⟩ => ?_
  · rw [c₁ c hc, c₂ c hc, ← bd.2.2.2]; exact (shares_low _ _ _ _ le_rfl).symm
  have e₂' (c) (hc : c < 64 * words) : (⟨bit (iB c), slots x.carry x.product m x.masked c, 0⟩ : Local (shape side).n) =
      L₂Of (shape side) (iA c) (iB c) (seedA d c) (seedB m c) := by
    refine congrArg (fun f => (⟨bit (iB c), f, 0⟩ : Local _)) (funext fun l => ?_)
    have := congrFun (ex c hc 0) l
    cases l <;> first | exact this | rfl
  have f (c) (hc : c < 64 * words) (p : Fin (shape side).n) :
      sent₁ (side := side) (fun c => ⟨bit (iA c), seedA d c, 1⟩) (fun c => ⟨bit (iB c), slots x.carry x.product m x.masked c, 0⟩)
        (fun c => iC c + 1) c p = (run (shape side) (iA c) (iB c) (iC c) (seedA d c) (seedB m c)).fromE₁ p ∧
      sent₂ (side := side) (fun c => ⟨bit (iA c), seedA d c, 1⟩) (fun c => ⟨bit (iB c), slots x.carry x.product m x.masked c, 0⟩)
        (fun c => iC c + 1) c p = (run (shape side) (iA c) (iB c) (iC c) (seedA d c) (seedB m c)).fromE₂ p := by
    simp only [sent₁, sent₂, carryOf, e₂' c hc]
    exact ⟨rfl, rfl⟩
  refine spec_bind (evaluator_output_spec _ _ _ _ _ hB.at₁) fun o₁ ⟨u₁, w₁⟩ => ?_
  refine spec_bind (evaluator_output_spec _ _ _ _ _ hB.at₂) fun o₂ ⟨u₂, w₂⟩ => ?_
  refine spec_bind (unslice_spec _ _ _ u₁ h0 hw (by omega)) fun v₁ ⟨l₁, y₁⟩ => ?_
  refine spec_bind (unslice_spec _ _ _ u₂ h0 hw (by omega)) fun v₂ ⟨l₂, y₂⟩ => ?_
  refine (spec_ok _).2 ⟨ll, ⟨l₁, l₂, fun c hc => ?_⟩, fun c hc => ⟨ex c hc _, fun p hp => ?_⟩⟩
  · have hv := value_sum (shape side) (by omega) (run (shape side) (iA c) (iB c) (iC c) (seedA d c) (seedB m c))
      (fun p => sent₁ (side := side) (fun c => ⟨bit (iA c), seedA d c, 1⟩)
        (fun c => ⟨bit (iB c), slots x.carry x.product m x.masked c, 0⟩) (fun c => iC c + 1) c p +
        sent₂ (side := side) (fun c => ⟨bit (iA c), seedA d c, 1⟩)
        (fun c => ⟨bit (iB c), slots x.carry x.product m x.masked c, 0⟩) (fun c => iC c + 1) c p)
      fun p _ => (congrArg₂ (· + ·) (f c hc p).1 (f c hc p).2).symm
    have ho (j) (hj : j ∈ Finset.range ((shape side).n - (shape side).b)) :=
      hB.opened c hc ((shape side).b - 3 + j) (by simp at hj; omega)
    have ej (j : ℕ) : 3 + ((shape side).b - 3 + j) = (shape side).b + j := by omega
    refine ⟨((y₁ c hc).trans (Finset.sum_congr rfl fun j hj => ?_)).trans hv.symm,
      ((y₂ c hc).trans (Finset.sum_congr rfl fun j hj => ?_)).trans hv.symm⟩
    · rw [w₁ j (by simpa using hj) c hc, (ho j hj).1, ej]
    · rw [w₂ j (by simpa using hj) c hc, (ho j hj).2, ej]
  · have := hl (p.val - 3) (by have := p.2; omega) c hc
    rw [show 3 + 0 + (p.val - 3) = p.val by omega] at this
    exact ⟨this.1.trans (f c hc p).1, this.2.trans (f c hc p).2⟩

theorem Outputs.congr {words : ℕ} {u v : List U32} {y z : ℕ → ℕ} (h : Outputs words u v y) (e : ∀ c, y c = z c) :
    Outputs words u v z := (funext e : y = z) ▸ h

theorem dealt_shape (side : Side) : Side.dealt side ⦃ r => r.val = dealtCount side ⦄ := by
  have := shape_bounds side
  unfold Side.dealt dealtCount
  step with width_shape side as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step with steps_shape side as ⟨d, ed⟩
  step as ⟨e, ee⟩
  omega
theorem dealt_bytes_spec (side : Side) (words : Usize) (h : words.val < 2 ^ 20) :
    nunatak.adder.Dealt.bytes side words ⦃ r => r.val = 8 * dealtCount side * words.val ⦄ := by
  have : dealtCount side ≤ 64 := by cases side <;> decide
  unfold nunatak.adder.Dealt.bytes
  step as ⟨a, ea⟩
  step with dealt_shape side as ⟨b, eb⟩
  have : a.val * b.val ≤ 2 ^ 23 * 64 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨c, ec⟩
  rw [ec, ea, eb]; ring

theorem adds : Adds where
  sizes side := ⟨⟨precision_shape side, width_shape side, top_shape side, steps_shape side, openings_shape side,
    dealt_shape side⟩, dealt_bytes_spec side⟩
  reads _ := ⟨rfl, rfl, rfl, rfl⟩
  slice := planes_slice_spec
  unslice := unslice_spec
  put := planes_put_spec
  take := planes_take_spec
  drawFirst := draw_first_spec
  drawSecond := draw_second_spec
  encode := dealt_encode_spec
  decode := dealt_decode_spec
  deal := deal_spec
  first := shares_first_spec
  second := shares_second_spec
  new := evaluator_new_spec
  share := evaluator_share_spec
  «open» := evaluator_open_spec
  output := evaluator_output_spec
  runs := runs_spec
  rounds := fun _ _ _ _ _ _ _ _ _ h => spec_mono (runs_spec _ _ _ _ _ _ _ _ _ _ h) fun _ hy =>
    hy.2.1.congr fun _ => design.1 _ _ _ _ _
  masks := fun _ x₁ x₂ x₃ ηA ηB _ _ _ d m h => spec_mono (runs_spec _ _ _ _ _ _ _ _ _ _ h) fun _ hy =>
    hy.2.1.congr fun c => val_of_cast
      ((value_eq 4 14 3 _ _ _ (seedA d c) (seedB m c) ⟨.inr rfl, by norm_num, by norm_num⟩).trans_lt (Nat.mod_lt _ (by norm_num)))
      (masked (x₁ c) (x₂ c) (x₃ c) (ηA c) (ηB c) (seedA d c) (seedB m c))

end Refine.Nunatak
