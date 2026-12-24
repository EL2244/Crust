import Refine.Gyre.Proof.Rounds
/-! # The layout, the factors of slots, and the nonce -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (number ones small factor const matAct nth)
variable {β θ τ sq : ℕ → Fq} {slot : ℕ → ℕ} {n m : ℕ}

/-- The places of a layout. -/
structure LayoutIs (l : circuit.Layout) (m2 u bits trits scale : ℕ) : Prop where
  (m2_bits : l.m2_bits.val = m2) (u_bits : l.u_bits.val = u) (bits_eq : l.bits.val = bits) (trits_eq : l.trits.val = trits)
  (trit_at : l.trit_at.val = bits + 3) (trit_mask_at : l.trit_mask_at.val = bits + 3 + trits) (scale_at : l.scale_at.val = scale)
  (slot_mask_at : l.slot_mask_at.val = scale + 2830) (group_at : l.group_at.val = scale + 8490)
theorem form_eq (a b : circuit.Form) : circuit.Form.Insts.CoreCmpPartialEqForm.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [circuit.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, circuit.Form.read_discriminant]
theorem layout_short : circuit.layout .Short ⦃ l => LayoutIs l 72770 74306 80450 5635 91723 ⦄ := by
  unfold circuit.layout
  have := N1_val; have := N2_val
  refine spec_bind (form_eq _ _) fun b hb => ?_
  rw [if_pos (hb.2 rfl)]
  step*
  constructor <;> scalar_tac
theorem layout_wide : circuit.layout .Wide ⦃ l => LayoutIs l 84290 104258 110402 0 110405 ⦄ := by
  unfold circuit.layout
  have := N1_val; have := N2_val
  refine spec_bind (form_eq _ _) fun b hb => ?_
  rw [if_neg (mt hb.1 nofun)]
  step*
  constructor <;> scalar_tac
theorem const_eq (k : ℤ) : (const k : Fq) = k := by simp [const]

theorem slot_factors_spec {l : circuit.Layout} {tape bits square : Slice U32} {k : ℕ} (ht : Reads tape.val n τ)
    (hb : Reads bits.val m β) (hm : 65090 ≤ m) (hs : Has square.val k sq) (hn : n < 2 ^ 20) (h1 : l.scale_at.val + 2830 ≤ n)
    (h2 : l.slot_mask_at.val + 5660 ≤ n) (h3 : l.trit_at.val + k ≤ n) :
    circuit.slot_factors l tape bits square ⦃ r => Gates r (5660 + k) fun i =>
      if i < 5660 then (τ (l.scale_at.val + i / 2), factor β i, τ (l.slot_mask_at.val + i))
      else (τ (l.trit_at.val + (i - 5660)), sq (i - 5660), 0) ⦄ := by
  unfold circuit.slot_factors circuit.slot_factors_loop0 circuit.slot_factors_loop1
  have hl : (Slice.len square).val = k := hs.1
  generalize hG : (fun i => if i < 5660 then (τ (l.scale_at.val + i / 2), factor β i, τ (l.slot_mask_at.val + i))
      else (τ (l.trit_at.val + (i - 5660)), sq (i - 5660), (0 : Fq))) = G
  have G1 (i) (hi : i < 5660) : G i = (τ (l.scale_at.val + i / 2), factor β i, τ (l.slot_mask_at.val + i)) := hG ▸ if_pos hi
  have G2 (i) : G (5660 + i) = (τ (l.trit_at.val + i), sq i, 0) := by
    rw [← hG]; simp only [Nat.add_sub_cancel_left]; exact if_neg (by omega)
  step as ⟨i, _⟩; step as ⟨i1, _⟩; step as ⟨i3, _⟩
  refine spec_bind (round_room i3 G) fun r hr => ?_
  step as ⟨i4, e4⟩
  refine spec_bind (index_loop _ (fun j (s : circuit.Round) => Gates s (2 * j) G)
    (fun s : circuit.Layout × circuit.Round => s.1 = l ∧ Gates s.2 5660 G) _ _ _ (by simp) hr ?_ ?_) ?_
  · intro j it it' s hj e hs
    simp only [circuit.slot_factors_loop0.body, e, bind_tc_ok]
    step as ⟨a1, ea1⟩; step as ⟨a2, ea2⟩
    refine spec_bind (ones_spec hb (k := 23 * j.val + 13) (by omega) (by decide) (by show _ + 10 ≤ _; omega)) fun top htop => ?_
    step as ⟨a3, ea3⟩
    refine spec_bind (ones_spec hb ea3 (by decide) (by show _ + 13 ≤ _; omega)) fun low hlow => ?_
    step as ⟨a4, ea4⟩
    refine spec_bind (read_slice ht ea4 (by omega)) fun x hx => spec_bind (add_is (is_nat 296#u32 296 rfl (by decide)) htop) fun y hy => ?_
    step as ⟨a6, ea6⟩; step as ⟨a7, ea7⟩
    have g0 := G1 (2 * j.val) (by omega); have g1 := G1 (2 * j.val + 1) (by omega)
    rw [show 2 * j.val / 2 = j.val by omega] at g0
    rw [show (2 * j.val + 1) / 2 = j.val by omega] at g1
    refine spec_bind (read_slice ht (k := l.slot_mask_at.val + 2 * j.val) (by omega) (by omega)) fun z hz =>
      spec_bind (round_push hs (g0 ▸ hx) (g0 ▸ hy.of_eq ?_) (g0 ▸ hz) (by omega)) fun r1 hr1 => ?_
    · rw [factor, if_pos (by omega), show 2 * j.val / 2 = j.val by omega, const_eq, add_comm]; rfl
    step as ⟨a9, ea9⟩
    refine spec_bind (read_slice ht ea9 (by omega)) fun x hx => spec_bind (add_is (is_nat 941794#u32 941794 rfl (by decide)) htop)
      fun y hy => spec_bind (sub_is hy hlow) fun y' hy' => ?_
    step as ⟨b3, eb3⟩; step as ⟨b4, eb4⟩; step as ⟨b5, eb5⟩
    refine spec_bind (read_slice ht (k := l.slot_mask_at.val + (2 * j.val + 1)) (by omega) (by omega)) fun z hz =>
      spec_bind (round_push hr1 (g1 ▸ hx) (g1 ▸ hy'.of_eq ?_) (g1 ▸ hz) (by omega)) fun r2 hr2 => (spec_ok _).2 ⟨_, rfl, hr2⟩
    rw [factor, if_neg (by omega), show (2 * j.val + 1) / 2 = j.val by omega, const_eq, const_eq]
    show 941794 + ones β _ 10 - ones β _ 13 = _
    push_cast; ring
  · intro it it' s e hs
    simp only [circuit.slot_factors_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [e4] at hs⟩
  rintro ⟨l', r1⟩ ⟨h0, hr1⟩
  obtain rfl : l = l' := h0.symm
  refine index_loop _ (fun j (s : circuit.Round) => Gates s (5660 + j) G) _ _ _ _ (by simp) hr1 ?_ ?_
  · intro j it it' s hj e hs'
    simp only [circuit.slot_factors_loop1.body, e, bind_tc_ok]
    step as ⟨a1, ea1⟩
    exact spec_bind (read_slice ht ea1 (by omega)) fun x hx => spec_bind (read_slice hs.reads rfl (by omega)) fun y hy =>
      spec_bind (round_push hs' (G2 _ ▸ hx) (G2 _ ▸ hy) (G2 _ ▸ is_zero) (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
  · intro it it' s e hs'
    simp only [circuit.slot_factors_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ hs'⟩

/-- The kept slots. -/
abbrev Kept (v : alloc.vec.Vec Usize) (slot : ℕ → ℕ) : Prop :=
  ∃ L, Rust.nats v.val = L ∧ 2816 ≤ L.length ∧ ∀ c < 2816, L.getD c 0 = 23 * slot c ∧ slot c < 2830
theorem is_centre : Is circuit.CENTRE (const 523776) :=
  (is_nat _ 523776 (by unfold circuit.CENTRE; rfl) (by decide)).of_eq (by rw [const_eq]; rfl)
theorem is_shift : Is circuit.SHIFT (const 261880) :=
  (is_nat _ 261880 (by unfold circuit.SHIFT; rfl) (by decide)).of_eq (by rw [const_eq]; rfl)
variable {s : circuit.Attempt} {a : mldsa.ring.Matrix}
def maskAt (β θ : ℕ → Fq) (c : ℕ) : Fq := small θ c + 9 • number β (65090 + 6 * c) 6 - const 284
theorem nonce_spec (ha : Shaped a) (hb : Reads s.bits.val 80450 β) (ht : Reads s.trits.val 5632 θ) (hk : Kept s.kept slot)
    (h2 : s.at.m2_bits.val = 72770) (hu : s.at.u_bits.val = 74306) : circuit.Attempt.nonce s a ⦃ s' => ∃ xi m x,
      s' = { s with ready := { s.ready with xi := xi, m := m, x := x } } ∧ Has xi.val 1280 (fun c => number β (23 * slot c) 23) ∧
      Has m.val 1280 (maskAt β θ) ∧ Has x.val 1536 fun c => 16 • (nth (matAct (matrixOf a) fun c : Fin (5 * 256) =>
        number β (23 * slot c + 3) 20 - const 523776 - maskAt β θ c) c + (small θ (1280 + c) + 9 • β (72770 + c) - const 5) +
        const 261880) + number β (74306 + 4 * c) 4 ⦄ := by
  unfold circuit.Attempt.nonce circuit.Attempt.nonce_loop0 circuit.Attempt.nonce_loop1
  have := N1_val; have := N2_val
  step as ⟨v1, e1⟩; step as ⟨v2, e2⟩; step as ⟨v3, e3⟩
  refine spec_bind (index_loop _ (fun k (y : field.Shares × field.Shares × field.Shares) =>
    Has y.1.val k (fun c => number β (23 * slot c) 23) ∧ Has y.2.1.val k (maskAt β θ) ∧
      Has y.2.2.val k fun c => number β (23 * slot c + 3) 20 - const 523776 - maskAt β θ c)
    (fun y => Has y.1.val 1280 (fun c => number β (23 * slot c) 23) ∧ Has y.2.1.val 1280 (maskAt β θ) ∧
      Has y.2.2.val 1280 fun c => number β (23 * slot c + 3) 20 - const 523776 - maskAt β θ c) _ _ _ (by simp)
    ⟨e1 ▸ has_nil, e2 ▸ has_nil, e3 ▸ has_nil⟩ ?_ ?_) ?_
  · rintro c it it' ⟨xi, m, y⟩ hc e ⟨p1, p2, p3⟩
    simp only [circuit.Attempt.nonce_loop0.body, e, bind_tc_ok]
    refine spec_bind (small_spec ht.deref rfl (by omega)) fun _ a1 => ?_
    step as ⟨i1, _⟩; step as ⟨i2, _⟩; step as ⟨i3, _⟩
    refine spec_bind (number_spec hb.deref (k := 65090 + 6 * c.val) (by omega) (by decide) (by show _ + 6 ≤ _; omega)) fun _ a2 =>
      spec_bind (mul_is (is_nat 9#u32 9 rfl (by decide)) a2) fun _ a3 => spec_bind (add_is a1 a3) fun _ a4 =>
      spec_bind (sub_is a4 (is_nat 284#u32 284 rfl (by decide))) fun mask a5 => ?_
    replace a5 : Is mask (maskAt β θ c.val) := a5.of_eq (by rw [maskAt, const_eq, nsmul_eq_mul]; rfl)
    refine spec_bind (kept_spec hk rfl (by omega)) fun p hp =>
      spec_bind (number_spec hb.deref hp.1 (by decide) (by have := hp.2; show _ + 23 ≤ _; omega)) fun _ a6 =>
      spec_bind (push_has p1 a6 (by omega)) fun _ q1 => spec_bind (push_has p2 a5 (by omega)) fun _ q2 =>
      spec_bind (kept_spec hk rfl (by omega)) fun p' hp' => ?_
    have := hp'.1; have := hp'.2
    step as ⟨i10, _⟩
    exact spec_bind (number_spec hb.deref (k := 23 * slot c.val + 3) (by omega) (by decide) (by show _ + 20 ≤ _; omega)) fun _ a7 =>
      spec_bind (sub_is a7 is_centre) fun _ a8 => spec_bind (sub_is a8 a5) fun _ a9 => spec_bind (push_has p3 a9 (by omega))
      fun _ q3 => (spec_ok _).2 ⟨_, rfl, q1, q2, q3⟩
  · rintro it it' ⟨xi, m, y⟩ e h
    simp only [circuit.Attempt.nonce_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, N1_val ▸ h⟩
  rintro ⟨xi, m, y⟩ ⟨p1, p2, p3⟩
  refine spec_bind (apply_spec ha p3.reads.deref) fun w hw => ?_
  generalize nth (matAct (S := Fq) (matrixOf a) _) = W at hw ⊢
  step as ⟨v4, e4⟩
  refine spec_bind (index_loop _ (fun k (y : field.Shares × field.Shares) => y.1 = w ∧ Has y.2.val k fun c =>
      16 • (W c + (small θ (1280 + c) + 9 • β (72770 + c) - const 5) + const 261880) + number β (74306 + 4 * c) 4)
    (fun y : circuit.Layout × field.Shares => y.1 = s.at ∧ Has y.2.val 1536 fun c =>
      16 • (W c + (small θ (1280 + c) + 9 • β (72770 + c) - const 5) + const 261880) + number β (74306 + 4 * c) 4) _ _ _ (by simp)
    ⟨rfl, e4 ▸ has_nil⟩ ?_ ?_) ?_
  · rintro c it it' ⟨_, x⟩ hc e ⟨rfl, p⟩
    simp only [circuit.Attempt.nonce_loop1.body, e, bind_tc_ok]
    step as ⟨i, _⟩
    refine spec_bind (small_spec ht.deref (k := 1280 + c.val) (by omega) (by omega)) fun _ a1 => ?_
    step as ⟨i2, _⟩
    refine spec_bind (read_vec hb (k := 72770 + c.val) (by omega) (by omega)) fun _ a2 =>
      spec_bind (mul_is (is_nat 9#u32 9 rfl (by decide)) a2) fun _ a3 => spec_bind (add_is a1 a3) fun _ a4 =>
      spec_bind (sub_is a4 (is_nat 5#u32 5 rfl (by decide))) fun _ a5 => ?_
    step as ⟨i6, _⟩; step as ⟨i7, _⟩
    refine spec_bind (number_spec hb.deref (k := 74306 + 4 * c.val) (by omega) (by decide) (by show _ + 4 ≤ _; omega)) fun _ a6 =>
      spec_bind (read_vec hw.reads rfl (by omega)) fun _ a7 => spec_bind (add_is a7 a5) fun _ a8 => spec_bind (add_is a8 is_shift)
      fun _ a9 => spec_bind (mul_is (is_nat 16#u32 16 rfl (by decide)) a9) fun _ b1 => spec_bind (add_is b1 a6) fun _ b2 =>
      spec_bind (push_has p (b2.of_eq ?_) (by omega)) fun _ q => (spec_ok _).2 ⟨_, rfl, rfl, q⟩
    rw [nsmul_eq_mul, nsmul_eq_mul, const_eq 5]; rfl
  · rintro it it' ⟨_, x⟩ e ⟨-, h⟩
    simp only [circuit.Attempt.nonce_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, N2_val ▸ h⟩
  rintro ⟨_, x⟩ ⟨rfl, h⟩
  exact (spec_ok _).2 ⟨xi, m, x, rfl, p1, p2, h⟩
theorem wide_nonce_spec (ha : Shaped a) (hb : Reads s.bits.val 110402 β) (hk : Kept s.kept slot)
    (h2 : s.at.m2_bits.val = 84290) (hu : s.at.u_bits.val = 104258) : circuit.Attempt.wide_nonce s a ⦃ s' => ∃ xi m m2 x,
      s' = { s with ready := { s.ready with xi := xi, m := m, m2 := m2, x := x } } ∧
      Has xi.val 1280 (fun c => number β (23 * slot c) 23) ∧ Has m.val 1280 (fun c => number β (65090 + 15 * c) 15) ∧
      Has m2.val 1536 (fun c => number β (84290 + 13 * c) 13) ∧ Has x.val 1536 fun c => 16 • (nth (matAct (matrixOf a)
        fun c : Fin (5 * 256) => number β (23 * slot c + 3) 20 - const 523776) c + const 261880) + number β (104258 + 4 * c) 4 ⦄ := by
  unfold circuit.Attempt.wide_nonce circuit.Attempt.wide_nonce_loop0 circuit.Attempt.wide_nonce_loop1
  have := N1_val; have := N2_val
  step as ⟨v1, e1⟩; step as ⟨v2, e2⟩; step as ⟨v3, e3⟩
  refine spec_bind (index_loop _ (fun k (y : field.Shares × field.Shares × field.Shares) =>
    Has y.1.val k (fun c => number β (23 * slot c) 23) ∧ Has y.2.1.val k (fun c => number β (65090 + 15 * c) 15) ∧
      Has y.2.2.val k fun c => number β (23 * slot c + 3) 20 - const 523776)
    (fun y => Has y.1.val 1280 (fun c => number β (23 * slot c) 23) ∧ Has y.2.1.val 1280 (fun c => number β (65090 + 15 * c) 15) ∧
      Has y.2.2.val 1280 fun c => number β (23 * slot c + 3) 20 - const 523776) _ _ _ (by simp)
    ⟨e1 ▸ has_nil, e2 ▸ has_nil, e3 ▸ has_nil⟩ ?_ ?_) ?_
  · rintro c it it' ⟨xi, m, y⟩ hc e ⟨p1, p2, p3⟩
    simp only [circuit.Attempt.wide_nonce_loop0.body, e, bind_tc_ok]
    refine spec_bind (kept_spec hk rfl (by omega)) fun p hp =>
      spec_bind (number_spec hb.deref hp.1 (by decide) (by have := hp.2; show _ + 23 ≤ _; omega)) fun _ a6 =>
      spec_bind (push_has p1 a6 (by omega)) fun _ q1 => ?_
    step as ⟨i1, _⟩; step as ⟨i2, _⟩; step as ⟨i3, _⟩
    refine spec_bind (number_spec hb.deref (k := 65090 + 15 * c.val) (by omega) (by decide) (by show _ + 15 ≤ _; omega)) fun _ a2 =>
      spec_bind (push_has p2 a2 (by omega)) fun _ q2 => spec_bind (kept_spec hk rfl (by omega)) fun p' hp' => ?_
    have := hp'.1; have := hp'.2
    step as ⟨i10, _⟩
    exact spec_bind (number_spec hb.deref (k := 23 * slot c.val + 3) (by omega) (by decide) (by show _ + 20 ≤ _; omega)) fun _ a7 =>
      spec_bind (sub_is a7 is_centre) fun _ a8 => spec_bind (push_has p3 a8 (by omega)) fun _ q3 => (spec_ok _).2 ⟨_, rfl, q1, q2, q3⟩
  · rintro it it' ⟨xi, m, y⟩ e h
    simp only [circuit.Attempt.wide_nonce_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, N1_val ▸ h⟩
  rintro ⟨xi, m, y⟩ ⟨p1, p2, p3⟩
  refine spec_bind (apply_spec ha p3.reads.deref) fun w hw => ?_
  generalize nth (matAct (S := Fq) (matrixOf a) _) = W at hw ⊢
  step as ⟨v4, e4⟩; step as ⟨v5, e5⟩
  refine spec_bind (index_loop _ (fun k (y : field.Shares × field.Shares × field.Shares) => y.1 = w ∧
      Has y.2.1.val k (fun c => number β (84290 + 13 * c) 13) ∧ Has y.2.2.val k fun c => 16 • (W c + const 261880) + number β (104258 + 4 * c) 4)
    (fun y : circuit.Layout × field.Shares × field.Shares => y.1 = s.at ∧ Has y.2.1.val 1536 (fun c => number β (84290 + 13 * c) 13) ∧
      Has y.2.2.val 1536 fun c => 16 • (W c + const 261880) + number β (104258 + 4 * c) 4) _ _ _ (by simp)
    ⟨rfl, e4 ▸ has_nil, e5 ▸ has_nil⟩ ?_ ?_) ?_
  · rintro c it it' ⟨_, m2, x⟩ hc e ⟨rfl, p, p'⟩
    simp only [circuit.Attempt.wide_nonce_loop1.body, e, bind_tc_ok]
    step as ⟨i, _⟩; step as ⟨i1, _⟩
    refine spec_bind (number_spec hb.deref (k := 84290 + 13 * c.val) (by omega) (by decide) (by show _ + 13 ≤ _; omega)) fun _ a1 =>
      spec_bind (push_has p a1 (by omega)) fun _ q => spec_bind (read_vec hw.reads rfl (by omega)) fun _ a7 =>
      spec_bind (add_is a7 is_shift) fun _ a9 => spec_bind (mul_is (is_nat 16#u32 16 rfl (by decide)) a9) fun _ b1 => ?_
    step as ⟨i6, _⟩; step as ⟨i7, _⟩
    refine spec_bind (number_spec hb.deref (k := 104258 + 4 * c.val) (by omega) (by decide) (by show _ + 4 ≤ _; omega)) fun _ a6 =>
      spec_bind (add_is b1 a6) fun _ b2 => spec_bind (push_has p' (b2.of_eq ?_) (by omega)) fun _ q' => (spec_ok _).2 ⟨_, rfl, rfl, q, q'⟩
    rw [nsmul_eq_mul]; rfl
  · rintro it it' ⟨_, m2, x⟩ e ⟨-, h⟩
    simp only [circuit.Attempt.wide_nonce_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, N2_val ▸ h⟩
  rintro ⟨_, m2, x⟩ ⟨rfl, h, h'⟩
  exact (spec_ok _).2 ⟨xi, m, m2, x, rfl, p1, p2, h, h'⟩
end Refine.Gyre
