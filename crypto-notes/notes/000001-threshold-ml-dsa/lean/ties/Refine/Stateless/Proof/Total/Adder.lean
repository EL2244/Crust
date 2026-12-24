import Refine.Stateless.Proof.Total.AdderTop
/-! # The calls of the adder return and keep its shapes -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

variable [nunatak_stateless.Ext] {a : adder.Adder} {w : ℕ}

theorem Runs.keyed {O : Oracles} (h : Runs O) : Keyed := fun k p x hp hx =>
  spec_mono (h.prf k p x (by unfold Brief; omega) (by unfold Brief; omega)) fun _ ⟨f, e⟩ => ⟨f, 0, e⟩
/-- Every table of relations at a stage fits the proofs. -/
theorem At.rel {st : Stage} (h : At a w st) {i j : ℕ} (hi : i < 3) (hj : j < 2) :
    a.words.val ≤ 1536 ∧ RelOk a.words.val 2501 ((a.rel.val[i]!).val[j]!) :=
  ⟨h.2.1.1.words, (h.2.1.2 i hi j hj).mono h.budget⟩

theorem new_total (K : Keyed) (which : Usize) (role : adder.Role) (words : Usize) (s t : Std.Array U8 32#usize)
    (ia ib r : alloc.vec.Vec Words) (hw : words.val ≤ 1536)
    (ha : Has role 0 → Planes ia.val (PD.low (planData which.val) + PD.top (planData which.val)) words.val)
    (hb : Has role 1 → Planes ib.val (PD.low (planData which.val) + PD.top (planData which.val)) words.val)
    (hr : role ≠ .Dealer → Planes r.val (PD.low (planData which.val) + PD.top (planData which.val)) words.val) :
    adder.Adder.new which role words s t ia ib r ⦃ x => At x which.val .fresh ∧ x.role = role ∧ x.words = words ⦄ := by
  unfold adder.Adder.new
  step with zeros _ clone64 as ⟨o, eo⟩
  step with zeros _ clone64 as ⟨o1, eo1⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (K _ _ _ (by simp) (by simp)) fun s1 h1 => spec_bind (K _ _ _ (by simp) (by simp)) fun s2 h2 => ?_
  step as ⟨p, hp⟩
  refine spec_bind (room_spec _ _ dealt_le (by omega)) fun _ _ => ?_
  rw [cap_new]
  refine spec_bind (Pₘ := Rels words.val fun _ _ => 1) ?_ fun tb ht => (spec_ok _).2 ⟨⟨⟨hp, ha, hb, hr, All.nil⟩,
    ⟨⟨hw, ⟨h1, h2⟩, ⟨Nat.one_pos, le_rfl, fun x hx => ?_⟩, ⟨by simp, by simp⟩, by simp, by simp⟩, ht⟩, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩
  · simp only [core.default.DefaultArray.default, adder.Rel.Insts.CoreDefaultDefault, adder.Rel.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, spec_ok]
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> simp [RelOk, All, nats]
  · rw [List.mem_singleton.1 (show x ∈ [_] from hx)]
    exact halves_of (fun _ => by simp [eo]) fun _ => by simp [eo1]
theorem exchanges_exact (p : adder.Plan) (h : IsPlan p w) : adder.Plan.exchanges p ⦃ x => x.val = PD.E (planData w) ⦄ :=
  exchanges_at (plan_words h) (good w)
theorem receive_total {st : Stage} (h : At a w st) (x : Words) (hx : x.val.length ≤ 2 ^ 62) :
    adder.Adder.receive a x ⦃ a' => At a' w st ∧ Same a a' ⦄ := by
  obtain ⟨hb, ⟨f, r⟩, hs⟩ := h
  unfold adder.Adder.receive
  dsimp only
  split <;> exact (spec_ok _).2 ⟨⟨hb, ⟨⟨f.words, f.streams, f.wires, f.products, f.out, by simp, hx⟩, r⟩, hs⟩, rfl, rfl, rfl⟩
theorem dealt_total {st : Stage} (h : At a w st) :
    adder.Adder.dealt a ⦃ o a' => o.val.length ≤ 2 ^ 22 ∧ At a' w st ∧ Same a a' ⦄ := by
  have b := h.budget
  obtain ⟨hb, ⟨f, r⟩, hs⟩ := h
  have := f.out
  have := f.words
  unfold adder.Adder.dealt
  refine spec_bind (room_spec _ _ dealt_le (by omega)) fun _ _ => ?_
  simp only [cap_new, core.mem.swap, Std.uncurry_apply_pair]
  exact (spec_ok _).2 ⟨by omega, ⟨hb, ⟨⟨f.words, f.streams, f.wires, f.products, by simp, f.inbox⟩, r⟩, hs⟩,
    rfl, rfl, rfl⟩
theorem deal_round_total (hw : Words64) (K : Keyed) (h : At a w .fresh) (v : Std.Array U8 64#usize) :
    adder.Adder.deal_round a v ⦃ a' => At a' w (.heard 0) ∧ Same a a' ⦄ :=
  deal_round_spec hw K h v
theorem open_total (K : Keyed) (e : Usize) (he : 1 ≤ e.val) (hE : e.val ≤ PD.E (planData w)) (h : At a w (.heard (e.val - 1)))
    (v : Std.Array U8 64#usize) :
    adder.Adder.open a e v ⦃ o a' => o.val.length ≤ 2 ^ 16 ∧ At a' w (.opened e.val) ∧ Same a a' ⦄ :=
  open_spec K e he hE h v
theorem deal_products_total (hw : Words64) (e : Usize) (h : At a w (.opened e.val)) :
    adder.Adder.deal_products a e ⦃ a' => At a' w (.dealt e.val) ∧ Same a a' ⦄ :=
  deal_products_spec hw e h
theorem hear_total (hw : Words64) (e : Usize) (h : At a w (.dealt e.val)) (x : Slice U64) : adder.Adder.hear a e x ⦃ b a' =>
    Same a a' ∧ (a.role = .Dealer → b = true) ∧ if b then At a' w (.heard e.val) else a' = a ⦄ :=
  hear_spec hw e h x
theorem top_total (K : Keyed) (h : At a w (.heard (PD.E (planData w)))) (v : Std.Array U8 64#usize) :
    adder.Adder.top a v ⦃ o a' => o.val.length ≤ 2 ^ 13 ∧ At a' w .topped ∧ Same a a' ⦄ :=
  top_spec K h v
theorem hear_top_total (h : At a w .topped) (hr : a.role ≠ .Dealer) (x : Slice U64) : adder.Adder.hear_top a x ⦃ b a' =>
    Same a a' ∧ if b then At a' w .last else a' = a ⦄ :=
  hear_top_spec h hr x
theorem At.last (h : At a w .topped) : At a w .last :=
  ⟨h.1, h.2.1.mono (show 2485 ≤ 2501 by omega), h.2.2.2⟩
theorem eta_halves_total (h : At a w .last) (hr : a.role ≠ .Dealer) :
    adder.Adder.eta_halves a ⦃ o => o.val.length ≤ 2 ^ 13 ⦄ :=
  eta_halves_spec h hr
theorem eta_of_total (h : At a w .last) (hr : a.role = .Dealer) (i : Usize) (hi : i.val < 2) :
    adder.Adder.eta_of a i ⦃ o => o.val.length ≤ 2 ^ 13 ⦄ :=
  eta_of_spec h hr i hi
theorem output_total (h : At a w .last) (hr : a.role ≠ .Dealer) (x : Slice U64) : adder.Adder.output a x ⦃ o =>
    ∀ v ∈ o, v.val.length = 64 * a.words.val ∧ ∀ y ∈ v.val, y.val < 2 ^ PD.top (planData w) ⦄ :=
  output_spec h hr x

end Refine.Stateless.Total
