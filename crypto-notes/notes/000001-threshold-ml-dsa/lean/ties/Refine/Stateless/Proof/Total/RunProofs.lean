import Refine.Stateless.Proof.Total.RunInv
import Refine.Stateless.Proof.Verdict
import Refine.Stateless.Proof.RoundsSets
/-! # The rounds of the proofs return -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H IsTag RustTag vec_read vec_write zeros clone64)

variable [nunatak_stateless.Ext]
/-- The calls on links return. -/
structure Links : Prop where
  eta : ∀ k v (d : Slice U8), d.val.length < 2 ^ 30 → link.eta_mac k v d ⦃ _ => True ⦄
  encrypt : ∀ k n v i l (m : Slice U8), m.val.length < 2 ^ 29 →
    link.encrypt_named k n v i l m ⦃ y => y.val.length ≤ m.val.length + 96 ⦄
  next : ∀ v s, link.next_view v s ⦃ _ => True ⦄
/-- The premises of the claims on one party. -/
structure Ctx (O : Oracles) (T : Streams) (K : Keys) (e : Party) (k : keys.Keys) : Prop where
  (W : Words64) (R : Runs O) (D : Draws T) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (L : Links)
variable {O : Oracles} {T : Streams} {K : Keys} {e : Party} {k : keys.Keys} {w : ℕ} {g : Index → Vec 5 (ZMod 8)}
  {r : party.Run} {st : Stage}

omit [nunatak_stateless.Ext] in
theorem party_at (f : Firm O K e w g r) (i : Usize) (h : i.val < 3) : Array.index_usize r.parties i ⦃ x => x.val < 4 ⦄ :=
  spec_mono (at_bang r.parties i h) fun _ e => e ▸ f.party _ h
omit [nunatak_stateless.Ext] in
theorem other_ret (f : Firm O K e w g r) : party.Run.other r ⦃ x o => x.val < 4 ∧
    o = if r.role = .First then 2#usize else 1#usize ⦄ := by
  unfold party.Run.other
  rw [role_eq, bind_tc_ok]
  split <;> rename_i c
  · step with party_at f as ⟨x, h⟩
    exact ⟨h, by rw [if_pos (of_decide_eq_true c)]⟩
  · step with party_at f as ⟨x, h⟩
    exact ⟨h, by rw [if_neg (by simpa using c)]⟩
theorem rel_at (h : Geared w r st) (i : Usize) (hi : i.val < 3) {β : Type} {P : β → Prop} (j : Usize) (hj : j.val < 2)
    {f : adder.Rel → Result β} (hf : ∀ y, RelOk r.words.val 2501 y → f y ⦃ P ⦄) :
    (Array.index_usize r.adder.rel i >>= fun a => Array.index_usize a j >>= f) ⦃ P ⦄ :=
  spec_bind (at_bang _ i hi) fun a ea => spec_bind (at_bang a j hj) fun y ey =>
    hf y (by rw [ey, ea, ← h.2.2]; exact (h.1.rel hi hj).2)
omit [nunatak_stateless.Ext] in
theorem plan_top (h : Geared w r st) (f : Firm O K e w g r) : r.adder.plan.top.val = PD.top (planData w) ∧
    r.adder.plan.top.val ≤ 4 := by
  have p : IsPlan r.adder.plan w := h.1.1.plan
  have e : r.adder.plan.top.val = PD.top (planData w) := by rw [PD.top, ← p]
  have := f.size.2.2
  exact ⟨e, by rw [e, this]; split <;> omega⟩
omit [nunatak_stateless.Ext] in
theorem coins_len : check.COINS_LEN ⦃ n => n.val = 224 ⦄ := by
  unfold check.COINS_LEN check.COINS check.COIN_BYTES check.FIRST_COIN_BYTES nunatak.params.LEVELS
  step*
omit [nunatak_stateless.Ext] in
theorem which_lt : adder.DEALER.val < 3 ∧ adder.FIRST.val < 3 ∧ adder.SECOND.val < 3 := by
  unfold adder.DEALER adder.FIRST adder.SECOND; decide
theorem Geared.put {a : adder.Adder} {st' : Stage} (h : Geared w r st) (ha : At a w st') (s : Same r.adder a) :
    Geared w { r with adder := a } st' := ⟨ha, s.2.1.trans h.2.1, s.2.2.trans h.2.2⟩

theorem receive_dealt_ret (h : Geared w r st) (x : Slice U8) : party.Run.receive_dealt r x ⦃ _ r' =>
    ∃ a, r' = { r with adder := a } ∧ Geared w r' st ⦄ := by
  have := x.property
  have := usize_small
  unfold party.Run.receive_dealt
  step with words_of_ret as ⟨y, hy⟩
  refine tried (fun v ev => ?_) fun a _ => by
    simp only [passes, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  have := hy v ev
  step with receive_total h.1 v (by omega) as ⟨a, ha, s⟩
  split <;> exact (spec_ok _).2 ⟨a, rfl, h.put ha s⟩
theorem open_bytes_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (i : Usize) (h1 : 1 ≤ i.val) (hE : i.val ≤ r.exchanges.val)
    (h : Geared w r (.heard (i.val - 1))) : party.Run.open_bytes r i ⦃ o r' =>
      o.val.length ≤ 2 ^ 19 ∧ ∃ a, r' = { r with adder := a } ∧ Geared w r' (.opened i.val) ⦄ := by
  unfold party.Run.open_bytes
  step with open_total (Runs.keyed C.R) i h1 (f.ex ▸ hE) h.1 as ⟨v, a, lv, ha, s⟩
  step with plane_bytes_ret v 0#usize (by omega) (by simp) as ⟨o, lo⟩
  exact ⟨by omega, a, rfl, h.put ha s⟩
theorem put_set_hash_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (hr : r.role ≠ .Dealer) (out : Buf)
    (h : out.val.length < 2 ^ 30) : party.Run.put_set_hash r k out ⦃ o => o.val.length ≤ out.val.length + 64 ⦄ := by
  have := usize_big
  obtain ⟨d, ed, -⟩ := Round.put_set_hash_eq C.R C.D C.hk (f.begun hr 0 0) f.fits out
  rw [ed]
  split
  · exact spec_mono (extend_spec _ _ (by simp; omega)) fun o eo => by simp [eo]
  · exact (spec_ok _).2 (by omega)
theorem proof_round_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (hr : r.role ≠ .Dealer)
    (h : Geared w r (.heard r.exchanges.val)) :
    party.Run.proof_round r k ⦃ y r' => ∃ a, r' = { r with adder := a, top_view := r.view } ∧
      Geared w r' .topped ∧ ∀ o, y = .Ok o → o.1.val.length < 2 ^ 21 ∧ o.2.val.length < 2 ^ 21 ⦄ := by
  have := usize_big
  have wh := which_lt
  unfold party.Run.proof_round party.place
  step with party_at f as ⟨e1, h1⟩
  step with party_at f as ⟨e2, h2⟩
  rw [role_eq, bind_tc_ok]
  step with top_total (Runs.keyed C.R) (f.ex ▸ h.1) as ⟨v, a, lv, ha, s⟩
  step with plane_bytes_ret v 0#usize (by omega) (by simp) as ⟨top, lt⟩
  refine spec_bind (Pₘ := fun _ => True) (by unfold adder.role_place; split <;> simp) fun i _ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (evaluator_view_ret C.R _ _ _ _ (by simp at *; omega)) fun pv _ => ?_
  refine spec_bind (Pₘ := fun x => x.val < 3) (by split <;> simp [wh]) fun which hw => ?_
  refine spec_bind (Pₘ := fun _ => True) (by split <;> step) fun k1 _ => ?_
  refine spec_bind (Pₘ := fun _ => True) (by split <;> step) fun k2 _ => ?_
  have G := h.put ha s
  refine rel_at G which hw 0#usize (by simp) fun y hy => rel_at G which hw 1#usize (by simp) fun y' hy' => ?_
  step with prove_total C.D y y' f.items.2.2 hy hy' as ⟨p, hp⟩
  refine tried (fun u eu => ?_) fun b _ => by
    simp only [passes, bind_tc_ok]; exact (spec_ok _).2 ⟨a, rfl, G, by simp⟩
  obtain ⟨l1, l2⟩ := hp u eu
  step as ⟨n, en⟩
  refine spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity])) fun o0 e0 => ?_
  simp only [alloc.vec.Vec.with_capacity] at e0
  refine spec_bind (extend_spec _ _ (by simp [e0] at *; omega)) fun o1 e1 => ?_
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o2 e2 => ?_
  refine spec_bind (extend_spec _ _ (by simp [e2] at *; omega)) fun o3 e3 => ?_
  refine spec_bind (put_set_hash_ret C (r := { r with adder := a, top_view := r.view }) (f.move (by constructor <;> rfl)) hr o3
    (by simp [e3, e2] at *; omega)) fun o4 e4 => ?_
  refine (spec_ok _).2 ⟨a, rfl, G, ?_⟩
  rintro _ ⟨⟩
  simp [e0, e1, e3, e2] at *
  omega
theorem hear_other_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (hr : r.role ≠ .Dealer) (h : Geared w r .topped) (x : Slice U8) :
    party.Run.hear_other r k x ⦃ y r' => y = .Ok () → ∃ a p c v,
      r' = { r with adder := a, other_pair := p, other_coins := c, other_view := v } ∧ Geared w r' .last ∧
        c.val.length ≤ 2 ^ 10 ⦄ := by
  have := usize_big
  have wh := which_lt
  have := f.items.2.2
  have := (plan_top h f).2
  have tw : r.adder.plan.top.val * r.words.val ≤ 4 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  unfold party.Run.hear_other adder.Adder.impl.plan
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  refine spec_bind (Pₘ := fun x => x.val < 3) (by unfold party.proof_of; split <;> simp [wh]) fun which hw => ?_
  step as ⟨n, en⟩
  step with read_words_ret x 0#usize n (by omega) as ⟨y, p, hy⟩
  refine tried (fun v ev => ?_) fun b _ => by simp [passes]
  obtain ⟨lv, lx⟩ := hy v ev
  step as ⟨m, em⟩
  step as ⟨m', em'⟩
  step with read_ret as ⟨y', p', _⟩
  refine tried (fun lev _ => ?_) fun b _ => by simp [passes]
  step with hear_top_total h.1 (h.2.1 ▸ hr) as ⟨b, a, s, ha⟩
  split
  swap
  · simp
  rename_i c
  rw [if_pos c] at ha
  have G := h.put ha s
  simp only [cap_new]
  step with words_bytes_ret v.deref (alloc.vec.Vec.new U8) (by simp; omega) as ⟨top, lt⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (evaluator_view_ret C.R _ _ _ _ (by simp at *; omega)) fun ov _ => ?_
  step with party_at f o o3 as ⟨i4, h4⟩
  step as ⟨k1⟩
  refine rel_at G which hw 1#usize (by simp) fun z hz => ?_
  step with second_total C.D z f.items.2.2 hz as ⟨u, hu⟩
  refine tried (fun ⟨pair, coins⟩ eu => ?_) fun b _ => by simp [passes]
  exact (spec_ok _).2 fun _ => ⟨a, pair, coins, ov, rfl, G, hu _ eu⟩
theorem hear_dealer_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (h : Geared w r st) (x : Slice U8) (p : Usize) :
    party.Run.hear_dealer r k x p ⦃ y r' _ => y = .Ok () → ∃ q c,
      r' = { r with dealer_pair := q, dealer_coins := c } ∧ c.val.length ≤ 2 ^ 10 ⦄ := by
  have wh := which_lt
  unfold party.Run.hear_dealer
  step with party_at f as ⟨e1, h1⟩
  step with party_at f as ⟨e2, h2⟩
  step with dealer_view_ret C.R as ⟨dv⟩
  rw [role_eq, bind_tc_ok]
  split
  · step with coins_len as ⟨n, en⟩
    step with read_ret as ⟨y, p', hy⟩
    refine tried (fun v ev => ?_) fun b _ => by simp [passes]
    step with to_vec8 as ⟨c, ec⟩
    refine rel_at h _ wh.1 0#usize (by simp) fun z hz => ?_
    step as ⟨k1⟩
    step with first_total C.D z f.items.2.2 hz as ⟨u⟩
    refine tried (fun q _ => ?_) fun b _ => by simp [passes]
    exact (spec_ok _).2 fun _ => ⟨q, c, rfl, by rw [ec, (hy v ev).1, en]; norm_num⟩
  · refine rel_at h _ wh.1 1#usize (by simp) fun z hz => ?_
    step with levels_bytes_total z f.items.2.2 hz as ⟨n, _⟩
    step with read_ret as ⟨y, p', _⟩
    refine tried (fun v ev => ?_) fun b _ => by simp [passes]
    refine rel_at h _ wh.1 1#usize (by simp) fun z' hz' => ?_
    step as ⟨k1⟩
    step with second_total C.D z' f.items.2.2 hz' as ⟨u, hu⟩
    refine tried (fun ⟨pair, coins⟩ eu => ?_) fun b _ => by simp [passes]
    exact (spec_ok _).2 fun _ => ⟨pair, coins, rfl, hu _ eu⟩
theorem read_verdict_ret (x : Slice U8) : party.read_verdict x ⦃ _ => True ⦄ := by
  unfold party.read_verdict check.FIELD_BYTES
  step as ⟨n⟩
  step with read_ret as ⟨y, p, _⟩
  refine tried (fun v _ => ?_) fun b _ => by simp [passes]
  step with pair_from_total as ⟨u⟩
  refine tried (fun q _ => ?_) fun b _ => by simp [passes]
  step with read_view_ret as ⟨z⟩
  refine tried (fun q _ => ?_) fun b _ => by simp [passes]
  dsimp only
  split <;> simp
theorem verdicts_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (c : Coins r) (p : Std.Array Buf 3#usize) :
    party.Run.verdicts r k p ⦃ _ r' => r' = r ⦄ := by
  obtain ⟨c1, c2⟩ := c
  unfold party.Run.verdicts
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  step as ⟨v⟩
  step with read_verdict_ret as ⟨y⟩
  refine tried (fun ⟨pair, hash⟩ _ => ?_) fun b _ => by simp [passes]
  refine spec_bind (Pₘ := fun _ => True) ?_ fun b1 _ => ?_
  · unfold party.Run.other_proof_fails
    refine spec_bind (verdict_hash_ret C.R _ _ _ (by simp; omega)) fun _ _ => spec_bind (differs_spec _ _) fun _ _ => ?_
    exact spec_bind (misses_spec _ _ _ _) fun _ _ => (spec_ok _).2 trivial
  step as ⟨v'⟩
  step with read_verdict_ret as ⟨y'⟩
  refine tried (fun ⟨pair', hash'⟩ _ => ?_) fun b _ => by simp [passes]
  refine spec_bind (Pₘ := fun _ => True) ?_ fun b2 _ => ?_
  · unfold party.Run.dealer_proof_fails
    refine spec_bind (coins_used_ret C.R _ _ (by simp; omega)) fun _ _ => spec_bind (differs_spec _ _) fun _ _ => ?_
    simp only [bind_tc_ok, role_eq]
    split <;> exact spec_bind (misses_spec _ _ _ _) fun _ _ => (spec_ok _).2 trivial
  simp only [lift, bind_tc_ok, ct.open]
  split <;> simp
theorem unmask_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (hr : r.role ≠ .Dealer) (h : Geared w r .last) (x : Slice U8) :
    party.Run.unmask r k x ⦃ y r' => r' = r ∧ ∀ v, y = .Ok v → v.val.length = 64 * r.words.val ∧
      ∀ z ∈ v.val, z.val < if (listing r.session).attempts then 16 else 8 ⦄ := by
  have := usize_big
  have := f.items.2.2
  have := (plan_top h f).2
  have tw : r.adder.plan.top.val * r.words.val ≤ 4 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  unfold party.Run.unmask adder.Adder.impl.plan
  step with other_ret f as ⟨s0, o, s4, _⟩
  step as ⟨n, en⟩
  step as ⟨m, em⟩
  step with read_ret as ⟨y, p, hy⟩
  refine tried (fun v ev => ?_) fun b _ => by simp [passes]
  step with read_key_ret as ⟨y', p'⟩
  refine tried (fun t _ => ?_) fun b _ => by simp [passes]
  dsimp only
  split
  · simp
  step as ⟨k1⟩
  refine spec_bind (C.L.eta _ _ _ (by rw [(hy v ev).1]; omega)) fun mc _ => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨b⟩
  split
  swap
  · simp
  step with words_of_ret as ⟨u, _⟩
  refine tried (fun ws _ => ?_) fun b _ => by simp [passes]
  step with output_total h.1 (h.2.1 ▸ hr) as ⟨z, hz⟩
  cases z with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, passes]
  | some z =>
    obtain ⟨l, b⟩ := hz z rfl
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ct.open_slice]
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    rintro _ ⟨⟩
    refine ⟨by rw [l, h.2.2], fun y hy => (b y hy).trans_eq ?_⟩
    rw [f.size.2.2]
    split <;> rfl
theorem dealer_verdict_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (h : Geared w r st) (x : Slice U8) (i j s : Usize)
    (hi : i.val < 3) (hj : j.val < 4) (hs : s.val < 4) :
    party.Run.dealer_verdict r k x i j s ⦃ y => ∀ o, y = .Ok o → o.val.length ≤ 128 ⦄ := by
  have := usize_big
  unfold party.Run.dealer_verdict
  rw [Round.hashes_set_eq _ _ hj, bind_tc_ok]
  refine spec_bind (Pₘ := fun _ => True) (by split <;> simp) fun l _ => ?_
  step with read_view_ret as ⟨y, p⟩
  refine tried (fun v _ => ?_) fun b _ => by simp [passes]
  step with coins_len as ⟨n, en⟩
  step with read_ret as ⟨y', p', hy⟩
  refine tried (fun c ec => ?_) fun b _ => by simp [passes]
  step with to_vec8 as ⟨c', ec'⟩
  have lc := (hy c ec).1
  step with read_ret as ⟨y'', p'', _⟩
  refine tried (fun _ _ => ?_) fun b _ => by simp [passes]
  dsimp only
  split
  · simp
  refine rel_at h i hi 0#usize (by simp) fun z hz => ?_
  step as ⟨k1⟩
  step with first_total C.D z f.items.2.2 hz as ⟨u⟩
  refine tried (fun q _ => ?_) fun b _ => by simp [passes]
  step with pair_bytes_total as ⟨a⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o eo => ?_
  refine spec_bind (verdict_hash_ret C.R _ _ _ (by simp [ec']; omega)) fun a' _ => ?_
  refine spec_bind (extend_spec _ _ (by simp [eo]; omega)) fun o' eo' => ?_
  refine (spec_ok _).2 ?_
  rintro _ ⟨⟩
  simp [eo', eo]

end Refine.Stateless.Total
