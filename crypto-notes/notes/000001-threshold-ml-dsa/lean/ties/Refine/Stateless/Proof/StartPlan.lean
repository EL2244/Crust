import Refine.Stateless.Proof.StartBase
/-! # The plans of the adder, its start and the planes of values -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H IsMat IsNonce IsTag RustTag IsKey IsChallenge Clears vec_read slice_read vec_write set_at zeros vec_fill
  nats_iff ints_iff below_iff val_of_cast clone32 clone64 Q_val q_val)

/-- The four plans: b, κ, the digits and the nodes. -/
def planData (w : ℕ) : ℕ × ℕ × List ℕ × List (List ℕ) :=
  if w = 0 then (17, 3, [2, 3, 3, 3, 3, 3], [[0, 1], [6, 2], [7, 3], [8, 4], [9, 5]])
  else if w = 1 then (15, 4, [3, 3, 3, 3, 3], [[0, 1], [5, 2], [6, 3], [7, 4]])
  else if w = 2 then (17, 3, [2, 3, 3, 3, 3, 3], [[0, 1], [2, 3], [4, 5], [6, 7, 8]])
  else (15, 4, [3, 3, 3, 3, 3], [[0, 1, 2], [5, 3, 4]])
def IsPlan (p : adder.Plan) (w : ℕ) : Prop :=
  (p.low.val, p.top.val, nats p.digits.val, p.nodes.val.map (nats ·.val)) = planData w

theorem to_vecSize (s : Slice Usize) : alloc.slice.Slice.to_vec core.clone.CloneUsize s = ok ⟨s⟩ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := s) (clone := core.clone.CloneUsize.clone) fun _ _ => rfl)
  simp [alloc.slice.Slice.to_vec, e, ← h]
theorem push_eq {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 1000) :
    alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ∧ r.val.length = v.val.length + 1 ⦄ := by
  have := usize_big
  step as ⟨r, e⟩
  simp [e]

@[step] theorem plan_of_spec (w : Usize) : adder.plan_of w ⦃ p => IsPlan p w.val ⦄ := by
  unfold adder.plan_of adder.NONCE_SERIAL adder.COMMIT_SERIAL adder.NONCE_PAIRS
  simp only [lift, bind_tc_ok, to_vecSize]
  split
  · rename_i c; subst c
    step with push_eq as ⟨a, ea, la⟩
    have la : a.val.length = 1 := by simpa using la
    step with push_eq as ⟨b, eb, lb⟩
    step with push_eq as ⟨c, ec, lc⟩
    step with push_eq as ⟨d, ed, ld⟩
    step with push_eq as ⟨e, ee, le⟩
    simp [IsPlan, planData, ee, ed, ec, eb, ea, nats]
  split
  · rename_i c; subst c
    step with push_eq as ⟨a, ea, la⟩
    have la : a.val.length = 1 := by simpa using la
    step with push_eq as ⟨b, eb, lb⟩
    step with push_eq as ⟨c, ec, lc⟩
    step with push_eq as ⟨d, ed, ld⟩
    simp [IsPlan, planData, ed, ec, eb, ea, nats]
  split
  · rename_i c; subst c
    step with push_eq as ⟨a, ea, la⟩
    have la : a.val.length = 1 := by simpa using la
    step with push_eq as ⟨b, eb, lb⟩
    step with push_eq as ⟨c, ec, lc⟩
    step with push_eq as ⟨d, ed, ld⟩
    simp [IsPlan, planData, ed, ec, eb, ea, nats]
  · rename_i c0 c1 c2
    have h0 : w.val ≠ 0 := fun h => c0 (UScalar.eq_of_val_eq h)
    have h1 : w.val ≠ 1 := fun h => c1 (UScalar.eq_of_val_eq h)
    have h2 : w.val ≠ 2 := fun h => c2 (UScalar.eq_of_val_eq h)
    step with push_eq as ⟨a, ea, la⟩
    have la : a.val.length = 1 := by simpa using la
    step with push_eq as ⟨b, eb, lb⟩
    simp [IsPlan, planData, eb, ea, nats, h0, h1, h2]

/-- What the count of exchanges reads of a plan. -/
theorem IsPlan.shape {p : adder.Plan} {w : ℕ} (h : IsPlan p w) : 0 < p.nodes.val.length ∧ p.nodes.val.length ≤ 5 ∧
    ∀ v ∈ p.nodes.val, ∀ c ∈ v.val, c.val < p.digits.val.length + p.nodes.val.length := by
  have hd : p.digits.val.length = (planData w).2.2.1.length := by rw [← h]; simp
  have hn : p.nodes.val.map (nats ·.val) = (planData w).2.2.2 := by rw [← h]
  have hl : p.nodes.val.length = (planData w).2.2.2.length := by rw [← hn]; simp
  have : 0 < (planData w).2.2.2.length ∧ (planData w).2.2.2.length ≤ 5 ∧
      ∀ v ∈ (planData w).2.2.2, ∀ c ∈ v, c < (planData w).2.2.1.length + (planData w).2.2.2.length := by
    unfold planData; split_ifs <;> decide
  refine ⟨hl ▸ this.1, hl ▸ this.2.1, fun v hv c hc => ?_⟩
  rw [hd, hl]
  exact this.2.2 (nats v.val) (hn ▸ List.mem_map_of_mem hv) _ (List.mem_map_of_mem hc)

@[step] theorem exchanges_spec (p : adder.Plan) {w : ℕ} (h : IsPlan p w) : adder.Plan.exchanges p ⦃ x => x.val ≤ 6 ⦄ := by
  obtain ⟨h0, h5, hc⟩ := h.shape
  have := usize_big
  unfold adder.Plan.exchanges adder.Plan.node_exchanges adder.Plan.node_exchanges_loop0
  simp only [bind_assoc]
  step with zeros core.clone.CloneUsize (fun _ => rfl) as ⟨o, eo⟩
  refine spec_bind (index_loop _ (fun k (ex : alloc.vec.Vec Usize) => ex.val.length = p.nodes.val.length ∧
    ∀ j : ℕ, (ex.val[j]!).val ≤ k) (fun ex : alloc.vec.Vec Usize => ex.val.length = p.nodes.val.length ∧
    ∀ j : ℕ, (ex.val[j]!).val ≤ 5) _ _ _ (by simp)
    ⟨by simp [eo], fun j => ?_⟩ ?_ ?_) ?_
  · rw [eo, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
  · rintro k it it' ex hk e ⟨lx, hx⟩
    have hk : k.val < p.nodes.val.length := by simpa using hk
    simp only [adder.Plan.node_exchanges_loop0.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    unfold adder.Plan.node_exchanges_loop0_loop0
    refine spec_bind (index_loop _ (fun _ (l : Usize) => l.val ≤ k.val) (fun l => l.val ≤ k.val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
    · intro i jt jt' l hi e' hl
      have hi : i.val < v.val.length := by simpa using hi
      simp only [adder.Plan.node_exchanges_loop0_loop0.body, e', bind_tc_ok]
      step as ⟨v1, ev1⟩
      obtain rfl : v1 = v := ev1.trans ev.symm
      step as ⟨c, ec⟩
      have bc := hc v1 (ev1 ▸ List.getElem_mem _) c (ec ▸ List.getElem_mem _)
      split
      · step as ⟨i1, e1⟩
        have e1' : i1.val = c.val - p.digits.val.length := by simpa using e1
        step with vec_read ex i1 (by omega) as ⟨i2, e2⟩
        split
        · step as ⟨i3, e3⟩
          have e3' : i3.val = c.val - p.digits.val.length := by simpa using e3
          step with vec_read ex i3 (by omega) as ⟨i4, e4⟩
          exact ⟨_, rfl, e4 ▸ hx _⟩
        · exact (spec_ok _).2 ⟨_, rfl, hl⟩
      · exact (spec_ok _).2 ⟨_, rfl, hl⟩
    · intro jt jt' l e' hl
      simp only [adder.Plan.node_exchanges_loop0_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hl⟩
    intro l hl
    step as ⟨n, en⟩
    step with vec_write ex k (by omega) as ⟨c, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, lx], fun j => ?_⟩
    rw [hb, set_at _ _ _ _ (by omega)]
    split
    · omega
    · exact (hx j).trans (by omega)
  · rintro it it' ex e ⟨lx, hx⟩
    simp only [adder.Plan.node_exchanges_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lx, fun j => (hx j).trans (by simpa using h5)⟩
  rintro ex ⟨lx, hx⟩
  step as ⟨i1, e1⟩
  have e1' : i1.val = ex.val.length - 1 := by simpa using e1
  step with vec_read ex i1 (by omega) as ⟨i2, e2⟩
  have := e2 ▸ hx i1.val
  step as ⟨i3, e3⟩
  omega

/-- `width` planes of `words` words each. -/
def Planes (v : List (alloc.vec.Vec U64)) (width words : ℕ) : Prop := v.length = width ∧ ∀ p < width, (v[p]!).val.length = words

theorem clone_words (v : alloc.vec.Vec U64) : (core.clone.CloneallocvecVec core.clone.CloneU64).clone v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU64.clone) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

@[step] theorem slice_spec (v : Slice U32) (width : Usize) {words : ℕ} (hv : v.val.length = 64 * words) (hw : width.val ≤ 32) :
    adder.slice v width ⦃ P => Planes P.val width.val words ⦄ := by
  unfold adder.slice adder.slice_loop0
  step as ⟨n, en⟩
  have en' : n.val = words := by simp [en, hv]
  step with zeros _ clone64 as ⟨o, eo⟩
  step with alloc.vec.from_elem_spec _ o width (clone_words o) as ⟨P, eP, lP⟩
  refine index_loop _ (fun _ (P : alloc.vec.Vec (alloc.vec.Vec U64)) => Planes P.val width.val words) _ _ _ _ (by simp)
    ⟨by simpa using lP, fun p hp => ?_⟩ ?_ ?_
  · rw [eP, getElem!_pos _ _ (by simpa using hp)]; simp [eo, en']
  · intro c it it' P hc e hP
    have hc : c.val < 64 * words := by simpa [hv] using hc
    simp only [adder.slice_loop0.body, e, bind_tc_ok]
    unfold adder.slice_loop0_loop0
    refine spec_bind (index_loop _ (fun _ (P : alloc.vec.Vec (alloc.vec.Vec U64)) => Planes P.val width.val words)
      (fun P => Planes P.val width.val words) _ _ _ (by simp) hP ?_ ?_) fun P' h => (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro p jt jt' Q hp e' ⟨lQ, hQ⟩
      simp only [adder.slice_loop0_loop0.body, e', bind_tc_ok]
      step as ⟨x, ex⟩
      step as ⟨x1, e1⟩
      step as ⟨x2, e2⟩
      step as ⟨x3, e3⟩
      step as ⟨x4, e4⟩
      step as ⟨x5, e5⟩
      step with vec_write Q p (by omega) as ⟨u, back, eu, hb⟩
      step as ⟨x6, e6⟩
      have lu : u.val.length = words := eu ▸ hQ _ hp
      step with vec_write u x6 (by omega) as ⟨y, back1, _, hb1⟩
      step as ⟨x8, e8⟩
      refine ⟨_, rfl, by simp [hb, lQ], fun j hj => ?_⟩
      rw [hb, set_at _ _ _ _ (by omega)]
      split
      · simp [hb1, lu]
      · exact hQ j hj
    · intro jt jt' Q e' hQ
      simp only [adder.slice_loop0_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hQ⟩
  · intro it it' P e hP
    simp only [adder.slice_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hP⟩

theorem cap_new (T : Type) (n : Usize) : alloc.vec.Vec.with_capacity T n = alloc.vec.Vec.new T := rfl
/-- The room for a count of planes fits a word. -/
theorem room_spec (c w : Usize) (hc : c.val ≤ 48) (hw : w.val ≤ 2 ^ 20) : (c * w : Result Usize) ⦃ _ => True ⦄ := by
  have := Rust.usize_big
  have : c.val * w.val ≤ 48 * 2 ^ 20 := Nat.mul_le_mul hc hw
  step as ⟨_⟩
theorem dealt_le : adder.DEALT.val ≤ 48 := by simp [adder.DEALT]
theorem opened_le : adder.OPENED.val ≤ 48 := by simp [adder.OPENED]

theorem adder_new_spec [nunatak_stateless.Ext] {O : Oracles} (hO : Runs O) (which : Usize) (role : adder.Role) (words : Usize)
    (a b : Std.Array U8 32#usize) (ia ib r : alloc.vec.Vec (alloc.vec.Vec U64)) (hw : words.val ≤ 2 ^ 20) :
    adder.Adder.new which role words a b ia ib r ⦃ x => IsPlan x.plan which.val ∧ x.role = role ∧ x.words = words ∧
      x.index_a = ia ∧ x.index_b = ib ∧ x.r = r ∧ x.malformed = false ⦄ := by
  unfold adder.Adder.new
  step with zeros _ clone64 as ⟨o, eo⟩
  step with zeros _ clone64 as ⟨o1, eo1⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (hO.prf _ _ _ (by simp [Brief]) (by simp [Brief])) fun s1 _ => ?_
  refine spec_bind (hO.prf _ _ _ (by simp [Brief]) (by simp [Brief])) fun s2 _ => ?_
  step as ⟨p, hp⟩
  refine spec_bind (room_spec _ _ dealt_le hw) fun _ _ => ?_
  simp [core.default.DefaultArray.default, adder.Rel.Insts.CoreDefaultDefault, adder.Rel.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, hp]

end Refine.Stateless
