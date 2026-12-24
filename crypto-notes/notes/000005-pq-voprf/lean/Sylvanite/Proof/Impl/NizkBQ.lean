import Sylvanite.Proof.Impl.NizkBRows
/-! The polynomials `Q_j` of tail B. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_core Finset Polynomial
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.B
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {p : nizk_b.ParamsB} {B logk logq : ℕ} {ψk ψq : ZMod q}

/-- The sum of `R u * R v` over a list of pairs. -/
def pairSum {A : Type} [CommRing A] (R : ℕ → A) (l : List (Usize × Usize)) : A :=
  (l.map fun uv => R uv.1.val * R uv.2.val).sum

/-- The rows, then the quadratic terms. -/
def term {A : Type} [CommRing A] (p : nizk_b.ParamsB) (R : ℕ → A) (i : ℕ) : A :=
  if i < p.m.val then R i else pairSum R (p.quad.val[i - p.m.val]!).val

theorem pairSum_take {A : Type} [CommRing A] (R : ℕ → A) (l : List (Usize × Usize)) {i} (hi : i < l.length) :
    pairSum R (l.take (i + 1)) = pairSum R (l.take i) + R l[i]!.1.val * R l[i]!.2.val := by
  rw [List.take_succ_eq_append_getElem hi, getElem!_pos l i hi, pairSum, List.map_append, List.sum_append]
  simp [pairSum]

theorem map_pairSum {A A' : Type} [CommRing A] [CommRing A'] (g : A →+* A') (R : ℕ → A) (l) :
    g (pairSum R l) = pairSum (fun i => g (R i)) l := by
  simp [pairSum, map_list_sum, Function.comp_def]

theorem map_term {A A' : Type} [CommRing A] [CommRing A'] (g : A →+* A') (R : ℕ → A) (i) :
    g (term p R i) = term p (fun i => g (R i)) i := by
  unfold term; split_ifs; exacts [rfl, map_pairSum ..]

theorem pairSum_congr {A : Type} [CommRing A] {R S : ℕ → A} {l : List (Usize × Usize)} {m}
    (hl : ∀ uv ∈ l, uv.1.val < m ∧ uv.2.val < m) (h : ∀ i < m, R i = S i) : pairSum R l = pairSum S l := by
  unfold pairSum
  rw [List.map_congr_left fun uv hu => by rw [h _ (hl uv hu).1, h _ (hl uv hu).2]]

theorem quad_at (hp : ParamsB.WF q p B logk logq ψk ψq) {i} (hi : i < p.quad.val.length) :
    (p.quad.val[i]!).val.length ≤ 2 ^ 12 ∧ ∀ uv ∈ (p.quad.val[i]!).val, uv.1.val < p.m.val ∧ uv.2.val < p.m.val :=
  hp.quad.2 _ (by rw [getElem!_pos _ i hi]; exact List.getElem_mem hi)

theorem spread_rows_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (rows : Slice VecU)
    {r} {R : ℕ → (ZMod q)[X]} (hr : IsMat q r p.decs.d1.val rows.val fun i => (R i).coeff)
    (hR : ∀ i, (R i).natDegree < p.decs.d1.val) (hn : p.m.val ≤ r) :
    nizk_b.spread_rows z p rows ⦃ o => IsMat q p.m.val p.nq.val o.val
      fun i c => (R i).eval (nttPoint logq ψq c) ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.d1; have := hp.dq1; have := hp.nq.2; have := hp.quad.1
  unfold nizk_b.spread_rows nizk_b.spread_rows_loop
  step as ⟨n, hn'⟩
  refine count_loop _ p.m.val (fun i (o : alloc.vec.Vec VecU) => IsMat q i p.nq.val o.val
    fun i c => (R i).eval (nttPoint logq ψq c)) _ (by simpa using mat_nil _ _) ?_ ?_
  · intro o i hi ho
    have := ho.len
    simp only [nizk_b.spread_rows_loop.body]
    rw [if_pos (by scalar_tac)]
    step with row_spec rows i hr (by omega) as ⟨v, hv⟩
    step with spread_spec h hp _ (dv hv) (hR _) (by omega) as ⟨v1, hv1⟩
    step as ⟨o1, ho1⟩
    step as ⟨i1, hi1⟩
    exact ⟨_, _, rfl, hi1, ho1 ▸ mat_push ho hv1⟩
  · intro o i hi
    simp only [nizk_b.spread_rows_loop.body]
    rw [if_neg (by scalar_tac)]

omit [Fact q.Prime] in
theorem pair_products_spec (h : Zq.WF z q) (pairs : Slice (Usize × Usize)) (ph : Slice VecU) (len : Usize)
    {r m} {F : ℕ → ℕ → ZMod q} (hr : IsMat q r len.val ph.val F) (hm : m ≤ r) (hl : pairs.val.length ≤ 2 ^ 12)
    (hu : ∀ uv ∈ pairs.val, uv.1.val < m ∧ uv.2.val < m) :
    nizk_b.pair_products z pairs ph len ⦃ o => IsVec q len.val o.val fun c => pairSum (F · c) pairs.val ⦄ := by
  have := usize_max_ge
  unfold nizk_b.pair_products nizk_b.pair_products_loop
  step with AccVec.new_spec q as ⟨a, ha⟩
  have : loop (fun x : zq.AccVec × Usize => nizk_b.pair_products_loop.body z pairs ph x.1 x.2) (a, 0#usize)
      ⦃ r => ∃ G, AccVec.Rep q r len.val pairs.val.length G ∧
        ∀ c < len.val, G c = pairSum (F · c) (pairs.val.take pairs.val.length) ⦄ := by
    refine count_loop _ pairs.val.length (fun i (s : zq.AccVec) => ∃ G, AccVec.Rep q s len.val i G ∧
      ∀ c < len.val, G c = pairSum (F · c) (pairs.val.take i)) _ ⟨_, ha, fun _ _ => by simp [pairSum]⟩ ?_ ?_
    · rintro s i hi ⟨G, hs, hG⟩
      simp only [nizk_b.pair_products_loop.body]
      rw [if_pos (by scalar_tac)]
      step with idx_spec as ⟨uv, huv⟩
      obtain ⟨u, v⟩ := uv
      have hb := hu (u, v) (by rw [huv, getElem!_pos pairs.val i.val hi]; exact List.getElem_mem hi)
      dsimp only at hb
      step with row_spec ph u hr (by omega) as ⟨x, hx⟩
      step with row_spec ph v hr (by omega) as ⟨y, hy⟩
      step with vmac_spec h _ _ hs (by omega) (dv hx) (dv hy) as ⟨G1, s1, hs1, hG1⟩
      step as ⟨i1, hi1⟩
      exact ⟨_, _, rfl, hi1, G1, hs1, fun c hc => by rw [hG1 c hc, hG c hc, pairSum_take _ _ hi, ← huv]⟩
    · intro o i hi
      simp only [nizk_b.pair_products_loop.body]
      rw [if_neg (by scalar_tac)]
  step with this as ⟨G, s, hs, hG⟩
  step with AccVec.finish_spec h hs (by omega) as ⟨o, h1, h2, h3⟩
  exact ⟨h1, h2, fun c hc => by rw [h3 c hc, hG c hc, List.take_length]⟩

theorem append_products_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (ph : alloc.vec.Vec VecU)
    (len : Usize) {F : ℕ → ℕ → ZMod q} (hr : IsMat q p.m.val len.val ph.val F) :
    nizk_b.append_products z p ph len ⦃ o => IsMat q (p.m.val + p.quad.val.length) len.val o.val
      fun i c => term p (F · c) i ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.quad.1
  unfold nizk_b.append_products nizk_b.append_products_loop
  refine count_loop _ p.quad.val.length (fun i (o : alloc.vec.Vec VecU) => IsMat q (p.m.val + i) len.val o.val
    fun i c => term p (F · c) i) _ (hr.congr fun i hi _ _ => by rw [term, if_pos hi]) ?_ ?_
  · intro o i hi ho
    have := ho.len
    obtain ⟨q1, q2⟩ := quad_at hp hi
    simp only [nizk_b.append_products_loop.body]
    rw [if_pos (by scalar_tac)]
    step with vidx_spec as ⟨v, hv⟩
    step with pair_products_spec h v.deref _ len (dm ho) (Nat.le_add_right _ _) (by rwa [val_deref, hv])
      (by rwa [val_deref, hv]) as ⟨x, hx⟩
    step as ⟨o1, ho1⟩
    step as ⟨i1, hi1⟩
    refine ⟨_, _, rfl, hi1, ho1 ▸ mat_push ho (hx.congr fun c _ => ?_)⟩
    rw [term, if_neg (by omega), Nat.add_sub_cancel_left, val_deref, hv]
    exact pairSum_congr q2 fun a ha => by rw [term, if_pos ha]
  · intro o i hi
    simp only [nizk_b.append_products_loop.body]
    rw [if_neg (by scalar_tac)]

/-- `∑ interp(co_i) * term_i`. -/
noncomputable def bodyR (p : nizk_b.ParamsB) (logk : ℕ) (ψ : ZMod q) (R : ℕ → (ZMod q)[X]) (co : ℕ → ZMod q) :
    (ZMod q)[X] :=
  ∑ i ∈ range (p.m.val + p.quad.val.length), ip p.k.val logk ψ (fun c => co (i * p.k.val + c)) * term p R i

theorem bodyR_deg (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) {R : ℕ → (ZMod q)[X]}
    (hR : ∀ i, (R i).natDegree < p.decs.d1.val) (co) : (bodyR p logk ψk R co).natDegree < p.dq1.val := by
  have := hp.d1; have := hp.dq1
  refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_) |>.trans_eq this.symm
  have h1 := ip_deg h hp.tk.root hp.k.1 fun c => co (i * p.k.val + c)
  have h2 : (term p R i).natDegree ≤ 2 * (p.k.val + p.decs.ell.val) := by
    unfold term; split_ifs
    · have := hR i; omega
    · generalize (p.quad.val[i - p.m.val]!).val = l
      induction l with
      | nil => simp [pairSum]
      | cons uv l ih =>
        have := hR uv.1.val; have := hR uv.2.val
        exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) ih)
  omega

theorem q_sum_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (co : Slice U64) (terms : Slice VecU)
    {R : ℕ → (ZMod q)[X]} {cf} (hR : ∀ i, (R i).natDegree < p.decs.d1.val)
    (hc : IsVec q ((p.m.val + p.quad.val.length) * p.k.val) co.val cf)
    (ht : IsMat q (p.m.val + p.quad.val.length) p.nq.val terms.val fun i c => (term p R i).eval (nttPoint logq ψq c)) :
    nizk_b.q_sum z p co terms ⦃ o => IsVec q p.dq1.val o.val (bodyR p logk ψk R cf).coeff ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.quad.1; have := hp.dq1; have := hp.nq.2; have := ht.len
  have b4 : (p.m.val + p.quad.val.length) * p.k.val ≤ 8192 * 512 := Nat.mul_le_mul (by omega) s2
  unfold nizk_b.q_sum nizk_b.q_sum_loop
  step with AccVec.new_spec q as ⟨a, ha⟩
  have : loop (fun x : zq.AccVec × Usize => nizk_b.q_sum_loop.body z p.decs p.k p.m p.rho p.dq1 p.nq p.tk p.tq p.kinv
      p.quad co terms x.1 x.2) (a, 0#usize) ⦃ r => ∃ G, AccVec.Rep q r p.nq.val (p.m.val + p.quad.val.length) G ∧
        ∀ c < p.nq.val, G c = (bodyR p logk ψk R cf).eval (nttPoint logq ψq c) ⦄ := by
    refine count_loop _ (p.m.val + p.quad.val.length) (fun i (s : zq.AccVec) => ∃ G, AccVec.Rep q s p.nq.val i G ∧
      ∀ c < p.nq.val, G c = (∑ i ∈ range i, ip p.k.val logk ψk (fun c => cf (i * p.k.val + c)) * term p R i).eval
        (nttPoint logq ψq c)) _ ⟨_, ha, fun _ _ => by simp⟩ ?_ ?_
    · rintro s i hi ⟨G, hs, hG⟩
      have b2 : (i.val + 1) * p.k.val ≤ (p.m.val + p.quad.val.length) * p.k.val := Nat.mul_le_mul_right _ hi
      rw [add_mul, one_mul] at b2
      simp only [nizk_b.q_sum_loop.body]
      rw [if_pos (by scalar_tac)]
      step as ⟨i8, h8⟩
      step as ⟨i9, h9⟩
      step as ⟨i10, h10⟩
      rw [h9, add_mul, one_mul] at h10
      step with range_spec co i8 i10 hc (k := p.k.val) (by omega) (by omega) as ⟨s0, hs0⟩
      step with interp_spec h hp.tk hp.k.1 s0 hs0 as ⟨v, hv⟩
      step with spread_spec h hp _ (dv hv) (ip_deg h hp.tk.root hp.k.1 _) (by omega) as ⟨v1, hv1⟩
      step with row_spec terms i ht hi as ⟨y, hy⟩
      step with vmac_spec h _ _ hs (by omega) (dv hv1) (dv hy) as ⟨G1, s1, hs1, hG1⟩
      exact ⟨_, _, rfl, h9, G1, hs1, fun c hc => by rw [hG1 c hc, hG c hc, sum_range_succ, eval_add, eval_mul, h8]⟩
    · intro o i hi
      simp only [nizk_b.q_sum_loop.body]
      rw [if_neg (by scalar_tac)]
  step with this as ⟨G, s, hs, hG⟩
  step with AccVec.finish_spec h hs (by omega) as ⟨o, h1, h2, h3⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have ho : IsVec q (2 ^ logq) o.slice.val G := hp.nq.1 ▸ ⟨h1, h2, h3⟩
  step with inv_vec h hp.tq o.slice ho (bodyR p logk ψk R cf)
    (hp.nq.1 ▸ (bodyR_deg h hp hR cf).trans_le hp.nq.2) (hp.nq.1 ▸ hG) as ⟨r, hr⟩
  step with vrange_spec { slice := r } 0#usize p.dq1 hr (k := p.dq1.val) (by simp) (hp.nq.1 ▸ hp.nq.2) as ⟨r1, hr1⟩
  step with to_vec_spec as ⟨r2, hr2⟩
  simpa [hr2] using hr1

theorem q_polys_raw (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (rows co : Slice VecU)
    {r} {R : ℕ → (ZMod q)[X]} {cf} (hr : IsMat q r p.decs.d1.val rows.val fun i => (R i).coeff)
    (hR : ∀ i, (R i).natDegree < p.decs.d1.val) (hn : p.decs.nr.val ≤ r)
    (hc : IsMat q p.rho.val ((p.m.val + p.quad.val.length) * p.k.val) co.val cf) :
    nizk_b.q_polys z p rows co ⦃ o => IsVec q (p.rho.val * p.dq1.val) o.val fun t =>
      (maskP p R (t / p.dq1.val) + bodyR p logk ψk R (cf (t / p.dq1.val))).coeff (t % p.dq1.val) ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.rho; have := hp.dq1; have := hp.nr
  have b4 : p.rho.val * p.dq1.val ≤ 8 * 4096 := Nat.mul_le_mul (by omega) (by omega)
  unfold nizk_b.q_polys nizk_b.q_polys_loop
  step with spread_rows_spec h hp rows hr hR (by omega) as ⟨t0, ht0⟩
  step with append_products_spec h hp t0 p.nq ht0 as ⟨t1, ht1⟩
  replace ht1 : IsMat q (p.m.val + p.quad.val.length) p.nq.val t1.val
      fun i c => (term p R i).eval (nttPoint logq ψq c) :=
    ht1.congr fun i _ c _ => (map_term (evalRingHom (nttPoint logq ψq c)) R i).symm
  step as ⟨n, hn'⟩
  refine count_loop _ p.rho.val (fun j (o : VecU) => IsVec q (j * p.dq1.val) o.val fun t =>
      (maskP p R (t / p.dq1.val) + bodyR p logk ψk R (cf (t / p.dq1.val))).coeff (t % p.dq1.val)) _
    (by simpa using vec_nil _) ?_ ?_
  · intro o j hj ho
    have b2 : (j.val + 1) * p.dq1.val ≤ p.rho.val * p.dq1.val := Nat.mul_le_mul_right _ hj
    rw [add_mul, one_mul] at b2
    have := ho.len
    simp only [nizk_b.q_polys_loop.body]
    rw [if_pos (by scalar_tac)]
    step with mask_poly_spec h hp rows j hr hR hn hj as ⟨v, hv⟩
    step with row_spec co j hc hj as ⟨y, hy⟩
    step with q_sum_spec h hp _ _ hR (dv hy) (dm ht1) as ⟨v3, hv3⟩
    step with vadd_poly h _ _ (dv hv) (dv hv3) as ⟨v4, hv4⟩
    have := hv4.len
    step with extend_u64 o v4.deref (by rw [val_deref]; omega) as ⟨o1, ho1⟩
    step as ⟨j1, hj1⟩
    refine ⟨_, _, rfl, hj1, ?_⟩
    rw [ho1, val_deref, add_mul, one_mul]
    refine vec_append ho hv4 fun i hi => ?_
    rw [add_comm (j.val * _) i, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi, zero_add]
  · intro o i hi
    simp only [nizk_b.q_polys_loop.body]
    rw [if_neg (by scalar_tac)]

end Sylvanite.Impl.B
