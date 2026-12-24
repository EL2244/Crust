import Sylvanite.Spec.Lemmas.Code.NizkBVer
import Sylvanite.Proof.Impl.NizkBQ
import Sylvanite.Proof.Impl.Halves
import Sylvanite.Proof.Math.Ntt
/-! The verifier's column computations in tail B. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_core Finset Polynomial
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.B
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {p : nizk_b.ParamsB} {B logk logq : ℕ} {ψk ψq : ZMod q}

theorem point_rev {ψ : ZMod q} (hψ : ψ ^ 2 ^ logk = -1) {c} (hc : c < 2 ^ logk) :
    nttPoint logk ψ (2 ^ logk - 1 - c) * nttPoint logk ψ c = 1 := by
  have := brv_compl hc
  rw [nttPoint, nttPoint, ← pow_add, show 2 * brv logk (2 ^ logk - 1 - c) + 1 + (2 * brv logk c + 1) = 2 ^ logk * 2 by
    omega, pow_mul, hψ]; simp

/-- The Lagrange basis at `y`. -/
def lag (k logk : ℕ) (ψ κ y : ZMod q) (c : ℕ) : ZMod q :=
  ∑ j ∈ range k, κ * y ^ j * nttPoint logk ψ (k - 1 - c) ^ j

theorem eval_ip (h : Zq.WF z q) {k : ℕ} {ψ κ : ZMod q} (hψ : ψ ^ 2 ^ logk = -1) (hk : k = 2 ^ logk) (hκ : κ * k = 1)
    (v : ℕ → ZMod q) (y : ZMod q) :
    (ip k logk ψ fun c => v c).eval y = ∑ c ∈ range k, v c * lag k logk ψ κ y c := by
  subst hk
  let G : (ZMod q)[X] := pf (2 ^ logk) fun j => ∑ c ∈ range (2 ^ logk), v c * (κ * nttPoint logk ψ (2 ^ logk - 1 - c) ^ j)
  have hG : ∀ y, G.eval y = ∑ c ∈ range (2 ^ logk), v c * lag (2 ^ logk) logk ψ κ y c := fun y => by
    rw [eval_eq_sum_range' (pf_deg Nat.one_le_two_pow _)]
    simp only [lag, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [ofFn_coeff_eq_val_of_lt _ (mem_range.1 hj), sum_mul]
    exact sum_congr rfl fun c _ => by ring
  rw [← hG]
  congr 1
  refine (Lagrange.eq_interpolate_of_eval_eq _ (ω_inj h hψ rfl).injOn ?_ fun a _ => ?_).symm
  · rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast pf_deg Nat.one_le_two_pow _)
  · rw [hG, sum_eq_single_of_mem a.val (mem_range.2 a.2)]
    · have : lag (2 ^ logk) logk ψ κ (nttPoint logk ψ a) a = 1 := by
        simp only [lag, mul_assoc, ← mul_pow, mul_comm (nttPoint logk ψ a), point_rev hψ a.2]
        simpa [mul_comm] using hκ
      rw [this, mul_one]
    · intro c hc hne
      have hc := mem_range.1 hc
      have e1 : (nttPoint logk ψ a * nttPoint logk ψ (2 ^ logk - 1 - c)) ^ 2 ^ logk = 1 := by
        rw [mul_pow, Neg.nttPoint_pow logk hψ, Neg.nttPoint_pow logk hψ]; simp
      have e2 : nttPoint logk ψ a * nttPoint logk ψ (2 ^ logk - 1 - c) ≠ 1 := fun e => hne <| by
        refine nttPoint_inj (neg_one_ne_one (q_ne_two h)) hψ hc a.2 ?_
        have := point_rev hψ hc
        linear_combination nttPoint logk ψ a * this - nttPoint logk ψ c * e
      simp only [lag, mul_assoc, ← mul_pow, ← mul_sum]
      rw [geom_sum_eq e2, e1]; simp

theorem lagrange_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (pw : Slice U64) {n} {y : ZMod q}
    (hw : IsVec q n pw.val fun j => y ^ j) (hn : p.k.val ≤ n) :
    nizk_b.lagrange z p pw ⦃ r => IsVec q p.k.val r.val (lag p.k.val logk ψk p.kinv.val y) ⦄ := by
  unfold nizk_b.lagrange
  step with range_spec pw 0#usize p.k hw (k := p.k.val) (by simp) hn as ⟨s, hs⟩
  step with nvscale_spec h s p.kinv hs (by have := hp.kinv.1; have := h.lt48; omega) as ⟨a, ha⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with fwd_vec h hp.tk a.slice (hp.k.1 ▸ ha) as ⟨b, hb⟩
  rw [← hp.k.1] at hb
  step with reversed_spec _ (dv (v := { slice := b }) hb) as ⟨r, hr⟩
  exact hr.congr fun i _ => by simp [lag]

/-- For `q ≥ 2 ^ 32`, `x` holds the two halves of the words of `a`. Smaller moduli do not use the halves. -/
def Split (q : ℕ) (x : halves.Halves) (a : List U64) : Prop :=
  ¬ q < 2 ^ 32 → Parts x.lo.val x.hi.val a.length fun i => a[i]!.val

theorem split_spec (h : Zq.WF z q) (a : Slice U64) (ha : Bd q a.val) : nizk_b.split z a ⦃ x => Split q x a.val ⦄ := by
  have hb : Bd (2 ^ 56) a.val := ha.mono (by have := h.lt; omega)
  unfold nizk_b.split
  split
  · rename_i hs
    exact WP.spec_mono (split24_spec a 0#usize (by simp) hb) fun _ _ c => absurd (h.small.1 hs) c
  · exact WP.spec_mono (split24_spec a a.len (by simp) hb) fun _ hr _ => by simpa using hr

theorem split_all_spec (h : Zq.WF z q) (co : Slice VecU) {r c cf} (hc : IsMat q r c co.val cf) :
    nizk_b.split_all z co ⦃ o => o.val.length = r ∧ ∀ j < r, Split q o.val[j]! co.val[j]!.val ⦄ := by
  have lc := hc.len
  have : r ≤ Usize.max := lc ▸ co.property
  unfold nizk_b.split_all nizk_b.split_all_loop
  refine count_loop _ r (fun n (o : alloc.vec.Vec halves.Halves) => o.val.length = n ∧
    ∀ j < n, Split q o.val[j]! co.val[j]!.val) _ (by simp) ?_ ?_
  · rintro o j hj ⟨h1, h2⟩
    simp only [nizk_b.split_all_loop.body]
    rw [if_pos (by scalar_tac)]
    step with idx_spec as ⟨v, hv⟩
    step with split_spec h v.deref (by rw [deref_val, hv]; exact (hc.row _ hj).bd) as ⟨x, hx⟩
    step as ⟨o1, ho1⟩
    step as ⟨j1, hj1⟩
    refine ⟨_, _, rfl, hj1, by simp [ho1, h1], fun i hi => ?_⟩
    rw [ho1, getElem!_concat, h1]
    split_ifs with c
    · subst c; rwa [deref_val, hv] at hx
    · exact h2 i (by omega)
  · intro o i hi
    simp only [nizk_b.split_all_loop.body]
    rw [if_neg (by scalar_tac)]

theorem row_value_spec (h : Zq.WF z q) (co : Slice U64) (ch lh : halves.Halves) (o k : Usize) (lg : Slice U64) {m cf L}
    (hc : IsVec q m co.val cf) (hl : IsVec q k.val lg.val L) (sc : Split q ch co.val) (sl : Split q lh lg.val)
    (hk : k.val ≤ 2 ^ 15) (ho : o.val + k.val ≤ m) :
    nizk_b.row_value z co ch o k lg lh ⦃ r => r.val < q ∧
      (r.val : ZMod q) = ∑ c ∈ range k.val, cf (o.val + c) * L c ⦄ := by
  have : m ≤ Usize.max := hc.len ▸ co.property
  unfold nizk_b.row_value
  split
  · step as ⟨e, he⟩
    step with range_spec co o e hc (k := k.val) (by omega) (by omega) as ⟨s, hs⟩
    exact vdot_spec h s lg hs hl le_rfl hk
  · rename_i hs
    have hq : ¬ q < 2 ^ 32 := fun e => hs (h.small.2 e)
    have pl := sl hq
    rw [hl.len] at pl
    refine WP.spec_mono (dot_halves_spec h hq ch lh o k (hc.len ▸ ho) hk (sc hq) pl hc.bd
      fun i hi => hl.bd i (hl.len ▸ hi)) fun r hr => ⟨hr.1, hr.2.trans (sum_congr rfl fun c hc' => ?_)⟩
    have := mem_range.1 hc'
    rw [← hc.val _ (by omega), ← hl.val _ this]; rfl

theorem row_values_spec (h : Zq.WF z q) (co : Slice U64) (ch lh : halves.Halves) (n k : Usize) (lg : Slice U64) {cf L}
    (hc : IsVec q (n.val * k.val) co.val cf) (hl : IsVec q k.val lg.val L) (sc : Split q ch co.val)
    (sl : Split q lh lg.val) (hk : k.val ≤ 2 ^ 15) (hn : n.val ≤ 2 ^ 15) :
    nizk_b.row_values z co ch n k lg lh ⦃ r => IsVec q n.val r.val
      fun i => ∑ c ∈ range k.val, cf (i * k.val + c) * L c ⦄ := by
  have := usize_max_ge
  have b4 : n.val * k.val ≤ Usize.max := hc.len ▸ co.property
  unfold nizk_b.row_values nizk_b.row_values_loop
  refine count_loop _ n.val (fun i (o : VecU) => IsVec q i o.val
    fun i => ∑ c ∈ range k.val, cf (i * k.val + c) * L c) _ (by simpa using vec_nil _) ?_ ?_
  · intro o i hi ho
    have b2 : (i.val + 1) * k.val ≤ n.val * k.val := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at b2
    have := ho.len
    simp only [nizk_b.row_values_loop.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨i1, h1⟩
    step with row_value_spec h co ch lh i1 k lg hc hl sc sl hk (by omega) as ⟨x, hx, hx'⟩
    step as ⟨o1, ho1⟩
    step as ⟨i2, h2⟩
    exact ⟨_, _, rfl, h2, ho1 ▸ vec_push ho hx (by rw [hx', h1])⟩
  · intro o i hi
    simp only [nizk_b.row_values_loop.body]
    rw [if_neg (by scalar_tac)]

theorem pair_value_spec (h : Zq.WF z q) (pairs : Slice (Usize × Usize)) (col : Slice U64) {r m} {F : ℕ → ZMod q}
    (hr : IsVec q r col.val F) (hm : m ≤ r) (hu : ∀ uv ∈ pairs.val, uv.1.val < m ∧ uv.2.val < m) :
    nizk_b.pair_value z pairs col ⦃ x => x.val < q ∧ (x.val : ZMod q) = pairSum F pairs.val ⦄ := by
  unfold nizk_b.pair_value nizk_b.pair_value_loop
  refine WP.spec_mono (count_loop _ pairs.val.length (fun i (s : U64) => s.val < q ∧
    (s.val : ZMod q) = pairSum F (pairs.val.take i)) _ ⟨h.pos, by simp [pairSum]⟩ ?_ ?_) (by simp)
  · rintro s i hi ⟨hs, hG⟩
    simp only [nizk_b.pair_value_loop.body]
    rw [if_pos (by scalar_tac)]
    step with idx_spec as ⟨uv, huv⟩
    obtain ⟨u, v⟩ := uv
    have hb := hu (u, v) (by rw [huv, getElem!_pos pairs.val i.val hi]; exact List.getElem_mem hi)
    dsimp only at hb
    step with ent_spec col u hr (by omega) as ⟨x, hx, hx'⟩
    step with ent_spec col v hr (by omega) as ⟨y, hy, hy'⟩
    step with mul_spec h as ⟨w, hw, hw'⟩
    step with add_spec h as ⟨s1, hs1, hs1'⟩
    step as ⟨i1, hi1⟩
    exact ⟨_, _, rfl, hi1, hs1, by rw [hs1', hw', hx', hy', hG, pairSum_take _ _ hi, ← huv]⟩
  · intro o i hi
    simp only [nizk_b.pair_value_loop.body]
    rw [if_neg (by scalar_tac)]

theorem term_values_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (col : Slice U64) {r}
    {F : ℕ → ZMod q} (hr : IsVec q r col.val F) (hm : p.m.val ≤ r) :
    nizk_b.term_values z p col ⦃ o => IsVec q (p.m.val + p.quad.val.length) o.val (term p F) ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.quad.1
  unfold nizk_b.term_values nizk_b.term_values_loop
  step with range_spec col 0#usize p.m hr (k := p.m.val) (by simp) hm as ⟨s, hs⟩
  step with to_vec_spec as ⟨o0, ho0⟩
  refine count_loop _ p.quad.val.length (fun i (o : VecU) => IsVec q (p.m.val + i) o.val (term p F)) _
    (ho0 ▸ hs.congr fun i hi => by simp [term, hi]) ?_ ?_
  · intro o i hi ho
    have := ho.len
    obtain ⟨q1, q2⟩ := quad_at hp hi
    simp only [nizk_b.term_values_loop.body]
    rw [if_pos (by scalar_tac)]
    step with vidx_spec as ⟨v, hv⟩
    step with pair_value_spec h v.deref col hr hm (by rwa [val_deref, hv]) as ⟨x, hx, hx'⟩
    step as ⟨o1, ho1⟩
    step as ⟨i1, hi1⟩
    refine ⟨_, _, rfl, hi1, ho1 ▸ vec_push ho hx ?_⟩
    rw [hx', term, if_neg (by omega), Nat.add_sub_cancel_left, val_deref, hv]
  · intro o i hi
    simp only [nizk_b.term_values_loop.body]
    rw [if_neg (by scalar_tac)]

theorem eval_pf {n} (hn : 1 ≤ n) (f : ℕ → ZMod q) (y) : (pf n f).eval y = ∑ i ∈ range n, f i * y ^ i := by
  rw [eval_eq_sum_range' (pf_deg hn _)]
  exact sum_congr rfl fun i hi => by rw [ofFn_coeff_eq_val_of_lt _ (mem_range.1 hi)]

/-- The value `A_j(y)` that `Q` forces. -/
noncomputable def forced (p : nizk_b.ParamsB) (logk : ℕ) (ψ : ZMod q) (Q co F : ℕ → ZMod q) (y : ZMod q) (j : ℕ) :
    ZMod q :=
  (pf p.dq1.val Q).eval y - (y ^ p.k.val * F (p.m.val + 3 * j) + y ^ (2 * p.k.val) * F (p.m.val + 3 * j + 1) +
    y ^ (p.dq1.val - p.decs.d1.val) * F (p.m.val + 3 * j + 2)) - (bodyR p logk ψ (fun i => C (F i)) co).eval y

theorem full_column_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (qs co : Slice VecU)
    (ch : Slice halves.Halves) (pw col : Slice U64) {Q cf : ℕ → ℕ → ZMod q} {F} {y : ZMod q} (hq : IsMat q p.rho.val p.dq1.val qs.val Q)
    (hc : IsMat q p.rho.val ((p.m.val + p.quad.val.length) * p.k.val) co.val cf)
    (lch : ch.val.length = p.rho.val) (hch : ∀ j < p.rho.val, Split q ch.val[j]! co.val[j]!.val)
    (hw : IsVec q p.dq1.val pw.val fun j => y ^ j) (hF : IsVec q p.decs.nopen.val col.val F) :
    nizk_b.full_column z p qs co ch pw col ⦃ o => IsVec q p.decs.nr.val o.val fun i =>
      if i < p.decs.nopen.val then F i
      else forced p logk ψk (Q (i - p.decs.nopen.val)) (cf (i - p.decs.nopen.val)) F y (i - p.decs.nopen.val) ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.quad.1; have := hp.d1; have := hp.dq1; have := hp.rho; have := hp.nr; have := hp.nopen; have := hp.ell
  unfold nizk_b.full_column nizk_b.full_column_loop
  step with lagrange_spec h hp pw hw (by omega) as ⟨lg, hlg⟩
  step with split_spec h lg.deref (dv hlg).bd as ⟨lh, hlh⟩
  step with term_values_spec h hp col hF (by omega) as ⟨tv, htv⟩
  step with ent_spec pw p.k hw (by omega) as ⟨x0, h0, h0'⟩
  step as ⟨i1, hi1⟩
  step with ent_spec pw i1 hw (by omega) as ⟨x1, h1, h1'⟩
  step as ⟨i3, hi3, _⟩
  step with ent_spec pw i3 hw (by omega) as ⟨x2, h2, h2'⟩
  step with to_vec_spec as ⟨o0, ho0⟩
  have hsh : IsVec q 3 [x0, x1, x2] fun i => if i = 0 then y ^ p.k.val else if i = 1 then y ^ (2 * p.k.val)
      else y ^ (p.dq1.val - p.decs.d1.val) :=
    vec_push (vec_push (vec_push (vec_nil _) h0 h0') h1 (hi1 ▸ h1')) h2 (hi3 ▸ h2')
  have ltv := htv.len
  rw [show p.decs.nr.val = p.decs.nopen.val + p.rho.val by omega]
  refine count_loop _ p.rho.val (fun j (o : VecU) => IsVec q (p.decs.nopen.val + j) o.val fun i =>
      if i < p.decs.nopen.val then F i
      else forced p logk ψk (Q (i - p.decs.nopen.val)) (cf (i - p.decs.nopen.val)) F y (i - p.decs.nopen.val)) _
    (ho0 ▸ hF.congr fun i hi => by rw [if_pos hi]) ?_ ?_
  · intro o j hj ho
    have := ho.len
    simp only [nizk_b.full_column_loop.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨i3, hi3⟩
    step as ⟨b, hb⟩
    have lco := hc.len
    step with idx_spec as ⟨v, ev⟩
    have hv := ev ▸ hc.row _ hj
    step with idx_spec as ⟨cj, ecj⟩
    have hcj : Split q cj v.deref.val := by rw [deref_val, ev, ecj]; exact hch _ hj
    have e : (alloc.vec.Vec.len tv).val = p.m.val + p.quad.val.length := by simpa using ltv
    step with row_values_spec h v.deref cj lh tv.len p.k lg.deref (e ▸ dv hv) (dv hlg) hcj hlh (by omega) (by omega) as ⟨v1, hv1⟩
    rw [e] at hv1
    step with vdot_spec h _ _ (dv hv1) (dv htv) le_rfl (by omega) as ⟨s, hs, hs'⟩
    step with row_spec qs j hq hj as ⟨v2, hv2⟩
    step with vdot_spec h _ _ (dv hv2) hw le_rfl (by omega) as ⟨t, ht, ht'⟩
    step with sub_spec h as ⟨u, hu, hu'⟩
    step as ⟨s6, hs6⟩
    step as ⟨i7, hi7⟩
    step with range_spec col b i7 hF (k := 3) (by omega) (by omega) as ⟨s7, hs7⟩
    step with vdot_spec h s6 s7 (by rw [hs6]; exact hsh) hs7 le_rfl (by omega) as ⟨w, hw1, hw'⟩
    step with sub_spec h as ⟨r, hr, hr'⟩
    step as ⟨o1, ho1⟩
    step as ⟨j1, hj1⟩
    refine ⟨_, _, rfl, hj1, ho1 ▸ vec_push ho hr ?_⟩
    rw [if_neg (by omega), Nat.add_sub_cancel_left, hr', hu', hw', ht', hs', forced, bodyR, eval_finsetSum,
      eval_pf (by omega)]
    have e1 : ∀ i, (term p (fun i => C (F i)) i).eval y = term p F i := fun i => by
      simpa using map_term (p := p) (evalRingHom y) (fun i => C (F i)) i
    have e2 := fun i => eval_ip h hp.tk.root hp.k.1 hp.kinv.2 (fun c => cf j.val (i * p.k.val + c)) y
    simp only [eval_mul, e1, e2, sum_range_succ, hb, hi3]
    generalize ∑ i ∈ range p.dq1.val, (_ : ZMod q) = a
    generalize ∑ i ∈ range (p.m.val + p.quad.val.length), (_ : ZMod q) = b
    simp
    ring
  · intro o i hi
    simp only [nizk_b.full_column_loop.body]
    rw [if_neg (by scalar_tac)]

theorem sums_ok_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (qs : Slice VecU) (t : Slice U64)
    {Q : ℕ → ℕ → ZMod q} {tf} (hq : IsMat q p.rho.val p.dq1.val qs.val Q) (ht : IsVec q p.rho.val t.val tf) :
    nizk_b.sums_ok z p qs t ⦃ b => b = true ↔ ∀ j < p.rho.val, sumR p.k.val logk ψk (pf p.dq1.val (Q j)) = tf j ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.rho; have := hp.dq1
  have hq27 : 2 ^ 27 < q := by rcases h.ok with h | h <;> omega
  unfold nizk_b.sums_ok nizk_b.sums_ok_loop
  refine count_loop _ p.rho.val (fun n (b : Bool) => b = true ↔
    ∀ j < n, sumR p.k.val logk ψk (pf p.dq1.val (Q j)) = tf j) _ (by simp) ?_ ?_
  · intro b j hj hb
    simp only [nizk_b.sums_ok_loop.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨k, hk⟩
    have hk' : k.val = p.k.val := by rw [hk]; scalar_tac
    step with row_spec qs j hq hj as ⟨v, hv⟩
    step with mean_spec h hp _ (isVec_pf (dv hv)) (pf_deg (by omega) _) as ⟨s, hs, hs'⟩
    step with mul_spec h k s (by omega) hs as ⟨x, hx, hx'⟩
    step with ent_spec t j ht hj as ⟨y, hy, hy'⟩
    have e : x = y ↔ sumR p.k.val logk ψk (pf p.dq1.val (Q j.val)) = tf j.val := by
      rw [← hs', ← hk', ← hx', ← hy']
      refine ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq ?_⟩
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    have key : (if (x != y) = true then ok false else ok b : Result Bool) ⦃ r => r = true ↔
        ∀ i < j.val + 1, sumR p.k.val logk ψk (pf p.dq1.val (Q i)) = tf i ⦄ := by
      rw [Nat.forall_lt_succ_right, ← hb, ← e]
      split <;> simp_all
    step with key as ⟨r, hr⟩
    step as ⟨j1, hj1⟩
    exact ⟨_, _, rfl, hj1, hr⟩
  · intro o i hi
    simp only [nizk_b.sums_ok_loop.body]
    rw [if_neg (by scalar_tac)]

end Sylvanite.Impl.B
