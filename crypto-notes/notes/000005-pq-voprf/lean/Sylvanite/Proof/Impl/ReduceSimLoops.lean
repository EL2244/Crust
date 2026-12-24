import Sylvanite.Proof.Impl.ReduceSimDefs
import Sylvanite.Proof.Impl.WireBytes
/-! The helpers of the key-proof simulator. -/
open Aeneas Aeneas.Std Result sylvanite_core sylvanite_reduce Finset Sylvanite.Hash
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk B Impl.Merkle

theorem string_spec (tg : U64) (x y : Slice U64) (hl : x.val.length + y.val.length ≤ 2 ^ 20) :
    publish.string tg x y ⦃ r => bytesV r.val = hashIn tg.bv (wordsV x.val ++ wordsV y.val) ∧
      r.val.length = 8 * (1 + x.val.length + y.val.length) ⦄ := by
  have := usize_big
  have len : ∀ w : List U64, (bytes (wordsV w)).length = 8 * w.length := fun w => by
    rw [bytes, Fips202.length_flatMap_const _ 8 (fun _ => by simp [Fips202.bytesOfLane])]; simp [wordsV]
  unfold publish.string
  step as ⟨s, hs⟩
  have hs' : s.val = [tg] := by rw [hs]; rfl
  step with words_to_bytes_spec' s (alloc.vec.Vec.new U8) (by simp [hs']; omega) as ⟨o, ho⟩
  have l0 : o.val.length = 8 := by simpa [len, hs'] using congrArg List.length ho
  step with words_to_bytes_spec' x o (by simp only [alloc.vec.Vec.length, Slice.length]; omega) as ⟨o1, ho1⟩
  have l1 : o1.val.length = 8 + 8 * x.val.length := by simpa [len, l0] using congrArg List.length ho1
  apply WP.spec_mono (words_to_bytes_spec' y o1 (by simp only [alloc.vec.Vec.length, Slice.length]; omega))
  intro o2 ho2
  have l2 : o2.val.length = 8 + 8 * x.val.length + 8 * y.val.length := by
    simpa [len, l1] using congrArg List.length ho2
  refine ⟨?_, by omega⟩
  rw [ho2, ho1, ho, hs']
  simp [hashIn, bytes, wordsV, bytesV]

/-- The entry that gives the string `b` the digest `d`. -/
def setTo (b : List Byte) (d : Digest) : List Byte × Block := (b, patchB d (hashFn b))

theorem entry_spec (tg : U64) (x y : Slice U64) (dg : Dg) (hl : x.val.length + y.val.length ≤ 2 ^ 20) :
    publish.entry tg x y dg ⦃ r => entV r = setTo (hashIn tg.bv (wordsV x.val ++ wordsV y.val)) (digestV dg) ∧
      r.1.val.length ≤ 2 ^ 24 ⦄ := by
  unfold publish.entry params.HW
  step as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s, back, _, ls, hk⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s dg.to_slice (by simpa using ls) as ⟨t, ht⟩
  step with string_spec tg x y hl as ⟨v, h1, h2⟩
  refine ⟨Prod.ext h1 ?_, by omega⟩
  simp only [entV, setTo, ← hb]
  funext i
  have := i.2
  simp only [blockV, patchB, digestV, hk, ht, Array.val_to_slice]
  split <;> simp_lists

theorem digests_spec (n : Usize) (c : Slice U64) (hl : num(digestWords) * n.val ≤ c.val.length) :
    publish.digests n c ⦃ r => Digests n.val r.val (Consts.digestOf (wordsV c.val)) ⦄ := by
  have := c.property
  unfold publish.digests publish.digests_loop
  refine count_loop _ n.val (fun i (o : alloc.vec.Vec Dg) => Digests i o.val (Consts.digestOf (wordsV c.val))) _
    ⟨rfl, by simp⟩ ?_ ?_
  · intro o i hi ⟨h1, h2⟩
    simp only [publish.digests_loop.body, params.HW, bind_tc_ok]
    rw [if_pos (by scalar_tac)]
    step as ⟨a', ha'⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨s, hs, hs'⟩
    step with digest_at_spec s (by omega) as ⟨d, hd⟩
    step as ⟨o1, ho1⟩
    step as ⟨j, hj⟩
    refine ⟨_, _, rfl, hj, by simp [ho1, h1], fun u hu => ?_⟩
    rw [ho1, get_append]
    split_ifs with e
    · exact h2 u (h1 ▸ e)
    · obtain rfl : u = i.val := by omega
      funext v
      have := congrArg (·.getD v.val 0) hd
      have hv := v.2
      simp only [h1, Nat.sub_self, List.getElem!_cons_zero]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn] at this
      rw [this]
      simp [hs, wordsV, List.slice, ha', ha, hb, hv, Consts.digestOf]
  · intro o i hi
    simp only [publish.digests_loop.body]
    rw [if_neg (by scalar_tac)]

variable {q B : ℕ} {z : zq.Zq} {p : nizk_decs.Decs}

/-- `out'` is `out` followed by short entries that read as `l`. -/
def Pushed (out out' : alloc.vec.Vec Entry) (l : List (List Byte × Block)) : Prop :=
  ∃ es, out'.val = out.val ++ es ∧ es.map entV = l ∧ ∀ e ∈ es, e.1.val.length ≤ 2 ^ 24

omit [Hashing 𝒪] in
theorem Pushed.len {a b l} (h : Pushed a b l) : b.val.length = a.val.length + l.length := by
  obtain ⟨es, h1, rfl, -⟩ := h; simp [h1]

omit [Hashing 𝒪] in
theorem Pushed.trans {a b c l l'} (h : Pushed a b l) (h' : Pushed b c l') : Pushed a c (l ++ l') := by
  obtain ⟨es, h1, rfl, h3⟩ := h; obtain ⟨es', k1, rfl, k3⟩ := h'
  exact ⟨es ++ es', by simp [k1, h1], by simp, fun e he => (List.mem_append.1 he).elim (h3 e) (k3 e)⟩

omit [Hashing 𝒪] in
theorem Pushed.one {a b : alloc.vec.Vec Entry} {e x} (h : b.val = a.val ++ [e]) (he : entV e = x)
    (hl : e.1.val.length ≤ 2 ^ 24) : Pushed a b [x] := ⟨[e], h, by simp [he], by simpa⟩

theorem push_nodes_spec (hp : Decs.WF q p B) (tree : Slice Dg) {td} (ht : Digests (2 * 2 ^ p.logn.val) tree.val td)
    (out : alloc.vec.Vec Entry) (ho : out.val.length ≤ 2 ^ 25) :
    publish.push_nodes p tree out ⦃ r => Pushed out r ((List.range (2 ^ p.logn.val - 1)).map fun j =>
      setTo (hashIn (tag (Decs.dom p + 3) (j + 1)) (List.ofFn (td (2 * (j + 1))) ++ List.ofFn (td (2 * (j + 1) + 1))))
        (td (j + 1))) ⦄ := by
  have := usize_big
  have pn : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hp.logn
  have pp : 0 < 2 ^ p.logn.val := by positivity
  have l := ht.1
  unfold publish.push_nodes publish.push_nodes_loop
  apply loop.spec_decr_nat (fun x : alloc.vec.Vec Entry × Usize => 2 ^ p.logn.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 2 ^ p.logn.val ∧ Pushed out x.1 ((List.range (x.2.val - 1)).map fun j =>
      setTo (hashIn (tag (Decs.dom p + 3) (j + 1)) (List.ofFn (td (2 * (j + 1))) ++ List.ofFn (td (2 * (j + 1) + 1))))
        (td (j + 1))))
  · rintro ⟨o, i⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2 ⊢
    have lo := h2.len
    simp only [List.length_map, List.length_range] at lo
    unfold publish.push_nodes_loop.body
    step as ⟨n, hn⟩
    have hn' : n.val = 2 ^ p.logn.val := by simp [hn, l]
    split
    · have hi : i.val < 2 ^ p.logn.val := by scalar_tac
      have e3 : tags.N_NODE.val = 3 := by simp [tags.N_NODE]
      step with dtag_spec hp tags.N_NODE i (by omega) (by omega) as ⟨tg, htg⟩
      step as ⟨a, ha⟩
      step with sidx as ⟨x, hx⟩
      step as ⟨s, hs⟩
      step as ⟨b, hb⟩
      step with sidx as ⟨y, hy⟩
      step as ⟨s1, hs1⟩
      step with sidx as ⟨w, hw⟩
      step with entry_spec tg s s1 w (by simp [hs, hs1]) as ⟨e, e1, e2⟩
      step as ⟨o1, ho1⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hj, show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.range_succ, List.map_append]
      refine h2.trans (.one ho1 ?_ e2)
      beta_reduce
      rw [e1, htg, e3, hs, hs1, show i.val - 1 + 1 = i.val by omega, ← ht.2 _ (by omega), ← ht.2 _ (by omega),
        ← ht.2 i.val (by omega), ofFn_digestV, ofFn_digestV, hx, hy, hw, hb, ha]
      simp
    · have : i.val = 2 ^ p.logn.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, pp, [], by simp, rfl, by simp⟩

theorem push_leaves_spec [Fact q.Prime] {ι : Type} {n η d : ℕ} (h : Zq.WF z q) (hp : Decs.WF q p B)
    (ix : ι ≃ Fin n) (hn : p.nr.val = n) (hη : p.eta.val = η) (hd : p.d1.val = d + 1) (rows : Slice VecU) {P M}
    (hR : RowsRep ix rows.val P (M : Polys (ZMod q) η d)) (pos : Slice Usize) (hl : pos.val.length ≤ 2 ^ 8)
    (hpos : ∀ x ∈ pos.val, x.val < 2 ^ p.logn.val) (tree : Slice Dg) {td}
    (ht : Digests (2 * 2 ^ p.logn.val) tree.val td) (out : alloc.vec.Vec Entry) (ho : out.val.length ≤ 2 ^ 26) :
    publish.push_leaves z p rows pos tree out ⦃ r => Pushed out r ((idsV pos.val).map fun x =>
      setTo (hashIn (tag (Decs.dom p + 2) (2 ^ p.logn.val + x)) (encLeaf z.bits.val ix
        (leafAt P M (nttPoint p.logn.val (p.psi.val : ZMod q) x)))) (td (2 ^ p.logn.val + x))) ⦄ := by
  have := usize_big
  have hL := hp.logn
  have pn : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hp.logn
  obtain ⟨r1, r2, r3⟩ := hp.rows
  have hd1 : p.d1.val ≤ 2 ^ 14 := hp.d1.2.trans (Nat.pow_le_pow_right (by omega) (by have := hp.lc; omega))
  have l := ht.1
  unfold publish.push_leaves publish.push_leaves_loop
  refine WP.spec_mono (count_loop _ pos.val.length (fun i (o : alloc.vec.Vec Entry) => Pushed out o
    ((idsV (pos.val.take i)).map fun x => setTo (hashIn (tag (Decs.dom p + 2) (2 ^ p.logn.val + x))
      (encLeaf z.bits.val ix (leafAt P M (nttPoint p.logn.val (p.psi.val : ZMod q) x)))) (td (2 ^ p.logn.val + x))))
    _ ⟨[], by simp, rfl, by simp⟩ ?_ ?_) fun r hr => by rwa [List.take_length] at hr
  · intro o i hi h2
    have lo := h2.len
    simp only [idsV, List.length_map, List.length_take] at lo
    simp only [publish.push_leaves_loop.body]
    rw [if_pos (by scalar_tac)]
    step with Merkle.shl_spec p.logn (by omega) as ⟨N, hN'⟩
    step with sidx as ⟨x, hx⟩
    have hx' : x.val < 2 ^ p.logn.val := hpos x (by rw [hx, getElem!_pos pos.val i.val hi]; exact List.getElem_mem hi)
    step as ⟨y, hy⟩
    step with point_powers_spec h hp as ⟨pw, hpw⟩
    have lr : (Slice.len rows).val = n + η := by simp [hR.mat.len]
    step with dots_spec h rows rows.len _ hR.mat (dv hpw) lr.le hd.ge (by omega) as ⟨v, hv⟩
    have e2 : tags.N_LEAF.val = 2 := by simp [tags.N_LEAF]
    step with dtag_spec hp tags.N_LEAF y (by omega) (by omega) as ⟨tg, htg⟩
    step with packedF_spec h v.deref (dv hv) as ⟨w, w1, w2⟩
    have lw : w.val.length ≤ n + η := by rw [w2, lr]; exact pw_le (bits_le h)
    step as ⟨s, hs⟩
    have hs' : s.val = [] := by rw [hs]; rfl
    step with sidx as ⟨a, ha⟩
    step with entry_spec tg w.deref s a (by simp only [val_deref, hs', List.length_nil]; omega) as ⟨e, e1, e3⟩
    step as ⟨o1, ho1⟩
    step as ⟨j, hj⟩
    refine ⟨_, _, rfl, hj, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, idsV, List.map_append, List.map_append]
    refine h2.trans (.one ho1 ?_ e3)
    rw [e1, htg, e2, hs', val_deref, w1, lr, leaf_values ix hR.deg, ha, ht.2 _ (by omega), hy, hN',
      ← getElem!_pos pos.val i.val hi, ← hx]
    simp [wordsV, encLeaf]
  · intro o i hi
    simp only [publish.push_leaves_loop.body]
    rw [if_neg (by scalar_tac)]

section
open Polynomial
variable [Fact q.Prime] {p : nizk_b.ParamsB} {logk logq : ℕ} {ψk ψq : ZMod q}
  {St Con Grp : Type} [Fintype Con] [Fintype Grp] {nz dq : ℕ}
  {T : TailB (ZMod q) St (Raw B) Con Grp p.m.val p.k.val p.decs.ell.val p.decs.eta.val nz p.rho.val 3 dq}
  {c : TailB.Coins (ZMod q) p.m.val p.k.val p.decs.ell.val p.decs.eta.val p.rho.val 3} {f : ℕ → ZMod q}

/-- The rows `R` with `δ j / k` added to mask `j`, for `j < n`. -/
noncomputable def bumped (p : nizk_b.ParamsB) (R : ℕ → (ZMod q)[X]) (δ : ℕ → ZMod q) (n i : ℕ) : (ZMod q)[X] :=
  if p.decs.nopen.val ≤ i ∧ i < p.decs.nopen.val + n then
    R i + C ((p.k.val : ZMod q)⁻¹ * δ (i - p.decs.nopen.val)) else R i

theorem bumped_deg {R : ℕ → (ZMod q)[X]} {d} (hR : ∀ i, (R i).natDegree < d) (δ n i) :
    (bumped p R δ n i).natDegree < d := by
  unfold bumped; split_ifs
  · exact (natDegree_add_le _ _).trans_lt (by rw [natDegree_C]; simpa using hR i)
  · exact hR i

theorem fake_rows_raw (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (ts coins : Slice U64) {N δ}
    (ht : IsVec q p.rho.val ts.val δ) (hf : IsVec q N coins.val f)
    (hN : p.m.val * (p.decs.ell.val + 1) + (4 * p.rho.val + p.decs.eta.val) * p.decs.d1.val ≤ N) :
    publish.fake_rows z p ts coins ⦃ r => IsMat q (p.decs.nr.val + p.decs.eta.val) p.decs.d1.val r.val
      fun i => (bumped p (rowsR p logk ψk (fun _ => 0) f) δ p.rho.val i).coeff ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.d1; have := hp.rho; have := hp.nr; have := hp.nopen; have := ht.len
  have b : p.m.val * p.k.val ≤ 4096 * 512 := Nat.mul_le_mul s3 s2
  have hk : (p.kinv.val : ZMod q) = (p.k.val : ZMod q)⁻¹ := eq_inv_of_mul_eq_one_left hp.kinv.2
  unfold publish.fake_rows publish.fake_rows_loop
  step as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 n rfl as ⟨w, hw, _⟩
  have hw' : IsVec q (p.m.val * p.k.val) w.deref.val fun _ => 0 := by
    rw [val_deref, hw, hn]
    exact .of_get (by simp) fun i hi => by simp [hi, h.pos]
  step with rows_b_raw h hp _ coins hw' hf hN as ⟨rows, hr⟩
  unfold rowsR
  generalize centred p logk ψk _ _ = R at hr ⊢
  refine count_loop _ p.rho.val (fun j (o : alloc.vec.Vec VecU) => IsMat q _ p.decs.d1.val o.val
    fun i => (bumped p R δ j i).coeff) _ (hr.congr fun i _ _ _ => by rw [bumped, if_neg (by omega)]) ?_ ?_
  · intro o j hj ho
    have := ho.len
    simp only [publish.fake_rows_loop.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨i, hi⟩
    have hrow := ho.row i.val (by omega)
    have := hrow.len
    step with vidx_spec as ⟨v1, hv1⟩
    step with vidx_spec as ⟨x, hx⟩
    have hx1 : x.val < q := by rw [hx, hv1]; exact hrow.bd _ (by rw [hrow.len]; omega)
    have hx2 : (x.val : ZMod q) = (R i.val).coeff 0 := by
      have := hrow.val 0 (by omega)
      rw [bumped, if_neg (by omega)] at this
      rw [hx, hv1]; exact this
    step with sidx as ⟨s, hs⟩
    obtain ⟨t1, t2⟩ := ht.get hj
    rw [← hs] at t1 t2
    step with mul_spec h _ _ hp.kinv.1 t1 as ⟨m, hm, hm'⟩
    step with add_spec h as ⟨y, hy, hy'⟩
    step with vget_mut_spec as ⟨v3, bk, hv3, hbk⟩
    step with vget_mut_spec as ⟨_, bk1, _, hbk1⟩
    step as ⟨j1, hj1⟩
    refine ⟨_, _, rfl, hj1, ?_⟩
    rw [hbk]
    refine (ho.set (i := i.val) (by omega) (x := bk1 y) (hbk1 y ▸ hv3 ▸ hrow.set (i := 0) (by omega) hy)).congr
      fun a _ c _ => ?_
    split_ifs with ha
    · subst ha
      have c1 : ¬ (p.decs.nopen.val ≤ i.val ∧ i.val < p.decs.nopen.val + j.val) := by omega
      have c2 : p.decs.nopen.val ≤ i.val ∧ i.val < p.decs.nopen.val + (j.val + 1) := by omega
      simp only [bumped]
      rw [if_neg c1, if_pos c2, coeff_add, coeff_C, show i.val - p.decs.nopen.val = j.val by omega,
        hy', hm', hx2, hk, t2]
      split_ifs with hc
      · subst hc; rfl
      · simp
    · simp only [bumped]
      by_cases c1 : p.decs.nopen.val ≤ a ∧ a < p.decs.nopen.val + j.val
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1, if_neg (by omega)]
  · intro o i hi
    simp only [publish.fake_rows_loop.body]
    rw [if_neg (by scalar_tac)]

theorem bumped_eq (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk) (hc : CoinsB c f)
    (δ : Fin p.rho.val → ZMod q) (a) : bumped p (rowsR p logk ψk (fun _ => 0) f) (ext0 δ) p.rho.val
      (TailB.rowIx _ _ 3 a) = T.rowsδ δ 0 c a := by
  have e := rows_eq (wf := fun _ => 0) h hp hT hc a
  have hn := hp.nopen
  rcases a with (i | ⟨j, s⟩) | j
  · rw [bumped, if_neg (by rw [ix_w]; omega), e]; rfl
  · rw [bumped, if_neg (by rw [ix_b]; omega), e]; rfl
  · rw [bumped, if_pos (by rw [ix_a]; omega), e, ix_a, ← hn, Nat.add_sub_cancel_left, ext0, dif_pos j.2]; rfl

theorem bumped_rep (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk) (hc : CoinsB c f)
    (δ : Fin p.rho.val → ZMod q) {r} (hr : IsMat q (p.decs.nr.val + p.decs.eta.val) p.decs.d1.val r
      fun i => (bumped p (rowsR p logk ψk (fun _ => 0) f) (ext0 δ) p.rho.val i).coeff) :
    RowsRep (TailB.rowIx _ _ 3) r (T.rowsδ δ 0 c) c.M := by
  have h1 := hp.nopen; have hd := hp.d1; have hn := hp.nr
  refine ⟨?_, fun a => ?_⟩
  · rw [hn, hd] at hr
    refine hr.congr fun i hi j hj => ?_
    split_ifs with c1
    · rw [← bumped_eq h hp hT hc, Equiv.apply_symm_apply]
    · have c2 : i - (p.m.val + p.rho.val * 3 + p.rho.val) < p.decs.eta.val := by omega
      rw [bumped, if_neg (by omega), rowsR, centred, if_neg (by omega), rawRow, if_neg (by omega), hd,
        ofFn_coeff_eq_val_of_lt _ hj, ext0, dif_pos hj, ext0, dif_pos c2, hc.M,
        show i - p.m.val = p.rho.val * 3 + p.rho.val + (i - (p.m.val + p.rho.val * 3 + p.rho.val)) by omega]
  · rw [← bumped_eq h hp hT hc]
    exact Nat.le_of_lt_succ ((bumped_deg (centred_deg (rawRow_deg h hp _ _) _) _ _ _).trans_eq hd)

theorem q_polys_bumped (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk)
    (hc : CoinsB c f) (δ : Fin p.rho.val → ZMod q) (rows co : Slice VecU) {cf} {body : Fin p.rho.val → _}
    (hr : IsMat q (p.decs.nr.val + p.decs.eta.val) p.decs.d1.val rows.val
      fun i => (bumped p (rowsR p logk ψk (fun _ => 0) f) (ext0 δ) p.rho.val i).coeff)
    (hco : IsMat q p.rho.val ((p.m.val + p.quad.val.length) * p.k.val) co.val cf)
    (hF : ∀ j : Fin p.rho.val, FormB p.quad.val T.interp (body j) (cf j)) :
    nizk_b.q_polys z p rows co ⦃ o => IsVec q (p.rho.val * (dq + 1)) o.val fun t => ext2 (fun j : Fin p.rho.val =>
      toFn (dq + 1) (T.rowsδ δ 0 c (.inr j) + T.shifted (TailB.rowB c j) + body j (T.rowW 0 c.r)))
        (t / (dq + 1)) (t % (dq + 1)) ⦄ := by
  apply WP.spec_mono (q_polys_raw h hp rows co hr (bumped_deg (centred_deg (rawRow_deg h hp _ _) _) _ _)
    (by omega) hco)
  intro o ho
  rw [hT.dq] at ho
  refine ho.congr fun t ht => ?_
  have h1 : t / (dq + 1) < p.rho.val := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  rw [ext2, ext0, dif_pos (Nat.mod_lt _ (by omega)), ext0, dif_pos h1, mask_eq hp hT, Impl.B.body_eq hp hT (hF ⟨_, h1⟩)]
  have ea := bumped_eq h hp hT hc δ (.inr ⟨_, h1⟩)
  have eb := fun s => bumped_eq h hp hT hc δ (.inl (.inr (⟨_, h1⟩, s)))
  have ew := fun i => bumped_eq h hp hT hc δ (.inl (.inl i))
  simp only [ix_a, ix_b, ix_w, ← hp.nopen] at ea eb ew
  simp only [ea, eb, ew]
  rfl

end

theorem degree_words [Fact q.Prime] {ι : Type} [Fintype ι] {n d : ℕ} (hn : p.nr.val = n) (ix : ι ≃ Fin n)
    (hd : p.d1.val = d + 1) {Γ P} {M : Polys (ZMod q) p.eta.val d} :
    ((List.range (p.eta.val * p.d1.val)).map fun t =>
      (if h : p.nr.val + t / p.d1.val < n then (P (ix.symm ⟨_, h⟩)).coeff (t % p.d1.val)
        else ext0 (ext0 M (p.nr.val + t / p.d1.val - n)) (t % p.d1.val)) +
      ∑ i ∈ range p.nr.val, ext2 (fun j i => Γ j (ix.symm i)) (t / p.d1.val) i *
        (if h : i < n then (P (ix.symm ⟨i, h⟩)).coeff (t % p.d1.val)
          else ext0 (ext0 M (i - n)) (t % p.d1.val))) = rowMajor (degMsg Γ P M) := by
  subst hn
  rw [rowMajor_eq, hd]
  apply List.map_congr_left
  intro u hu
  have u1 : u / (d + 1) < p.eta.val := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.1 hu)
  have u2 : u % (d + 1) < d + 1 := Nat.mod_lt _ (by omega)
  rw [ext2_fin _ u1 u2, dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, ext0_fin M u1,
    degMsg, Polynomial.toFn]
  simp only [LinearMap.pi_apply, Polynomial.lcoeff_apply, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, coeff_ofFn_ext0]
  congr 1
  rw [← ix.symm.sum_comp, Finset.sum_range]
  exact sum_congr rfl fun i _ => by rw [ext2_fin _ u1 i.2, dif_pos i.2]

end Sylvanite.Impl
