import Sylvanite.Proof.Impl.NizkSumcheck
import Sylvanite.Proof.Impl.NizkRowsA
import Sylvanite.Proof.Impl.NizkForm
import Sylvanite.Proof.Impl.NizkDecsStart
import Sylvanite.Proof.Impl.NizkDecsFinish
/-! The prover of the client proof computes the specification's proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ} {p : nizk_a.ParamsA} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))]
  {St : Type} {s : St} {p₀ : Nizk.Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val}
  {p₁ : Nizk.Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val}
  {t : ntt.Ntt} {key : Slice (alloc.vec.Vec VecU)} {st : nizk_a.Stmt} {M : ℕ → ℕ → ZMod q} {ct : ℕ → ZMod q}

/-- Plane `t` of `∑ g(slot i) P_i + g(top) u₁ + g(0) u₀` from the planes of its parts. -/
theorem vMat_sum {e : ℕ} [NeZero e] {β : ZMod q} {m μ : ℕ} (g : ℕ → Kx e β) (R : ℕ → ZMod q) (P : Fin m → ZMod q)
    (u₀ u₁ : Kx e β) (hP : ∀ i : Fin m, R i = P i) (h1 : ∀ t < e, R (m + t) = kco u₁ t)
    (h0 : ∀ t < e, R (m + e + t) = kco u₀ t) (t : ℕ) :
    ∑ j ∈ range (m + e + e), vMat m μ g t j * R j =
      kco (∑ r : Fin m, g (slot μ r) * algebraMap _ _ (P r) + g 0 * u₀ + g (2 ^ μ - 1) * u₁) t := by
  rw [sum_range_add, sum_range_add, kco_add, kco_add, kco_sum, kco_mul (g 0), kco_mul (g _) u₁, Finset.sum_range,
    add_right_comm]
  congr 1
  · congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [vMat, if_pos r.2, hP, mul_comm (g _), ← Algebra.smul_def, kco_smul, mul_comm]
    · refine sum_congr rfl fun j hj => ?_
      rw [vMat, if_neg (by omega), if_neg (by omega), h0 j (mem_range.1 hj), Nat.add_sub_cancel_left]
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [vMat, if_neg (by omega), if_pos (by omega), h1 j this, Nat.add_sub_cancel_left]

theorem rounds_spec (hz : Zq.WF z q) (hp : ParamsA.WF q p B) {enc W co R ys pre L} (hy : ys.length = 3)
    (hL : L ≤ 2 ^ 29) (h3 : Array U64 num(digestWords)#usize) (a rows : Slice VecU) (out : VecU)
    (ha : FormRep a.val ((ParamsA.tail p z.bits.val B p₀ p₁).formA s (ys.getD 1 default)
      ((ParamsA.tail p z.bits.val B p₀ p₁).chalγ ys)))
    (hR : RowsRep (TailA.rowIx p.m.val p.e.val) rows.val ((ParamsA.tail p z.bits.val B p₀ p₁).rows W co) co.M)
    (hs : ScState z B p p₀ p₁ enc s W co R ys pre L 0 (digestV h3) out.val []) :
    nizk_a.rounds z p h3 a rows out ⦃ r out' => match r with
      | none => R = none
      | some h => ∃ ms xs, R = some (digestV h, ms, xs) ∧
          wordsV out'.val = pre ++ (ParamsA.codec (q := q) p z.bits.val enc).encMsgs 0 ms ∧ out'.val.length ≤ 2 ^ 30 ⦄ := by
  unfold nizk_a.rounds
  have hmu := hp.mu
  have he := hp.ext.le
  have := usize_max_ge
  have hb := hz.bits48
  have hd1 := hp.d1
  have hk := hp.sizes.2
  have hell := hp.decs.ell.2
  have hm := hp.mk_le
  set T := ParamsA.tail p z.bits.val B p₀ p₁
  have hM := hR.mat
  set F : ℕ → ℕ → ZMod q := fun i c => if h : i < p.m.val + p.e.val + p.e.val then
    (T.rows W co ((TailA.rowIx p.m.val p.e.val).symm ⟨i, h⟩)).coeff c
    else ext0 (ext0 co.M (i - (p.m.val + p.e.val + p.e.val))) c
  have hF : ∀ x : TailA.Row p.m.val p.e.val, ∀ c, F (TailA.rowIx _ _ x) c = (T.rows W co x).coeff c := fun x c => by
    simp only [F, Fin.is_lt, _root_.dite_true, Fin.eta, Equiv.symm_apply_apply]
  have hpl : ∀ (U : Polynomial (Kx p.e.val (p.beta.val : ZMod q))) t (ht : t < p.e.val), ∀ c < p.k.val + p.decs.ell.val + 1,
      (T.plane U ⟨t, ht⟩).coeff c = kco (U.coeff c) t := fun U t ht c hc => by
    rw [TailA.plane, Polynomial.ofFn_coeff_eq_val_of_lt _ hc, kco, dif_pos ht]; rfl
  have fP : ∀ i : Fin p.m.val, ∀ j < p.k.val + p.decs.ell.val + 1, F i j = (TailA.rowW W co.ρ i).coeff j :=
    fun i j _ => hF (.inl (.inl i)) j
  have f1 : ∀ t < p.e.val, ∀ j < p.k.val + p.decs.ell.val + 1, F (p.m.val + t) j = kco ((TailA.U₁ co).coeff j) t :=
    fun t ht j hj => (hF (.inl (.inr ⟨t, ht⟩)) j).trans (hpl _ t ht j hj)
  have f0 : ∀ t < p.e.val, ∀ j < p.k.val + p.decs.ell.val + 1,
      F (p.m.val + p.e.val + t) j = kco ((TailA.U₀ co).coeff j) t :=
    fun t ht j hj => (hF (.inr ⟨t, ht⟩) j).trans (hpl _ t ht j hj)
  step with slots_spec p.mu p.m hmu.1 hmu.2 hp.cube.1 as ⟨sl, hsl, hsv⟩
  rw [← deref_val] at hsl hsv
  step with cube_a_spec hz hp _ a hsl hsv ha as ⟨ca, hca⟩
  step with cube_w_spec hp _ rows hsl hsv hM (by omega) (by omega) fP f1 f0 as ⟨cw, hcw⟩
  have hca' : IsCube (2 ^ p.mu.val) p.k.val ca.val fun i =>
      ext0 (TailA.tabA p.mu.val (T.formA s (ys.getD 1 default) (T.chalγ ys)) i) := by
    convert hca using 4
    funext r c
    have : 0 < p.k.val := by have := c.2; omega
    simp [ext2, ext0, Nat.mul_comm r.val, Nat.mul_add_div this, Nat.div_eq_of_lt c.2, Nat.mod_eq_of_lt c.2, T]
  step with sumcheck_spec hz hp hy hL h3 ca cw out rfl rfl hca' hcw hs as ⟨o, out1, ho⟩
  cases o with
  | none => simpa using ho
  | some x =>
    obtain ⟨r, h4⟩ := x
    obtain ⟨rs, hrs, ms, xs, tl, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ho
    dsimp only at hrs b3 b5 ⊢
    step with eq_table_spec hz hp _ ((deref_val r).symm ▸ hrs) b9 as ⟨eq, heq⟩
    step with v_matrix_spec hz hp _ _ ((deref_val eq).symm ▸ heq) hsl hsv as ⟨vm, hvm⟩
    have hed : p.e.val * p.decs.d1.val ≤ 8 * 2 ^ 11 := Nat.mul_le_mul he (by omega)
    step with combine_spec hz _ rows p.decs.d1 ((deref_val vm).symm ▸ hvm) hM as ⟨v, hv⟩
    step with packedF_spec hz _ ((deref_val v).symm ▸ hv) as ⟨vw, hvw, hvl⟩
    have : vw.val.length ≤ 2 ^ 14 := by
      have := Nat.mul_le_mul hed hb
      rw [hvl, packedWords]; omega
    step with extend_u64 out1 vw.deref (by rw [deref_val]; omega) as ⟨o2, ho2⟩
    simp only [lift, bind_tc_ok]
    have hc := cast_u32 p.mu
    step as ⟨i, ei⟩
    step with absorb_spec hp.decs as ⟨h5, hh5⟩
    rw [deref_val] at ho2 hh5
    rw [ei, hc] at hh5
    have hlen : (ys ++ tl).length = 3 + p.mu.val := by rw [← b3]; simp; omega
    set V := Polynomial.toFn (p.k.val + p.decs.ell.val + 1) (foldAll p.mu.val rs
      (TailA.tabW p.mu.val (TailA.rowW W co.ρ) (TailA.U₀ co) (TailA.U₁ co)) 0)
    have hmsg : T.iop.msg s W co (ys ++ tl) = .v V := by
      show TailA.msg _ _ _ _ _ = _
      unfold TailA.msg
      rw [if_neg (by omega), if_neg (by omega), if_neg (by show ¬ _ < p.mu.val + 3; omega), ← b8]
      rfl
    have henc : (ParamsA.codec (q := q) p z.bits.val enc).msg (2 + p.mu.val) (.v V) = some (wordsV vw.val) := by
      refine (if_pos rfl).trans ?_
      rw [hvw, rowMajor_eq, hd1]
      congr 2
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      have h1 : i / (p.k.val + p.decs.ell.val + 1) < p.e.val := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have h2 : i % (p.k.val + p.decs.ell.val + 1) < p.k.val + p.decs.ell.val + 1 := Nat.mod_lt _ (by omega)
      rw [vMat_sum _ _ _ _ _ (fun r => fP r _ h2) (fun t ht => f1 t ht _ h2) (fun t ht => f0 t ht _ h2)]
      simp only [ext2, ext0, h1, h2, _root_.dite_true, V, TailA.foldAll_tabW hmu.1 hp.cube.1 b9, kco, Polynomial.toFn]
      simp [Polynomial.coeff_map]
    refine ⟨ms ++ [.v V], ys ++ tl, ?_, ?_, by rw [ho2]; simp; omega⟩
    · rw [b5, show p.mu.val + 1 - p.mu.val = 0 + 1 by omega, restA,
        rounds_succ _ _ _ _ _ _ _ _ _ (by omega) hp.decs.blocks.2.2
          (x := rawChal (Decs.dom p.decs) B (2 + p.mu.val) (digestV h4)) (mi := .v V) (by rw [b1]; rfl)
          (by rw [b3, hmsg]), b3, if_pos (show T.iop.ok s _ _ = true from b4 _), b1,
        oracle_absorb _ _ (by omega) henc, hh5]
      rfl
    · rw [encMsgs_append, zero_add, b2, henc, ← List.append_assoc, ← b6, ho2]; simp [wordsV]

private theorem len1 {α} (a : α) : ([] ++ [a]).length = 1 := rfl
private theorem len2 {α} (a b : α) : ([] ++ [a] ++ [b]).length = 2 := rfl

theorem prove_a_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (enc : St → Option (List Byte)) (roots : Slice U64)
    (hr : IsVec q (2 ^ p.decs.logn.val) roots.val fun k => (p.decs.psi.val : ZMod q) ^ brv p.decs.logn.val k)
    (h0 : Merkle.Dg) (hh : digestV h0 = ((ParamsA.codec (q := q) p z.bits.val enc).oracle B hashFn).hash (.init s))
    (w ev y coins : Slice U64) {fw fy fc} {N : ℕ} (hw : IsVec q p.nw.val w.val fw)
    (he : IsVec q p.ne.val ev.val fun a => ct a - ∑ i ∈ range p.nw.val, M a i * fw i)
    (hy : IsVec q (p.p1.rows.val + p.p2.rows.val) y.val fy) (hc : IsVec q N coins.val fc)
    (hN : ParamsA.nCoins p ≤ N) {c} (hcr : CoinsRep (Kx.basis p.e.val (p.beta.val : ZMod q)) fc c) :
    nizk_a.prove_a z t roots p key st h0 w ev y coins ⦃ r => r.map (fun v => wordsV v.val) =
      (ParamsA.codec (q := q) p z.bits.val enc).prove (ParamsA.tail p z.bits.val B p₀ p₁).iop hashFn s
        (tableOf _ _ (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0))) c ⦄ := by
  unfold nizk_a.prove_a
  have := usize_max_ge
  have hb := h.bits48
  have hB := hp.decs.blocks.2.2
  have hm := hp.mk_le
  set T := ParamsA.tail p z.bits.val B p₀ p₁
  set C := ParamsA.codec (q := q) p z.bits.val enc
  set W := tableOf p.m.val p.k.val (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0)) with hW
  rw [prove_eq, ← hh]
  step with rows_a_spec h hp T w y coins hw hy hc hN c hcr as ⟨rows, hrows⟩
  rw [← hW, ← deref_val] at hrows
  set tr := treeOf C.toWire B T.iop.logN (T.iop.leaf s W c)
  set h1 := hRoot C.dom (digestV h0) (tr 1)
  step with start_spec h hp.decs _ hp.nr rfl hp.d1 C.toWire rfl rfl roots hr h0 _ hrows (t := tr) (h1 := h1) rfl rfl
    as ⟨o, ho⟩
  set x0 := rawChal (Decs.dom p.decs) B 0 h1
  show _ ⦃ r => _ = Option.bind (T.iop.rounds (m := Id) _ s W c (p.mu.val + 2 + 1) h1 [] []) _ ⦄
  rw [rounds_succ C T.iop s W c _ h1 [] [] (by simp) hB (x := x0) rfl rfl]
  have ok0 : ∀ ms, T.iop.ok s ms ([] ++ [x0]) = (T.decΓ x0).isSome := fun _ => rfl
  rw [ok0]
  change Option.Rel _ o (T.decΓ x0) at ho
  generalize hΓ : T.decΓ x0 = dΓ at ho
  cases ho with
  | none => simp
  | @some o Γ ho =>
  obtain ⟨tree, out, h2⟩ := o
  obtain ⟨a1, a2, a3, a4⟩ := ho
  dsimp only at a1 a2 a3 a4 ⊢
  have m0 : T.iop.msg s W c ([] ++ [x0]) = .c (degMsg Γ (T.rows W c) c.M) := by
    show TailA.Msg.c (degMsg ((T.decΓ x0).getD 0) _ _) = _
    rw [hΓ]; rfl
  have e0 : C.msg 0 (.c (degMsg Γ (T.rows W c) c.M)) = some (packF z.bits.val (rowMajor (degMsg Γ (T.rows W c) c.M))) := rfl
  rw [m0, if_pos (by rfl), List.length_nil, oracle_absorb _ _ (by norm_num) e0]
  change _ ⦃ r => _ = Option.bind (T.iop.rounds (m := Id) _ s W c (p.mu.val + 1 + 1)
    (hAbs (Decs.dom p.decs) 0 h1 _) _ _) _ ⦄
  rw [← a4]
  set x1 := rawChal (Decs.dom p.decs) B 1 (digestV h2)
  rw [rounds_succ C T.iop s W c _ (digestV h2) _ ([] ++ [x0]) (by rw [len1]; norm_num) hB (x := x1)
    (by rw [len1]; rfl) rfl]
  set zf := (Front.ofProj p₀ p₁).proj s x1 W with hzf
  have m1 : T.iop.msg s W c ([] ++ [x0] ++ [x1]) = .z zf := rfl
  have ok1 : ∀ m, T.iop.ok s ([] ++ [m] ++ [.z zf]) ([] ++ [x0] ++ [x1]) = (Front.ofProj (B := B) p₀ p₁).zok s zf :=
    fun _ => rfl
  rw [m1, ok1]
  step with expand_r_spec hp.decs h2 0#u64 p.p1 hp.p1 0 rfl as ⟨r1, hr1⟩
  step with expand_r_spec hp.decs h2 1#u64 p.p2 hp.p2 1 rfl as ⟨r2, hr2⟩
  rw [← deref_val] at hr1 hr2
  step with to_vec_u64 as ⟨s1, hs1⟩
  have lw := hw.len
  have le := he.len
  have := hp.fits
  have := hp.sizes
  have ls : s1.val.length = p.nw.val := by rw [hs1, lw]
  step with extend_u64 s1 ev (by omega) as ⟨s2, hs2⟩
  have hv := hw.append he
  rw [← hs1, ← hs2, ← deref_val] at hv
  step with z_words_spec h hp hs _ _ _ y hr1 hr2 hv (fun _ _ => rfl) hy hzf as ⟨o1, ho1⟩
  cases o1 with
  | none => rw [if_neg (ne_true_of_eq_false (show (Front.ofProj (B := B) p₀ p₁).zok s zf = false from ho1))]; simp
  | some zw =>
  obtain ⟨c1, c2, c3⟩ := ho1
  have e1 : C.msg 1 (.z zf) = some (wordsV zw.val) := c2
  have lo : out.val.length + zw.val.length ≤ 2 ^ 29 := by
    have b1 : p.decs.eta.val * (p.k.val + p.decs.ell.val + 1) * z.bits.val ≤ 2 ^ 8 * 2 ^ 11 * 48 :=
      Nat.mul_le_mul (Nat.mul_le_mul hp.decs.rows.2.2 (by have := hp.decs.ell.2; omega)) hb
    have zb : ∀ r : nizk_proj.Proj, Proj.WF q r B → r.rows.val * r.zb.val ≤ 2 ^ 10 * 48 := fun r hr =>
      Nat.mul_le_mul hr.rows.2 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 (hr.zb.2.trans_lt h.lt48)).le
    have := zb _ hp.p1
    have := zb _ hp.p2
    rw [a3, c3]; simp only [packedWords]; omega
  rw [if_pos c1]
  dsimp only
  step with extend_u64 out zw.deref (by rw [deref_val]; omega) as ⟨out1, ho⟩
  step with absorb_spec hp.decs as ⟨h3, hh3⟩
  rw [deref_val] at ho hh3
  rw [len1, oracle_absorb _ _ (by norm_num) e1]
  change _ ⦃ r => _ = Option.bind (T.iop.rounds (m := Id) _ s W c (p.mu.val + 1)
    (hAbs (Decs.dom p.decs) 1 _ _) _ _) _ ⦄
  rw [← show digestV h3 = hAbs (Decs.dom p.decs) 1 _ _ from hh3]
  set x2 := rawChal (Decs.dom p.decs) B 2 (digestV h3)
  have ok2 : ∀ ms, T.ok s ms [x0, x1, x2] = (T.decγ x2).isSome := fun _ => rfl
  step with batching_spec (p₀ := p₀) (p₁ := p₁) h hp h3 as ⟨o2, ho2⟩
  change Option.Rel _ o2 (T.decγ x2) at ho2
  generalize hγ : T.decγ x2 = dγ at ho2 ok2
  cases ho2 with
  | none =>
    rw [rounds_succ C T.iop s W c _ (digestV h3) _ ([] ++ [x0] ++ [x1]) (by rw [len2]; norm_num) hB (x := x2)
      (by rw [len2]; rfl) rfl,
      if_neg]
    · simp
    · exact ne_true_of_eq_false (ok2 [])
  | @some gam γ hg =>
  dsimp only
  rw [← deref_val] at hg
  step with pull_back_spec h hp _ _ _ hr1 hr2 hg as ⟨g, hG⟩
  step with form_spec h hp hs _ _ ((deref_val g).symm ▸ hG) hg z.bits.val as ⟨a, ha⟩
  have hγ' : T.chalγ [x0, x1, x2] = γ := by show (T.decγ x2).getD 0 = γ; rw [hγ]; rfl
  set R := T.iop.rounds (m := Id) (C.oracle B hashFn) s W c (p.mu.val + 1) (digestV h3)
    ([] ++ [.c (degMsg Γ (T.rows W c) c.M)] ++ [.z zf]) ([] ++ [x0] ++ [x1]) with hR
  have sc : ScState z B p p₀ p₁ enc s W c R [x0, x1, x2] (List.ofFn (tr 1)) (2 ^ 29) 0 (digestV h3) out1.val [] :=
    ⟨_, _, [], len2 _ _, len2 _ _, rfl, fun ms => ok2 ms, hR, by
      rw [encMsgs_append, encMsgs_append]
      simp only [Codec.encMsgs, List.length_nil, List.length_append, List.length_singleton, add_zero, zero_add]
      rw [e0, e1, ho, wordsV, List.map_append]
      exact (congrArg (· ++ wordsV zw.val) a2).trans (List.append_assoc ..), by rw [ho]; simpa using lo, rfl, rfl⟩
  step with rounds_spec h hp rfl le_rfl h3 _ _ out1 (by rw [hγ', deref_val]; exact ha) hrows sc as ⟨o3, out2, ho3⟩
  cases o3 with
  | none => rw [show R = none from ho3]; simp
  | some h5 =>
  obtain ⟨ms, xs, d1, d2, d3⟩ := ho3
  dsimp only
  step with finish_spec h hp.decs _ hp.nr rfl hp.d1 hp.nopen finSumFinEquiv Sum.inl (fun _ => rfl) C T.iop rfl rfl rfl
    rfl rfl rfl (fun _ _ => rfl) h5 _ hrows _ ((deref_val tree).symm ▸ a1) out2 d3 as ⟨r, hr⟩
  rw [hr, show R = _ from d1, d2]
  simp only [Option.bind_some, List.append_assoc]
  rfl

end Sylvanite.Impl
