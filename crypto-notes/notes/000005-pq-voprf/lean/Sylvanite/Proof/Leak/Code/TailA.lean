import Sylvanite.Proof.Leak.Code.Sumcheck
import Sylvanite.Proof.Leak.Code.Masked
import Sylvanite.Proof.Impl.NizkLinkGen
/-! What the client's prover declassifies. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Nizk Hash
open Leak (Dec.loop Pubs)
open Leak.Of.sylvanite_core
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ} {p : nizk_a.ParamsA} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))]
  {St : Type} {p₀ : Nizk.Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val}
  {p₁ : Nizk.Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val}
  {s : St} {t : ntt.Ntt} {key : Slice (alloc.vec.Vec VecU)} {st : nizk_a.Stmt} {M : ℕ → ℕ → ZMod q} {ct : ℕ → ZMod q}

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))] in
theorem batching_dec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (d : Merkle.Dg) :
    nizk_a.batching.dec z p d ⦃ o => o = Sampler.rejects q z.bits.val (p.e.val * (p.p1.rows.val + p.p2.rows.val))
      ((rawChal (Decs.dom p.decs) B 2 (digestV d)).stream 0) ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  have := usize_max_ge; have j1 := hp.p1.rows.2; have j2 := hp.p2.rows.2
  have a1 : p.e.val * (p.p1.rows.val + p.p2.rows.val) ≤ 8 * 2 ^ 11 := Nat.mul_le_mul b2 (by omega)
  have c5 : tags.N_CHAL.val = 5 := by unfold tags.N_CHAL; rfl
  unfold nizk_a.batching.dec
  step as ⟨n, en⟩
  step with dtag_spec hp.decs tags.N_CHAL 2#usize (by omega) (by simp) as ⟨tg, etg⟩
  step as ⟨i1, e1⟩
  rw [en] at e1; rw [c5] at etg
  rw [← e1]
  exact uniform_chal_dec (B := B) h tg d i1 etg (by simp) (by rw [e1]; exact hp.blocks.1) hp.decs.blocks.2.2

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))] in
theorem z_words_dec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (r1 r2 sv y : Slice U64) {x : Raw B} {fw fe fy} (h1 : RWords p.p1 r1.val x 0) (h2 : RWords p.p2 r2.val x 1)
    (hv : IsVec q (p.nw.val + p.ne.val) sv.val (glue p.nw.val fw fe))
    (he : ∀ a < p.ne.val, fe a = ct a - ∑ i ∈ range p.nw.val, M a i * fw i)
    (hy : IsVec q (p.p1.rows.val + p.p2.rows.val) y.val fy) {zf}
    (hz : zf = (Front.ofProj p₀ p₁).proj s x
      (tableOf _ _ (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0)))) :
    nizk_a.z_words.dec z p r1 r2 sv y ⦃ d => d = Words.bit (p₀.zok fun i => zf (Fin.castAdd _ i)) ++
      if p₀.zok fun i => zf (Fin.castAdd _ i) then Words.bit (p₁.zok fun i => zf (Fin.natAdd _ i)) else [] ⦄ := by
  have := usize_max_ge; have j1 := hp.p1.rows.2; have j2 := hp.p2.rows.2
  rw [proj_honest hp hs x he] at hz
  have k1 := zok_iff p₀ fun r => ∑ j ∈ range p.p1.cols.val, x.bin q p.p1.cols.val 0 r j *
    gatherF p.p1.segs.val (glue p.nw.val fw fe) j + fy (0 + r)
  have k2 := zok_iff p₁ fun r => ∑ j ∈ range p.p2.cols.val, x.bin q p.p2.cols.val 1 r j *
    gatherF p.p2.segs.val (glue p.nw.val fw fe) j + fy (p.p1.rows.val + r)
  rw [hs.test₀.1, hs.test₀.2] at k1; rw [hs.test₁.1, hs.test₁.2] at k2
  simp only [hz, Fin.addCases_left, Fin.addCases_right]
  simp only [zero_add] at k1
  simp only [k1, k2]
  unfold nizk_a.z_words.dec
  step with gather_spec h _ sv (val_deref _) hp.s1 hv as ⟨v, hv1⟩
  step with range_spec y 0#usize p.p1.rows (by simp) (by rw [hy.len]; omega) as ⟨s3, e3⟩
  have y1 : IsVec q p.p1.rows.val s3.val fun i => fy i := by
    rw [e3]; simpa using hy.slice (lo := 0) (hi := p.p1.rows.val) (by omega)
  rw [← val_deref] at hv1
  refine spec_bind' (masked_dec h p.p1 r1 _ s3 hp.p1 h1 hv1 y1) ?_
  rintro _ rfl
  step with masked_spec h p.p1 r1 _ s3 hp.p1 h1 hv1 y1 as ⟨o, ho⟩
  cases o with
  | none => rw [if_neg (mt k1.1 ho)]; simp
  | some u1 =>
    obtain ⟨o1, -⟩ := ho
    simp only
    step with gather_spec h _ sv (val_deref _) hp.s2 hv as ⟨v1, hv2⟩
    step as ⟨i, ei⟩
    step with range_spec y p.p1.rows i (by omega) (by rw [hy.len]; omega) as ⟨s6, e6⟩
    have y2 := (hy.slice (lo := p.p1.rows.val) (hi := i.val) (by omega)).cast (show _ = p.p2.rows.val by omega)
    rw [← e6] at y2
    rw [← val_deref] at hv2
    refine spec_bind' (masked_dec h p.p2 r2 _ s6 hp.p2 h2 hv2 y2) ?_
    rintro _ rfl
    rw [if_pos (k1.2 o1), WP.spec_ok]

theorem rounds_dec (hz : Zq.WF z q) (hp : ParamsA.WF q p B) {enc W co ys l} (hy : ys.length = 3)
    (h3 : Array U64 num(digestWords)#usize) (a rows : Slice VecU) (out : VecU) (hL : out.val.length ≤ 2 ^ 29)
    (ha : FormRep a.val ((ParamsA.tail p z.bits.val B p₀ p₁).formA s (ys.getD 1 default)
      ((ParamsA.tail p z.bits.val B p₀ p₁).chalγ ys)))
    (hR : RowsRep (TailA.rowIx p.m.val p.e.val) rows.val ((ParamsA.tail p z.bits.val B p₀ p₁).rows W co) co.M)
    (hs : ScL z B p p₀ p₁ enc s W co ys l 0 (digestV h3) []) :
    nizk_a.rounds.dec z p h3 a rows out ⦃ d => d = l ⦄ := by
  unfold nizk_a.rounds.dec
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
  exact sumcheck_dec hz hp hy h3 ca cw out hL rfl rfl hca' hcw hs

private theorem len1 {α} (a : α) : ([] ++ [a]).length = 1 := rfl
private theorem len2 {α} (a b : α) : ([] ++ [a] ++ [b]).length = 2 := rfl

theorem prove_a_dec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (enc : St → Option (List Byte)) (roots : Slice U64)
    (hr : IsVec q (2 ^ p.decs.logn.val) roots.val fun k => (p.decs.psi.val : ZMod q) ^ brv p.decs.logn.val k)
    (h0 : Merkle.Dg) (hh : digestV h0 = ((ParamsA.codec (q := q) p z.bits.val enc).oracle B hashFn).hash (.init s))
    (w ev y coins : Slice U64) {fw fy fc} {N : ℕ} (hw : IsVec q p.nw.val w.val fw)
    (he : IsVec q p.ne.val ev.val fun a => ct a - ∑ i ∈ range p.nw.val, M a i * fw i)
    (hy : IsVec q (p.p1.rows.val + p.p2.rows.val) y.val fy) (hc : IsVec q N coins.val fc)
    (hN : ParamsA.nCoins p ≤ N) {c} (hcr : CoinsRep (Kx.basis p.e.val (p.beta.val : ZMod q)) fc c) :
    nizk_a.prove_a.dec z t roots p key st h0 w ev y coins ⦃ d => d =
      ((ParamsA.tail p z.bits.val B p₀ p₁).iop.proveL (m := Id) (shownA z B p p₀ p₁)
        (Raw.tried p.decs.logn.val p.decs.ell.val) ((ParamsA.codec (q := q) p z.bits.val enc).oracle B hashFn) s
        (tableOf _ _ (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0))) c).run.1 ⦄ := by
  unfold nizk_a.prove_a.dec
  have := usize_max_ge
  have hb := h.bits48
  have hB := hp.decs.blocks.2.2
  have hm := hp.mk_le
  set T := ParamsA.tail p z.bits.val B p₀ p₁
  set C := ParamsA.codec (q := q) p z.bits.val enc
  set W := tableOf p.m.val p.k.val (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0)) with hW
  rw [proveL_eq, ← hh]
  step with rows_a_spec h hp T w y coins hw hy hc hN c hcr as ⟨rows, hrows⟩
  rw [← hW, ← deref_val] at hrows
  set tr := treeOf C.toWire B T.iop.logN (T.iop.leaf s W c)
  set h1 := hRoot C.dom (digestV h0) (tr 1)
  refine spec_bind' (start_dec h hp.decs _ hp.nr rfl hp.d1 C.toWire rfl rfl roots hr h0 _ hrows (t := tr) (h1 := h1)
    rfl rfl) ?_
  rintro _ rfl
  step with start_spec h hp.decs _ hp.nr rfl hp.d1 C.toWire rfl rfl roots hr h0 _ hrows (t := tr) (h1 := h1) rfl rfl
    as ⟨o, ho⟩
  set x0 := rawChal (Decs.dom p.decs) B 0 h1
  show _ ⦃ r => _ = roundsW C T.iop _ s W c (p.mu.val + 2 + 1) h1 [] [] ++
    Option.elim (T.iop.rounds (m := Id) _ s W c (p.mu.val + 2 + 1) h1 [] []) _ _ ⦄
  rw [rounds_succ C T.iop s W c _ h1 [] [] (by simp) hB (x := x0) rfl rfl,
    roundsW_succ C T.iop _ s W c _ h1 [] [] (by simp) hB (x := x0) rfl rfl]
  have sh0 : ∀ ms, shownA z B p p₀ p₁ s ms ([] ++ [x0]) = Sampler.rejects q z.bits.val
    (p.decs.eta.val * (p.m.val + p.e.val + p.e.val)) (x0.stream 0) := fun _ => rfl
  rw [sh0]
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
  rw [m0, if_pos (by rfl), if_pos (by rfl), List.length_nil, oracle_absorb _ _ (by norm_num) e0]
  change _ ⦃ r => _ = _ ++ roundsW C T.iop _ s W c (p.mu.val + 1 + 1) (hAbs (Decs.dom p.decs) 0 h1 _) _ _ ++
    Option.elim (T.iop.rounds (m := Id) _ s W c (p.mu.val + 1 + 1) (hAbs (Decs.dom p.decs) 0 h1 _) _ _) _ _ ⦄
  rw [← a4]
  set x1 := rawChal (Decs.dom p.decs) B 1 (digestV h2)
  rw [rounds_succ C T.iop s W c _ (digestV h2) _ ([] ++ [x0]) (by rw [len1]; norm_num) hB (x := x1)
    (by rw [len1]; rfl) rfl,
    roundsW_succ C T.iop _ s W c _ (digestV h2) _ ([] ++ [x0]) (by rw [len1]; norm_num) hB (x := x1)
    (by rw [len1]; rfl) rfl]
  set zf := (Front.ofProj p₀ p₁).proj s x1 W with hzf
  have m1 : T.iop.msg s W c ([] ++ [x0] ++ [x1]) = .z zf := rfl
  have ok1 : ∀ m, T.iop.ok s ([] ++ [m] ++ [.z zf]) ([] ++ [x0] ++ [x1]) = (Front.ofProj (B := B) p₀ p₁).zok s zf :=
    fun _ => rfl
  have sh1 : ∀ m, shownA z B p p₀ p₁ s ([] ++ [m] ++ [.z zf]) ([] ++ [x0] ++ [x1]) =
      x1.binWords p.p1.rows.val p.p1.cols.val 0 ++ x1.binWords p.p2.rows.val p.p2.cols.val 1 ++
        Words.bit (p₀.zok fun i => zf (Fin.castAdd _ i)) ++
        if p₀.zok fun i => zf (Fin.castAdd _ i) then Words.bit (p₁.zok fun i => zf (Fin.natAdd _ i)) else [] :=
    fun _ => rfl
  rw [m1, ok1, sh1]
  refine spec_bind' (expand_r_dec hp.decs h2 0#u64 p.p1 hp.p1 0 rfl) ?_
  rintro _ rfl
  step with expand_r_spec hp.decs h2 0#u64 p.p1 hp.p1 0 rfl as ⟨r1, hr1⟩
  refine spec_bind' (expand_r_dec hp.decs h2 1#u64 p.p2 hp.p2 1 rfl) ?_
  rintro _ rfl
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
  refine spec_bind' (z_words_dec h hp hs _ _ _ y hr1 hr2 hv (fun _ _ => rfl) hy hzf) ?_
  rintro _ rfl
  step with z_words_spec h hp hs _ _ _ y hr1 hr2 hv (fun _ _ => rfl) hy hzf as ⟨o1, ho1⟩
  cases o1 with
  | none => simp [show (Front.ofProj (B := B) p₀ p₁).zok s zf = false from ho1, x1]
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
  rw [if_pos c1, if_pos c1]
  dsimp only
  step with extend_u64 out zw.deref (by rw [deref_val]; omega) as ⟨out1, ho⟩
  step with absorb_spec hp.decs as ⟨h3, hh3⟩
  rw [deref_val] at ho hh3
  rw [len1, oracle_absorb _ _ (by norm_num) e1]
  change _ ⦃ r => _ = _ ++ (_ ++ roundsW C T.iop _ s W c (p.mu.val + 1) (hAbs (Decs.dom p.decs) 1 _ _) _ _) ++
    Option.elim (T.iop.rounds (m := Id) _ s W c (p.mu.val + 1) (hAbs (Decs.dom p.decs) 1 _ _) _ _) _ _ ⦄
  rw [← show digestV h3 = hAbs (Decs.dom p.decs) 1 _ _ from hh3]
  set x2 := rawChal (Decs.dom p.decs) B 2 (digestV h3)
  have ok2 : ∀ ms, T.ok s ms [x0, x1, x2] = (T.decγ x2).isSome := fun _ => rfl
  have sh2 : ∀ ms, shownA z B p p₀ p₁ s ms ([] ++ [x0] ++ [x1] ++ [x2]) = Sampler.rejects q z.bits.val
    (p.e.val * (p.p1.rows.val + p.p2.rows.val)) (x2.stream 0) := fun _ => rfl
  have eW := roundsW_succ C T.iop (shownA z B p p₀ p₁) s W c p.mu.val (digestV h3)
    ([] ++ [.c (degMsg Γ (T.rows W c) c.M)] ++ [.z zf]) ([] ++ [x0] ++ [x1]) (by rw [len2]; norm_num) hB (x := x2)
    (by rw [len2]; rfl) rfl
  rw [sh2] at eW
  refine spec_bind' (batching_dec h hp h3) ?_
  rintro _ rfl
  step with batching_spec (p₀ := p₀) (p₁ := p₁) h hp h3 as ⟨o2, ho2⟩
  change Option.Rel _ o2 (T.decγ x2) at ho2
  generalize hγ : T.decγ x2 = dγ at ho2 ok2
  cases ho2 with
  | none =>
    rw [rounds_succ C T.iop s W c _ (digestV h3) _ ([] ++ [x0] ++ [x1]) (by rw [len2]; norm_num) hB (x := x2)
      (by rw [len2]; rfl) rfl, eW]
    have no : ∀ ms, ¬ T.iop.ok s ms ([] ++ [x0] ++ [x1] ++ [x2]) = true := fun ms => ne_true_of_eq_false (ok2 ms)
    rw [if_neg (no _), if_neg (no _)]
    simp [x1, x2]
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
  have lo1 : out1.val.length ≤ 2 ^ 29 := by rw [ho]; simpa using lo
  refine spec_bind' (rounds_dec (enc := enc) (ys := [x0, x1, x2]) h hp rfl h3 _ _ out1 lo1
    (by rw [hγ', deref_val]; exact ha) hrows ⟨_, _, [], len2 _ _, rfl, fun ms => ok2 ms, eW, rfl, rfl⟩) ?_
  rintro _ rfl
  rw [eW]
  step with rounds_spec h hp rfl le_rfl h3 _ _ out1 (by rw [hγ', deref_val]; exact ha) hrows sc as ⟨o3, out2, ho3⟩
  cases o3 with
  | none => rw [show R = none from ho3]; simp [x1, x2]
  | some h5 =>
  obtain ⟨ms, xs, d1, d2, d3⟩ := ho3
  dsimp only
  refine spec_bind' (finish_dec hp.decs C T.iop rfl rfl rfl h5 _ _ _) ?_
  rintro _ rfl
  rw [show R = _ from d1]
  simp [x1, x2]

section
open Params Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem shownA_eq {z : zq.Zq} {p : nizk_a.ParamsA} [NeZero p.e.val]
    [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod P.q)))] {H : Hashes P} {B fits}
    (hp : PaShape p P) (K : P.FullKey) :
    shownA z B p (clP₀ H hp z.bits.val B fits K) (clP₁ H hp z.bits.val B fits K) =
      (cfgOf p P z.bits.val B fits).shown := by
  funext st ms xs
  simp only [shownA, ClientCfg.shown, hp.cols₀, hp.cols₁]
  rfl

variable {e : ℕ} [NeZero e] {β : ZMod P.q} [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))]
  [Fintype (Kx e β)] {c : ClientCfg P (Kx e β)} {k : KeyCfg P}

open Classical in
theorem client_prove_dec (h : Ctx.WF cx C) (ha : ClAgrees cx.s c) (hF : C.Fits) (f : ProofFits c k)
    (hC : c.nCoins * 256 ≤ 17 * C.B)
    (mx : Slice _) (K : P.FullKey) (st : ClSt C.hashes) (hh u v w y : Slice U64) (h0 x σ)
    (wit : P.ClWit) (wr wb y0 y1 : List U64) (z0 z1 : List ℤ)
    (hm : KeyMat C.logN h.rg.root cx.pa.shape mx.val (keyM K)) (hx : Vals h.rg hh.val fun _ : Fin 1 => x)
    (hx' : ∀ b, x = P.red (P.incl (P.short (st.h b)))) (hd : digestV h0 = C.h0Cl hashFn st)
    (hu : Coefs2 P.q P.N u.val st.ct.u) (hv : Coefs2 P.q P.N v.val st.ct.v)
    (ew : w.val = wr ++ wb) (hr : Coefs2 P.q P.N wr wit.r) (hβ : Coefs2 P.q P.N wb (cols wit.β))
    (ey : y.val = y0 ++ y1) (m0 : ModList P.q y0 z0) (m1 : ModList P.q y1 z1) (l0 : z0.length = C.J0)
    (l1 : z1.length = C.J1) :
    nizk.client_prove.dec cx.rg.zq cx.rg.ntt cx.pa mx cx.th.deref cx.tinv.deref hh h0 u v w y
        cx.s.b_sq cx.s.w_sq σ ⦃ d =>
      let N := proofs C.hashes c k
      let H := (proofBytes hF f).cl.typedFn hashFn
      let s := (C.strm hashFn 0x47 (digestV σ) 0).word
      d = (shows C.hashes c k).coinsCl s ++ (N.coinsCl.run s).1.elim [] fun r =>
        wordsOf H ((shows C.hashes c k).proveCl st K wit (N.clMask z0 z1) r) ++
          if ((N.proveCl st K wit (N.clMask z0 z1) r).val H).join.isSome
          then Words.bit (wit.Short K st.h st.ct) else [] ⦄ := by
  have hz := h.rg.zq
  obtain ⟨wf, hp, pc⟩ := params_a_of_eq ha hz h.pa
  have hb := ha.bits hz
  have hi := Hs_init_cl hF f hashFn st
  have hpe := cl_prove_eq hF f hashFn st K wit (c.maskOf z0 z1)
  have hwo := cl_wordsOf hF f st K wit (c.maskOf z0 z1)
  have hre : (shows C.hashes c k).coinsCl (C.strm hashFn 0x47 (digestV σ) 0).word =
      Sampler.rejects P.q c.bits c.nCoins (stream hashFn (tg C.id 0x47 0) (digestV σ) 0) :=
    congrArg Prod.fst (run_strm C (Sampler.reads_manyL (Sampler.reads_triesL _ _) _) hC ..)
  have j0 : z0.length = cx.pa.p1.rows.val := by rw [l0, pc.J₀, ← h.num.j1]; exact ha.num.2.2.1.1
  have j1 : z1.length = cx.pa.p2.rows.val := by rw [l1, pc.J₁, ← h.num.j2]; exact ha.num.2.2.1.2.1
  have hco : ((proofs C.hashes c k).coinsCl.run (C.strm hashFn 0x47 (digestV σ) 0).word).1 =
      ((Sampler.vec P.q c.bits c.nCoins).run (stream hashFn (tg C.id 0x47 0) (digestV σ) 0)).1.map c.coinsOf := by
    change (c.coins.run _).1 = _
    rw [ClientCfg.coins, Sampler.run_bind]
    exact congrArg (Option.map c.coinsOf) (run_strm C (Sampler.reads_vec ..) hC ..)
  dsimp only
  rw [hco, hre]
  obtain ⟨rfl, rfl⟩ := ha.field_eq pc
  obtain ⟨bits, B, fits, rfl⟩ : ∃ bits B fits, c = cfgOf cx.pa P bits B fits := ⟨_, _, ha.cfg_eq pc⟩
  obtain rfl : cx.rg.zq.bits.val = bits := hb
  have hdom := dom_eq h.num pc.suite pc.sys
  have hw : IsVec P.q cx.pa.nw.val w.val (coefF (witRing wit)) :=
    ew ▸ wit_isVec hp wit hr.len hr.red hr.eq hβ.len hβ.red hβ.eq
  have hy := (modList_get m0).append (modList_get m1)
  rw [← ey, j0, j1] at hy
  unfold nizk.client_prove.dec
  refine client_head h hp hh u v hx hu hv _ _ fun x0 x1 c h0' h1 hc => ?_
  have hs := stmtRep (bits := cx.rg.zq.bits.val) (B := B) (fits := fits) h.rg.nttOk hp mx ⟨x0, x1, c⟩ st K x hx' hm h0' h1 hc
  refine spec_bind' (forward_flat h.rg.nttOk hp mx _ _ w K x hm (by rwa [val_deref]) (by rwa [val_deref]) hw)
    fun v1 hv1 => ?_
  refine spec_bind' (nvsub_spec hz c.deref v1.deref (by rwa [val_deref]) (by rwa [val_deref])) fun ev hev => ?_
  refine spec_bind' (to_vec_u64 w) fun s4 e4 => ?_
  have hsz := wf.sizes
  have hfit := wf.fits
  have hm' : cx.pa.m.val * cx.pa.k.val ≤ 2 ^ 12 * 2 ^ 10 :=
    Nat.mul_le_mul (by have := wf.decs.rows; have := wf.nr; omega) hsz.2
  refine spec_bind' (extend_u64 s4 ev.deref (by
    rw [e4, val_deref, hw.len, hev.len]; have := usize_max_ge; omega)) fun s6 e6 => ?_
  have h6 : IsVec P.q (cx.pa.nw.val + cx.pa.ne.val) s6.deref.val (glue cx.pa.nw.val (coefF (witRing wit)) fun a =>
      coefF (ctRing st.ct) a - ∑ i ∈ range cx.pa.nw.val, clM cx.pa K x a i * coefF (witRing wit) i) := by
    rw [val_deref, e6, e4, val_deref]; exact hw.append hev
  have n7 : tags.N_COINS.val = 7 := by unfold tags.N_COINS; rfl
  refine spec_bind' (dtag_spec wf.decs _ _ (by omega) (by simp)) fun i1 e1 => ?_
  refine spec_bind' (coins_a_spec wf) fun i2 e2 => ?_
  have e2' : i2.val = (cfgOf cx.pa P cx.rg.zq.bits.val B fits).nCoins := by
    rw [e2, ParamsA.nCoins, wf.d1]; simp only [ClientCfg.nCoins]; ring
  refine spec_bind' (uniform_vec_dec hz i1 σ i2) fun d ed => ?_
  rw [e1, hdom, n7, show (0#usize : Usize).val = 0 from rfl, C.tag_dom, e2'] at ed
  subst ed
  refine spec_bind' (uniform_vec_spec hz i1 σ i2) fun o ho => ?_
  rw [e1, hdom, n7, show (0#usize : Usize).val = 0 from rfl, C.tag_dom, e2'] at ho
  generalize ((Sampler.vec _ _ _).run _).1 = ov at ho ⊢
  cases ho with
  | none => exact (WP.spec_ok _).2 (List.append_nil _).symm
  | @some coins cv hcv =>
    dsimp only
    step as ⟨i3, e3⟩
    have e3' : i3.val = cx.pa.decs.logn.val := by rw [e3]; simp
    refine spec_bind' (roots_spec hz i3 _ (by have := wf.decs.logn; omega) wf.decs.psi_lt) fun rt hrt => ?_
    rw [e3'] at hrt
    have hd' := prove_a_dec hz wf hs C.stCl rt.deref (by rw [val_deref]; exact ⟨hrt.1, hrt.2.1, hrt.2.2⟩) h0
      (by rw [ParamsA.codec, hdom, hd]; exact hi.symm) w ev.deref y coins.deref hw (by rwa [val_deref]) hy (by rwa [val_deref])
      (by rw [← e2, e2']) (coinsRep (cfgOf cx.pa P cx.rg.zq.bits.val B fits) cv)
    rw [ParamsA.codec, hdom, shownA_eq, iop_eq hp K, table_eq (bits := cx.rg.zq.bits.val) (B := B) (fits := fits) hp wit z0 z1
      (fun i hi => if_pos hi) fun i _ => by simp] at hd'
    refine spec_bind' hd' fun d1 ed => ?_
    obtain rfl := ed.trans (hwo _).symm
    have := prove_a_spec hz wf hs C.stCl rt.deref (by rw [val_deref]; exact ⟨hrt.1, hrt.2.1, hrt.2.2⟩) h0
      (by rw [ParamsA.codec, hdom, hd]; exact hi.symm) w ev.deref y coins.deref hw (by rwa [val_deref]) hy (by rwa [val_deref])
      (by rw [← e2, e2']) (coinsRep (cfgOf cx.pa P cx.rg.zq.bits.val B fits) cv)
    rw [ParamsA.codec, hdom, iop_eq hp K, table_eq (bits := cx.rg.zq.bits.val) (B := B) (fits := fits) hp wit z0 z1
      (fun i hi => if_pos hi) fun i _ => by simp] at this
    refine spec_bind' this fun o1 e => ?_
    have e' := e.trans (hpe _)
    rw [Option.map_some]
    erw [Option.elim_some]
    have es := congrArg Option.isSome e'
    rw [Option.isSome_map] at es
    erw [Option.isSome_map] at es
    erw [← es]
    cases o1 with
    | none =>
      simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, if_false, List.append_nil]
      rfl
    | some pf =>
      dsimp only
      refine spec_bind' (gather_spec hz _ _ (val_deref _) wf.s1 h6) fun v2 h2 => ?_
      refine spec_bind' (short_spec hz v2.deref _ (by rwa [val_deref]) wf.p1.cols.2.1) fun ok1 k1 => ?_
      refine spec_bind' (gather_spec hz _ _ (val_deref _) wf.s2 h6) fun v3 h3 => ?_
      refine spec_bind' (short_spec hz v3.deref _ (by rwa [val_deref]) wf.p2.cols.2.1) fun ok2 k2 => ?_
      rw [normSq_cast hp.cols₀ (gather_vec₀ hp wit K st.h st.ct x hx'), h.num.bSq] at k1
      rw [normSq_cast hp.cols₁ (gather_vec₁ hp wit K st.ct x), h.num.wSq] at k2
      have hS : (ok1 && ok2) = true ↔ wit.Short K st.h st.ct := by
        rw [Bool.and_eq_true, k1, k2, Client.short_iff]; push_cast; rfl
      simp only [WP.spec_ok, Option.isSome_some, if_true, List.append_assoc, Words.bit, ← hS]
      cases ok1 && ok2 <;> rfl
end

end Sylvanite.LeakCode
