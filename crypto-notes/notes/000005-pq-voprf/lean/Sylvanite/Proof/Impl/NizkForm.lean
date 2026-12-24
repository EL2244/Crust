import Sylvanite.Proof.Impl.NizkDecsBase
import Sylvanite.Proof.Impl.NizkFormMath
import Sylvanite.Proof.Impl.NizkRowsA
/-! The projection round and the batched linear claim of tail A. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Impl.Merkle
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ} {p : nizk_a.ParamsA}

theorem packedWords_le {b n : ℕ} (h : b ≤ 64) : packedWords b n ≤ n := by
  unfold packedWords; have := Nat.mul_le_mul_left n h; omega

omit [Fact q.Prime] in
theorem Zq.WF.bits_le (h : Zq.WF z q) : z.bits.val ≤ 48 := by
  by_contra hb
  have := h.bits_lo; have := h.lt48
  have : 2 ^ 48 ≤ 2 ^ (z.bits.val - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

omit [Fact q.Prime] in
theorem Proj.WF.zb_le (h : Zq.WF z q) {r : nizk_proj.Proj} (hr : Proj.WF q r B) : r.zb.val ≤ 48 := by
  by_contra hb
  have := hr.zb.2; have := h.lt48
  have : 2 ^ 48 ≤ 2 ^ r.zb.val := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem layout_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) :
    nizk_a.layout z p ⦃ l => l.z1.val = num(digestWords) + packedWords z.bits.val (p.decs.eta.val * p.decs.d1.val) ∧
      l.z2.val = l.z1.val + packedWords p.p1.zb.val p.p1.rows.val ∧
      l.s.val = l.z2.val + packedWords p.p2.zb.val p.p2.rows.val ∧
      l.v.val = l.s.val + p.mu.val * packedWords z.bits.val (2 * p.e.val) ∧
      l.nonce.val = l.v.val + packedWords z.bits.val (p.e.val * p.decs.d1.val) ∧
      l.sibs.val = l.nonce.val + 1 + packedWords z.bits.val (p.decs.ell.val * p.decs.nopen.val) ∧
      l.sibs.val ≤ 2 ^ 26 ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  have := usize_max_ge; have hl := hp.decs.ell.2; obtain ⟨r1, r2, r3⟩ := hp.decs.rows
  have hb := h.bits_le; have z1 := hp.p1.zb_le h; have z2 := hp.p2.zb_le h
  have j1 := hp.p1.rows.2; have j2 := hp.p2.rows.2; have hmu := hp.mu.2
  have pw : ∀ (b : U32) (n : Usize), b.val ≤ 48 → n.val ≤ 2 ^ 21 →
      pack.packed_words b n ⦃ r => r.val = packedWords b.val n.val ∧ r.val ≤ n.val ⦄ := fun b n h1 h2 =>
    WP.spec_mono (Pack.packed_words_spec b n (by have := Nat.mul_le_mul h2 h1; omega)) fun r hr =>
      ⟨hr, hr ▸ packedWords_le (by omega)⟩
  have a1 := Nat.mul_le_mul r3 b3; have a2 := Nat.mul_le_mul b2 b3
  have a3 := Nat.mul_le_mul hl (r1.trans r2)
  unfold nizk_a.layout params.HW
  step as ⟨i, e⟩
  step with pw z.bits i hb (by omega) as ⟨i1, e1, l1⟩
  step as ⟨y1, f1⟩
  step with pw p.p1.zb p.p1.rows (by omega) (by omega) as ⟨i2, e2, l2⟩
  step as ⟨y2, f2⟩
  step with pw p.p2.zb p.p2.rows (by omega) (by omega) as ⟨i3, e3, l3⟩
  step as ⟨ys, fs⟩
  step as ⟨i4, e4⟩
  have e4' : i4.val = p.mu.val := by rw [e4]; exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  step as ⟨i5, e5⟩
  step with pw z.bits i5 hb (by omega) as ⟨i6, e6, l6⟩
  have a4 : i4.val * i6.val ≤ 11 * 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i7, e7⟩
  step as ⟨yv, fv⟩
  step as ⟨i8, e8⟩
  step with pw z.bits i8 hb (by omega) as ⟨i9, e9, l9⟩
  step as ⟨yn, fn⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step with pw z.bits i11 hb (by omega) as ⟨i12, e12, l12⟩
  step as ⟨i13, e13⟩
  rw [← e, ← e5, ← e8, ← e11, ← e4', ← e1, ← e2, ← e3, ← e6, ← e9, ← e12]
  omega

variable [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  {St : Type} {s : St} {p₀ : Nizk.Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val}
  {p₁ : Nizk.Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val}
  {t : ntt.Ntt} {key : Slice (alloc.vec.Vec VecU)} {st : nizk_a.Stmt} {M : ℕ → ℕ → ZMod q} {ct : ℕ → ZMod q}

/-- The planes of `γ`. -/
def GamRep (g : List VecU) (γ : Fin (p.p1.rows.val + p.p2.rows.val) → Kx p.e.val (p.beta.val : ZMod q)) : Prop :=
  IsMat q p.e.val (p.p1.rows.val + p.p2.rows.val) g fun c i => kco (ext0 γ i) c

/-- The planes of the form `a`, row after row. -/
def FormRep (a : List VecU) (f : Fin p.m.val → Fin p.k.val → Kx p.e.val (p.beta.val : ZMod q)) : Prop :=
  IsMat q p.e.val (p.m.val * p.k.val) a fun c i => kco (ext2 f (i / p.k.val) (i % p.k.val)) c

/-- Plane `c` of `g` is `γᵀ R`, pulled back through the segments. -/
def PullRep (g : List VecU) (x : Raw B)
    (γ : Fin (p.p1.rows.val + p.p2.rows.val) → Kx p.e.val (p.beta.val : ZMod q)) : Prop :=
  ∃ G, IsMat q p.e.val (p.nw.val + p.ne.val) g G ∧ ∀ c < p.e.val, Pulled p (G c) x fun r => kco (ext0 γ r) c

theorem batching_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (d : Dg) :
    nizk_a.batching z p d ⦃ r => Option.Rel (fun (g : alloc.vec.Vec VecU) γ => GamRep g.val γ) r
      ((ParamsA.tail p z.bits.val B p₀ p₁).decγ (rawChal (Decs.dom p.decs) B 2 (digestV d))) ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  have := usize_max_ge; have j1 := hp.p1.rows.2; have j2 := hp.p2.rows.2
  have a1 : p.e.val * (p.p1.rows.val + p.p2.rows.val) ≤ 8 * 2 ^ 11 := Nat.mul_le_mul b2 (by omega)
  have c5 : tags.N_CHAL.val = 5 := by unfold tags.N_CHAL; rfl
  unfold nizk_a.batching
  step as ⟨n, en⟩
  step with dtag_spec hp.decs tags.N_CHAL 2#usize (by omega) (by simp) as ⟨tg, etg⟩
  step as ⟨i1, e1⟩
  rw [en] at e1; rw [c5] at etg
  step with uniform_chal_spec (B := B) h tg d i1 etg (by simp) (by rw [e1]; exact hp.blocks.1) hp.decs.blocks.2.2
    as ⟨o, ho⟩
  have ho' : Option.Rel (fun (v : VecU) f => IsVec q (p.e.val * (p.p1.rows.val + p.p2.rows.val)) v.val (ext0 f)) o
      ((rawChal (Decs.dom p.decs) B 2 (digestV d)).unif q z.bits.val (p.e.val * (p.p1.rows.val + p.p2.rows.val))) := by
    rw [← e1]; exact ho
  simp only [TailA.ofStreams, Raw.mat]
  generalize Raw.unif _ _ _ _ = u at ho'
  cases ho' with
  | none => simp only [WP.spec_ok]; exact .none
  | @some v f hv =>
    simp only
    step with cut_spec v.deref 0#usize p.e n (by rw [val_deref]; exact hv) (by simp [en]) as ⟨g, hg⟩
    refine .some ((hg.cast rfl en).congr fun c hc i hi => ?_)
    rw [ext0_lt _ hi]
    refine Eq.trans ?_ (kco_equivFun _ ⟨c, hc⟩).symm
    refine Eq.trans ?_ (ext0_val f _)
    simp [en, mul_comm, add_comm]

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))] in
theorem nspread_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (x1 x2 : Slice U64) {f g}
    (h1 : IsVec q p.p1.cols.val x1.val f) (h2 : IsVec q p.p2.cols.val x2.val g) :
    nizk_a.spread z p x1 x2 ⦃ o => o.val.length = p.nw.val + p.ne.val ∧ Bd q o.val ∧ ∀ s : ℕ → ZMod q,
      ∑ i ∈ range (p.nw.val + p.ne.val), vw q o.val i * s i =
        ∑ j ∈ range p.p1.cols.val, f j * gatherF p.p1.segs.val s j +
        ∑ j ∈ range p.p2.cols.val, g j * gatherF p.p2.segs.val s j ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  have := usize_max_ge; have := hp.fits; have := hp.sizes.1
  unfold nizk_a.spread
  step as ⟨i, e⟩
  step with zeros_isVec h.pos as ⟨g0, hg0⟩
  step with deref_mut_spec as ⟨s1, bk, es1, hbk⟩
  step with scatter_spec h _ x1 s1 (val_deref _) hp.s1 h1 (by rw [es1]; exact hg0.cast e) as ⟨s2, l2, d2, v2⟩
  step with deref_mut_spec as ⟨s4, bk1, es4, hbk1⟩
  rw [hbk] at es4
  step with scatter_spec h _ x2 s4 (val_deref _) hp.s2 h2 (by rw [es4]; exact (IsVec.self d2).cast l2)
    as ⟨s5, l5, d5, v5⟩
  rw [hbk1]
  exact ⟨l5, d5, fun s => by rw [v5, v2]; simp⟩

theorem pull_back_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (r1 r2 : Slice U64) (gam : Slice VecU) {x : Raw B} {γ}
    (h1 : RWords p.p1 r1.val x 0) (h2 : RWords p.p2 r2.val x 1) (hg : GamRep (q := q) (p := p) gam.val γ) :
    nizk_a.pull_back z p r1 r2 gam ⦃ g => PullRep g.val x γ ⦄ := by
  have := usize_max_ge; have j1 := hp.p1.rows.2; have j2 := hp.p2.rows.2; have he := hp.ext.le
  unfold nizk_a.pull_back
  step with transposed_spec h p.p1 r1 gam 0#usize hp.p1 h1 hg he (by simp) (by simp; omega) as ⟨x1, hx1⟩
  step with transposed_spec h p.p2 r2 gam p.p1.rows hp.p2 h2 hg he le_rfl (by omega) as ⟨x2, hx2⟩
  unfold nizk_a.pull_back_loop
  have l1 := hx1.len; have l2 := hx2.len
  apply loop.spec_decr_nat (fun (o : alloc.vec.Vec VecU × Usize) => p.e.val - o.2.val)
    (fun o => o.2.val ≤ p.e.val ∧ ∃ G, IsMat q o.2.val (p.nw.val + p.ne.val) o.1.val G ∧
      ∀ c < o.2.val, Pulled p (G c) x fun r => kco (ext0 γ r) c)
  · rintro ⟨o, c⟩ ⟨h3, G, h4, h5⟩
    dsimp only at h3 h4 h5 ⊢
    unfold nizk_a.pull_back_loop.body
    split
    · have hlt : c.val < p.e.val := by scalar_tac
      step with vidx_spec as ⟨v1, hv1⟩
      step with vidx_spec as ⟨v2, hv2⟩
      have a1 := hv1 ▸ hx1.row c.val hlt
      have a2 := hv2 ▸ hx2.row c.val hlt
      rw [← val_deref] at a1 a2
      step with nspread_spec h hp _ _ a1 a2 as ⟨v3, l3, d3, s3⟩
      have := h4.len
      step as ⟨o1, ho1⟩
      step as ⟨c1, ec⟩
      refine ⟨by omega, ⟨fun i => if i = c.val then vw q v3.val else G i, ?_, fun i hi => ?_⟩, by omega⟩
      · rw [ho1, ec]
        refine (h4.congr fun i hi _ _ => by rw [if_neg (by omega)]).push ?_
        simpa using (IsVec.self d3).cast l3
      · by_cases hc : i = c.val
        · subst hc
          intro s
          simp only [if_true, s3, sum_mul, mul_sum, mul_assoc]
          rw [sum_comm, sum_comm (s := range p.p2.cols.val)]
          simp
        · simp only [hc, if_false]; exact h5 i (by omega)
    · simp only [WP.spec_ok]
      have : c.val = p.e.val := by scalar_tac
      exact ⟨G, h4.cast this rfl, fun i hi => h5 i (by omega)⟩
  · exact ⟨by simp, fun _ _ => 0, by simpa using IsMat.nil _ _, by simp⟩

theorem form_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (g gam : Slice VecU) {x : Raw B} {γ} (hG : PullRep g.val x γ) (hg : GamRep gam.val γ) (bits : ℕ) :
    nizk_a.form z t p key st g gam ⦃ a => FormRep a.val ((ParamsA.tail p bits B p₀ p₁).formA s x γ) ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  have := usize_max_ge; have hf := hp.fits; have := hp.sizes.1
  obtain ⟨G, hG, hP⟩ := hG
  unfold nizk_a.form nizk_a.form_loop
  have l1 := hG.len; have l2 := hg.len
  apply loop.spec_decr_nat (fun (o : alloc.vec.Vec VecU × Usize) => p.e.val - o.2.val)
    (fun o => o.2.val ≤ p.e.val ∧ IsMat q o.2.val (p.m.val * p.k.val) o.1.val fun c i =>
      kco (ext2 ((ParamsA.tail p bits B p₀ p₁).formA s x γ) (i / p.k.val) (i % p.k.val)) c)
  · rintro ⟨o, c⟩ ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    unfold nizk_a.form_loop.body
    split
    · have hlt : c.val < p.e.val := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      have a1 := hv ▸ hG.row c.val hlt
      step as ⟨i5, e5⟩
      step with vrange_spec v p.nw i5 (by omega) (by rw [a1.len]; omega) as ⟨s3, e3⟩
      have a3 := (a1.slice (lo := p.nw.val) (hi := i5.val) (by omega)).cast (show _ = p.ne.val by omega)
      rw [← e3] at a3
      step with hs.adj s3 _ a3 as ⟨ad, had⟩
      step with vrange_spec v 0#usize p.nw (by simp) (by rw [a1.len]; omega) as ⟨s4, e4⟩
      have a4 : IsVec q p.nw.val s4.val (G c.val) := by
        rw [e4]; simpa using a1.slice (lo := 0) (hi := p.nw.val) (by omega)
      step with nvsub_spec h s4 ad.deref a4 (by rw [val_deref]; exact had) as ⟨a, ha⟩
      step with idx_spec as ⟨v1, hv1⟩
      have a5 := hv1 ▸ hg.row c.val hlt
      step with extend_u64 a v1.deref (by rw [val_deref, ha.len, a5.len]; omega) as ⟨a', ea⟩
      step as ⟨i6, e6⟩
      step as ⟨a2, ea2⟩
      have := h4.len
      step as ⟨o1, ho1⟩
      step as ⟨c1, ec⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ec]
      refine h4.push ?_
      rw [ea2, ea, val_deref, e6]
      refine ((ha.append a5).resize h.pos hf).congr fun n hn => ?_
      obtain ⟨i, j, rfl⟩ := exists_row hn
      have hk : 0 < p.k.val := j.pos
      rw [show (i * p.k.val + j : ℕ) / p.k.val = i by
          rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.2, zero_add],
        show (i * p.k.val + j : ℕ) % p.k.val = j by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]]
      simp only [ext2, ext0_val, TailA.formA, kco_sum, kco_mul_alg]
      have := form_plane hs (hP c.val hlt) i j
      simp only [ext0_val] at this
      refine Eq.trans ?_ this.symm
      simp only [glue]; split_ifs <;> first | rfl | omega
    · simp only [WP.spec_ok]
      exact h4.cast (by scalar_tac) rfl
  · exact ⟨by simp, by simpa using IsMat.nil _ _⟩

theorem target_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (c : Slice U64) (hc : c.val = st.ct.val) (g gam : Slice VecU) (zv : Slice U64) {x : Raw B} {γ zf}
    (hG : PullRep g.val x γ) (hg : GamRep gam.val γ)
    (hz : IsVec q (p.p1.rows.val + p.p2.rows.val) zv.val (ext0 zf)) (bits : ℕ) :
    nizk_a.target z p c g gam zv ⦃ r => IsK r.val ((ParamsA.tail p bits B p₀ p₁).formT s x γ zf) ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  have := usize_max_ge; have hf := hp.fits; have := hp.sizes.1
  have j1 := hp.p1.rows.2; have j2 := hp.p2.rows.2
  obtain ⟨G, hG, hP⟩ := hG
  unfold nizk_a.target nizk_a.target_loop
  have l1 := hG.len; have l2 := hg.len
  apply loop.spec_decr_nat (fun (o : VecU × Usize) => p.e.val - o.2.val)
    (fun o => o.2.val ≤ p.e.val ∧ IsVec q o.2.val o.1.val (kco ((ParamsA.tail p bits B p₀ p₁).formT s x γ zf)))
  · rintro ⟨o, i⟩ ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    unfold nizk_a.target_loop.body
    split
    · have hlt : i.val < p.e.val := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      have a0 := hv ▸ hg.row i.val hlt
      rw [← val_deref] at a0
      step with dot_isVec h _ zv a0 hz le_rfl (by omega) as ⟨d1, hd1, ed1⟩
      step with idx_spec as ⟨v1, hv1⟩
      have a1 := hv1 ▸ hG.row i.val hlt
      step as ⟨i4, e4⟩
      step with vrange_spec v1 p.nw i4 (by omega) (by rw [a1.len]; omega) as ⟨s3, e3⟩
      have a3 := (a1.slice (lo := p.nw.val) (hi := i4.val) (by omega)).cast (show _ = p.ne.val by omega)
      rw [← e3] at a3
      step with dot_isVec h s3 c a3 (by rw [hc]; exact hs.ct_eq) le_rfl (by omega) as ⟨d2, hd2, ed2⟩
      step as ⟨d3, hd3, ed3⟩
      have := h4.len
      step as ⟨o1, ho1⟩
      step as ⟨c1, ec⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ec]
      refine h4.push hd3 ?_
      have := target_plane hs (hP i.val hlt)
      simp only [ext0_val] at this
      rw [ed3, ed1, ed2, ← this, ← Fin.sum_univ_eq_sum_range (fun r => kco (ext0 γ r) i.val * ext0 zf r)]
      simp only [ext0_val, TailA.formT, kco_sum, kco_mul_alg, mul_sub, sum_sub_distrib]
      rfl
    · simp only [WP.spec_ok]
      exact h4.cast (by scalar_tac)
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

theorem claim_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (h2 h3 : Dg) (zv : Slice U64) {zf} (hz : IsVec q (p.p1.rows.val + p.p2.rows.val) zv.val (ext0 zf)) :
    nizk_a.claim z t p key st h2 h3 zv ⦃ r => Option.Rel (fun (o : alloc.vec.Vec VecU × VecU) γ =>
        FormRep o.1.val ((ParamsA.tail p z.bits.val B p₀ p₁).formA s (rawChal (Decs.dom p.decs) B 1 (digestV h2)) γ) ∧
        IsK o.2.val ((ParamsA.tail p z.bits.val B p₀ p₁).formT s (rawChal (Decs.dom p.decs) B 1 (digestV h2)) γ zf)) r
      ((ParamsA.tail p z.bits.val B p₀ p₁).decγ (rawChal (Decs.dom p.decs) B 2 (digestV h3))) ⦄ := by
  unfold nizk_a.claim
  step with batching_spec (p₀ := p₀) (p₁ := p₁) h hp h3 as ⟨o, ho⟩
  generalize (ParamsA.tail p z.bits.val B p₀ p₁).decγ _ = u at ho ⊢
  cases ho with
  | none => simp only [WP.spec_ok]; exact .none
  | @some gam γ hg =>
    simp only
    rw [← val_deref] at hg
    step with expand_r_spec hp.decs h2 0#u64 p.p1 hp.p1 0 rfl as ⟨r1, h1⟩
    step with expand_r_spec hp.decs h2 1#u64 p.p2 hp.p2 1 rfl as ⟨r2, h2'⟩
    rw [← val_deref] at h1 h2'
    step with pull_back_spec h hp _ _ _ h1 h2' hg as ⟨g, hG⟩
    rw [← val_deref] at hG
    step with form_spec h hp hs _ _ hG hg z.bits.val as ⟨a, ha⟩
    step with target_spec h hp hs _ (val_deref _) _ _ zv hG hg hz z.bits.val as ⟨tv, ht⟩
    exact .some ⟨ha, ht⟩

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))] in
/-- With `sv` the witness followed by the derived values `ct - M w`, `z_words` returns the encoding of `zf` if it passes
the test, and nothing otherwise. -/
theorem z_words_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (r1 r2 sv y : Slice U64) {x : Raw B} {fw fe fy} (h1 : RWords p.p1 r1.val x 0) (h2 : RWords p.p2 r2.val x 1)
    (hv : IsVec q (p.nw.val + p.ne.val) sv.val (glue p.nw.val fw fe))
    (he : ∀ a < p.ne.val, fe a = ct a - ∑ i ∈ range p.nw.val, M a i * fw i)
    (hy : IsVec q (p.p1.rows.val + p.p2.rows.val) y.val fy) {zf}
    (hz : zf = (Front.ofProj p₀ p₁).proj s x
      (tableOf _ _ (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0)))) :
    nizk_a.z_words z p r1 r2 sv y ⦃ r => match r with
      | some v => (Front.ofProj (B := B) p₀ p₁).zok s zf = true ∧
          encZ p.p1.zb.val p.p2.zb.val zf = some (wordsV v.val) ∧
          v.val.length = packedWords p.p1.zb.val p.p1.rows.val + packedWords p.p2.zb.val p.p2.rows.val
      | none => (Front.ofProj (B := B) p₀ p₁).zok s zf = false ⦄ := by
  have := usize_max_ge; have j1 := hp.p1.rows.2; have j2 := hp.p2.rows.2
  have z1 := hp.p1.zb_le h; have z2 := hp.p2.zb_le h
  rw [proj_honest hp hs x he] at hz
  have k1 := zok_iff p₀ fun r => ∑ j ∈ range p.p1.cols.val, x.bin q p.p1.cols.val 0 r j *
    gatherF p.p1.segs.val (glue p.nw.val fw fe) j + fy (0 + r)
  have k2 := zok_iff p₁ fun r => ∑ j ∈ range p.p2.cols.val, x.bin q p.p2.cols.val 1 r j *
    gatherF p.p2.segs.val (glue p.nw.val fw fe) j + fy (p.p1.rows.val + r)
  rw [hs.test₀.1, hs.test₀.2] at k1; rw [hs.test₁.1, hs.test₁.2] at k2
  have wn : ∀ l : List U64, wordsV l = words (l.map (·.val)) := fun l => by
    simp only [wordsV, words, List.map_map]
    exact List.map_congr_left fun a _ => by simp
  unfold nizk_a.z_words
  step with gather_spec h _ sv (val_deref _) hp.s1 hv as ⟨v, hv1⟩
  step with range_spec y 0#usize p.p1.rows (by simp) (by rw [hy.len]; omega) as ⟨s3, e3⟩
  have y1 : IsVec q p.p1.rows.val s3.val fun i => fy (0 + i) := by
    rw [e3]; exact hy.slice (lo := 0) (hi := p.p1.rows.val) (by omega)
  rw [← val_deref] at hv1
  step with masked_spec h p.p1 r1 _ s3 hp.p1 h1 hv1 y1 as ⟨o, ho⟩
  cases o with
  | none =>
    have ho := Bool.eq_false_iff.2 (mt k1.1 ho)
    simp only [WP.spec_ok, zero_add] at ho ⊢
    simp only [hz, Front.ofProj, Fin.addCases_left, ho, Bool.false_and]
  | some u1 =>
    obtain ⟨o1, o2, -⟩ := ho
    simp only
    step with gather_spec h _ sv (val_deref _) hp.s2 hv as ⟨v1, hv2⟩
    step as ⟨i, ei⟩
    step with range_spec y p.p1.rows i (by omega) (by rw [hy.len]; omega) as ⟨s6, e6⟩
    have y2 := (hy.slice (lo := p.p1.rows.val) (hi := i.val) (by omega)).cast (show _ = p.p2.rows.val by omega)
    rw [← e6] at y2
    rw [← val_deref] at hv2
    step with masked_spec h p.p2 r2 _ s6 hp.p2 h2 hv2 y2 as ⟨o', ho'⟩
    cases o' with
    | none =>
      have ho' := Bool.eq_false_iff.2 (mt k2.1 ho')
      simp only [WP.spec_ok]
      simp only [hz, Front.ofProj, Fin.addCases_right, ho', Bool.and_false]
    | some u2 =>
      obtain ⟨o3, o4, -⟩ := ho'
      simp only
      step with packed_spec p.p1.zb u1.deref hp.p1.zb.1 (by omega) (by rw [val_deref]; exact o2.bd) as ⟨zw, hzw⟩
      have lw : zw.val.length = packedWords p.p1.zb.val p.p1.rows.val := by
        simpa [pack, digitsN, o2.len] using congrArg List.length hzw
      have := packedWords_le (b := p.p1.zb.val) (n := p.p1.rows.val) (by omega)
      have := packedWords_le (b := p.p2.zb.val) (n := p.p2.rows.val) (by omega)
      have l2 : u2.deref.length = p.p2.rows.val := by rw [← o4.len, ← val_deref]
      step with Pack.pack_spec p.p2.zb u2.deref zw hp.p2.zb.1 (by omega) (by rw [val_deref]; exact o4.bd)
        (by rw [l2]; show zw.val.length + _ ≤ _; omega) as ⟨ex, zw1, hx1, hx2⟩
      have lx : ex.length = packedWords p.p2.zb.val p.p2.rows.val := by
        simpa [pack, digitsN, o4.len] using congrArg List.length hx2
      have f1 := o1.fits; have f2 := o3.fits; have g1 := o2.packZ; have g2 := o4.packZ
      rw [← k1] at o1; rw [← k2] at o3
      simp only [zero_add] at o1 f1 g1
      refine ⟨by simp only [hz, Front.ofProj, Fin.addCases_left, Fin.addCases_right, o1, o3, Bool.and_self], ?_,
        by rw [hx1, List.length_append, lw, lx]⟩
      simp only [hz, encZ, Fin.addCases_left, Fin.addCases_right, f1, f2, and_self, if_true, ← g1, ← g2]
      rw [val_deref] at hzw hx2
      rw [wn, hx1, List.map_append]
      simp only [nats] at hzw hx2
      rw [hzw, hx2]; simp [words]

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))] in
theorem read_zs_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (pf : Slice U64) (l : nizk_a.Layout) (h2 : l.z2.val = l.z1.val + packedWords p.p1.zb.val p.p1.rows.val)
    (h3 : l.s.val = l.z2.val + packedWords p.p2.zb.val p.p2.rows.val) (hl : l.s.val ≤ pf.length) :
    nizk_a.read_zs z p pf l ⦃ r => Option.Rel (fun (v : VecU) o =>
        IsVec q (p.p1.rows.val + p.p2.rows.val) v.val (ext0 o.1) ∧ o.2 = (wordsV pf.val).drop l.s.val ∧
        encZ p.p1.zb.val p.p2.zb.val o.1 = some (((wordsV pf.val).drop l.z1.val).take (l.s.val - l.z1.val))) r
      ((decZ q p.p1.zb.val p.p2.zb.val ((wordsV pf.val).drop l.z1.val)).filter
        fun o => (Front.ofProj (B := B) p₀ p₁).zok s o.1) ⦄ := by
  have := usize_max_ge; have j1 := hp.p1.rows.2; have j2 := hp.p2.rows.2
  unfold nizk_a.read_zs
  step with read_z_spec h p.p1 hp.p1 pf l.z1 (by omega) p₀ hs.test₀ as ⟨o, ho⟩
  have d1 : ∀ a, secZ q p.p1.zb.val p.p1.rows.val ((wordsV pf.val).drop l.z1.val) = some a →
      a.2 = (wordsV pf.val).drop l.z2.val := by
    intro a ha
    simp only [secZ, section_, Option.map_map, Option.map_eq_some_iff] at ha
    obtain ⟨_, _, rfl⟩ := ha
    simp [h2]
  unfold decZ
  rcases hA : secZ q p.p1.zb.val p.p1.rows.val ((wordsV pf.val).drop l.z1.val) with _ | a
  · rw [hA] at ho; cases ho; simp only [WP.spec_ok]; exact .none
  have ea := d1 a hA
  rw [hA] at ho
  simp only [Option.bind_some, ea, Front.ofProj]
  by_cases ok1 : p₀.zok a.1 = true
  swap
  · rw [Option.filter_some_neg (by simpa using ok1)] at ho
    cases ho
    simp only [WP.spec_ok]
    rcases secZ q p.p2.zb.val p.p2.rows.val ((wordsV pf.val).drop l.z2.val) with _ | b
    · exact .none
    · rw [Option.map_some, Option.filter_some_neg (by simp [ok1])]; exact .none
  rw [Option.filter_some_pos (by exact ok1)] at ho
  cases ho with
  | @some zv _ hv =>
    obtain ⟨v1, -, f1, g1⟩ := hv
    simp only
    step with read_z_spec h p.p2 hp.p2 pf l.z2 (by omega) p₁ hs.test₁ as ⟨o', ho'⟩
    rcases hB : secZ q p.p2.zb.val p.p2.rows.val ((wordsV pf.val).drop l.z2.val) with _ | b
    · rw [hB] at ho'; cases ho'; simp only [WP.spec_ok]; exact .none
    rw [hB] at ho'
    by_cases ok2 : p₁.zok b.1 = true
    swap
    · rw [Option.filter_some_neg (by simpa using ok2)] at ho'
      cases ho'
      simp only [WP.spec_ok]
      rw [Option.map_some, Option.filter_some_neg (by simp [ok2])]; exact .none
    rw [Option.filter_some_pos (by exact ok2)] at ho'
    cases ho' with
    | @some z2 _ hv' =>
      obtain ⟨v2, eb, f2, g2⟩ := hv'
      simp only
      step with extend_u64 zv z2.deref (by rw [val_deref, v1.len, v2.len]; omega) as ⟨zv1, e1⟩
      rw [Option.map_some, Option.filter_some_pos (by simp [ok1, ok2])]
      refine .some ⟨?_, by rw [h3]; exact eb, ?_⟩
      · rw [e1, val_deref]
        refine (v1.append v2).congr fun i hi => ?_
        rw [ext0_lt _ hi]
        split_ifs with hc
        · rw [ext0_lt _ hc]; exact (Fin.append_left a.1 b.1 ⟨i, hc⟩).symm
        · rw [ext0_lt _ (show i - p.p1.rows.val < p.p2.rows.val by omega), ← Fin.append_right a.1 b.1]
          congr 1; ext; simp; omega
      · simp only [encZ, Fin.append_left, Fin.append_right, f1, f2, and_self, if_true, g1, g2]
        rw [show l.s.val - l.z1.val = packedWords p.p1.zb.val p.p1.rows.val + packedWords p.p2.zb.val p.p2.rows.val by
          omega, List.take_add, List.drop_drop, h2]

end Sylvanite.Impl
