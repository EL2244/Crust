import Meta.Num
import Sylvanite.Gen.Reduce.Keys
import Sylvanite.Proof.Impl.ReduceDraw
import Sylvanite.Proof.Impl.WireBytes
import Sylvanite.Proof.Math.Cost.SampRepl
/-! code/reduce, keys.rs: public keys from challenges. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix

namespace Sylvanite.Impl.Reduce
open Params Spec.Sample Cost
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

/-- `st` holds `A`, the published matrices, `k₀` and the sum of the entries of `k₁`. -/
structure StartRep (h : Ctx.WF cx C) (st : keys.Start) (k₀ : P.F) (k₁ : Fin P.e → P.F) (A : P.MatA)
    (mat : P.PubMat) : Prop where
  a : MatVals h.rg st.a.val A
  b : MatVals h.rg st.b.val mat.B
  u : MatVals h.rg st.u.val (cols mat.U)
  v : MatVals h.rg st.v.val (cols mat.V)
  k0 : Fp.Rep P.p st.k0 k₀
  k1 : Fp.Rep P.p st.k1 (∑ b, k₁ b)

theorem sum_one {x : P.F} {f : Fin P.e → P.F} (e : P.e = 1) (h : ∀ b, x = f b) : ∑ b, f b = x := by
  rw [Finset.sum_congr rfl fun b _ => (h b).symm]; simp [e]

theorem sum_none {f : Fin P.e → P.F} (e : P.e = 0) : ∑ b, f b = 0 :=
  Finset.sum_eq_zero fun b _ => by have := b.2; omega

theorem block_spec (h : Ctx.WF cx C) (deg e : Usize) (x : Slice U64) (out : alloc.vec.Vec U64) {k : ℕ}
    {v : Fin k → P.Rq} (hd : deg.val = P.N) (hx : Vals h.rg x.val v) (he : e.val < k)
    (ho : out.val.length ≤ 512 * 1024) :
    (do let i2 ← e * deg
        let i3 ← e + 1#usize
        let i4 ← i3 * deg
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U64) x
          { start := i2, «end» := i4 }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s) ⦃ o =>
      ∃ a, o.val = out.val ++ a ∧ Vals h.rg a fun _ : Fin 1 => v ⟨e, he⟩ ⦄ := by
  have s1 := h.num.small.1
  have xl := hx.len
  have b2 : (e.val + 1) * deg.val ≤ k * P.N := hd ▸ Nat.mul_le_mul_right _ he
  have b3 : (e.val + 1) * deg.val = e.val * deg.val + deg.val := by ring
  have b4 : e.val + 1 ≤ (e.val + 1) * deg.val :=
    Nat.le_mul_of_pos_right _ (hd ▸ Nat.pos_of_ne_zero (NeZero.ne _))
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have : i3.val * deg.val ≤ Usize.max := by rw [e3]; scalar_tac
  step as ⟨i4, e4⟩
  rw [e3] at e4
  step as ⟨s, hs1, hs2⟩
  have hs := hx.slice (s := e.val) (m := 1) he
  rw [← show s.val = x.val.slice (e.val * P.N) ((e.val + 1) * P.N) by rw [hs1, e4, e2, hd]] at hs
  apply WP.spec_mono (extend_slice_spec out s (by rw [hs.len]; scalar_tac))
  intro o ho
  refine ⟨_, ho, ?_⟩
  convert hs using 3 with t
  simp [Fin.fin_one_eq_zero t]

theorem mix_spec (h : Ctx.WF cx C) (deg rows cs i : Usize) (x y w : Slice U64) {a b : ℕ}
    {X W : Matrix (Fin a) (Fin b) P.Rq} {Y : Fin a → P.Rq} (j : Fin b) (hd : deg.val = P.N)
    (ha : rows.val = a) (hb : cs.val = b) (hi : i.val = j) (hx : MatVals h.rg x.val X)
    (hy : Vals h.rg y.val Y) (hw : MatVals h.rg w.val W) (hs : a * b ≤ 512) :
    keys.mix deg rows cs i x y w ⦃ o => MatVals h.rg o.val (mix (Equiv.refl _) j X Y W) ⦄ := by
  have s1 := h.num.small.1
  have b0 : 0 < b := j.pos
  let v := fun e : ℕ => if he : e < a * b then mix (Equiv.refl _) j X Y W
    (finProdFinEquiv.symm ⟨e, he⟩).1 (finProdFinEquiv.symm ⟨e, he⟩).2 else 0
  have hv (e) (he : e < a * b) : v e = if e % b < j.val then X (finProdFinEquiv.symm ⟨e, he⟩).1
      (finProdFinEquiv.symm ⟨e, he⟩).2 else if e % b = j.val then Y (finProdFinEquiv.symm ⟨e, he⟩).1
      else W (finProdFinEquiv.symm ⟨e, he⟩).1 (finProdFinEquiv.symm ⟨e, he⟩).2 := by
    simp only [v, dif_pos he, mix, Matrix.of_apply, Equiv.refl_apply, Fin.lt_def, Fin.ext_iff]; rfl
  unfold keys.mix keys.mix_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => a * b - p.2.val)
    (fun p => p.2.val ≤ a * b ∧ Blocks P.q P.N p.2.val p.1.val
      fun i c => if hc : c < P.N then Neg.ntt C.logN C.ψ h.rg.root (v i) ⟨c, hc⟩ else 0)
  · rintro ⟨o, e⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keys.mix_loop.body
    have : rows.val * cs.val ≤ 512 := by rw [ha, hb]; exact hs
    step as ⟨n, hn⟩
    rw [ha, hb] at hn
    split
    · have he : e.val < a * b := by scalar_tac
      have b1 : o.val.length ≤ 512 * 1024 := h2.len ▸ Nat.mul_le_mul (by omega) s1
      step as ⟨col, hc⟩
      rw [hb] at hc
      refine WP.spec_bind (Pₘ := fun r => ∃ z, r.val = o.val ++ z ∧
        Vals h.rg z fun _ : Fin 1 => v e.val) ?_ ?_
      · split
        · rename_i c
          refine WP.spec_mono (block_spec h deg e x o hd (matVals_iff.1 hx) he b1) ?_
          have : e.val % b < j.val := by scalar_tac
          rw [hv _ he, if_pos this]; exact fun _ h => h
        · rename_i c
          have c : ¬ e.val % b < j.val := by scalar_tac
          split
          · rename_i c'
            have c' : e.val % b = j.val := by scalar_tac
            step as ⟨r, hr⟩
            rw [hb] at hr
            have : r.val < a := hr ▸ Nat.div_lt_of_lt_mul (mul_comm a b ▸ he)
            refine WP.spec_mono (block_spec h deg r y o hd hy this b1) ?_
            rw [hv _ he, if_neg c, if_pos c', show (finProdFinEquiv.symm ⟨e.val, he⟩).1 = ⟨r.val, this⟩ from
              Fin.ext hr.symm]
            exact fun _ h => h
          · rename_i c'
            have c' : ¬ e.val % b = j.val := fun e => c' (by scalar_tac)
            refine WP.spec_mono (block_spec h deg e w o hd (matVals_iff.1 hw) he b1) ?_
            rw [hv _ he, if_neg c, if_neg c']; exact fun _ h => h
      · rintro r ⟨z, hr, hz⟩
        step as ⟨e1, he1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hr, he1]
        exact h2.push hz
    · have : e.val = a * b := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at h2
      refine matVals_iff.2 ?_
      convert Vals.blocks (h := h.rg) h2 using 2 with u
      simp only [v, u.2, dif_pos]
  · exact ⟨by simp, Blocks.nil _ _ _⟩

theorem cols_mix {ι α : Type} (j) (X : Matrix ι P.Col α) (y) (W : Matrix ι P.Col α) :
    mix (Equiv.refl _) j (cols X) y (cols W) = cols (mix (colIx P) j X y W) := by
  funext r k; simp only [cols, mix, Matrix.of_apply, Equiv.apply_symm_apply, Equiv.refl_apply]; rfl

theorem run_wideS (n l o) : ((wideS P n).run (tape l o)).2 = tape l (o + n * 12) := by
  rw [wideS, Sampler.run_bind, Sampler.run_words, Sampler.run_pure]; exact tape_shift ..

theorem wide_at (n) {l : List U64} {o} (b : Fin n) (h : o + (b * 12 + 12) ≤ l.length) :
    ((wideS P n).run (tape l o)).1 b =
      (wordsVal (l.slice (o + b * 12) (o + b * 12 + 12)) : ZMod P.p) := by
  rw [← wide_words, ← words_tape (by omega), wideS, Sampler.run_bind, Sampler.run_words,
    Sampler.run_pure]
  simp only [Consts.wideP]
  congr 3; funext i
  have := b.2; have := i.2
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  simp only [tape, add_assoc]

theorem wides_spec (h : Ctx.WF cx C) (n : Usize) (c : Slice U64) (o : Usize) {k : ℕ} (hn : n.val = k)
    (hc : o.val + k * 12 ≤ c.length) :
    keys.wides cx n c o ⦃ r => Fps P.p r.val ((wideS P k).run (tape c.val o.val)).1 ⦄ := by
  unfold keys.wides keys.wides_loop
  let f := fun b : ℕ => if hb : b < k then ((wideS P k).run (tape c.val o.val)).1 ⟨b, hb⟩ else 0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec (fp.Fp num(limbs)#usize) × Usize => k - p.2.val)
    (fun p => p.2.val ≤ k ∧ p.1.val.length = p.2.val ∧ Fp.RepL P.p p.1.val f)
  · rintro ⟨x, b⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold keys.wides_loop.body
    split
    · have hi : b.val < k := by scalar_tac
      simp only [bind_tc_ok]
      have e12 : params.FP_WORDS.val = 12 := by simp [params.FP_WORDS]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      rw [e12] at e1 e4
      step as ⟨s, hs, _⟩
      step with from_wide_spec h.fc as ⟨a, ha⟩
      step as ⟨y, hy⟩
      rw [hs, e2, e1, show i5.val = o.val + b.val * 12 + 12 by omega,
        ← wide_at k ⟨b, hi⟩ (by simp only [Slice.length] at hc ⊢; omega)] at ha
      refine ⟨by omega, by simp [hy, e3, h2], fun j hj => ?_, by omega⟩
      simp only [hy] at hj ⊢
      by_cases c : j < x.val.length
      · rw [List.getElem_append_left c]; exact h3 j c
      · obtain rfl : j = b.val := by simp at hj; omega
        rw [List.getElem_append_right (by omega)]
        simp only [h2, Nat.sub_self, List.getElem_cons_zero, f, dif_pos hi]
        exact ha
    · have : b.val = k := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2.trans this, fun i hi => by simpa [f] using h3 i hi⟩
  · exact ⟨by simp, by simp, fun i hi => by simp at hi⟩

theorem sample_spec (h : Ctx.WF cx C) (x s e : Slice U64) (ua uk ub : Usize) {a k b : ℕ}
    {X : Matrix (Fin a) (Fin k) P.Rq} {S : Matrix (Fin k) (Fin b) P.Rq}
    {E : Matrix (Fin a) (Fin b) P.Rq} (ha : ua.val = a) (hk : uk.val = k) (hb : ub.val = b)
    (hx : MatVals h.rg x.val X) (hs : MatVals h.rg s.val S) (he : MatVals h.rg e.val E)
    (h1 : a ≤ 32) (h2 : k ≤ 32) (h3 : b ≤ 32) :
    keys.sample cx x ua uk s ub e ⦃ o => MatVals h.rg o.val (X * S + E) ⦄ := by
  unfold keys.sample
  have := h.num.small.1
  step with matmul_spec h.rg x s _ _ _ ha hk hb hx hs (by omega) (by omega) (by omega) (by omega)
    as ⟨y, hy⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with mat_vadd_spec h y.slice e hy he as ⟨z, hz⟩
  exact hz

theorem start_spec (h : Ctx.WF cx C) (a b u v : alloc.vec.Vec U64) (k : Slice _) {f : P.Blk → P.F}
    {A : P.MatA} {B} {U : Matrix (Fin P.n) P.Col P.Rq} {V : Matrix (Fin P.m) P.Col P.Rq}
    (ha : MatVals h.rg a.val A) (hb : MatVals h.rg b.val B) (hu : MatVals h.rg u.val (cols U))
    (hv : MatVals h.rg v.val (cols V)) (hk : Fps P.p k.val f) :
    keys.start cx a b u v k ⦃ st => StartRep h st (f 0) (Fin.tail f) A ⟨B, U, V + keyTerm f⟩ ⦄ := by
  unfold keys.start
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with lifts_spec h k hk as ⟨kt, hkt⟩
  step with scale_spec h.rg cx.tinv.deref kt.deref (deref_val _ ▸ h.tinv) (deref_val _ ▸ hkt)
    as ⟨x, hx⟩
  step with diagonal_spec h x.deref (deref_val _ ▸ hx) as ⟨dg, hdg⟩
  step with mat_vadd_spec h v.slice dg.deref hv (deref_val _ ▸ hdg) as ⟨w, hw⟩
  replace hw : MatVals h.rg w.val (cols (V + keyTerm f)) := by
    refine (?_ : _ = cols (V + keyTerm f)) ▸ hw
    funext i j
    refine congrArg₂ (fun a b : P.Rq => a + b) rfl ?_
    show (if i = (finProdFinEquiv.symm j).2 then _ else 0) =
      P.tinv * P.red (if i = (finProdFinEquiv.symm j).2 then _ else 0)
    split_ifs
    · rfl
    · simp
  have kl := hk.len
  have ht := h.num.tau
  have he := h.num.small.2.2.2.2.1
  split
  · have : P.e = 1 := by scalar_tac
    step as ⟨k1, e1⟩
    step as ⟨k0, e0⟩
    refine ⟨ha, hb, hu, hw, e0 ▸ hk.rep 0 _, ?_⟩
    rw [sum_one (x := f ⟨1, by omega⟩) (f := Fin.tail f) this fun b =>
      congrArg f (Fin.ext (by have := b.2; simp; omega))]
    exact e1 ▸ hk.rep ⟨1, by omega⟩ _
  · rename_i c
    have : P.e = 0 := by
      by_contra hh; exact c (by scalar_tac)
    step with fp_zero_spec h.fc as ⟨k1, e1⟩
    step as ⟨k0, e0⟩
    exact ⟨ha, hb, hu, hw, e0 ▸ hk.rep 0 _, by rwa [sum_none this]⟩

theorem symbol_spec (h : Ctx.WF cx C) {k0} {k x : P.F} (hk : Fp.Rep P.p k0 k) (pt : Slice U8)
    (hp : bytesV pt.val = encF x) :
    keys.symbol cx k0 pt ⦃ o => bytesV o.val = encF (P.chi (k + x)) ⦄ := by
  unfold keys.symbol
  step with from_bytes_spec h.fc as ⟨o, ho⟩
  have e := bytesVal_of_encF h.p_le hp
  have l : pt.val.length = cx.fc.nbytes.val := by
    rw [h.nbytes, ← length_bytesV, hp, length_encF]
  rw [if_pos ⟨l, e ▸ ZMod.val_lt x⟩, e, ZMod.natCast_zmod_val] at ho
  obtain ⟨a, rfl, ha⟩ := ho
  step with fp_add_spec h.fc hk ha as ⟨y, hy⟩
  step with chi_spec h hy as ⟨z, hz⟩
  apply WP.spec_mono (put_fp_spec h hz _ (by simp; scalar_tac))
  intro o ho; simpa [bytesV] using ho

end Sylvanite.Impl.Reduce
