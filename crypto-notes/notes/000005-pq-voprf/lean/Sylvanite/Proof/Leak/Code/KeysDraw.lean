import Sylvanite.Spec.Traced.Code.KeysDraw
import Sylvanite.Proof.Leak.Code.Defs
import Sylvanite.Proof.Leak.Code.Uniform
import Sylvanite.Proof.Impl.ProtoKeys
import Sylvanite.Proof.Math.Leak.PlusCoins
/-! What drawing a key declassifies. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Params Hash Words Classical
open Leak (upTo)
open Leak.Of.sylvanite_core
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem a_entry_dec (h : Ctx.WF cx C) (rho) (i : Usize) :
    keygen.a_entry.dec cx rho i ⦃ d =>
      d = Sampler.rejects P.q C.qb P.N (C.strm hashFn 0x10 (digestV rho) i.val).word ⦄ := by
  unfold keygen.a_entry.dec
  step with tag_spec h as ⟨t, ht⟩
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx, hv⟩
  step with zeros_spec as ⟨o, ho, _⟩
  simp only [alloc.vec.Vec.deref_mut]
  have hb : cx.rg.zq.bits.val < 64 := by have := h.qb; have := h.bits; have := h.rg.zq.bits; omega
  apply WP.spec_mono (uniform_fill_dec Xof.streamSpec x cx.s.q cx.rg.zq.bits o.slice hb hx)
  rintro _ rfl
  have ol : o.slice.length = P.N := ho.trans h.num.deg
  have r1 := (Sampler.reads_manyL (p := Sampler.uniformL P.q C.qb) (Sampler.reads_triesL _ _) P.N).run_flat (B := C.B)
    (le_trans (Nat.mul_le_mul_right _ h.num.small.1) h.num.blocks.1)
    fun j => hashFn (streamIn (tg C.id 0x10 0) (digestV rho) (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 j))
  have e2 : U64.bv (UScalar.cast .U64 i) = BitVec.ofNat 64 i.val := by
    have e1 : (UScalar.cast .U64 i).val = i.val := by simp
    rw [← e1]; exact (BitVec.ofNat_toNat ..).symm.trans rfl ▸ (BitVec.setWidth_eq _).symm
  refine Eq.trans ?_ (congrArg Prod.fst r1)
  rw [ol, h.num.q, h.bits]
  rw [hv, ht, e2, show tags.X_A.val = 0x10 by simp [tags.X_A]]
  rfl

theorem upTo_comp {α β : Type} (g : α → β) (f : β → Words) (bad : β → Prop) (l : List α) :
    upTo (fun a => f (g a)) (fun a => bad (g a)) l = upTo f bad (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [upTo, List.map_cons, ih]

theorem range_prod (n : ℕ) :
    (List.finRange n ×ˢ List.finRange n).map (fun ij => ij.1.val * n + ij.2.val) = List.range (n * n) := by
  have : ∀ m, (List.range m).flatMap (fun i => (List.range n).map (i * n + ·)) = List.range (m * n) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]; simp
  rw [← this, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp only [SProd.sprod, List.product, List.map_flatMap, Function.comp_def, List.map_map]

theorem expand_a_dec (h : Ctx.WF cx C) (rho) :
    keygen.expand_a.dec cx rho ⦃ d => d = upTo
      (fun ij : Fin P.n × Fin P.n => Sampler.rejects P.q C.qb P.N (C.strm hashFn 0x10 (digestV rho) (ij.1 * P.n + ij.2)).word)
      (fun ij => C.unifN (C.strm hashFn 0x10 (digestV rho) (ij.1 * P.n + ij.2)) = none)
      (List.finRange _ ×ˢ List.finRange _) ⦄ := by
  unfold keygen.expand_a.dec keygen.expand_a_loop.dec
  step with a_entries_spec h as ⟨n, hn⟩
  obtain ⟨s1, s2, -⟩ := h.num.small
  have n1 : P.n * P.n ≤ 16 * 16 := Nat.mul_le_mul s2 s2
  let f := fun i : ℕ => Sampler.rejects P.q C.qb P.N (C.strm hashFn 0x10 (digestV rho) i).word
  let bad := fun i : ℕ => C.unifN (C.strm hashFn 0x10 (digestV rho) i) = none
  rw [upTo_comp (fun ij : Fin P.n × Fin P.n => ij.1.val * P.n + ij.2.val) f bad, range_prod, ← hn]
  apply Leak.Dec.loop_spec (fun p : alloc.vec.Vec U64 × Bool × Usize => n.val - p.2.2.val)
    (fun p => p.2.2.val ≤ n.val ∧ p.1.val.length ≤ p.2.2.val * P.N)
    (fun p => upTo f bad ((List.range n.val).drop p.2.2.val))
  · rintro ⟨x, b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keygen.expand_a_loop.body.dec keygen.expand_a_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      apply WP.spec_mono (a_entry_dec h rho i)
      rintro _ rfl
      rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_range, upTo]
      step with a_entry_spec h as ⟨o, ho⟩
      have b1 : i.val * P.N + P.N ≤ n.val * P.N := blk_le hi
      cases e : C.unifN (C.strm hashFn 0x10 (digestV rho) i.val) with
      | none =>
        rw [e] at ho; subst ho
        simp only [WP.spec_ok]
        exact ⟨le_rfl, by omega, by omega, by rw [if_pos e, List.drop_of_length_le (by simp)]; rfl⟩
      | some v =>
        rw [e] at ho
        obtain ⟨a, rfl, a1, -⟩ := ho
        have b2 : n.val * P.N ≤ 256 * 1024 := Nat.mul_le_mul (by omega) s1
        have := extend_spec x a (by rw [a1]; scalar_tac)
        step with this as ⟨y, hy⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega, ?_⟩
        · rw [hy, hi1, List.length_append, a1, Nat.succ_mul]; omega
        · rw [if_neg (by simp [bad, e]), hi1]
    · simp only [WP.spec_ok]
      rw [List.drop_of_length_le (by simp; scalar_tac)]; rfl
  · exact ⟨by simp, by simp⟩

theorem digest_words (a : Array U64 num(digestWords)#usize) : [List.map Leak.Word.word a.val] = Words.digest (digestV a) := by
  have := congrArg (List.map BitVec.toNat) (wordsV_digest a)
  rw [List.map_ofFn, wordsV, List.map_map] at this
  exact congrArg ([·]) this

theorem draw_dec (E : Env) (σ) : keygen.draw.dec E.cx σ ⦃ d => d = drawShown E (digestV σ) ⦄ := by
  have h := E.wf
  obtain ⟨s1, s2, s3, -, s5, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have hn := h.num.n
  have hd := h.num.deg
  have n2 : (E.P.e + 1) * E.P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  have n3 : E.P.n * E.P.m ≤ 16 * 16 := Nat.mul_le_mul s2 s3
  have n4 : E.P.n * ((E.P.e + 1) * E.P.m) ≤ 16 * 32 := Nat.mul_le_mul s2 n2
  have n5 : E.P.m * ((E.P.e + 1) * E.P.m) ≤ 16 * 32 := Nat.mul_le_mul s3 n2
  unfold keygen.draw.dec drawShown
  have : E.cx.s.tau.val * E.cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  step with tag_spec h as ⟨t, et⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨rho, hρ⟩
  replace hρ : digestV rho = rhoOf E.C (digestV σ) := by
    rw [hρ, et, rhoOf, ← wordsV_digest]; simp [tags.RHO]
  step
  step with expand_a_dec E.wf as ⟨dA, hA⟩
  have e0 : [List.map Leak.Word.word rho.to_slice.val] ++ dA =
      Leak.seedShown E.C (rhoOf E.C (digestV σ)) (E.raw (rhoOf E.C (digestV σ))) := by
    rw [hA, ← hρ, Leak.seedShown, key_slice_val, digest_words]; rfl
  step with expand_a_spec E.wf as ⟨o, ho⟩
  rw [hρ] at ho
  cases eA : expandA E.C (rhoOf E.C (digestV σ)) with
  | none => rw [eA] at ho; subst ho; simp only [WP.spec_ok, e0]; simp
  | some A =>
  rw [eA] at ho
  obtain ⟨a, rfl, ha⟩ := ho
  set c := E.C.keyCoins (E.C.keyTape hashFn (digestV σ)) with hc
  have : E.cx.s.n.val * E.cx.s.m.val ≤ 256 := by rw [hn, hm]; exact n3
  step as ⟨i1, e1⟩
  rw [hn, hm] at e1
  step with small_spec E.wf σ 0#u64 i1 (Equiv.refl _) e1 (by omega) as ⟨s, hs⟩
  step with small_spec E.wf σ 1#u64 i1 (Equiv.refl _) e1 (by omega) as ⟨e, he⟩
  replace hs : MatVals E.wf.rg s.val (c.S.map E.P.red) := hs
  replace he : MatVals E.wf.rg e.val (c.E.map E.P.red) := he
  have : E.cx.s.n.val * tm.val ≤ 512 := by rw [hn, etm]; exact n4
  step as ⟨i2, e2⟩
  rw [hn, etm] at e2
  step with small_spec E.wf σ 2#u64 i2 finProdFinEquiv e2 n4 as ⟨pr, hpr⟩
  step with small_spec E.wf σ 3#u64 i2 finProdFinEquiv e2 n4 as ⟨pu, hpu⟩
  have : E.cx.s.m.val * tm.val ≤ 512 := by rw [hm, etm]; exact n5
  step as ⟨i3, e3⟩
  rw [hm, etm] at e3
  step with small_spec E.wf σ 4#u64 i3 finProdFinEquiv e3 n5 as ⟨pv, hpv⟩
  replace hpr : MatVals E.wf.rg pr.val (cols (c.Pr.map E.P.red)) := hpr
  replace hpu : MatVals E.wf.rg pu.val (cols (c.Pu.map E.P.red)) := hpu
  replace hpv : MatVals E.wf.rg pv.val (cols (c.Pv.map E.P.red)) := hpv
  step with prf_keys_spec E.wf as ⟨k, hk⟩
  step with lifts_spec E.wf k.deref (deref_val _ ▸ hk) as ⟨kt, hkt⟩
  step with matmul_spec E.wf.rg a.deref s.deref _ _ _ hn hn hm (deref_val _ ▸ ha) (deref_val _ ▸ hs)
    (by omega) (by omega) (by omega) (by omega) as ⟨b0, hb0⟩
  step with mat_vadd_spec E.wf b0.slice e.deref hb0 (deref_val _ ▸ he) as ⟨b, hb⟩
  step with transpose_spec E.wf.rg _ a.deref _ _ hd hn hn (deref_val _ ▸ ha) as ⟨at', hat⟩
  step with matmul_spec E.wf.rg at'.deref pr.deref _ _ _ hn hn etm (deref_val _ ▸ hat)
    (deref_val _ ▸ hpr) (by omega) (by omega) (by omega) (by omega) as ⟨u0, hu0⟩
  step with mat_vadd_spec E.wf u0.slice pu.deref hu0 (deref_val _ ▸ hpu) as ⟨u, hu⟩
  step with transpose_spec E.wf.rg _ (alloc.vec.Vec.deref ⟨b⟩) _ _ hd hn hm
    (by rw [deref_val]; exact hb) as ⟨bt, hbt⟩
  step with matmul_spec E.wf.rg bt.deref pr.deref _ _ _ hm hn etm (deref_val _ ▸ hbt)
    (deref_val _ ▸ hpr) (by omega) (by omega) (by omega) (by omega) as ⟨v0, hv0⟩
  step with mat_vadd_spec E.wf v0.slice pv.deref hv0 (deref_val _ ▸ hpv) as ⟨v1, hv1⟩
  step with scale_spec E.wf.rg E.cx.tinv.deref kt.deref (deref_val _ ▸ E.wf.tinv)
    (deref_val _ ▸ hkt) as ⟨x, hx⟩
  step with diagonal_spec E.wf x.deref (deref_val _ ▸ hx) as ⟨dg, hdg⟩
  step with mat_vadd_spec E.wf v1 dg.deref hv1 (deref_val _ ▸ hdg) as ⟨v, hv⟩
  step; step
  rw [e0, Option.elim_some, Leak.bodyShown, deref_val, deref_val, deref_val]
  have hv' : MatVals E.wf.rg v.val (cols (c.pub A).V) := by
    refine (?_ : _ = cols (c.pub A).V) ▸ hv
    funext i j
    refine congrArg₂ (fun a b : E.P.Rq => a + b) rfl ?_
    show (if i = (finProdFinEquiv.symm j).2 then _ else 0) =
      E.P.tinv * E.P.red (if i = (finProdFinEquiv.symm j).2 then _ else 0)
    split_ifs
    · rfl
    · simp
  have a1 : [List.map Leak.Word.word b.val] = Leak.values E.C (Equiv.refl _) (c.pub A).B :=
    congrArg ([·]) ((matVals_nats h).1 hb)
  have a2 : [List.map Leak.Word.word u.val] = Leak.values E.C finProdFinEquiv (c.pub A).U :=
    congrArg ([·]) ((matVals_nats h).1 hu)
  have a3 : [List.map Leak.Word.word v.val] = Leak.values E.C finProdFinEquiv (c.pub A).V :=
    congrArg ([·]) ((matVals_nats h).1 hv')
  rw [← a1, ← a2, ← a3]
  simp only [List.append_assoc]; rfl

theorem k2_dec (E : Env) (d : keygen.Draw) {ρ A c} (hd : E.DrawRep d ρ A c) (hc : SmallKey c) :
    keygen.k2.dec E.cx d ⦃ r => r = bit (¬ c.K2) ⦄ := by
  have h := E.wf
  obtain ⟨s1, s2, s3, -, s5, -, s7, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have n2 : (E.P.e + 1) * E.P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  unfold keygen.k2.dec
  have : E.cx.s.tau.val * E.cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  step with vec_clone_spec as ⟨x, ex⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have := matmul_spec E.wf.rg d.st.deref d.body.u.deref E.cx.s.m E.cx.s.n tm hm h.num.n etm
    (deref_val _ ▸ hd.st) (deref_val _ ▸ hd.body.u) (by omega) (by omega) (by omega) (by omega)
  step with this as ⟨v, hv⟩
  have := mat_vsub_spec E.wf x.slice v.deref (ex ▸ hd.body.v) (deref_val _ ▸ hv)
  step with this as ⟨w, hw⟩
  have := times_t_spec E.wf (alloc.vec.Vec.deref ⟨w⟩) (by rw [deref_val]; exact hw)
  step with this as ⟨g, hg⟩
  have := times_t_spec E.wf d.et.deref (deref_val _ ▸ hd.et)
  step with this as ⟨te, hte⟩
  have := times_t_spec E.wf d.st.deref (deref_val _ ▸ hd.st)
  step with this as ⟨ts, hts⟩
  step with len_n_spec h as ⟨ln, eln⟩
  step with len_beta_spec h as ⟨lg, elg⟩
  have hw' : (UScalar.cast .U128 E.cx.s.weight).val = E.P.L := by
    rw [← h.num.weight]; simp
  have : (UScalar.cast .U128 E.cx.s.weight).val * (UScalar.cast .U128 E.cx.s.weight).val ≤ 2 ^ 32 := by
    rw [hw']; nlinarith
  step as ⟨l2, el2⟩
  have rE := fun i => row_small h (fun a => c.E a i) fun a => hc.E a i
  have rS := fun i => row_small h (fun a => c.S a i) fun a => hc.S a i
  have := k2_loop_spec h g te ts ln lg l2 hg hte hts eln elg (by rw [el2, hw', sq])
    (fun i => (congrArg Neg.nsqV (rE i).1).trans_le (rE i).2)
    (fun i => (congrArg Neg.nsqV (rS i).1).trans_le (rS i).2)
  step with this as ⟨b, b1, hb⟩
  suffices b.val = 0 ↔ c.K2 by
    unfold bit; by_cases k : c.K2 <;> simp only [k, iff_true, iff_false] at this <;> simp [k] <;> omega
  rw [hb]
  refine forall_congr' fun i => iff_of_eq ?_
  congr 2
  · congr 1
    congr 1
    exacts [congrArg Neg.nsqV (rE i).1, congrArg Neg.nsqV (rS i).1]
  · refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun j => congrArg Neg.nsq ?_
    refine Neg.lift_eq_of_cast (red_G' c A i _).symm fun u => ?_
    have := abs_G'_le hc i (finProdFinEquiv.symm j) u
    have := h.num.k2Fit
    linarith

end Sylvanite.LeakCode
