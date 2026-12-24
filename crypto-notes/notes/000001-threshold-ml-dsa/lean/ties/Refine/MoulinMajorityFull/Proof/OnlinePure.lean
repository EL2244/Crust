import Refine.MoulinMajorityFull.Proof.GateCells
import Refine.MoulinMajorityFull.Proof.GateFactors
import Refine.MoulinMajorityFull.Proof.OnlineBase
import Refine.MoulinMajorityFull.Proof.OnlineTake
import Refine.MoulinMajorityFull.Proof.PortAfter
open Common Shared.Gauss Moulin.Proof MoulinMajority
open _root_.Rust moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext]

omit X in
@[step]
theorem add_into_spec {w x : Slice field.Fq} {wv xv : ℕ → Fq} (hw : Audit.Tab IsQ w.val w.val.length wv)
    (hx : Audit.Tab IsQ x.val x.val.length xv) :
    add_into w x ⦃ r => Audit.Tab IsQ r.val w.val.length
      fun k => if k < min w.val.length x.val.length then wv k + xv k else wv k ⦄ := by
  unfold add_into
  have e : ∀ c : Usize, c.val = min w.val.length x.val.length →
      add_into_loop ⟨0#usize, c⟩ w x ⦃ r => Audit.Tab IsQ r.val w.val.length
        fun k => if k < min w.val.length x.val.length then wv k + xv k else wv k ⦄ :=
    fun c hc => hc ▸ add_into_loop_spec hw hx c hc
  dsimp only
  split
  · rename_i h; simp only [bind_tc_ok]; exact e w.len (by simp [Slice.len] at h ⊢; omega)
  · rename_i h; simp only [bind_tc_ok]; exact e x.len (by simp [Slice.len] at h ⊢; omega)

omit X in
@[step]
theorem image_spec {key : fips.PublicKey} {rho : Key} {A : Mat} {T : Vec 6 Fq} (hk : PublicKeyIs key rho A T)
    {x : Slice field.Fq} {xv : ℕ → Fq} (hx : Audit.Tab IsQ x.val 2816 xv) :
    signing.image key x ⦃ w => Audit.Tab IsQ w.val 1536 (nth (imageOf A xv)) ⦄ := by
  have hx1 := hx.1
  unfold signing.image
  simp only [fips.PublicKey.impl.matrix, bind_tc_ok, core.slice.index.Slice.index]
  refine spec_bind Fips.len_l_spec fun i hi => ?_
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _
    (by dsimp only; simp only [Slice.length]; omega)) fun s hsl => ?_
  have hs : Audit.Tab IsQ s.val 1280 xv := by
    rw [hsl.1]; dsimp only; rw [hi]
    have := (hx.slice (a := 0) (b := 1280) (by norm_num))
    simpa using this
  refine spec_bind (Fips.times_spec hk.1 (x := fun j : Fin (5 * 256) => xv j) (tab_below.1 hs)) fun w hw => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
    uncurry_apply_pair]
  refine spec_bind Fips.len_l_spec fun i1 hi1 => ?_
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _
    (by dsimp only; simp only [Slice.length]; omega)) fun s2 hs2l => ?_
  have hw' : Audit.Tab IsQ w.val 1536 (nth (A.app fun j => xv j)) := tab_of_below hw
  have hs2 : Audit.Tab IsQ s2.val 1536 (fun k => xv (1280 + k)) := by
    rw [hs2l.1]; dsimp only; rw [hi1]; simpa using hx.drop 1280
  have hwl : w.slice.val.length = 1536 := hw'.1
  have hs2len : s2.val.length = 1536 := hs2.1
  refine spec_bind (add_into_spec (w := w.slice) (x := s2) (by rw [hwl]; exact hw') (by rw [hs2len]; exact hs2))
    fun s3 h3 => ?_
  refine (spec_ok _).2 ?_
  rw [hwl, hs2len] at h3
  refine h3.congr fun k hk => ?_
  rw [if_pos (by simpa using hk)]
  simp only [nth, dif_pos hk, imageOf, both, Pi.add_apply]

omit X in
@[step]
theorem acc_spec {c : params.Params} {k : Moulin.Proof.Class} (hk : ClassReads c k) {gv : field.Fp} {v : Moulin.Fp} (hv : IsP gv v)
    {own : Attempt} {τ : ℕ} {o : OutputShares} (ho : PointsIs own τ o) :
    acc c gv own ⦃ a => IsP a (accC k.row v τ o) ⦄ := by
  classical
  have hr := Gate.rowIs_of hk
  have hgv : gv.val = v.val := by
    obtain ⟨h1, h2⟩ := hv
    change FpOk gv at h1; change fpOf gv = v at h2
    rw [← h2, fpOf, ZMod.val_cast_of_lt h1]
  have hc := ho.coin
  unfold acc
  refine spec_bind (Gate.admitted_spec hr hgv) fun adm hadm => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift, bind_tc_ok, alloc.vec.Vec.index]
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by
    show 1 ≤ own.coin.val.length; have := hc.1; omega)) fun hot he => ?_
  have e1 : hot.val = own.coin.val.drop 1 := he.1
  have hh : Audit.Tab IsP hot.val 120 fun j => (o (.noise τ) (1 + j)).1 := by
    have := hc.drop 1; rw [← e1] at this; exact this
  have hcount : ∀ n : Usize, n.val = 120 →
      acc_loop ⟨0#usize, n⟩ adm hot field.Fp.ZERO ⦃ a => IsP a (accC k.row v τ o) ⦄ := by
    intro n hn
    unfold acc_loop
    refine Fips.range_loop _ 120 (fun j (s : field.Fp) => IsP s (∑ i ∈ Finset.range j with Admitted k.row v i,
      (o (.noise τ) (1 + i)).1)) _ _ _ hn (by simp) ?_ ?_ ?_
    · exact ⟨by show FpOk field.Fp.ZERO; unfold FpOk field.Fp.ZERO; simp, by show fpOf field.Fp.ZERO = _; simp [fpOf, field.Fp.ZERO]⟩
    · intro i it it' s hi e hs
      simp only [acc_loop.body, e, bind_tc_ok]
      have hia : i.val < adm.val.length := by simp; omega
      refine spec_bind (Array.index_usize_spec adm i (by simpa using hi)) fun b eb => ?_
      have hb := hadm i.val hi
      rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]
      by_cases ha : Admitted k.row v i.val
      · rw [if_pos ha]
        have bt : b = true := by rw [eb]; simpa [getElem!_pos adm.val i.val hia] using hb.2 ha
        rw [bt, if_pos rfl]
        refine spec_bind (Audit.tab_slice hot i hh hi) fun f hf => ?_
        refine spec_bind (fp_add_spec s f hs.1 hf.1) fun s' hs' => ?_
        refine (spec_ok _).2 ⟨s', rfl, hs'.1, ?_⟩
        change fpOf s' = _; rw [hs'.2]; exact congrArg₂ _ hs.2 hf.2
      · rw [if_neg ha, add_zero]
        have bf : b = false := by
          rw [eb]; exact Bool.eq_false_iff.2 fun h => ha (hb.1 (by simpa [getElem!_pos adm.val i.val hia] using h))
        rw [bf, if_neg (by simp)]
        exact (spec_ok _).2 ⟨s, rfl, hs⟩
    · intro it s e hs
      simp only [acc_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨s, rfl, ?_⟩
      rw [accC_eq]; exact hs
  have h120 : hot.len.val = 120 := by simp [Slice.len, ← hh.1]
  have a120 : adm.to_slice.len.val = 120 := by simp [Slice.len]
  split
  · rename_i h; simp only [bind_tc_ok]; exact hcount _ h120
  · simp only [bind_tc_ok]; exact hcount _ a120

omit X in
@[step]
theorem gv_spec {G : Setup} {t : MoulinMajority.Task G} {e : Entered} {p : ReadyBatch} {k : Moulin.Proof.Class} {o : OutputShares}
    (he : EnteredIs e p k (some o)) (hr : k.row = t.row) {pick : moulin_majority_full.pick.Pick} {ch : Chal}
    (hc : IntsAre pick.c.val ch) (hcc : IntsAre pick.cc.val (times ch (conj ch))) (h1 : ∀ j, |ch j| ≤ 1)
    {own : Attempt} {τ : ℕ} (ho : PointsIs own τ o) :
    signing.gv e pick own ⦃ x => IsP x (testShare t p.maskedKey ch τ o) ⦄ := by
  have hrow := Gate.rowIs_of he.class_
  unfold signing.gv
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (Gate.factors_spec (d := p.maskedKey) (sd := alloc.vec.Vec.deref e.slots) hrow hc h1 hcc ?_) fun fs hfs => ?_
  · rw [Gate.deref_val]
    have h := tab_below_p.1 he.slots
    unfold Rust.Below at h ⊢
    rw [h]
  have hf := tab_of_below_p hfs
  have nf : ∀ n < 3201, nth (fun n : Fin 3201 => Gate.factor k.row ch p.maskedKey n) n = Gate.factor k.row ch p.maskedKey n :=
    fun n hn => dif_pos hn
  simp only [alloc.vec.Vec.index]
  refine spec_bind Gate.gram_spec fun g hg => ?_
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _
    (by dsimp only; show g.val ≤ fs.val.length; rw [hf.1, hg]; norm_num)) fun s1 hs1 => ?_
  have t1 : Audit.Tab IsP s1.val 3072 fun n => Gate.factor k.row ch p.maskedKey n := by
    rw [hs1.1]; dsimp only; rw [hg]
    exact ((hf.slice (a := 0) (b := 3072) (by norm_num)).congr fun n hn => by simp only [zero_add]; exact nf n (by omega))
  have t2 : Audit.Tab IsP (alloc.vec.Vec.deref own.gate).val 3072 (Gate.gateOf τ o) := by rw [Gate.deref_val]; exact ho.gate
  refine spec_bind (dot_tab t1 t2 (by norm_num)) fun a ha => ?_
  refine spec_bind Gate.gram_spec fun g1 hg1 => ?_
  refine spec_bind Gate.coin_spec fun c1 hc1 => ?_
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _
    (by dsimp only; scalar_tac) (by dsimp only; show c1.val ≤ fs.val.length; rw [hf.1]; omega)) fun s3 hs3 => ?_
  have t3 : Audit.Tab IsP s3.val 128 fun n => Gate.factor k.row ch p.maskedKey (3072 + n) := by
    rw [hs3.1]; dsimp only; rw [hg1, hc1]
    exact ((hf.slice (a := 3072) (b := 3200) (by norm_num)).congr fun n hn => nf _ (by omega))
  have hgm : Audit.Tab IsP e.gm.val 128 fun j => (o .key (2816 + j)).1 := he.gm
  have t4 : Audit.Tab IsP (alloc.vec.Vec.deref e.gm).val 128 fun j => (o .key (2816 + j)).1 := by rw [Gate.deref_val]; exact hgm
  refine spec_bind (dot_tab t3 t4 (by norm_num)) fun b hb => ?_
  refine spec_bind (fp_add_spec a b ha.1 hb.1) fun s hs => ?_
  refine spec_bind Gate.coin_spec fun c2 hc2 => ?_
  have hb2 : c2.val < fs.slice.length := by show c2.val < fs.val.length; rw [hf.1]; omega
  step as ⟨f3, e3⟩
  have hf3 : IsP f3 (Gate.factor k.row ch p.maskedKey 3200) := by
    rw [e3, show (3200 : ℕ) = c2.val from hc2.symm, ← nf c2.val (by omega)]
    exact hf.2 c2.val (by show c2.val < fs.val.length; rw [hf.1]; omega)
  have hcl : own.coin.val.length = 121 := ho.coin.1
  have hb3 : (0#usize).val < own.coin.slice.length := by show 0 < own.coin.val.length; rw [hcl]; norm_num
  step as ⟨f4, e4⟩
  have hf4 : IsP f4 (o (.noise τ) 0).1 := by
    rw [e4]; exact ho.coin.2 0 (by rw [hcl]; norm_num)
  refine spec_bind (fp_mul_spec f3 f4 hf3.1 hf4.1) fun m hm => ?_
  refine spec_mono (fp_add_spec s m hs.1 hm.1) fun x hx => ⟨hx.1, ?_⟩
  change fpOf x = _
  rw [hx.2, hs.2, hm.2, Gate.gvPoint_eq, ← hr]
  rw [show fpOf a = _ from ha.2, show fpOf b = _ from hb.2, show fpOf f3 = _ from hf3.2, show fpOf f4 = _ from hf4.2]

omit X in
@[step]
theorem tilde_spec {w image : Slice field.Fq} {wv iv : ℕ → Fq} (hw : Audit.Tab IsQ w.val w.val.length wv)
    (hi' : Audit.Tab IsQ image.val image.val.length iv) :
    tilde w image ⦃ r => Audit.Tab (fun (a : U16) (b : ℕ) => a.val = b) r.val (min w.val.length image.val.length)
      fun k => (Steer.ph (wv k + iv k)).val ⦄ := by
  have e : ∀ c : Usize, c.val = min w.val.length image.val.length →
      tilde_loop ⟨0#usize, c⟩ w image (alloc.vec.Vec.with_capacity U16 c) ⦃ r =>
        Audit.Tab (fun (a : U16) (b : ℕ) => a.val = b) r.val (min w.val.length image.val.length)
          fun k => (Steer.ph (wv k + iv k)).val ⦄ := by
    intro c hc
    unfold tilde_loop
    refine spec_mono (Fips.push_loop _ (fun i (x : U16) => x.val = (Steer.ph (wv i + iv i)).val) c c
      (fun i => do
        let f ← Slice.index_usize w i
        let f1 ← Slice.index_usize image i
        let f2 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
        lift.phase f2) ?_ ?_ ?_) ?_
    · intro i it it' v e
      simp only [tilde_loop.body, e, bind_tc_ok, LawfulMonad.bind_assoc]; rfl
    · intro it v e
      simp only [tilde_loop.body, e, bind_tc_ok]; rfl
    · intro i hi
      have h1 : i.val < w.val.length := by omega
      have h2 : i.val < image.val.length := by omega
      refine spec_bind (Audit.tab_slice w i hw h1) fun a ha => ?_
      refine spec_bind (Audit.tab_slice image i hi' h2) fun b hb => ?_
      refine spec_bind (fq_add_spec a b ha.1 hb.1) fun s hs => ?_
      refine spec_mono (phase_spec s hs.1) fun r hr => ?_
      rw [hr, hs.2]
      exact congrArg (fun y => (Steer.ph y).val) (congrArg₂ _ ha.2 hb.2)
    · rintro r ⟨h1, h2⟩
      exact ⟨by rw [h1, hc], fun i hi => h2 i hi⟩
  unfold tilde
  dsimp only
  split
  · rename_i h; simp only [bind_tc_ok]; exact e w.len (by simp [Slice.len] at h ⊢; omega)
  · rename_i h; simp only [bind_tc_ok]; exact e image.len (by simp [Slice.len] at h ⊢; omega)

omit X in
@[step]
theorem left_spec {ts : Attempts} {p : ReadyBatch} {k : Moulin.Proof.Class} {o : Option OutputShares} {z : ℕ → ℕ → Fq}
    (h : AttemptsIs ts p k o z) (hl : ts.attempts.val.length ≤ 256) :
    ts.left ⦃ l => nats l.val = (List.range ts.attempts.val.length).filter fun τ => (p.image τ).isSome ⦄ := by
  have hheld := h.held
  unfold Attempts.left Attempts.left_loop
  refine Fips.range_loop _ ts.attempts.val.length (fun i (l : alloc.vec.Vec U8) => l.val.length ≤ i ∧
    nats l.val = (List.range i).filter fun τ => (p.image τ).isSome) _ _ _ (by simp [alloc.vec.Vec.len]) (by simp)
    ⟨by simp, by simp [nats]⟩ ?_ ?_
  · intro n it it' l hn e ⟨hl', hv⟩
    simp only [Attempts.left_loop.body, e, bind_tc_ok]
    step as ⟨o1, eo⟩
    have key : core.option.Option.is_some o1 = (p.image n.val).isSome := by
      rw [Bool.eq_iff_iff, ← hheld n.val, List.getElem?_eq_getElem hn, ← eo]
      cases o1 <;> simp [core.option.Option.is_some]
    rw [List.range_succ, List.filter_append]
    rcases o1 with _ | tr
    · have hs : ¬ (p.image n.val).isSome = true := by rw [← key]; simp [core.option.Option.is_some]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).2 ⟨l, rfl, by omega, ?_⟩
      rw [hv]; simp [hs]
    · have hs : (p.image n.val).isSome = true := by rw [← key]; simp [core.option.Option.is_some]
      simp only [Option.isSome_some, ↓reduceIte, Std.lift, bind_tc_ok]
      have hc : (UScalar.cast UScalarTy.U8 n).val = n.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      refine spec_bind (alloc.vec.Vec.push_spec l _ (by scalar_tac)) fun l' el => ?_
      refine (spec_ok _).2 ⟨l', rfl, by simp [el]; omega, ?_⟩
      rw [el, nats, List.map_append, ← nats, hv]
      simp [hs, hc]
  · intro it l e ⟨hl', hv⟩
    simp only [Attempts.left_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨l, rfl, hv⟩

@[step]
theorem take_spec {ts : Attempts} {p : ReadyBatch} {k : Moulin.Proof.Class} {o : Option OutputShares} {z : ℕ → ℕ → Fq}
    (h : AttemptsIs ts p k o z) (approved : Bool) (b m : Slice U8) :
    let ns := ((risingIn (bytes b.val)).getD []);
    ts.take approved b m ⦃ r => if approved ∧ ns ≠ [] ∧ ∀ n ∈ ns, (p.image n).isSome then
        ∃ w, r.1 = .Ok w ∧ OnlineIs w p k o z ns (Fips.muOf X.H ⟨p.key.rho, p.A, high p.key.t⟩ (bytes m.val)) ∧ AttemptsIs r.2 (Pool.less p ns) k o z ∧
          r.2.attempts.val.length = ts.attempts.val.length
      else r.1 = .Err (End.Failed Test.FreshAttempts) ∧ r.2 = ts ⦄ :=
  take_spec' h approved b m

end Refine.MoulinMajorityFull.Online
