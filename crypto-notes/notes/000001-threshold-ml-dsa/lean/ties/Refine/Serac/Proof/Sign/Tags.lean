import Refine.Serac.Proof.Sign.Base
import Refine.SeedEngine.Proof.Prime
import Refine.NunatakCores.Proof.Profile.Rows
/-! # Mask and the terms of tags -/
noncomputable section
namespace Refine.Serac.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine serac Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Refine.NunatakCores (Pads keyBytes shifted IsPair block deg slotE slotOf slotF byPlace)
open Refine.NunatakCores.Proof.Sign hiding pads Ready others_lt others_spec pads_spec padQ shift_spec terms_spec opened_spec add_planes_spec plane_spec digits_spec wbit zero_loop packed_spec core_val
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem belowWide_lt {t i x j} (e : belowWide t i = some (x, j)) : x < wideP := by
  unfold belowWide at e
  split at e
  · exact (Prod.mk.inj (Option.some.inj e)).1 ▸ Nat.mod_lt _ wideP_pos
  · exact absurd e (by simp)
/-- One pad of Mask, as a step of the fold. -/
def padP (P : Pads) (x : Fp) (l : ℕ) : Option Fp := (belowWide (P.tape "serac/mask" 0 l) 0).map fun π => x + P.sign l * (π.1 : Fp)

theorem mask_spec (W : Words64) {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (point : U64) (out : alloc.vec.Vec U8) {b : Bytes}
    (hp : point.val < wideP) (ho : out.val.length < 2 ^ 60)
    (e : maskMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) (resP point) = some b) :
    sign.Step.mask st sh layer L point out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  have := h.small; have := h.me
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  change List.foldlM (padP (pads st sh layer)) _ _ = _ at ey
  unfold sign.Step.mask
  refine spec_bind (others_spec h L) fun o ho' => spec_bind (lagrangeP_spec _ _ (by omega)) fun w hw => ?_
  have lo : o.val.length = (pads st sh layer).others.length := by rw [← ho', nats_length]
  refine spec_bind (mulP point w ⟨hp, rfl⟩ hw) fun x hx => ?_
  unfold sign.Step.mask_loop
  refine spec_bind (index_loop _ (fun c (s : U64) => ∃ z, IsP s z ∧
    ((pads st sh layer).others.drop c).foldlM (padP (pads st sh layer)) z = some y) (fun s => IsP s y) _ _ _ (by simp)
    ⟨_, hx, by simpa using ey⟩ ?_ ?_) fun r hr => ?_
  · rintro j it it' p hj e ⟨z, hz, ez⟩
    have hj : j.val < (pads st sh layer).others.length := by simpa [lo] using hj
    rw [List.drop_eq_getElem_cons hj, List.foldlM_cons] at ez
    obtain ⟨z', ez', ez⟩ := Option.bind_eq_some_iff.1 ez
    obtain ⟨⟨π, t⟩, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez'
    simp only [sign.Step.mask_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (at_list ho' j hj) fun l el => ?_
    refine spec_bind (pads_spec h l 0#usize _ (by constructor <;> decide +kernel) (el ▸ others_lt h _ (List.getElem_mem _)) (by decide)) fun s hs => ?_
    rw [el] at hs
    refine spec_bind (drawP_spec s hs eπ) ?_
    rintro ⟨pad, s'⟩ ⟨hp, -⟩
    have hp : IsP pad (π : Fp) := isP_of_val hp (belowWide_lt eπ)
    refine spec_bind (at_list ho' j hj) fun l' el' => ?_
    rw [← el', Pads.sign] at ez
    split
    · rw [if_pos (show (pads st sh layer).j < l'.val from show sh.me.val < l'.val by scalar_tac)] at ez
      exact spec_bind (addP p pad hz hp) fun r hr => (spec_ok _).2 ⟨_, rfl, _, by simpa using hr, ez⟩
    · rw [if_neg (show ¬ (pads st sh layer).j < l'.val from show ¬ sh.me.val < l'.val by scalar_tac)] at ez
      exact spec_bind (subP p pad hz hp) fun r hr => (spec_ok _).2 ⟨_, rfl, _, by simpa [sub_eq_add_neg] using hr, ez⟩
  · rintro it it' p e ⟨z, hz, ez⟩
    rw [List.drop_eq_nil_of_le (by simp [lo])] at ez
    cases ez
    simp only [sign.Step.mask_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
  simp only [ct.open, lift, bind_tc_ok]
  refine spec_mono (putP_spec W out _ ho (by simp) (by simpa [RedP] using hr.1)) fun r' h' => ?_
  rw [h', pBytes, List.map_singleton, ← hr.val]; simp [nats]

/-- One pad of a tag, as a step of the fold. -/
def padTag (P : Pads) (v : ℕ) (x : F × K) (l : ℕ) : Option (F × K) :=
  let t := P.tape "serac/tag" v l
  (manyBelowQ t 11 0).map fun π => (x.1 + P.sign l * fOf π.1, x.2 + kOf (read t π.2 32))
theorem tagTerms_eq (sh : key.Share) (layer : List Bytes) (S : ℕ) (d : Bytes) (c : Rq) (a : attempts.Attempt) (v : ℕ) {ζ}
    (hζ : a.zeta.val[(listed S).idxOf v]? = some ζ) : tagTerms sh layer S d c a v = (padsOf sh layer S d).others.foldlM (padTag (padsOf sh layer S d) v)
      ((elF ζ.1 + dot (elsF ((sh.sigmas.val.drop (256 * v)).take 256)) ((ntt c).toList.map inF)) *
        inF (weight pointQ 0 S sh.me.val), elK ζ.2 * weight (pointE (deg sh.group.profile.cores)) 0 S sh.me.val) := by
  unfold tagTerms
  simp only [List.getElem!_eq_getElem?_getD, hζ, Option.getD_some]
  congr 1
  funext x l
  unfold padTag
  dsimp only
  cases e : manyBelowQ ((padsOf sh layer S d).tape "serac/tag" v l) 11 0 <;>
    simp [StateT.run', Bind.bind, StateT.bind, nextF, nextK, e, pure, StateT.pure]

theorem terms_spec {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (ch : Mldsa.Poly) (a : attempts.Attempt) (i v : Usize)
    (w : U32) (w' : k.K) {c : Rq} {y : F × K} (hc : Mldsa.Red ch) (ec : rq ch = ntt c) (hw : IsQ w (weight pointQ 0 st.signers.val sh.me.val))
    (hw' : elK w' = weight (pointE (deg sh.group.profile.cores)) 0 st.signers.val sh.me.val)
    (hσ : sh.sigmas.val.length = n * 256 ∧ RedF sh.sigmas.val) (hζ : i.val < a.zeta.val.length ∧ ∀ x ∈ a.zeta.val, Red x.1.val)
    (hv : v.val < n) (hi : (listed st.signers.val).idxOf v.val = i.val)
    (e : tagTerms sh (keyBytes layer.val) st.signers.val (bytes st.d.val) c a v.val = some y) :
    sign.Step.terms st sh layer L ch a i v (w, w') ⦃ r => IsPair r y ⦄ := by
  have := h.small
  have sl := slots_val
  unfold sign.Step.terms
  refine spec_bind (others_spec h L) fun o ho => spec_bind defaultSum_spec fun s0 h0 => ?_
  have lo : o.val.length = (pads st sh layer).others.length := by rw [← ho, nats_length]
  step as ⟨i1, e1⟩
  rw [sl] at e1
  step as ⟨s, es, ls⟩
  have ls' : nunatak_cores.key.SLOTS.val ≤ s.val.length := by rw [es, sl, e1, List.length_drop, hσ.1]; omega
  step as ⟨s1, es1, ls1⟩
  have es1 : s1.val = (sh.sigmas.val.drop (256 * v.val)).take 256 := by rw [es1, es, e1, sl]; simp [List.slice]
  have l1 : s1.val.length = 256 := by rw [es1]; simp; omega
  simp only [lift, bind_tc_ok]
  refine spec_bind (add_scaledF_spec s0 s1 _ h0 (fun f hf => hσ.2 f (List.mem_of_mem_drop (List.mem_of_mem_take (es1 ▸ hf))))
    (by simpa using red_poly hc) (by simp [l1]) (by rw [l1]; norm_num)) fun s2 h2 => ?_
  refine spec_bind (vec_at a.zeta i hζ.1) ?_
  rintro ⟨f, k1⟩ ef
  have rf : Red f.val := by have := hζ.2 _ (List.getElem_mem hζ.1); rwa [← ef] at this
  replace e := (tagTerms_eq _ _ _ _ c a v.val (ζ := (f, k1)) (by rw [hi, ef]; exact List.getElem?_eq_getElem hζ.1)).symm.trans e
  simp only [uncurry_apply_pair]
  refine spec_bind (reduceF_spec s2 h2) fun f1 h1 => spec_bind (plusF_spec f f1 rf h1.1) fun f2 hf2 => ?_
  refine spec_bind (scaleF_spec f2 w hf2.1 hw.1) fun x0 hx0 => spec_bind (vec_at a.zeta i hζ.1) ?_
  rintro _ rfl
  rw [← ef]
  simp only [uncurry_apply_pair]
  refine spec_bind (timesK_spec k1 w') fun y0 hy0 => ?_
  unfold sign.Step.terms_loop
  refine spec_bind (index_loop _ (fun c (s : fq.F × k.K) => ∃ z, IsPair s z ∧
    ((pads st sh layer).others.drop c).foldlM (padTag (pads st sh layer) v.val) z = some y) (fun s => IsPair s y) _ _ _ (by simp)
    ⟨_, ⟨⟨hx0.1, ?_⟩, ?_⟩, by simpa using e⟩ ?_ ?_) ?_
  · rw [hx0.2, hf2.2, h1.2, hw.2, zero_add, es1, ← ec, rq_toList, to_slice_val]
    simp [Function.comp_def]
  · rw [hy0, hw']
  · rintro j it it' ⟨p, p'⟩ hj e ⟨z, ⟨hz, hz'⟩, ez⟩
    have hj : j.val < (pads st sh layer).others.length := by simpa [lo] using hj
    dsimp only at hz hz'
    rw [List.drop_eq_getElem_cons hj, List.foldlM_cons] at ez
    obtain ⟨z', ez', ez⟩ := Option.bind_eq_some_iff.1 ez
    obtain ⟨⟨π, t⟩, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez'
    obtain ⟨f1, f2, -⟩ := manyBelowQ_facts eπ
    simp only [sign.Step.terms_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (at_list ho j hj) fun l el => ?_
    refine spec_bind (pads_spec h l v _ (by constructor <;> decide +kernel) (el ▸ others_lt h _ (List.getElem_mem _)) (by omega)) fun s hs => ?_
    rw [el] at hs
    refine spec_bind (drawF_spec s hs eπ) ?_
    rintro ⟨pad, s'⟩ ⟨hp, hs'⟩
    try dsimp only at hp hs' ⊢
    have rp : Red pad.val := fun u hu => f2 _ (hp ▸ List.mem_map_of_mem hu)
    refine spec_bind (at_list ho j hj) fun l' el' => ?_
    refine spec_bind (Pₘ := fun r => IsF r (z.1 + (pads st sh layer).sign (pads st sh layer).others[j.val] * fOf π)) ?_ fun x1 hx1 => ?_
    · rw [← el', ← hp, ← hz.2, Pads.sign]
      split
      · rw [if_pos (show (pads st sh layer).j < l'.val from show sh.me.val < l'.val by scalar_tac)]
        exact spec_mono (plusF_spec p pad hz.1 rp) fun r hr => by simpa [elF] using hr
      · rw [if_neg (show ¬ (pads st sh layer).j < l'.val from show ¬ sh.me.val < l'.val by scalar_tac)]
        exact spec_mono (minusF_spec p pad hz.1 rp) fun r hr => by simpa [elF, sub_eq_add_neg] using hr
    refine spec_bind (drawK_spec s' hs') ?_
    rintro ⟨kk, _⟩ ⟨hk, -⟩
    try dsimp only at hk ⊢
    refine spec_bind (plusK_spec p' kk) fun y1 hy1 => spec_bind (wipeF pad) fun _ _ => ?_
    exact (spec_ok _).2 ⟨_, rfl, _, ⟨hx1, by rw [hy1, hz', hk]⟩, ez⟩
  · rintro it it' ⟨p, p'⟩ e ⟨z, hz, ez⟩
    rw [List.drop_eq_nil_of_le (by simp [lo])] at ez
    cases ez
    simp only [sign.Step.terms_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
  rintro ⟨p, p'⟩ hz
  try dsimp only
  refine spec_bind (Pₘ := fun _ => True) (spec_mono defaultSum_spec fun _ _ => trivial) fun _ _ => (spec_ok _).2 hz

theorem tags_spec (W : Words64) {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (v : view.View) (a : attempts.Attempt)
    (out : alloc.vec.Vec U8) {t : Bytes} {own : F × K} (hn : n < 2 ^ deg sh.group.profile.cores) (hp : NunatakCores.Cores sh.group.profile.cores)
    (hme : sh.me.val ∈ listed st.signers.val) (hc : Mldsa.Red v.c) (hσ : sh.sigmas.val.length = n * 256 ∧ RedF sh.sigmas.val)
    (hζ : a.zeta.val.length = (listed st.signers.val).length ∧ ∀ x ∈ a.zeta.val, Red x.1.val)
    (hshown : Red a.shown.1.val) (ho : out.val.length < 2 ^ 59)
    (e2 : tagsMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) (rq v.c) a = some (t, own)) :
    sign.Step.tags st sh layer L v a out ⦃ r o => IsPair r own ∧ bytes o.val = bytes out.val ++ t ⦄ := by
  have := h.small; have := h.me
  have big := Put.usize_max W
  obtain ⟨sent, es, e2⟩ := Option.bind_eq_some_iff.1 e2
  obtain ⟨mine, em, e2⟩ := Option.bind_eq_some_iff.1 e2
  cases e2
  obtain ⟨all, rfl⟩ := mapM_some _ (0, 0) es
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Option (F × K), tagTerms sh (keyBytes layer.val) st.signers.val (bytes st.d.val) (rq v.c) a = T := ⟨_, rfl⟩
  simp only [hT] at all em ⊢
  clear es
  unfold sign.Step.tags sign.transform
  refine spec_bind (Mldsa.ntt_spec v.c hc) fun ch ⟨rc, ec⟩ => spec_bind (NunatakCores.Proof.small_spec' hp) fun e he => ?_
  refine spec_bind (lagrangeQ_spec _ _ (by omega)) fun w hw => spec_bind (lagrangeE_spec n e _ _ he hn h.signers h.me (by omega)) fun w1 hw1 => ?_
  refine spec_bind (embedK_spec e w1 he hw1) fun w' hw' => spec_bind (Batch.Proof.members_spec _) fun sg hsg => ?_
  have lsg : sg.val.length = (listed st.signers.val).length := by rw [← hsg, nats_length]
  have le32 := Batch.Proof.listed_le st.signers.val
  unfold sign.Step.tags_loop
  refine spec_bind (index_loop _ (fun c (s : attempts.Attempt × alloc.vec.Vec U8 × fq.F × k.K) => s.1 = a ∧ s.2.1.val.length ≤ out.val.length + 64 * c ∧
      bytes s.2.1.val = bytes out.val ++ ((((listed st.signers.val).take c).filter (· ≠ sh.me.val)).map fun u => (T u).getD (0, 0)).flatMap
        (fun x => fBytes x.1 ++ kBytes x.2) ∧
      (sh.me.val ∈ (listed st.signers.val).take c → IsPair s.2.2 (mine.1 + elF a.shown.1, mine.2 + elK a.shown.2)))
    (fun s : alloc.vec.Vec U8 × fq.F × k.K => IsPair s.2 (mine.1 + elF a.shown.1, mine.2 + elK a.shown.2) ∧ bytes s.1.val = bytes out.val ++
      ((pads st sh layer).others.map fun u => (T u).getD (0, 0)).flatMap fun x => fBytes x.1 ++ kBytes x.2) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a', o, f, g⟩ hi e ⟨ea, lo, ho, hown⟩
    obtain rfl : a = a' := ea.symm
    have hi : i.val < (listed st.signers.val).length := by simpa [lsg] using hi
    dsimp only at lo ho hown
    simp only [sign.Step.tags_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (at_list hsg i hi) fun u eu => ?_
    have mem : u.val ∈ listed st.signers.val := eu ▸ List.getElem_mem _
    have eT : T u.val = some ((T u.val).getD (0, 0)) := by
      by_cases c : u.val = sh.me.val
      · have : T u.val = some mine := c ▸ em
        rw [this]; rfl
      · exact all _ (List.mem_filter.2 ⟨mem, decide_eq_true c⟩)
    refine spec_bind (terms_spec h L ch _ i u w w' rc ec hw hw' hσ ⟨by omega, hζ.2⟩ (listed_lt h.signers _ mem)
      (by rw [eu]; exact List.Nodup.idxOf_getElem (Batch.Proof.listed_nodup _) ..) (y := (T u.val).getD (0, 0)) (by rw [hT, ← eT])) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    try dsimp only at hx hy ⊢
    refine spec_bind (at_list hsg i hi) fun u' eu' => ?_
    have eu' : u'.val = u.val := by rw [eu, eu']
    have tk : (listed st.signers.val).take (i.val + 1) = (listed st.signers.val).take i.val ++ [u.val] := by
      rw [eu, List.take_succ_eq_append_getElem hi]
    by_cases c : u.val = sh.me.val
    · rw [if_pos (UScalar.eq_of_val_eq (eu'.trans c))]
      have em' : (T u.val).getD (0, 0) = mine := by rw [show T u.val = some mine from c ▸ em]; rfl
      refine spec_bind (Pₘ := fun s => s.1 = a ∧ s.2.1 = o ∧ IsF s.2.2.1 (elF x + elF a.shown.1) ∧ elK s.2.2.2 = elK y + elK a.shown.2)
        (show (do let f3 ← x.plus a.shown.1; let k4 ← y.plus a.shown.2; ok (a, o, f3, k4)) ⦃ _ ⦄ from
          spec_bind (plusF_spec x _ hx.1 hshown) fun f3 h3 => spec_bind (plusK_spec y _) fun k4 h4 => (spec_ok _).2 ⟨rfl, rfl, h3, h4⟩) ?_
      rintro ⟨a', o', f3, k4⟩ ⟨ea, eo, h3, h4⟩
      obtain rfl : a = a' := ea.symm
      obtain rfl : o = o' := eo.symm
      dsimp only at h3 h4
      refine spec_bind (wipeF x) fun _ _ => spec_bind (wipeK y) fun _ _ => (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, ?_, fun _ => ?_⟩
      · rw [tk, List.filter_append]; simpa [c] using ho
      · exact ⟨by rw [← em', ← hx.2]; exact h3, by rw [← em', ← hy]; exact h4⟩
    · rw [if_neg fun z => c (eu'.symm.trans (congrArg UScalar.val z))]
      simp only [ct.open, bind_assoc, bind_tc_ok]
      refine spec_bind (put_f_spec W o x (by omega) hx.1) fun o2 h2 => ?_
      have l2 : o2.val.length = o.val.length + 32 := by simpa [fBytes_length] using congrArg List.length h2
      refine spec_bind (encodeK_spec y o2 (by omega)) fun o3 h3 => ?_
      have l3 : o3.val.length = o2.val.length + 32 := by simpa [kBytes_length] using congrArg List.length h3
      refine spec_bind (wipeF x) fun _ _ => spec_bind (wipeK y) fun _ _ => (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, ?_, fun hm => hown ?_⟩
      · dsimp only
        rw [h3, h2, ho, tk, List.filter_append, hx.2, hy]; simp [c]
      · rw [tk] at hm
        exact (List.mem_append.1 hm).resolve_right (by simpa using Ne.symm c)
  · rintro it it' ⟨a', o, f, g⟩ e ⟨ea, -, ho, hown⟩
    obtain rfl : a = a' := ea.symm
    rw [List.take_of_length_le (by simp [lsg])] at ho hown
    simp only [sign.Step.tags_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hown hme, ho⟩
  rintro ⟨o, f, g⟩ h1
  exact (spec_ok _).2 h1

end Refine.Serac.Proof.Sign
