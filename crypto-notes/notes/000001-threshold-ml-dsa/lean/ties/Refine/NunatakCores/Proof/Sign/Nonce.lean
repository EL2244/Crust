import Refine.NunatakCores.Proof.Sign.Residues
import Refine.NunatakCores.Proof.Sign.Check
import Refine.SeedEngine.Proof.Plan.Codes
/-! # The nonce and the terms of tags -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

theorem mapM_some {α β : Type} (f : α → Option β) (d : β) : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    (∀ x ∈ l, f x = some ((f x).getD d)) ∧ r = l.map fun x => (f x).getD d
  | [], r, e => by cases e; simp
  | x :: l, r, e => by
    rw [List.mapM_cons] at e
    obtain ⟨y, ey, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨s, es, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨h1, h2⟩ := mapM_some f d es
    exact ⟨fun z hz => (List.mem_cons.1 hz).elim (fun c => by simp [c, ey]) (h1 z), by simp [ey, h2]⟩
theorem rq_toList (a : Mldsa.Poly) : (rq a).toList = a.val.map res := by
  have l : a.val.length = 256 := a.property
  refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
  have hi : i < 256 := by simpa using h1
  rw [Vector.getElem_toList, ← getElem!_pos (rq a) i hi, rq_at a hi, List.getElem_map, getElem!_pos a.val i (by omega)]
theorem red_poly {a : Mldsa.Poly} (h : Mldsa.Red a) : Red a.val := Residue.red_of fun i hi => h i (by simpa using hi)
theorem fBytes_length (y : F) : (fBytes y).length = 32 := Batch.fBytes_length y
theorem vec_at {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ r => r = v.val[i.val] ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem kBytes_length (y : K) : (kBytes y).length = 32 := le_length ..

/-- One pad of a tag, as a step of the fold. -/
def padTag (P : Pads) (v : ℕ) (x : F × K) (l : ℕ) : Option (F × K) :=
  let t := P.tape "nunatak-cores/tag" v l
  (manyBelowQ t 11 0).map fun π => (x.1 + P.sign l * fOf π.1, x.2 + kOf (read t π.2 32))

theorem terms_spec {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (ch : Mldsa.Poly) (a : items.Attempt) (i v : Usize)
    (w : U32) (w' : k.K) {c : Rq} {x : SeedEngine.Fq} {y : F × K} (hc : Mldsa.Red ch) (ec : rq ch = ntt c) (hw : IsQ w x)
    (hσ : sh.sigmas.val.length = 256 * n ∧ RedF sh.sigmas.val) (hζ : i.val < a.zeta.val.length ∧ RedF a.zeta.val)
    (hζ' : i.val < a.bit_zeta.val.length) (hv : v.val < n) (hi : (listed st.signers.val).idxOf v.val = i.val)
    (e : (pads st sh layer).tags v.val (tagTerms sh a c st.signers.val x (elK w') v.val) = some y) :
    sign.Step.terms st sh layer L ch a i v (w, w') ⦃ r => IsPair r y ⦄ := by
  have := h.small
  have sl := slots_val
  change List.foldlM (padTag (pads st sh layer) v.val) _ _ = _ at e
  unfold sign.Step.terms rule.TAG_TARGET view.Limits.holds
  refine spec_bind (others_spec h L) fun o ho => spec_bind defaultSum_spec fun s0 h0 => ?_
  have lo : o.val.length = (pads st sh layer).others.length := by rw [← ho, nats_length]
  step as ⟨i1, e1⟩
  rw [sl] at e1
  step as ⟨s, es, ls⟩
  have ls' : key.SLOTS.val ≤ s.val.length := by rw [es, sl, e1, List.length_drop, hσ.1]; omega
  step as ⟨s1, es1, ls1⟩
  have es1 : s1.val = (sh.sigmas.val.drop (256 * v.val)).take 256 := by rw [es1, es, e1, sl]; simp [List.slice]
  have l1 : s1.val.length = 256 := by rw [es1]; simp; omega
  simp only [lift, bind_tc_ok]
  refine spec_bind (add_scaledF_spec s0 s1 _ h0 (fun f hf => hσ.2 f (List.mem_of_mem_drop (List.mem_of_mem_take (es1 ▸ hf))))
    (by simpa using red_poly hc) (by simp [l1]) (by rw [l1]; norm_num)) fun s2 h2 => ?_
  step as ⟨f, ef⟩
  refine spec_bind (reduceF_spec s2 h2) fun f1 h1 => spec_bind (plusF_spec f f1 (ef ▸ hζ.2 _ (List.getElem_mem _)) h1.1) fun f2 hf2 => ?_
  refine spec_bind (scaleF_spec f2 w hf2.1 hw.1) fun x0 hx0 => ?_
  step as ⟨k1, ek⟩
  refine spec_bind (timesK_spec k1 w') fun y0 hy0 => spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [bind_tc_ok, if_true]
  have start : IsPair (x0, y0) (tagTerms sh a c st.signers.val x (elK w') v.val) := by
    refine ⟨⟨hx0.1, ?_⟩, ?_⟩
    · rw [hx0.2, hf2.2, h1.2, hw.2, zero_add, es1, tagTerms, hi, getElem!_pos a.zeta.val _ hζ.1, ← ef, ← ec, rq_toList, List.map_map, to_slice_val]
      rfl
    · rw [hy0, tagTerms, hi, getElem!_pos a.bit_zeta.val _ hζ', ← ek]
  unfold sign.Step.terms_loop
  refine spec_bind (index_loop _ (fun c (s : fq.F × k.K) => ∃ z, IsPair s z ∧
    ((pads st sh layer).others.drop c).foldlM (padTag (pads st sh layer) v.val) z = some y) (fun s => IsPair s y) _ _ _ (by simp)
    ⟨_, start, by simpa using e⟩ ?_ ?_) ?_
  · rintro j it it' ⟨p, p'⟩ hj e ⟨z, ⟨hz, hz'⟩, ez⟩
    have hj : j.val < (pads st sh layer).others.length := by simpa [lo] using hj
    dsimp only at hz hz'
    rw [List.drop_eq_getElem_cons hj, List.foldlM_cons] at ez
    obtain ⟨z', ez', ez⟩ := Option.bind_eq_some_iff.1 ez
    obtain ⟨⟨π, t⟩, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez'
    obtain ⟨f1, f2, -⟩ := manyBelowQ_facts eπ
    simp only [sign.Step.terms_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vec_at o j (by omega)) fun l el => ?_
    have el : l.val = (pads st sh layer).others[j.val] := by simp only [← ho, nats, List.getElem_map, el]
    refine spec_bind (pads_spec h l v _ (by constructor <;> decide +kernel) (el ▸ others_lt h _ (List.getElem_mem _)) (by omega)) fun s hs => ?_
    rw [el] at hs
    refine spec_bind (drawF_spec s hs eπ) ?_
    rintro ⟨pad, s'⟩ ⟨hp, hs'⟩
    try dsimp only at hp hs' ⊢
    have rp : Red pad.val := fun u hu => f2 _ (hp ▸ List.mem_map_of_mem hu)
    refine spec_bind (vec_at o j (by omega)) fun l' el' => ?_
    have el' : l'.val = (pads st sh layer).others[j.val] := by simp only [← ho, nats, List.getElem_map, el']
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

theorem nonce_raw (W : Words64) {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (v : view.View) (a : items.Attempt)
    (item : items.Item) (out : alloc.vec.Vec U8) {m : ℕ} {b t : Bytes} {own : F × K} (hn : n < 2 ^ m)
    (hsmall : profile.Profile.small sh.group.profile ⦃ e => IsSmall e m ⦄) (hme : sh.me.val ∈ listed st.signers.val)
    (hc : Mldsa.Red v.c) (hp : item.points.val.length = 1280 ∧ Red item.points.val) (hs : sh.s1.val.length = 5 ∧ AllRed sh.s1.val 5)
    (hσ : sh.sigmas.val.length = 256 * n ∧ RedF sh.sigmas.val)
    (hζ : a.zeta.val.length = (listed st.signers.val).length ∧ RedF a.zeta.val) (hζ' : a.bit_zeta.val.length = (listed st.signers.val).length)
    (hshown : Red a.shown.1.val) (ho : out.val.length < 2 ^ 59)
    (e1 : (pads st sh layer).residues (stepName sh.group.profile.stages.val st.number.val) st.number.val
      (shifted item.points.val (rq v.c) sh.s1.val 8 (weight pointQ 0 st.signers.val sh.me.val)) = some b)
    (e2 : tagged (pads st sh layer) (tagTerms sh a (rq v.c) st.signers.val (weight pointQ 0 st.signers.val sh.me.val)
      (weight (pointE m) 0 st.signers.val sh.me.val)) (elF a.shown.1, elK a.shown.2) = some (t, own)) :
    sign.Step.nonce st sh layer L v a item out ⦃ r o => IsPair r own ∧ bytes o.val = bytes out.val ++ (b ++ t) ⦄ := by
  have := h.small; have := h.me
  have big := Put.usize_max W
  obtain ⟨sent, es, e2⟩ := Option.bind_eq_some_iff.1 e2
  obtain ⟨mine, em, e2⟩ := Option.bind_eq_some_iff.1 e2
  cases e2
  obtain ⟨all, rfl⟩ := mapM_some _ (0, 0) es
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Option (F × K), ∀ u, (pads st sh layer).tags u (tagTerms sh a (rq v.c) st.signers.val
    (weight pointQ 0 st.signers.val sh.me.val) (weight (pointE m) 0 st.signers.val sh.me.val) u) = T u := ⟨_, fun _ => rfl⟩
  simp only [hT] at all em ⊢
  clear es
  change T sh.me.val = _ at em
  have lb := residues_length e1
  rw [shifted_length, hp.1] at lb
  unfold sign.Step.nonce sign.transform
  refine spec_bind (Mldsa.ntt_spec v.c hc) fun ch ⟨rc, ec⟩ => spec_bind hsmall fun e he => ?_
  refine spec_bind (lagrangeQ_spec _ _ (by omega)) fun w hw => spec_bind (lagrangeE_spec n e _ _ he hn h.signers h.me (by omega)) fun w1 hw1 => ?_
  refine spec_bind (embedK_spec e w1 he hw1) fun w' hw' => ?_
  refine spec_bind (shifted_spec _ ch _ 8#u32 w (c := rq v.c) (a := 8) (by simpa using hp.2) (by simp [hp.1, hs.1]) (by simpa [hs.1] using hs.2) rc ec
    ⟨by decide, by simp [res]⟩ hw) fun vals hvals => ?_
  rw [deref_val, deref_val] at hvals
  refine spec_bind (send_residues_spec W h L vals out hvals (by rw [shifted_length, hp.1]; norm_num) (by omega) e1) fun o1 ho1 => ?_
  refine spec_bind (Batch.Proof.members_spec _) fun sg hsg => ?_
  have lsg : sg.val.length = (listed st.signers.val).length := by rw [← hsg, nats_length]
  have le32 := Batch.Proof.listed_le st.signers.val
  have l1 : o1.val.length = out.val.length + 3680 := by simpa [lb] using congrArg List.length ho1
  unfold sign.Step.nonce_loop
  refine spec_bind (index_loop _ (fun c (s : items.Attempt × alloc.vec.Vec U8 × fq.F × k.K) => s.1 = a ∧ s.2.1.val.length ≤ o1.val.length + 64 * c ∧
      bytes s.2.1.val = bytes o1.val ++ ((((listed st.signers.val).take c).filter (· ≠ sh.me.val)).map fun u => (T u).getD (0, 0)).flatMap
        (fun x => fBytes x.1 ++ kBytes x.2) ∧
      (sh.me.val ∈ (listed st.signers.val).take c → IsPair s.2.2 (mine.1 + elF a.shown.1, mine.2 + elK a.shown.2)))
    (fun s : alloc.vec.Vec U8 × fq.F × k.K => IsPair s.2 (mine.1 + elF a.shown.1, mine.2 + elK a.shown.2) ∧ bytes s.1.val = bytes o1.val ++
      ((pads st sh layer).others.map fun u => (T u).getD (0, 0)).flatMap fun x => fBytes x.1 ++ kBytes x.2) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a', o, f, g⟩ hi e ⟨ea, lo, ho, hown⟩
    obtain rfl : a = a' := ea.symm
    have hi : i.val < (listed st.signers.val).length := by simpa [lsg] using hi
    dsimp only at lo ho hown
    simp only [sign.Step.nonce_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vec_at sg i (by omega)) fun u eu => ?_
    have eu : u.val = (listed st.signers.val)[i.val] := by simp only [← hsg, nats, List.getElem_map, eu]
    have mem : u.val ∈ listed st.signers.val := eu ▸ List.getElem_mem _
    have eT : T u.val = some ((T u.val).getD (0, 0)) := by
      by_cases c : u.val = sh.me.val
      · have : T u.val = some mine := c ▸ em
        rw [this]; rfl
      · exact all _ (List.mem_filter.2 ⟨mem, decide_eq_true c⟩)
    refine spec_bind (terms_spec h L ch _ i u w w' rc ec hw hσ ⟨by omega, hζ.2⟩ (by omega) (listed_lt h.signers _ mem)
      (by rw [eu]; exact List.Nodup.idxOf_getElem (Batch.Proof.listed_nodup _) ..) (y := (T u.val).getD (0, 0)) (by rw [hw', hT, ← eT])) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    try dsimp only at hx hy ⊢
    refine spec_bind (vec_at sg i (by omega)) fun u' eu' => ?_
    have eu' : u'.val = u.val := by rw [eu]; simp only [← hsg, nats, List.getElem_map, eu']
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
    simp only [sign.Step.nonce_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hown hme, ho⟩
  rintro ⟨o, f, g⟩ ⟨h1, h2⟩
  refine (spec_ok _).2 ⟨h1, ?_⟩
  dsimp only at h2 ⊢
  rw [h2, ho1, List.append_assoc]

end Refine.NunatakCores.Proof.Sign
