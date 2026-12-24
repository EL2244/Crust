import Refine.NunatakCores.Proof.Sign.Base
/-! # Messages modulo q -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

theorem hold_length {v : List U32} {x : List SeedEngine.Fq} (h : nats v = x.map ZMod.val) : v.length = x.length := by
  simpa using congrArg List.length h
theorem hold_get {v : List U32} {x : List SeedEngine.Fq} (h : nats v = x.map ZMod.val) {i : ℕ} (hi : i < x.length) : IsQ v[i]! x[i]! := by
  have e : (v[i]!).val = (x[i]!).val := by rw [← Residue.nats_get, h]; simp [hi]
  exact ⟨e ▸ ZMod.val_lt _, by rw [res, e, ZMod.natCast_zmod_val]⟩
theorem hold_of {v : List U32} {x : List SeedEngine.Fq} (hl : v.length = x.length) (h : ∀ i < x.length, IsQ v[i]! x[i]!) :
    nats v = x.map ZMod.val := by
  refine List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_
  have hi : i < x.length := by simpa using h2
  obtain ⟨a, b⟩ := h i hi
  rw [getElem!_pos v i (by omega)] at a b
  rw [getElem!_pos x i hi] at b
  simp only [nats, List.getElem_map, ← b, res]
  exact (ZMod.val_cast_of_lt a).symm
theorem hold_red {v : List U32} {x : List SeedEngine.Fq} (h : nats v = x.map ZMod.val) : Red v := fun a ha => by
  have : a.val ∈ nats v := List.mem_map_of_mem ha
  rw [h] at this
  obtain ⟨y, -, e⟩ := List.mem_map.1 this
  exact e ▸ ZMod.val_lt y

theorem shift_spec (values pad : Slice U32) (add : Bool) {x : List SeedEngine.Fq} {π : List ℕ} (hv : nats values.val = x.map ZMod.val)
    (hp : nats pad.val = π) (hl : π.length = x.length) (hq : ∀ p ∈ π, p < SeedEngine.q) :
    sign.shift_residues values pad add ⦃ r => nats r.val =
      (List.zipWith (fun (v : SeedEngine.Fq) (p : ℕ) => v + ((if add then 1 else -1 : ℤ) : SeedEngine.Fq) * p) x π).map ZMod.val ⦄ := by
  have l1 := hold_length hv
  have l2 : pad.val.length = x.length := by rw [← hl, ← hp, nats_length]
  have el : pad.len = values.len := by scalar_tac
  have pq : ∀ i < x.length, IsQ pad.val[i]! (π[i]! : ℕ) := fun i hi =>
    Residue.isQ_of_val (by rw [← hp, Residue.nats_get]) (by rw [getElem!_pos π i (by omega)]; exact hq _ (List.getElem_mem _))
  have fin : ∀ (r : Slice U32) (s : ℤ), (r.val.length = values.val.length ∧ ∀ j < values.val.length, IsQ r.val[j]! (x[j]! + s * (π[j]! : ℕ))) →
      nats r.val = (List.zipWith (fun (v : SeedEngine.Fq) (p : ℕ) => v + (s : SeedEngine.Fq) * p) x π).map ZMod.val := fun r s ⟨h1, h2⟩ =>
    hold_of (by simp; omega) fun i hi => by
      have hi' : i < x.length := by simp at hi; omega
      have := h2 i (by omega)
      rwa [getElem!_pos (List.zipWith _ x π) i hi, List.getElem_zipWith, ← getElem!_pos x i hi', ← getElem!_pos π i (by omega)]
  unfold sign.shift_residues
  split
  · unfold sign.shift_residues_loop0
    simp only [el]
    refine spec_mono (Gaps.slice_loop _ (fun j v => IsQ v (x[j]! + (1 : ℤ) * (π[j]! : ℕ))) values ?_ ?_) fun r h => fin r 1 h
    · intro i it it' y hi e hy hs
      simp only [sign.shift_residues_loop0.body, e, bind_tc_ok]
      refine spec_bind (Residue.slice_at_spec y i (by omega)) fun a ea => spec_bind (Residue.slice_at_spec pad i (by omega)) fun b eb => ?_
      refine spec_bind (addQ_spec a b (ea ▸ hs ▸ hold_get hv (by omega)) (eb ▸ pq _ (by omega))) fun c hc => ?_
      step as ⟨z, hz⟩
      exact ⟨c, by simpa using hc, by rw [hz]⟩
    · intro it it' y e
      simp [sign.shift_residues_loop0.body, e]
  · unfold sign.shift_residues_loop1
    simp only [el]
    refine spec_mono (Gaps.slice_loop _ (fun j v => IsQ v (x[j]! + (-1 : ℤ) * (π[j]! : ℕ))) values ?_ ?_) fun r h => fin r (-1) h
    · intro i it it' y hi e hy hs
      simp only [sign.shift_residues_loop1.body, e, bind_tc_ok]
      refine spec_bind (Residue.slice_at_spec y i (by omega)) fun a ea => spec_bind (Residue.slice_at_spec pad i (by omega)) fun b eb => ?_
      refine spec_bind (subQ_spec a b (ea ▸ hs ▸ hold_get hv (by omega)) (eb ▸ pq _ (by omega))) fun c hc => ?_
      step as ⟨z, hz⟩
      exact ⟨c, by simpa [sub_eq_add_neg] using hc, by rw [hz]⟩
    · intro it it' y e
      simp [sign.shift_residues_loop1.body, e]

/-- One pad, as a step of the fold. -/
def padQ (P : Pads) (s : String) (i : ℕ) (x : List SeedEngine.Fq) (l : ℕ) : Option (List SeedEngine.Fq) :=
  (manyBelowQ (P.tape s i l) x.length 0).map fun π => List.zipWith (fun (v : SeedEngine.Fq) (p : ℕ) => v + P.sign l * p) x π.1
theorem fold_length {P : Pads} {s i} : ∀ {L : List ℕ} {x y}, L.foldlM (padQ P s i) x = some y → y.length = x.length
  | [], x, y, e => by cases e; rfl
  | l :: L, x, y, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨π, j⟩, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez
    rw [fold_length e, List.length_zipWith, (manyBelowQ_facts eπ).1, min_self]
theorem residues_length {P : Pads} {s i x b} (e : P.residues s i x = some b) : b.length = (x.length * 23 + 7) / 8 := by
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [pack, le_length, List.length_map, fold_length (P := P) (s := s) (i := i) ey]

theorem send_residues_spec (W : Words64) {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (values : alloc.vec.Vec U32)
    (out : alloc.vec.Vec U8) {x : List SeedEngine.Fq} {b : Bytes} (hv : nats values.val = x.map ZMod.val) (hl : x.length < 2 ^ 56)
    (ho : out.val.length < 2 ^ 60)
    (e : (pads st sh layer).residues (stepName sh.group.profile.stages.val st.number.val) st.number.val x = some b) :
    sign.Step.send_residues st sh layer L values out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  change List.foldlM (padQ (pads st sh layer) (stepName sh.group.profile.stages.val st.number.val) st.number.val) x _ = _ at ey
  have ly := fold_length ey
  have lv := hold_length hv
  unfold sign.Step.send_residues
  refine spec_bind (others_spec h L) fun o ho' => ?_
  have lo : o.val.length = (pads st sh layer).others.length := by rw [← ho', nats_length]
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 values.len rfl as ⟨pad, _, lp⟩
  unfold sign.Step.send_residues_loop
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) => s.2.val.length = x.length ∧ ∃ z, z.length = x.length ∧
    nats s.1.val = z.map ZMod.val ∧ ((pads st sh layer).others.drop k).foldlM
      (padQ (pads st sh layer) (stepName sh.group.profile.stages.val st.number.val) st.number.val) z = some y)
    (fun s => nats s.1.val = y.map ZMod.val) _ _ _ (by simp) ⟨by simpa [lv] using lp, x, rfl, hv, by simpa using ey⟩ ?_ ?_) ?_
  · rintro i it it' ⟨v, p⟩ hi e ⟨h1, z, lz, hz, ez⟩
    have hi : i.val < (pads st sh layer).others.length := by simpa [lo] using hi
    dsimp only at h1 hz
    rw [List.drop_eq_getElem_cons hi, List.foldlM_cons] at ez
    obtain ⟨z', ez', ez⟩ := Option.bind_eq_some_iff.1 ez
    obtain ⟨⟨π, j⟩, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez'
    obtain ⟨f1, f2, -⟩ := manyBelowQ_facts eπ
    simp only [sign.Step.send_residues_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step as ⟨l, el⟩
    have el : l.val = (pads st sh layer).others[i.val] := by simp only [← ho', nats, List.getElem_map, el]
    refine spec_bind (stream_spec h L l (el ▸ others_lt h _ (List.getElem_mem _))) fun s hs => ?_
    rw [el] at hs
    refine spec_bind (residues_spec s _ hs (show manyBelowQ _ p.val.length 0 = some (π, j) by rw [h1, ← lz]; exact eπ)) ?_
    rintro ⟨s', p'⟩ ⟨hp, -⟩
    try dsimp only at hp ⊢
    step as ⟨l', el'⟩
    have el' : l'.val = (pads st sh layer).others[i.val] := by simp only [← ho', nats, List.getElem_map, el']
    refine spec_bind (shift_spec _ _ _ (x := z) (π := π) hz (by simpa using hp) f1 f2) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, _, by rw [List.length_zipWith, f1, min_self, lz], ?_, ez⟩
    · have := congrArg List.length hp
      simp at this ⊢; omega
    · dsimp only
      refine Eq.trans (by simp) (hr.trans ?_)
      have : (if decide (sh.me < l') = true then (1 : ℤ) else -1) = (pads st sh layer).sign (pads st sh layer).others[i.val] := by
        rw [← el']; exact if_congr (by simp [pads, padsOf]) rfl rfl
      rw [this]
  · rintro it it' ⟨v, p⟩ e ⟨-, z, -, hz, ez⟩
    rw [List.drop_eq_nil_of_le (by simp [lo])] at ez
    cases ez
    simp only [sign.Step.send_residues_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
  rintro ⟨v, p⟩ hz
  dsimp only at hz ⊢
  refine spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => ?_
  step
  have lz := hold_length hz
  refine spec_mono (put_values_spec W out _ _ ho (by simp; omega) (by simp) fun a ha => (hold_red hz a (by simpa using ha)).trans (by decide)) fun r hr => ?_
  rw [hr, deref_val, hz]; rfl

theorem rq_at (a : Mldsa.Poly) {j : ℕ} (hj : j < 256) : (rq a)[j]! = res a.val[j]! := by
  rw [getElem!_pos (rq a) j hj, rq, Vector.getElem_ofFn]; rfl
theorem shifted_length (ξ c s a w) : (shifted ξ c s a w).length = ξ.length := List.length_mapIdx
theorem shifted_get {ξ c s a w} {m : ℕ} (h : m < ξ.length) :
    (shifted ξ c s a w)[m]! = w * (res ξ[m]! + a * (intt (multiplyNTT (ntt c) (rq s[m / 256]!)))[m % 256]!) := by
  rw [getElem!_pos _ m (by rwa [shifted_length]), getElem!_pos ξ m h]
  exact List.getElem_mapIdx
theorem shifted_spec (points : Slice U32) (ch : Mldsa.Poly) (s : Slice Mldsa.Poly) (factor weight : U32) {c : Rq} {a w : SeedEngine.Fq}
    (hp : Red points.val) (hl : points.val.length = 256 * s.val.length) (hs : AllRed s.val s.val.length) (hc : Mldsa.Red ch)
    (ec : rq ch = ntt c) (ha : IsQ factor a) (hw : IsQ weight w) :
    sign.shifted points ch s factor weight ⦃ r => nats r.val = (shifted points.val c s.val a w).map ZMod.val ⦄ := by
  have big := points.property
  unfold sign.shifted
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 points.len rfl as ⟨out, _, lo⟩
  unfold sign.shifted_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => o.val.length = points.val.length ∧
    ∀ j < 256 * k, IsQ o.val[j]! (shifted points.val c s.val a w)[j]!) _ _ _ _ (by simp) ⟨by simpa using lo, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < s.val.length := by simpa using hi
    simp only [sign.shifted_loop0.body, e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec s i hi) fun u eu => ?_
    refine spec_bind (Mldsa.multiply_out_spec ch u hc (eu ▸ hs.2 _ hi)) fun pr ⟨rp, ep⟩ => ?_
    unfold sign.shifted_loop0_loop0
    refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U32) => o.val.length = points.val.length ∧
      ∀ j < 256 * i.val + k, IsQ o.val[j]! (shifted points.val c s.val a w)[j]!) (fun o => o.val.length = points.val.length ∧
      ∀ j < 256 * (i.val + 1), IsQ o.val[j]! (shifted points.val c s.val a w)[j]!) _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_) fun o' ho' => ?_
    · rintro j it it' o hj e ⟨h1, h2⟩
      have hj : j.val < 256 := hj
      simp only [sign.shifted_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      refine spec_bind (Residue.slice_at_spec points i2 (by omega)) fun x ex => spec_bind (Residue.at_spec pr j hj) fun y ey => ?_
      refine spec_bind (mulQ_spec factor y ha (Residue.isQ_self (ey ▸ rp _ hj))) fun z hz => ?_
      refine spec_bind (addQ_spec x z (Residue.isQ_self (ex ▸ Residue.red_get hp _)) hz) fun t ht => spec_bind (mulQ_spec weight t hw ht) fun v hv => ?_
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨old, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, h1], fun m hm => ?_⟩
      by_cases c' : m = i8.val
      · have e : (shifted points.val c s.val a w)[m]! = w * (res x + a * res y) := by
          have e1 : (rq pr)[j.val]! = res y := ey ▸ rq_at pr hj
          have e2 : points.val[m]! = x := by rw [ex, show i2.val = m by omega]
          have e3 : m / 256 = i.val := by omega
          have e4 : m % 256 = j.val := by omega
          rw [shifted_get (by omega), e2, e3, e4, ← eu, ← ec, ← ep, e1]
        rw [e, hb, c']
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show i8.val < o.val.length by omega)] using hv
      · have := h2 m (by omega)
        rw [hb]
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c')] using this
    · rintro it it' o e h
      simp only [sign.shifted_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    refine spec_bind (wipe_array _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ho'⟩
  · rintro it it' o e ⟨h1, h2⟩
    simp only [sign.shifted_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hold_of (by rw [shifted_length, h1]) fun j hj => h2 j (by rw [shifted_length, hl] at hj; simpa using hj)⟩

end Refine.NunatakCores.Proof.Sign
