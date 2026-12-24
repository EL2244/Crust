import Refine.OutsideTables.Proof.Forms.Number
import Refine.OutsideTables.Proof.Values.Weights
/-! # The forms under Mask, Open and Answer -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Refine.Frazil (firstCell cells)

variable (W : Words64) {p : Profile} (h : Row p)
include W
theorem mask_at {r x} (hr : Picked r x) {key v û w y} (u : Slice U64) (hk : HasKey key v) (hu : Holds 256 u.val û) (hw : Has (wireLens p) w y) :
    forms.mask r u key w ⦃ z => z.val = (maskForm x.pick.c v û y).val ⦄ := by
  have hw := (has_iff.1 hw).1
  have lw : w.p.val.length = 5 + 8 * keepers p := hw.1
  unfold forms.mask
  refine spec_bind (number_at W hr u _ 0#usize 1#usize hu (by rw [deref_val]; exact hk.2.1.1) (by simp) (by simp) (by simp) (by simp)) fun t ht => ?_
  step as ⟨a, ea⟩
  exact spec_mono (addP t a ht (ea ▸ hw.2 _ _)) fun z hz => hz.val
include h
theorem open_at {r x} (hr : Picked r x) {key v û kit y} (D : U64) (u : Slice U64) (hk : HasKey key v) (hD : D.val < P) (hu : Holds 1024 u.val û)
    (hw : HasKit p kit y) : forms.open p r D u key kit ⦃ z => Has (4, 1) z (openForm p x.pick.c v D.val û y.1 y.2) ⦄ := by
  obtain ⟨a, b, ek, ha, hb⟩ := hw
  obtain ⟨a1, a2⟩ := has_iff.1 ha; obtain ⟨b1, b2⟩ := has_iff.1 hb; obtain ⟨k1, k2⟩ := has_iff.1 hk.2.1
  have la1 : a.p.val.length = 5 + 8 * keepers p := a1.1
  have la2 : a.k.val.length = 1 + 2 * keepers p := a2.1
  have lb1 : b.p.val.length = 4 + 6 * keepers p := b1.1
  have lb2 : b.k.val.length = 2 * keepers p + 128 := b2.1
  have lk1 : key.wires.p.val.length = 132 := k1.1
  have lk2 : key.wires.k.val.length = 1 := k2.1
  have sz := sizes h; have M := umax W
  unfold forms.open forms.open_loop
  refine spec_bind (zeros_has _ (isLens_make 4#usize 1#usize)) fun o ho => ?_
  obtain ⟨o1, o2⟩ := has_iff.1 ho
  refine spec_bind (write_loop (ρ := IsP) (n := 4) (fun z : Both => z.p.val) (fun _ z => z.k = o.k) 0 _ (openForm p x.pick.c v D.val û y.1 y.2).1 _
    (fun z : forms.Enrolled × Both => z.1 = key ∧ z.2.k = o.k ∧ Each IsP 4 z.2.p.val (openForm p x.pick.c v D.val û y.1 y.2).1) _ _ (by simp) o1 rfl ?_ ?_) ?_
  · rintro c it it' z hi hc e j lz -
    simp only [Nat.zero_add] at hi ⊢
    have hc : c.val < 4 := by simpa using hc
    simp only [forms.open_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (number_at W hr u _ c 4#usize hu (by rw [deref_val]; exact hk.2.2.1) hc (by simp) (by simp) (by simp)) fun t ht => ?_
    step as ⟨b', eb⟩
    simp only [ek, List.getElem_cons_succ, List.getElem_cons_zero] at eb
    subst eb
    step as ⟨i1, e1⟩
    refine spec_bind (addP t i1 ht (e1 ▸ b1.2 _ _)) fun s hs => ?_
    step as ⟨i2, e2⟩
    · simp; omega
    rw [Frazil.Proof.GAMMA_val] at e2
    step as ⟨i3, e3⟩
    refine spec_bind (mulP D i3 (isP_self hD) (e3 ▸ k1.2 _ _)) fun i4 h4 => ?_
    step as ⟨a', ea⟩
    simp only [ek, List.getElem_cons_zero] at ea
    subst ea
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (addP i4 i6 h4 (e6 ▸ a1.2 _ _)) fun i7 h7 => spec_bind (subP s i7 hs h7) fun i8 h8 => ?_
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec z.p c hi) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    refine (spec_ok _).2 ⟨_, i8, rfl, by simp, ?_, j⟩
    rw [e2, e5, ← sub_sub] at h8
    exact h8
  · rintro it it' z e j hz
    simp only [forms.open_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, j, patch_all hz⟩
  rintro ⟨_, z⟩ ⟨rfl, zk, z1⟩
  dsimp only at zk z1
  simp only [uncurry_apply_pair]
  step as ⟨c0, e0⟩
  step as ⟨b', eb⟩
  simp only [ek, List.getElem_cons_succ, List.getElem_cons_zero] at eb
  subst eb
  refine spec_bind (keepers_spec W h) fun n en => ?_
  step as ⟨n2, e2⟩
  refine spec_bind (Frazil.Proof.first_cell_spec D h.base.1 hD) fun f ⟨ef, lf⟩ => ?_
  rw [(h.base.1.toTabled.cells_three h.base.2.1).1] at lf
  step as ⟨i3, e3⟩
  step as ⟨c1, e1⟩
  step as ⟨c2, e4⟩
  step as ⟨a', ea⟩
  simp only [ek, List.getElem_cons_zero] at ea
  subst ea
  step as ⟨c3, e5⟩
  step as ⟨c4, e6⟩
  have lz : z.k.val.length = 1 := by rw [zk]; exact o2.1
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec z.k 0#usize (by simp [lz])) ?_
  rintro ⟨_, back⟩ ⟨-, rfl⟩
  refine (spec_ok _).2 (has_iff.2 ⟨z1, by simpa using lz, fun i hi => ?_⟩)
  obtain rfl : i = 0 := by simp [lz] at hi; omega
  have : (z.k.set 0#usize c4).val[0]'hi = c4 := by simp
  rw [IsK, this, e6, e4, e0, e1, e5, k2.2, b2.2, a2.2, e3, e2, en, ef]
  rfl
omit h in
theorem answer_k {n : ℕ} {e a b : Both} {v y y' : Vals} (kit : Array Both 2#usize) (z : alloc.vec.Vec seed_engine.k.K) (ek : kit.val = [a, b]) (hn : n < 2 ^ 32)
    (v2 : Each IsK 1 e.k.val v.2) (a2 : Each IsK (1 + n) a.k.val y.2) (b2 : Each IsK (n + 128) b.k.val y'.2) (hz : Each IsK n z.val 0) :
    forms.answer_loop1 ⟨0#usize, z.len⟩ e kit z ⦃ r => Each IsK n r.val (answerForm v y y').2 ⦄ := by
  have M := umax W; have lz := hz.1; have := v2.1; have := a2.1; have := b2.1
  unfold forms.answer_loop1
  refine write_loop (ρ := IsK) (fun z : alloc.vec.Vec seed_engine.k.K => z.val) (fun _ _ => True) 0 0 (answerForm v y y').2 _ _ _ _ (by simp [lz]) hz trivial ?_ ?_
  · rintro i it it' u hi hb en - lu -
    simp only [Nat.zero_add] at hi ⊢
    simp only [forms.answer_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a', ea⟩
    simp only [ek, List.getElem_cons_zero] at ea
    subst ea
    step as ⟨i1, f1⟩
    step as ⟨c0, g0⟩
    step as ⟨c1, g1⟩
    step as ⟨c2, g2⟩
    step as ⟨b', eb⟩
    simp only [ek, List.getElem_cons_succ, List.getElem_cons_zero] at eb
    subst eb
    step as ⟨c3, g3⟩
    step as ⟨c4, g4⟩
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec u i hi) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    refine (spec_ok _).2 ⟨_, c4, rfl, by simp, ?_⟩
    rw [IsK, g4, g2, g0, g1, g3, a2.2, v2.2, b2.2, f1]
    rfl
  · rintro it it' u en - hu
    simp only [forms.answer_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, patch_all (by simpa [lz] using hu)⟩
theorem answer_at {e v kit y} (he : Has (4, 1) e v) (hw : HasKit p kit y) :
    forms.answer p e kit ⦃ z => Has (6 * keepers p, 2 * keepers p) z (answerForm v y.1 y.2) ⦄ := by
  obtain ⟨a, b, ek, ha, hb⟩ := hw
  obtain ⟨a1, a2⟩ := has_iff.1 ha; obtain ⟨b1, b2⟩ := has_iff.1 hb; obtain ⟨v1, v2⟩ := has_iff.1 he
  have la1 : a.p.val.length = 5 + 8 * keepers p := a1.1
  have la2 : a.k.val.length = 1 + 2 * keepers p := a2.1
  have lb1 : b.p.val.length = 4 + 6 * keepers p := b1.1
  have lb2 : b.k.val.length = 2 * keepers p + 128 := b2.1
  have lv1 : e.p.val.length = 4 := v1.1
  have lv2 : e.k.val.length = 1 := v2.1
  have sz := sizes h; have M := umax W
  unfold forms.answer forms.answer_loop0
  refine spec_bind (keepers_spec W h) fun n en => ?_
  step as ⟨n6, e6⟩
  refine spec_bind (keepers_spec W h) fun n' en' => ?_
  step as ⟨n2, e2⟩
  refine spec_bind (zeros_has _ (isLens_make n6 n2)) fun o ho => spec_bind (keepers_spec W h) fun m hm => ?_
  rw [e6, e2, en, en'] at ho
  obtain ⟨o1, o2⟩ := has_iff.1 ho
  refine spec_bind (index_loop _ (fun i (z : Both) => z.k = o.k ∧ Each IsP (6 * keepers p) z.p.val (patch 0 (6 * i) (answerForm v y.1 y.2).1 0))
    (fun z : Both × Both => z.1 = e ∧ z.2.k = o.k ∧ Each IsP (6 * keepers p) z.2.p.val (answerForm v y.1 y.2).1) _ _ _ (by simp)
    ⟨rfl, o1.congr fun i _ => (if_neg (by simp)).symm⟩ ?_ ?_) ?_
  · rintro i it it' z hi en ⟨zk, hI⟩
    simp only [forms.answer_loop0.body, en, bind_tc_ok, uncurry_apply_pair, forms.answer_loop0_loop0]
    step as ⟨a', ea⟩
    simp only [ek, List.getElem_cons_zero] at ea
    subst ea
    step as ⟨i1, f1⟩
    step as ⟨i2, f2⟩
    step as ⟨s, es⟩
    refine spec_bind (circ_each W s _ (x := fun k => y.1.1 (5 + 8 * i.val + k)) (y := v.1) (fun k hk => ?_)
      fun k hk => ⟨by simpa [lv1] using hk, by simpa using v1.2 k (by omega)⟩) fun t ht => ?_
    · exact ⟨by simp [es]; omega, by simpa [es, f2, f1] using a1.2 (5 + 8 * i.val + k) (by omega)⟩
    refine spec_bind (write_loop (ρ := IsP) (fun z : Both => z.p.val) (fun _ z => z.k = o.k) (6 * i.val) _ (answerForm v y.1 y.2).1 _
      (fun z : Both => z.k = o.k ∧ Each IsP (6 * keepers p) z.p.val (patch 0 (6 * (i.val + 1)) (answerForm v y.1 y.2).1 0)) _ _ (by simp; omega) hI zk
      ?_ ?_) fun z h => (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro c jt jt' u hu hc en' j lu -
      have hc : c.val < 6 := by simpa using hc
      simp only [forms.answer_loop0_loop0.body, en', bind_tc_ok, uncurry_apply_pair]
      step as ⟨g, eg⟩
      step as ⟨b', eb⟩
      simp only [ek, List.getElem_cons_succ, List.getElem_cons_zero] at eb
      subst eb
      step as ⟨j2, g2⟩
      step as ⟨j3, g3⟩
      step as ⟨j4, g4⟩
      step as ⟨j5, g5⟩
      refine spec_bind (addP g j5 (eg ▸ ht.2 _ _) (g5 ▸ b1.2 _ _)) fun j6 g6 => ?_
      step as ⟨j7, g7⟩
      step as ⟨j8, g8⟩
      rw [g7] at g8
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec u.p j8 (by simpa [g8] using hu)) ?_
      rintro ⟨_, back⟩ ⟨-, rfl⟩
      refine (spec_ok _).2 ⟨_, j6, rfl, by simp [g8], ?_, j⟩
      simp only [answerForm, show (6 * i.val + c.val) / 6 = i.val by omega, show (6 * i.val + c.val) % 6 = c.val by omega]
      rwa [g4, g3, g2, Nat.add_assoc] at g6
    · rintro jt jt' u en' j hu
      simp only [forms.answer_loop0_loop0.body, en', bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, j, hu.congr fun k _ => ?_⟩
      simp only [patch, show (6#usize : Usize).val = 6 from rfl]
      split_ifs <;> first | rfl | omega
  · rintro it it' z en ⟨zk, hI⟩
    simp only [forms.answer_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, zk, patch_all (hm ▸ hI)⟩
  rintro ⟨e', z⟩ ⟨ee, zk, z1⟩
  dsimp only at ee zk z1
  subst ee
  have lz : z.k.val.length = 2 * keepers p := by rw [zk]; exact o2.1
  simp only [uncurry_apply_pair]
  exact spec_bind (answer_k W kit z.k ek (by omega) v2 a2 b2 (by rw [zk]; exact o2)) fun u hu => (spec_ok _).2 (has_iff.2 ⟨z1, hu⟩)
omit W h in
theorem forms_all : Forms := fun W _ h => ⟨fun _ _ _ _ => answer_at W h, fun _ _ hr => ⟨fun _ _ u _ hk =>
  ⟨fun _ _ => mask_at W hr u hk, fun D _ _ => open_at W h hr D u hk⟩, fun s z _ _ => respond_at W hr s z⟩⟩

end Refine.OutsideTables.Proof
