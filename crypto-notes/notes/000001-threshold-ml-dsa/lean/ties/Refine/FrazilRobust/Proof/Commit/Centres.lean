import Refine.FrazilRobust.Proof.Commit.Sites
/-! # Centres -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
variable {p : Profile}

theorem Fits.panel_lt {x : Site} (h : x.Fits p) (part : ℕ) : x.panel part < 2 ^ p.n.val := by
  unfold Site.panel
  split
  · exact (h.panels.2.2.2.ge.trans Nat.and_le_right).trans_lt h.panels.2.2.1
  · exact h.panels.2.2.1

theorem centres_spec (hp : Robust p) (a : At) (ha : (siteIn a).Fits p) (part j : Usize) (h : part.val < 2) (hj : j.val < p.n.val) (y : Slice U64)
    (count : ℕ) (hy : y.val.length = deg p * count) :
    At.centres a p part j y ⦃ r => nats r.val.val = (siteIn a).centres p part.val j.val count (laneG (deg p) 17 count y.val) ⦄ := by
  obtain ⟨dg, -, lt⟩ := degree_le hp
  have sz := hp.numbers
  unfold At.centres
  refine spec_bind (Frazil.Proof.small_on hp.tabled) fun e he => ?_
  rw [aget _ _ (by simpa using h), bind_tc_ok]
  refine spec_bind (Frazil.Proof.slot_on a.slot hp.tabled ha.numbers.2.2) fun z ⟨hz, hz'⟩ => ?_
  refine spec_bind (((inG_holds.2.2.2 e _ he).2.2.2 p.n.val _ z z j (by omega) (site_panel a part h ▸ Fits.panel_lt ha _) hz'.1).2 hj (by omega))
    fun w hw => spec_bind (scaledG_holds e _ he count y y w hy).2 fun v ⟨lv, hv⟩ => ?_
  rw [← site_panel a part h, hz] at hw
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  unfold At.centres_loop
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U64)) => z.val.val.length = count ∧
    (∀ i < k, (z.val.val[i]!).val = (v.val[i]!).val * scaleOf p part.val % 2 ^ 17 / 2 ^ part.val) ∧ ∀ i, k ≤ i → z.val.val[i]! = v.val[i]!)
    _ _ _ _ (by simp) ⟨lv, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' z hi nx ⟨z1, z2, z3⟩
    have hi : i.val < count := by simpa [lv] using hi
    simp only [At.centres_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, vget z.val i (by omega), vmut z.val i (by omega), lift, z3 _ le_rfl]
    refine spec_bind (Frazil.Proof.scale_spec p part) fun s hs => spec_bind (ring_spec hp 0#usize (by simp)) fun n hn => ?_
    replace hn : n.val = 17 := hn
    refine spec_bind (mask_spec n (by omega)) fun m hm => ?_
    step as ⟨u, hu, _⟩
    refine ⟨_, rfl, by simpa using z1, fun k hk => ?_, fun k hk => ?_⟩ <;> show _ = _ <;> rw [alloc.vec.Vec.set_val_eq]
    · by_cases c : i.val = k
      · subst c
        rw [set_same (by omega), hu, and_low hm, hn, core.num.U64.wrapping_mul_val_eq, size_eq, hs, Nat.shiftRight_eq_div_pow,
          Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide))]
      · rw [set_other _ c]; exact z2 k (by omega)
    · rw [set_other _ (by omega)]; exact z3 k (by omega)
  · rintro it it' z nx ⟨z1, z2, -⟩
    simp only [At.centres_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [Site.centres, z1]) fun i h1 h2 => ?_⟩
    have hi : i < count := by simpa [z1] using h1
    have e := hv 17 (by norm_num) (by norm_num) i hi
    rw [nats_at, hw.2 17 (by norm_num)] at e
    rw [← getElem!_pos, nats_at, z2 i (by simpa [lv] using hi), ← Nat.mod_mul_mod, e, ← prG_mul dg (by norm_num)]
    simp only [Site.centres, List.getElem_map, List.getElem_range]
    congr 2
    show _ = weight _ (inG _ _ (slotAt p a.slot.val)) _ _ * _ * _
    ring

theorem planes_spec (x : Slice U64) (part : Usize) (h : part.val < 2) {m : ℕ} (m8 : m ≤ 8) (hx : x.val.length = m * 2816) :
    commit.planes x part ⦃ r => r.val.val.length = m * places part.val ∧
      ∀ c < m, ∀ i < places part.val, r.val.val[c * places part.val + i]! = x.val[c * 2816 + (1280 * part.val + i)]! ⦄ := by
  have big := usize_big
  have both := Frazil.Proof.BOTH_val
  have pl : 1280 * part.val + places part.val ≤ 2816 ∧ places part.val ≤ 1536 := by unfold places; split <;> omega
  unfold commit.planes
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun n hn => ?_
  replace hn : n.val = 1536 := hn
  step as ⟨n8⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨k, hk⟩
  have hk : k.val = m := by rw [hk, both]; simp [hx]
  unfold commit.planes_loop
  refine index_loop _ (fun g (z : zeroize.Zeroizing (alloc.vec.Vec U64)) => z.val.val.length = g * places part.val ∧
    ∀ c < g, ∀ i < places part.val, z.val.val[c * places part.val + i]! = x.val[c * 2816 + (1280 * part.val + i)]!)
    _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro c it it' z hc nx ⟨z1, z2⟩
    have := Nat.mul_le_mul (show c.val ≤ 8 by omega) pl.2
    simp only [commit.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      Frazil.Proof.View.first_part]
    have : frazil.profile.BOTH.val * c.val ≤ Usize.max := by rw [both]; omega
    step as ⟨i, hi⟩
    step as ⟨i2, h2⟩
    rw [both] at hi
    step as ⟨i3, h3⟩
    step as ⟨s, hs, _⟩
    refine spec_bind (Frazil.Proof.places_spec part h) fun l hl => ?_
    have ls : l.val ≤ s.val.length := by rw [hs, List.length_drop]; omega
    step as ⟨u, hu, lu⟩
    have lu : u.val.length = places part.val := lu.trans hl
    refine spec_bind (extend_spec' _ (fun _ => rfl) z.val u (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_, fun d hd i hi' => ?_⟩
    · show v.val.length = _
      rw [hv, List.length_append, z1, lu, Nat.succ_mul]
    show v.val[_]! = _
    rw [hv]
    by_cases e : d = c.val
    · rw [e, List.getElem!_append_right _ _ _ (by omega), z1, Nat.add_sub_cancel_left, hu, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, hs,
        List.getElem!_drop]
      congr 1; omega
    · have := Nat.mul_le_mul_right (places part.val) (show d + 1 ≤ c.val by omega)
      rw [List.getElem!_append_left _ _ _ (by rw [Nat.succ_mul] at this; omega), z2 d (by omega) i hi']
  · rintro it it' z nx h
    simp only [commit.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩

theorem centres : Centres := by
  intro W p a part j y hp ha h hj
  refine ⟨fun count hy _ => centres_spec hp a ha part j h hj y count hy, fun hy => ?_⟩
  have sz := hp.numbers
  unfold At.part
  refine spec_bind (planes_spec y part h (degree_le hp).2.1 hy) fun z ⟨z1, z2⟩ => spec_bind (sends_spec a part j h (by omega)) fun b hb => ?_
  rw [Site.sent, ← hb]
  cases b
  · simp [zeroize.Zeroizing.new, Site.centres, nats]
  · simp only [if_true, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_mono (centres_spec hp a ha part j h hj _ _ (by rw [deref_val, z1])) fun r hr => hr.trans (List.map_congr_left fun i hi => ?_)
    have e : laneG (deg p) 17 (places part.val) z.val.deref.val i = partAt (deg p) y.val part.val i := by
      unfold partAt laneG along
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [deref_val, nats_at, z2 c (Finset.mem_range.1 hc) i (List.mem_range.1 hi)]
    rw [e]

end Refine.FrazilRobust.Proof.Values
