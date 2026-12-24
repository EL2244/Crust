import Refine.Frazil.Proof.Coordinator.Entries
import Refine.Frazil.Proof.Coordinator.Tools
/-! # The response, the keys of keepers and the masked numbers -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

/-- The values after adding w times values at the places of lane s among lanes. -/
def laneAdd (z : ℕ → Fq) (lanes s : ℕ) (w : Fq) (values : ℕ → Fq) (i : ℕ) : Fq := z i + if i % lanes = s then w * values (i / lanes) else 0
theorem add_lane_spec (z : Slice U32) (lanes s : Usize) (w : U32) (values : Slice U32) (hz : z.val.length = 1280)
    (hl : 0 < lanes.val) (hL : lanes.val ≤ 1280) (hs : s.val < lanes.val) (hv : 1279 / lanes.val < values.val.length)
    (hq : ∀ x ∈ z.val, x.val < q) (hw : w.val < q) (hvq : ∀ x ∈ values.val, x.val < q) :
    coordinator.add_lane z lanes s w values ⦃ r => r.val.length = 1280 ∧ (∀ x ∈ r.val, x.val < q) ∧ ∀ i < 1280,
      ((r.val[i]!).val : Fq) = laneAdd (fun k => ((z.val[k]!).val : Fq)) lanes.val s.val w.val (fun k => (values.val[k]!).val) i ⦄ := by
  have := usize_big
  unfold coordinator.add_lane coordinator.add_lane_loop
  step as ⟨n, hn⟩
  have hn' : n.val = 1280 := by rw [hn]; simp [profile.PLACES]
  have hsn : s.val ≤ n.val := by omega
  step as ⟨m, hm⟩
  step as ⟨c, hc⟩
  refine index_loop _ (fun k (y : Slice U32) => y.val.length = 1280 ∧ (∀ x ∈ y.val, x.val < q) ∧ ∀ i < 1280,
    ((y.val[i]!).val : Fq) = (z.val[i]!).val + if i % lanes.val = s.val ∧ i / lanes.val < k then (w.val : Fq) * (values.val[i / lanes.val]!).val else 0)
    _ _ _ _ (by simp) ⟨hz, hq, fun i hi => by simp⟩ ?_ ?_
  · rintro t it it' y ht e ⟨h1, h2, h3⟩
    have ht : t.val < c.val := by simpa using ht
    have hc' : c.val = (1280 - s.val + lanes.val - 1) / lanes.val := by rw [hc, hm, hn']
    have hp : lanes.val * t.val + s.val < 1280 := by
      have h1 : (t.val + 1) * lanes.val ≤ 1280 - s.val + lanes.val - 1 := (Nat.le_div_iff_mul_le hl).1 (by omega)
      rw [Nat.succ_mul] at h1; rw [Nat.mul_comm]; omega
    simp only [coordinator.add_lane_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨x, hx⟩
    have tv : t.val < values.val.length := by
      have : t.val ≤ 1279 / lanes.val := by rw [Nat.le_div_iff_mul_le hl]; nlinarith
      omega
    step as ⟨v, hv'⟩
    have xq : x.val < q := by rw [hx]; exact h2 _ (List.getElem_mem (by omega))
    have vq : v.val < q := by rw [hv']; exact hvq _ (List.getElem_mem tv)
    step with Refine.Mldsa.mul_spec w v hw vq as ⟨u, hu1, hu2⟩
    step with Refine.Mldsa.add_spec x u xq hu1 as ⟨r, hr1, hr2⟩
    step as ⟨a1, ha1⟩
    step as ⟨b1, hb1⟩
    step as ⟨y1, hy1⟩
    have ib : b1.val = lanes.val * t.val + s.val := by rw [hb1, ha1]
    have imod : (lanes.val * t.val + s.val) % lanes.val = s.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have idiv : (lanes.val * t.val + s.val) / lanes.val = t.val := by
      rw [Nat.mul_add_div hl, Nat.div_eq_of_lt hs, Nat.add_zero]
    have hy2 : y1.val = y.val.set b1.val r := by rw [hy1, Slice.set_val_eq]
    refine ⟨y1, rfl, by rw [hy2]; simp [h1], fun x hx => ?_, fun i hi => ?_⟩
    · rw [hy2] at hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact h2 x hx
      · rw [hx]; exact hr1
    · rw [hy2]
      by_cases c : i = b1.val
      · subst c
        have old := h3 _ hi
        rw [ib, imod, idiv, if_neg (by omega), add_zero] at old
        rw [getElem!_pos _ _ (by simp [h1]; omega), List.getElem_set_self, hr2, hu2, ib, imod, idiv, if_pos ⟨rfl, by omega⟩,
          hx, ← getElem!_pos y.val _ (by omega), show b.val = lanes.val * t.val + s.val by rw [hb, ha], old, hv', ← getElem!_pos values.val t.val tv]
      · rw [getElem!_pos _ _ (by simp [h1]; omega), List.getElem_set_ne (Ne.symm c), ← getElem!_pos y.val i (by omega), h3 i hi]
        congr 2
        apply propext
        constructor
        · rintro ⟨h4, h5⟩; exact ⟨h4, by omega⟩
        · rintro ⟨h4, h5⟩
          refine ⟨h4, lt_of_le_of_ne (by omega) fun e => c ?_⟩
          rw [ib, ← e, ← h4, Nat.div_add_mod]
  · rintro it it' y e ⟨h1, h2, h3⟩
    simp only [coordinator.add_lane_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨y, rfl, h1, h2, fun i hi => ?_⟩
    rw [h3 i hi, laneAdd]
    congr 1
    by_cases cm : i % lanes.val = s.val
    · have : i / lanes.val < c.val := by
        rw [hc, hm, hn']
        have e1 := Nat.div_add_mod i lanes.val
        rw [cm] at e1
        have : (i / lanes.val + 1) * lanes.val ≤ 1280 - s.val + lanes.val - 1 := by
          rw [Nat.succ_mul, Nat.mul_comm]; omega
        exact (Nat.le_div_iff_mul_le hl).2 this
      simp [cm, this]
    · simp [cm]
/-- The weight of holder j at the lane of place i. -/
def laneWeightAt (p : Profile) (S j i : ℕ) : Fq := weight pointQ (-(i % lanes p + 1 : ℕ)) S j
theorem add_point_spec (W : Words64) {p : Profile} (hp : Served p) (S : U32) (j : Usize) (hj : j.val < 32) (point : Slice U8) (z : Slice U32)
    (hz : z.val.length = 1280) (hq : ∀ x ∈ z.val, x.val < q) :
    coordinator.add_point p S j point z ⦃ good z' => match unpackQ (bundles p) (bytes point.val) with
      | some vs => good = true ∧ z'.val.length = 1280 ∧ (∀ x ∈ z'.val, x.val < q) ∧ ∀ i < 1280,
          ((z'.val[i]!).val : Fq) = (z.val[i]!).val + laneWeightAt p S.val j.val i * (vs[i / lanes p]! : ℕ)
      | none => good = false ∧ z' = z ⦄ := by
  have hl := hp.lanes_le
  have hb := hp.bundles_le
  unfold coordinator.add_point
  step with bundles_served hp as ⟨nb, hnb⟩
  step with take_residues_spec W point nb (by omega) as ⟨r, hr⟩
  cases eq : unpackQ (bundles p) (bytes point.val) with
  | none =>
    rw [hnb, eq] at hr
    cases r with
    | Ok v => exact hr.elim
    | Err a => simp
  | some vs =>
    rw [hnb, eq] at hr
    cases r with
    | Err a => exact hr.elim
    | Ok v =>
      have hv : nats v.val = vs := hr
      have vsl : vs.length = bundles p := Take.unpackQ_length eq
      have vl : v.val.length = bundles p := by have := congrArg List.length hv; simp only [nats, List.length_map] at this; omega
      have vsq : ∀ y ∈ vs, y < q := by simpa using (Option.filter_eq_some_iff.1 eq).2
      have vq : ∀ x ∈ v.val, x.val < q := fun x hx => vsq _ (by rw [← hv]; exact List.mem_map_of_mem hx)
      have getv (k : ℕ) : (vs[k]! : ℕ) = ((v.val[k]!).val) := by
        rw [← hv]
        by_cases h : k < v.val.length
        · rw [getElem!_pos _ _ (by simpa [nats] using h), getElem!_pos v.val _ h]; simp [nats]
        · rw [getElem!_neg _ _ (by simpa [nats] using h), getElem!_neg v.val _ h]; rfl
      simp only
      step with lanes_served hp as ⟨L, hL⟩
      unfold coordinator.add_point_loop
      refine spec_bind (index_loop _ (fun k (y : Slice U32) => y.val.length = 1280 ∧ (∀ x ∈ y.val, x.val < q) ∧ ∀ i < 1280,
          ((y.val[i]!).val : Fq) = (z.val[i]!).val + if i % lanes p < k then laneWeightAt p S.val j.val i * (vs[i / lanes p]! : ℕ) else 0)
        (fun y : Slice U32 => y.val.length = 1280 ∧ (∀ x ∈ y.val, x.val < q) ∧ ∀ i < 1280,
          ((y.val[i]!).val : Fq) = (z.val[i]!).val + laneWeightAt p S.val j.val i * (vs[i / lanes p]! : ℕ))
        _ _ _ (by simp) ⟨hz, hq, fun i _ => by simp⟩ ?_ ?_) ?_
      · rintro s it it' y hs e ⟨h1, h2, h3⟩
        have hs : s.val < lanes p := by simpa [hL] using hs
        simp only [coordinator.add_point_loop.body, e, bind_tc_ok]
        step with lanes_served hp as ⟨L2, hL2⟩
        step as ⟨s1, hs1⟩
        step with lagrange_atQ_spec S j s1 hj (by omega) as ⟨w, hw⟩
        step with add_lane_spec y L2 s w (alloc.vec.Vec.deref v) h1 (by omega) (by omega) (by omega)
          (by simp only [deref_val, vl]; have := hb.2.2.1; rw [hL2]; exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; omega))
          h2 hw.1 (by simpa using vq) as ⟨y1, hy1, hy2, hy3⟩
        refine ⟨y1, rfl, hy1, hy2, fun i hi => ?_⟩
        rw [hy3 i hi, laneAdd, h3 i hi, hL2, add_assoc]
        congr 1
        by_cases c1 : i % lanes p < s.val
        · rw [if_pos c1, if_neg (by omega), add_zero, if_pos (by omega)]
        · by_cases c2 : i % lanes p = s.val
          · rw [if_neg c1, if_pos c2, zero_add, if_pos (by omega), laneWeightAt, deref_val, ← getv, c2]
            have := hw.2
            rw [res] at this
            rw [this, hs1]
          · rw [if_neg c1, if_neg c2, if_neg (by omega), add_zero]
      · rintro it it' y e ⟨h1, h2, h3⟩
        simp only [coordinator.add_point_loop.body, e, bind_tc_ok, spec_ok]
        refine ⟨y, rfl, h1, h2, fun i hi => ?_⟩
        rw [h3 i hi, if_pos (by rw [hL]; exact Nat.mod_lt _ (by omega))]
      · rintro y ⟨h1, h2, h3⟩
        simp only [spec_ok]
        exact ⟨rfl, h1, h2, h3⟩
/-- Place i of a vector, or 0. -/
def at1280 (x : Vec 5 Fq) (i : ℕ) : Fq := if h : i < 5 * 256 then x ⟨i, h⟩ else 0
/-- The part of signer number k at place i, or 0 if its point is out of range. -/
def partAt (p : Profile) (S : ℕ) (pts : List Bytes) (k i : ℕ) : Fq :=
  match unpackQ (bundles p) pts[k]! with
  | some vs => laneWeightAt p S (rising S)[k]! i * (vs[i / lanes p]! : ℕ)
  | none => 0
omit X in
theorem below_get {e : List U32} {x : Vec 5 Fq} (he : Below q e x) {i : ℕ} (hi : i < 1280) : ((e[i]!).val : Fq) = at1280 x i := by
  have hl : e.length = 1280 := by have := congrArg List.length he; rw [nats, List.length_map, List.length_ofFn] at this; exact this
  have := congrArg (·[i]?) he
  simp only [nats, List.getElem?_map, List.getElem?_ofFn] at this
  rw [List.getElem?_eq_getElem (by omega)] at this
  simp only [Option.map_some] at this
  rw [getElem!_pos e i (by omega), at1280, dif_pos (by omega)]
  rw [dif_pos (show i < 5 * 256 by omega)] at this
  rw [Option.some.inj this]; simp
theorem most_spec (z : alloc.vec.Vec U32) (hq : ∀ v ∈ z.val, v.val < q) :
    coordinator.response_loop1 ⟨0#usize, z.len⟩ z 0#u32 ⦃ m => (m.val < 2 ^ 21 ↔ ∀ i < z.val.length, (Common.modpm (z.val[i]!).val q).natAbs < 2 ^ 21) ⦄ := by
  unfold coordinator.response_loop1
  refine index_loop _ (fun k (m : U32) => (m.val < 2 ^ 21 ↔ ∀ i < k, (Common.modpm (z.val[i]!).val q).natAbs < 2 ^ 21))
    (fun m : U32 => (m.val < 2 ^ 21 ↔ ∀ i < z.val.length, (Common.modpm (z.val[i]!).val q).natAbs < 2 ^ 21)) _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' m hi e h1
    have hi : i.val < z.val.length := by simpa using hi
    simp only [coordinator.response_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have aq : a.val < q := by rw [ha]; exact hq _ (List.getElem_mem hi)
    step with Refine.Mldsa.centre_spec a aq as ⟨c, hc⟩
    simp only [core.num.I32.unsigned_abs, bind_tc_ok]
    step as ⟨m1, hm1⟩
    refine ⟨m1, rfl, ?_⟩
    have hca : c.val.natAbs < 2 ^ 31 := by
      have e8 : (Common.q : ℤ) = 8380417 := rfl
      have e9 : (q : ℕ) = 8380417 := rfl
      rw [hc]; unfold Common.modpm; rw [e8]; split_ifs <;> omega
    have e1 : (⟨BitVec.ofNat 32 c.val.natAbs⟩ : U32).val = c.val.natAbs := by
      show (BitVec.ofNat 32 c.val.natAbs).toNat = _; rw [BitVec.toNat_ofNat]; omega
    have ec : (Common.modpm (z.val[i.val]!).val q).natAbs = c.val.natAbs := by rw [hc, ha, getElem!_pos z.val i.val hi]
    have sp : (∀ i' < i.val + 1, (Common.modpm (z.val[i']!).val q).natAbs < 2 ^ 21) ↔
        (∀ i' < i.val, (Common.modpm (z.val[i']!).val q).natAbs < 2 ^ 21) ∧ (Common.modpm (z.val[i.val]!).val q).natAbs < 2 ^ 21 :=
      ⟨fun h => ⟨fun j hj => h j (by omega), h _ (by omega)⟩, fun ⟨h, h'⟩ j hj => by
        rcases (show j < i.val ∨ j = i.val by omega) with hj | rfl
        exacts [h j hj, h']⟩
    rw [sp, ← h1, ec, ← e1, hm1]
    simp only [core.cmp.impls.OrdU32.max]
    split_ifs with hmx
    · have : (⟨BitVec.ofNat 32 c.val.natAbs⟩ : U32).val < m.val := by scalar_tac
      constructor
      · intro h; exact ⟨h, by omega⟩
      · intro h; exact h.1
    · have : m.val ≤ (⟨BitVec.ofNat 32 c.val.natAbs⟩ : U32).val := by scalar_tac
      constructor
      · intro h; exact ⟨by omega, h⟩
      · intro h; exact h.2
  · rintro it it' m e h1
    simp only [coordinator.response_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨m, rfl, by simpa using h1⟩
omit X in
theorem valMinAbs_modpm {x : ℕ} (h : x < q) : ((x : Fq).valMinAbs) = Common.modpm x q := by
  have e9 : (q : ℕ) = 8380417 := rfl
  rw [ZMod.valMinAbs_def_pos, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  unfold Common.modpm
  have e : ((x : ℤ) % (q : ℤ)) = x := Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)
  rw [e]
  split_ifs with h1 h2 h2 <;> push_cast at * <;> omega
omit X in
theorem response_eq {p : Profile} (hp : Served p) (S : ℕ) (pts : List Bytes) (x : Vec 5 Fq) (h : (rising S).length ≤ pts.length) :
    response p S pts x = if ∀ k < (rising S).length, (unpackQ (bundles p) pts[k]!).isSome then
      let z : Vec 5 Fq := fun i => x i + ((List.range (rising S).length).map fun k => partAt p S pts k i.val).sum
      if ∀ i, ((z i).valMinAbs).natAbs < 2 ^ 21 then some z else none
    else none := by
  unfold response
  have zl : ((rising S).zip pts).length = (rising S).length := by simp [List.length_zip]; omega
  by_cases hall : ∀ k < (rising S).length, (unpackQ (bundles p) pts[k]!).isSome
  · rw [if_pos hall]
    have hs : (((rising S).zip pts).mapM fun x => (unpackQ (bundles p) x.2).map (x.1, ·)).isSome := by
      refine (mapM_isSome _ _).2 fun y hy => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      have := hall k (by omega)
      rw [getElem!_pos pts k (by omega)] at this
      simpa [List.getElem_zip] using this
    obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.1 hs
    rw [hZ]
    have hm := mapM_eq hZ
    have lenZ : Z.length = (rising S).length := by have := congrArg List.length hm; simp only [List.length_map] at this; omega
    have getZ (k : ℕ) (hk : k < (rising S).length) :
        ∃ vs, unpackQ (bundles p) pts[k]! = some vs ∧ Z[k]'(by omega) = ((rising S)[k]!, vs) := by
      have e1 := congrArg (fun l => l[k]?) hm
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ((rising S).zip pts).length),
        List.getElem?_eq_getElem (by omega : k < Z.length)] at e1
      simp only [Option.map_some] at e1
      have e2 := Option.some.inj e1
      rw [List.getElem_zip] at e2
      obtain ⟨vs, hv, hz⟩ := Option.map_eq_some_iff.1 e2
      exact ⟨vs, by rw [getElem!_pos pts k (by omega)]; exact hv, by rw [← hz, getElem!_pos (rising S) k hk]⟩
    have sum_eq (i : ℕ) : (Z.map fun y => weight pointQ (-((i % lanes p + 1 : ℕ) : Fq)) S y.1 * ((y.2[i / lanes p]! : ℕ) : Fq)).sum =
        ((List.range (rising S).length).map fun k => partAt p S pts k i).sum := by
      congr 1
      refine List.ext_getElem (by simp [lenZ]) fun k k1 k2 => ?_
      have hk : k < (rising S).length := by simpa using k2
      obtain ⟨vs, h1, h2⟩ := getZ k hk
      simp only [List.getElem_map, List.getElem_range, h2, partAt, h1, laneWeightAt]
    have sz (z : Vec 5 Fq) : Common.size (Common.centred z) < 2 ^ 21 ↔ ∀ i, (ZMod.valMinAbs (z i)).natAbs < 2 ^ 21 := by
      unfold Common.size Common.centred; rw [Finset.sup_lt_iff (by norm_num)]; simp
    simp only [Option.bind_eq_bind, Option.bind_some, sum_eq, sz]
  · rw [if_neg hall]
    have : ¬ (((rising S).zip pts).mapM fun x => (unpackQ (bundles p) x.2).map (x.1, ·)).isSome := by
      rw [mapM_isSome]
      intro hh
      apply hall
      intro k hk
      have := hh ((rising S)[k], pts[k]'(by omega)) (List.mem_iff_getElem.2 ⟨k, by omega, by rw [List.getElem_zip]⟩)
      rw [getElem!_pos pts k (by omega)]
      simpa using this
    rw [Option.not_isSome_iff_eq_none.1 this]
    rfl
theorem response_spec (W : Words64) {p : Profile} (hp : Served p) (S : U32) (points : Messages) (e : Slice U32) (x : Vec 5 Fq)
    (h : (rising S.val).length ≤ points.val.length) (he : Below q e.val x) :
    coordinator.response p S points e ⦃ r => Option.Rel (fun v z => Below q v.val z) r (response p S.val (owned points.val) x) ⦄ := by
  have he' : e.val.length = 1280 := by
    have := congrArg List.length he; rw [nats, List.length_map, List.length_ofFn] at this; exact this
  have heq : ∀ y ∈ e.val, y.val < q := by
    intro y hy
    have hm : y.val ∈ nats e.val := List.mem_map_of_mem hy
    rw [he, List.mem_ofFn] at hm
    obtain ⟨i, hi⟩ := hm
    rw [← hi]; exact ZMod.val_lt _
  have hl := hp.lanes_le
  set pts := owned points.val
  unfold coordinator.response coordinator.response_loop0
  step with members_spec S as ⟨all, hall⟩
  have hal : all.val.length = (rising S.val).length := by rw [← hall]; simp [nats]
  have halv (k : ℕ) (hk : k < all.val.length) : (all.val[k]).val = (rising S.val)[k]! := by
    rw [← hall, getElem!_pos _ _ (by simpa [nats] using hk)]; simp [nats]
  step as ⟨z, hz⟩
  have hz' : z.val = e.val := by rw [hz]; rfl
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U32 × Bool) => y.1.val.length = 1280 ∧ (∀ v ∈ y.1.val, v.val < q) ∧
      (y.2 = true ↔ ∀ k' < k, (unpackQ (bundles p) pts[k']!).isSome) ∧
      (y.2 = true → ∀ i < 1280, ((y.1.val[i]!).val : Fq) = at1280 x i + ((List.range k).map fun k' => partAt p S.val pts k' i).sum))
    (fun y : alloc.vec.Vec U32 × Bool => y.1.val.length = 1280 ∧ (∀ v ∈ y.1.val, v.val < q) ∧
      (y.2 = true ↔ ∀ k' < (rising S.val).length, (unpackQ (bundles p) pts[k']!).isSome) ∧
      (y.2 = true → ∀ i < 1280, ((y.1.val[i]!).val : Fq) = at1280 x i + ((List.range (rising S.val).length).map fun k' => partAt p S.val pts k' i).sum))
    _ _ _ (by simp) ⟨by simp [hz', he'], by simpa [hz'] using heq, by simp, fun _ i hi => ?_⟩ ?_ ?_) ?_
  · rw [show (0#usize).val = 0 from rfl]
    simp only [List.range_zero, List.map_nil, List.sum_nil, add_zero, hz']; exact below_get he hi
  · rintro j it it' ⟨y, g⟩ hj e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hj : j.val < all.val.length := by simpa using hj
    have hjp : j.val < points.val.length := by omega
    simp only [coordinator.response_loop0.body, e, bind_tc_ok]
    split
    · rename_i hg
      step as ⟨a, ha⟩
      step as ⟨v, hv⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      have haj : a.val = (rising S.val)[j.val]! := by rw [ha]; exact halv _ hj
      have ha32 : a.val < 32 := by
        rw [haj, getElem!_pos _ _ (by omega)]; exact (mem_rising.1 (List.getElem_mem _)).1
      have hy1 : y.slice.val = y.val := rfl
      step with add_point_spec W hp S a ha32 (alloc.vec.Vec.deref v) y.slice (by rw [hy1]; exact h1) (by rw [hy1]; exact h2) as ⟨g1, s2, hp2⟩
      have ep : bytes (alloc.vec.Vec.deref v).val = pts[j.val]! := by
        rw [getElem!_pos _ _ (by simp [pts, owned]; omega)]; simp [pts, owned, hv, deref_val]
      rw [ep] at hp2
      have hg' := h3.1 hg
      have hs4 := h4 hg
      cases hu : unpackQ (bundles p) pts[j.val]! with
      | none =>
        rw [hu] at hp2
        obtain ⟨rfl, rfl⟩ := hp2
        refine ⟨_, rfl, by simpa using h1, by simpa using h2, ?_, by simp⟩
        simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨j.val, by omega, by rw [hu]; simp⟩
      | some vs =>
        rw [hu] at hp2
        obtain ⟨rfl, l2, q2, e2⟩ := hp2
        refine ⟨_, rfl, by simpa using l2, by simpa using q2, ?_, fun _ i hi => ?_⟩
        · simp only [true_iff]
          intro k' hk'
          by_cases c : k' = j.val
          · subst c; rw [hu]; rfl
          · exact hg' k' (by omega)
        · simp only [vec_mk_val]
          rw [e2 i hi, hy1, hs4 i hi, List.range_succ, List.map_append, List.sum_append, add_assoc]
          congr 2
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partAt]
          rw [hu, haj]
    · rename_i hg
      refine ⟨(y, false), rfl, h1, h2, ?_, by simp⟩
      simp only [Bool.false_eq_true, false_iff, not_forall]
      have := h3.not.1 (by simpa using hg)
      push_neg at this ⊢
      obtain ⟨k', hk', hn⟩ := this
      exact ⟨k', by omega, hn⟩
  · rintro it it' ⟨y, g⟩ e ⟨h1, h2, h3, h4⟩
    simp only [coordinator.response_loop0.body, e, bind_tc_ok, spec_ok]
    have el : all.len.val = (rising S.val).length := by simp [hal]
    rw [el] at h3 h4
    exact ⟨(y, g), rfl, h1, h2, h3, h4⟩
  · rintro ⟨y, g⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    rw [response_eq hp S.val pts x (by simpa [pts, owned] using h)]
    step with most_spec y h2 as ⟨mo, hmo⟩
    by_cases hg : g = true
    · have hall' := h3.1 hg
      rw [if_pos hall']
      simp only [hg, if_true]
      step with U32.ShiftLeft_IScalar_spec 1#u32 21#i32 (by simp) (by simp) as ⟨t, ht⟩
      have ht' : t.val = 2 ^ 21 := by rw [ht, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]
      have yq (i : ℕ) (hi : i < 1280) : (y.val[i]!).val < q := h2 _ (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
      have zeq (i : Fin (5 * 256)) : x i + ((List.range (rising S.val).length).map fun k => partAt p S.val pts k i.val).sum = ((y.val[i.val]!).val : Fq) := by
        rw [h4 hg i.val (by omega), at1280, dif_pos i.isLt]
      have key : (∀ i : Fin (5 * 256), (ZMod.valMinAbs (x i + ((List.range (rising S.val).length).map fun k => partAt p S.val pts k i.val).sum)).natAbs < 2 ^ 21)
          ↔ mo.val < 2 ^ 21 := by
        rw [hmo, h1]
        constructor
        · intro hh i hi; have := hh ⟨i, by omega⟩; rwa [zeq, valMinAbs_modpm (yq i hi)] at this
        · intro hh i; rw [zeq, valMinAbs_modpm (yq i.val (by omega))]; exact hh i.val (by omega)
      have below : Below q y.val (fun i : Fin (5 * 256) => x i + ((List.range (rising S.val).length).map fun k => partAt p S.val pts k i.val).sum) := by
        refine List.ext_getElem (by rw [nats, List.length_map, List.length_ofFn, h1]) fun i k1 k2 => ?_
        have hi : i < 1280 := by rw [nats, List.length_map, h1] at k1; exact k1
        simp only [nats, List.getElem_map, List.getElem_ofFn]
        rw [zeq ⟨i, by omega⟩, ZMod.val_natCast_of_lt (yq i hi), getElem!_pos y.val i (by omega)]
      split_ifs with c1 c2 c2
      · simp only [spec_ok]; exact Option.Rel.some below
      · exact absurd (key.2 (by scalar_tac)) c2
      · exact absurd (key.1 c2) (by scalar_tac)
      · simp only [spec_ok]; exact Option.Rel.none
    · have hg : g = false := by simpa using hg
      subst hg
      have hall' : ¬ ∀ k < (rising S.val).length, (unpackQ (bundles p) pts[k]!).isSome := fun hh => by simpa using h3.2 hh
      rw [if_neg hall']
      simp
theorem entries_holds : Entries := fun W => ⟨entry_spec W, list_entry_spec W, fun m i len h => spec_mono (xor_at_spec m i len h) fun _ h => h.1,
  fun _ hp => response_spec W hp⟩

end Refine.Frazil.Desk.Proof
