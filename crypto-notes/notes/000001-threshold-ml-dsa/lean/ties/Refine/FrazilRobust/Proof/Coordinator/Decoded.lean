import Refine.FrazilRobust.Proof.Coordinator.Lanes
import Refine.SeedEngineFirm.Proof.Fit
import Refine.SeedEngine.Proof.Plan.Vecs
/-! # The response from points that fit -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open Refine.SeedEngineFirm (ArePoints Fitting Lie through)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem places_zero : Array.index_usize frazil.profile.PLACES 0#usize ⦃ r => r = 1280#usize ⦄ := by
  step as ⟨n, hn⟩
  simp [hn, frazil.profile.PLACES]
omit X in
theorem put_lane_spec (v : Slice U32) (κ s : Usize) (w : Slice U32) (hv : v.val.length = 1280) (hw : w.val.length = 1280) (hκ : κ.val ≤ 16)
    (hs : s.val < κ.val) : coordinator.after.put_lane v κ s w ⦃ u => u.val.length = 1280 ∧
      ∀ i < 1280, u.val[i]! = if i % κ.val = s.val then w.val[i]! else v.val[i]! ⦄ := by
  have := usize_big
  unfold coordinator.after.put_lane coordinator.after.put_lane_loop
  step with places_zero as ⟨n, hn⟩
  subst hn
  step as ⟨m, hm⟩
  step as ⟨k, hk⟩
  have hk' : k.val = (1280 - s.val + κ.val - 1) / κ.val := by rw [hk, hm]
  have pos : 0 < κ.val := by omega
  refine index_loop _ (fun n (y : Slice U32) => y.val.length = 1280 ∧ ∀ i < 1280,
    y.val[i]! = if i % κ.val = s.val ∧ i / κ.val < n then w.val[i]! else v.val[i]!) _ _ _ _ (by simp) ⟨hv, fun i _ => by simp⟩ ?_ ?_
  · rintro t it it' y ht e ⟨h1, h2⟩
    have hp : κ.val * t.val + s.val < 1280 := by
      have h1 : (t.val + 1) * κ.val ≤ 1280 - s.val + κ.val - 1 := (Nat.le_div_iff_mul_le pos).1 (by omega)
      rw [Nat.succ_mul] at h1; rw [Nat.mul_comm]; omega
    simp only [coordinator.after.put_lane_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨x, hx⟩
    step as ⟨a1, ha1⟩
    step as ⟨b1, hb1⟩
    step as ⟨y1, hy1⟩
    have ib : b1.val = κ.val * t.val + s.val := by omega
    have imod : (κ.val * t.val + s.val) % κ.val = s.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have idiv : (κ.val * t.val + s.val) / κ.val = t.val := by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hs, Nat.add_zero]
    refine ⟨y1, rfl, by simp [hy1, h1], fun i hi => ?_⟩
    rw [hy1, Slice.set_val_eq]
    by_cases c : i = b1.val
    · rw [c, getElem!_pos _ _ (by simp [h1]; omega), List.getElem_set_self, ib, imod, idiv, if_pos ⟨rfl, by omega⟩, hx, getElem!_pos _ _ (by omega)]
      congr 1; omega
    · rw [getElem!_pos _ _ (by simp [h1]; omega), List.getElem_set_ne (Ne.symm c), ← getElem!_pos y.val i (by omega), h2 i hi]
      refine if_congr (and_congr_right fun h4 => ⟨by omega, fun h5 => lt_of_le_of_ne (by omega) fun e => c ?_⟩) rfl rfl
      rw [ib, ← e, ← h4, Nat.div_add_mod]
  · rintro it it' y e ⟨h1, h2⟩
    simp only [coordinator.after.put_lane_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨y, rfl, h1, fun i hi => ?_⟩
    rw [h2 i hi]
    refine if_congr (and_iff_left_of_imp fun cm => ?_) rfl rfl
    have e1 := Nat.div_add_mod i κ.val
    rw [hk', ← Nat.add_one_le_iff, Nat.le_div_iff_mul_le pos, Nat.succ_mul, Nat.mul_comm]
    omega
omit X in
theorem res_val {x : U32} (h : x.val < q) : x.val = (res x).val := (ZMod.val_cast_of_lt h).symm
omit X in
theorem below_of {n : ℕ} {v : List U32} {z : Fin n → Fq} (h : v.length = n) (k : ∀ i : Fin n, v[i.val]!.val < q ∧ res v[i.val]! = z i) : Below q v z := by
  refine List.ext_getElem (by simp [h]) fun i k1 k2 => ?_
  have hi : i < v.length := by simpa using k1
  obtain ⟨a, b⟩ := k ⟨i, h ▸ hi⟩
  rw [List.getElem_ofFn, ← b, ← res_val a]
  simp [nats, hi]
omit X in
theorem point_of {m : ℕ} {y : ℕ → List ℕ} {l : ℕ} {v : alloc.vec.Vec U32} (e : nats v.val = y l) (h : Bounded 1280 q (y l)) :
    SeedEngine.Batch.IsVec m m .Residue 1280 (.Residues v) (residuesBy y l) ∧ (residuesBy y l).There := by
  refine ⟨⟨rfl, by simpa [← e] using h.1, fun x hx => h.2 _ (e ▸ List.mem_map_of_mem hx), ?_⟩, nofun⟩
  rw [← e, nats, List.map_map]; rfl
theorem fitting (G : Ground g t) {U : ℕ} (hU : U < 2 ^ g.profile.n.val) {ring count} (hr : ring = .Residue ∨ ring = .F) (hc : 0 < count ∧ count < 2 ^ 32) :
    Fitting t ring count U :=
  ⟨G.terms.1, G.sizes.2.2.2.2.1 ▸ hU, by
    rcases hr with rfl | rfl <;> simp [SeedEngine.Batch.RingOk, SeedEngine.Batch.PlainRing, SeedEngineFirm.Served], hc⟩
theorem response_spec (G : Ground g t) (hg : C.group = g) (ht : C.terms = t) (U : U32) (hU : U.val < 2 ^ g.profile.n.val) (h0 : U.val ≠ 0)
    (d : Slice seed_engine.store.Data) {y} (hd : ArePoints t .Residue 1280 U.val d.val (residuesBy y)) :
    coordinator.after.Coordinator.response C U d ⦃ v => Below q v.val fun i : Fin (5 * 256) =>
      (through t .Residue 1280 U.val (residuesBy y) (SeedEngineFirm.slotAt t (i.val % lanes g.profile + 1))).qs.getD i.val 0 ⦄ := by
  unfold coordinator.after.Coordinator.response coordinator.after.Coordinator.response_loop
  have S := G.sizes
  rw [hg, ht]
  step with Frazil.Proof.lanes_on G.served.toTabled as ⟨κ, hκ⟩
  step with places_zero as ⟨n, hn⟩
  step as ⟨v, hv, lv⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.length = 1280 ∧ ∀ i < 1280, i % κ.val < k → v.val[i]!.val < q ∧ res v.val[i]! =
    (through t .Residue 1280 U.val (residuesBy y) (SeedEngineFirm.slotAt t (i % κ.val + 1))).qs.getD i 0) _ _ _ _ (by simp)
    ⟨by simp [lv, hn], fun i _ h => by simp at h⟩ ?_ ?_
  · rintro s it it' v hs e ⟨h1, h2⟩
    simp only [coordinator.after.Coordinator.response_loop.body, e, bind_tc_ok]
    step with places_zero as ⟨n, hn⟩
    subst hn
    step as ⟨s1, hs1⟩
    step with (SeedEngineFirm.Proof.fitCalls_holds G.words t .Residue 1280#usize U d _ (fitting G hU (.inl rfl) (by simp)) hd).2.1 (.Slot s1) h0
      ((Nat.lt_or_eq_of_le (show s1.val ≤ t.slots.val by omega)).imp_right fun k => ⟨rfl, k⟩) as ⟨w, hw⟩
    simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    step with SeedEngine.Batch.Proof.residues_spec as ⟨w1, hw1⟩
    obtain ⟨k1, k2, k3⟩ := hw.residuesIn
    rw [← hw1] at k1 k2 k3
    replace k3 : w1.val.length = 1280 := k3 nofun
    step with put_lane_spec v.slice κ s w1 h1 k3 (by omega) hs as ⟨u, u1, u2⟩
    refine ⟨_, rfl, u1, fun i hi hk => ?_⟩
    change u.val[i]!.val < q ∧ res u.val[i]! = _
    rw [u2 i hi]
    split
    · rename_i c
      rw [c, ← hs1, ← show _ = (through t .Residue 1280 U.val (residuesBy y) (SeedEngineFirm.slotAt t s1.val)).qs from k1,
        getElem!_pos _ _ (by omega)]
      exact ⟨k2 _ (List.getElem_mem _), by simp [k3, hi]⟩
    · exact h2 i hi (by omega)
  · rintro it it' v e ⟨h1, h2⟩
    simp only [coordinator.after.Coordinator.response_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, below_of h1 fun i => hκ ▸ h2 i.val i.isLt (Nat.mod_lt _ (by omega))⟩
theorem decoded_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 55) (hr : IsCourse r c) (hc : HasPassed g c) (U : U32)
    (hU : U.val < 2 ^ g.profile.n.val) (d : Slice seed_engine.store.Data) {y} (hd : ArePoints t .Residue 1280 U.val d.val (residuesBy y))
    (b : Blame) {z} (e : blamed b = z) (hz : z.any < 2 ^ g.profile.n.val) :
    coordinator.after.Coordinator.decoded C r U d b ⦃ Gave g t B R (O.decoded g t c U.val y z) ⦄ := by
  unfold coordinator.after.Coordinator.decoded Office.decoded
  have G := h.ground; have S := G.sizes
  have out := dismiss_spec h (by omega) hr.ends hc.1.1.cut_lt b e hz
  try dsimp only
  step with ones_spec as ⟨n, hn, _⟩
  simp only [Std.lift, bind_tc_ok]
  have := wide_cast n
  have ft : C.terms.f.val = g.profile.f.val := by rw [h.terms]; omega
  split
  · rw [if_pos (by scalar_tac)]; exact out
  have lt : g.profile.f.val < card U.val := by scalar_tac
  rw [if_neg (by omega)]
  step with response_spec G h.group h.terms U hU (fun c => by simp [c] at lt) d hd as ⟨v, hv⟩
  step with signature_spec G h.is hr hc v.deref (by rwa [deref_val]) as ⟨σ, hσ⟩
  rw [← hσ]
  rcases σ with _ | σ
  · exact out
  dsimp only [Option.map]
  step with erase_spec h (by omega) hr.ends as ⟨C1, h1⟩
  step with settle_spec h1 (by omega) b e hz as ⟨C2, h2⟩
  refine spec_bind (signed_spec h2 (by omega) σ) fun ⟨l, C3⟩ k => (spec_ok _).2 k

end Refine.FrazilRobust.Proof.Bureau
