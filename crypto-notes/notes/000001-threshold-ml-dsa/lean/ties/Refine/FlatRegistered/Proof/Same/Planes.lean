-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Segments
import Aggregate.Half.Statement.Rounds
import Rust.FlatVerifyRegistered.Funs.Planes
/-! # The parts of the planes, and the shares and sides that take them -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Flat (cat eqR part planeAt)
open Rust (range_loop)

theorem shl32 (a : U32) (k : Usize) (h : a.val * 2 ^ k.val < 2 ^ 32) (hk : k.val < 32) :
    (a <<< k : Result U32) ⦃ r => r.val = a.val * 2 ^ k.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using h)]
theorem pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

theorem range_weight_spec (o : U32) (k : Usize) (h1 : 2 ^ 18 ≤ o.val) (h2 : o.val ≤ 2 ^ 20) :
    planes.range_weight o k ⦃ r => r.val = if k.val < 19 then 2 ^ k.val else 2 * o.val + 1 - 2 ^ 19 ⦄ := by
  have top : planes.range_weight.TOP ⦃ r => r.val = 19 ⦄ := by
    unfold planes.range_weight.TOP
    have : planes.RANGE_PLANES.val = 20 := by simp [planes.RANGE_PLANES]
    step as ⟨r, hr⟩
    omega
  unfold planes.range_weight
  step with top as ⟨t, ht⟩
  split
  · have hk : k.val < 19 := by scalar_tac
    have := pow_le (show k.val ≤ 19 by omega)
    refine WP.spec_mono (shl32 _ k (by simp; omega) (by omega)) fun r h => ?_
    simpa [hk] using h
  · have hk : ¬ k.val < 19 := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with top as ⟨u, hu⟩
    step with shl32 1#u32 u (by simp [hu]) (by omega) as ⟨c, hc⟩
    rw [hu] at hc
    step as ⟨r, hr⟩
    rw [if_neg hk]
    scalar_tac
theorem low_weight_spec (k : Usize) : planes.low_weight k ⦃ r => r.val = if k.val < 16 then 32 * 2 ^ k.val else
    if k.val < 20 then 2 * 2 ^ (k.val - 16) else if k.val = 20 then 1 else if k.val = 21 then 32 else 2 ^ 21 ⦄ := by
  unfold planes.low_weight
  split
  · have hk : k.val < 16 := by scalar_tac
    have := pow_le hk.le
    refine WP.spec_mono (shl32 _ k (by simp; omega) (by omega)) fun r h => ?_
    simpa [hk] using h
  · have hk : ¬ k.val < 16 := by scalar_tac
    rw [if_neg hk]
    split
    · have hk' : k.val < 20 := by scalar_tac
      step as ⟨i, hi⟩
      have := pow_le (show i.val ≤ 4 by omega)
      refine WP.spec_mono (shl32 _ i (by simp; omega) (by omega)) fun r h => ?_
      rw [if_pos hk', h, show i.val = k.val - 16 by omega]; rfl
    · have hk' : ¬ k.val < 20 := by scalar_tac
      rw [if_neg hk']
      split
      · rw [WP.spec_ok, if_pos (show k.val = 20 by scalar_tac)]; rfl
      · rw [if_neg (show ¬ k.val = 20 by scalar_tac)]
        split
        · rw [WP.spec_ok, if_pos (show k.val = 21 by scalar_tac)]; rfl
        · rw [if_neg (show ¬ k.val = 21 by scalar_tac)]
          step as ⟨r, hr⟩
          rw [hr]; simp [U32.size, U32.numBits]

/-- The part of a plane over F in each form. -/
def ringPart : pins.Form → ℕ → Option (ℕ × ℕ)
  | .Whole => part
  | .Half => halfPart
/-- The count of places of the digest in each form. -/
def places : pins.Form → ℕ
  | .Whole => 108
  | .Half => 100

theorem plane_part_spec (form : pins.Form) (π : Usize) :
    planes.part form π ⦃ r => r.map (fun a => (a.1.val, a.2.val)) = ringPart form π.val ⦄ := by
  have h20 : planes.RANGE_PLANES.val = 20 := by simp [planes.RANGE_PLANES]
  have hz : planes.Z_OFFSET.val = 524091 := by simp [planes.Z_OFFSET]
  have hu : planes.U_OFFSET.val = 523777 := by simp [planes.U_OFFSET]
  have hq := Q_val
  cases form
  · simp only [planes.part, planes.whole_part, ringPart, part]
    split
    · rw [if_pos (show π.val < 100 by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step with range_weight_spec planes.Z_OFFSET j (by omega) (by omega) as ⟨w, hw⟩
      simp only [Option.map_some, hi, hw, hj, h20, hz]
      rfl
    · rw [if_neg (show ¬ π.val < 100 by scalar_tac)]
      split
      · rw [if_pos (show π.val < 244 by scalar_tac)]
        step as ⟨i, hi⟩
        step as ⟨k, hk⟩
        have ek : k.val = (π.val - 100) % 24 := by scalar_tac
        rw [← ek]
        split
        · rw [WP.spec_ok, if_pos (show k.val = 22 by scalar_tac)]; rfl
        · rw [if_neg (show ¬ k.val = 22 by scalar_tac)]
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          step as ⟨c, hc⟩
          step with low_weight_spec as ⟨w, hw⟩
          have ec : c.val = 6 + (π.val - 100) / 24 := by scalar_tac
          simp only [Option.map_some, ec, hw]
      · rw [if_neg (show ¬ π.val < 244 by scalar_tac)]
        split
        · rw [if_pos (show π.val < 250 by scalar_tac)]
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          step as ⟨c, hc⟩
          have eb : b.val = 6 + (π.val - 244) := by scalar_tac
          simp only [Option.map_some, eb, hc]
        · rw [if_neg (show ¬ π.val < 250 by scalar_tac)]
          split
          · rw [WP.spec_ok, if_pos (show π.val = 250 by scalar_tac)]; rfl
          · rw [if_neg (show ¬ π.val = 250 by scalar_tac)]
            split
            · rw [if_pos (show π.val = 251 by scalar_tac)]
              step as ⟨a, ha⟩
              have ea : a.val = 8380416 := by scalar_tac
              simp only [Option.map_some, ea]; rfl
            · rw [WP.spec_ok, if_neg (show ¬ π.val = 251 by scalar_tac)]; rfl
  · simp only [planes.part, planes.half_part, ringPart, halfPart, Aggregate.Half.place]
    split
    · rw [if_pos (show π.val < 220 by scalar_tac)]
      have ho : (if π < 100#usize then ok planes.Z_OFFSET else ok planes.U_OFFSET : Result U32) ⦃ o =>
          o.val = if π.val / 20 < 5 then 524091 else 523777 ⦄ := by
        split
        · rw [WP.spec_ok, if_pos (show π.val / 20 < 5 by scalar_tac), hz]
        · rw [WP.spec_ok, if_neg (show ¬ π.val / 20 < 5 by scalar_tac), hu]
      refine WP.spec_bind ho fun o ho => ?_
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step with range_weight_spec o j (by rw [ho]; split <;> omega) (by rw [ho]; split <;> omega) as ⟨w, hw⟩
      simp only [Option.map_some, hi, hw, hj, h20, ho]
      split_ifs <;> rfl
    · rw [WP.spec_ok, if_neg (show ¬ π.val < 220 by scalar_tac)]; rfl

theorem over_f_spec (form : pins.Form) : planes.over_f form ⦃ v => v.val.map partN = listed (ringPart form) 256 ⦄ := by
  unfold planes.over_f planes.over_f_loop
  refine range_loop _ 256 (fun i (v : alloc.vec.Vec planes.Part) => v.val.length ≤ i ∧ v.val.map partN = listed (ringPart form) i)
    _ _ _ (by simp [planes.PLANES]) (by simp) (by simp [listed]) ?_ ?_
  · intro i it it' v hi e ⟨hl, hv⟩
    simp only [planes.over_f_loop.body, e, bind_tc_ok]
    step with plane_part_spec as ⟨o, ho⟩
    rw [listed, List.range_succ, List.filterMap_append, ← listed, ← hv]
    rcases o with _ | ⟨s, w⟩
    · exact (WP.spec_ok _).2 ⟨v, rfl, by omega, by simp [← ho]⟩
    · have : v.val.length < Usize.max := by scalar_tac
      step as ⟨u, hu⟩
      exact ⟨u, rfl, by simp [hu]; omega, by simp [hu, ← ho, partN]⟩
  · intro it v e hv
    simp only [planes.over_f_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv.2⟩

theorem plane_at_spec (t : Usize) (h : t.val < 108) : planes.plane_at t ⦃ r => r.val = planeAt t.val ⦄ := by
  unfold planes.plane_at planeAt
  split
  · rw [WP.spec_ok, if_pos (show t.val < 100 by scalar_tac)]
  · rw [if_neg (show ¬ t.val < 100 by scalar_tac)]
    split
    · rw [if_pos (show t.val < 106 by scalar_tac)]
      step*
    · rw [if_neg (show ¬ t.val < 106 by scalar_tac)]
      step*

theorem planes_digits_spec (form : pins.Form) (b : Usize) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 31) :
    planes.digits form b ⦃ v => v.val.map partN = placed (places form) b.val ⦄ := by
  unfold planes.digits planes.digits_loop
  have hp : (match form with | .Whole => ok planes.DIGEST_PLACES | .Half => ok 100#usize : Result Usize) ⦃ c =>
      c.val = places form ⦄ := by cases form <;> simp [places, planes.DIGEST_PLACES]
  have hn : places form ≤ 108 := by cases form <;> simp [places]
  refine WP.spec_bind hp fun c hc => ?_
  refine range_loop _ (places form) (fun i (v : alloc.vec.Vec planes.Part) => v.val.map partN = placed i b.val)
    _ _ _ hc (by simp) (by simp [placed]) ?_ ?_
  · intro i it it' v hi e hv
    simp only [planes.digits_loop.body, e, bind_tc_ok]
    step with plane_at_spec i (by omega) as ⟨π, hπ⟩
    step as ⟨s, hs⟩
    step as ⟨k, hk⟩
    have hk' : k.val < b.val := hk ▸ Nat.mod_lt _ h1
    have := pow_le (show k.val ≤ 31 by omega)
    step with shl32 1#u32 k (by simp; omega) (by omega) as ⟨w, hw⟩
    have : v.val.length < Usize.max := by
      have := congrArg List.length hv
      simp only [placed, List.length_map, List.length_range] at this
      scalar_tac
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_⟩
    rw [hu, List.map_append, hv, placed, placed, List.range_succ, List.map_append]
    simp [partN, hπ, hs, hw, hk]
  · intro it v e hv
    simp only [planes.digits_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩

/-! ## Shares and sides -/

variable {sh : link.Shape}
theorem shape_low (h4 : 4 ≤ sh.r.val) : sh.low ⦃ r => r.val = sh.r.val - 4 ⦄ := by
  unfold link.Shape.low
  step as ⟨r, hr⟩
  scalar_tac
theorem shape_high (h4 : 4 ≤ sh.r.val) (hn : sh.r.val ≤ sh.n.val + 4) : sh.high ⦃ r => r.val = sh.n.val + 4 - sh.r.val ⦄ := by
  unfold link.Shape.high
  step with shape_low h4 as ⟨l, hl⟩
  step as ⟨r, hr⟩
  omega
theorem shape_groups (h4 : 4 ≤ sh.r.val) (hr : sh.r.val ≤ 35) :
    sh.groups ⦃ r => r.val = (sh.slots.val + 2 ^ (sh.r.val - 4) - 1) / 2 ^ (sh.r.val - 4) ⦄ := by
  unfold link.Shape.groups
  step with shape_low h4 as ⟨l, hl⟩
  step with one_shl l (by omega) as ⟨w, hw⟩
  have : 0 < w.val := hw ▸ Nat.two_pow_pos _
  step as ⟨r, hr⟩
  rw [hr, hw, hl]

theorem of_planes_spec {T R : Type} [Inhabited T] {I : T → R → Prop} (cp : core.marker.Copy T)
    (hcp : ∀ x, cp.cloneInst.clone x = ok x) (v : alloc.vec.Vec planes.Part) (pt : link.Point T) (ws : Slice T) {c : ℕ}
    {w xs xu : ℕ → R} (h4 : 4 ≤ sh.r.val) (hn : sh.r.val ≤ sh.n.val + 4) (hb : sh.n.val ≤ 64) (hw : Pt I ws.val c w)
    (hs : Pt I pt.slot.val sh.n.val xs) (hu : Pt I pt.coefficient.val 8 xu) :
    link.Share.of_planes cp v sh pt ws ⦃ r =>
      ShareIs I r (v.val.map partN) c w (sh.n.val + 4 - sh.r.val + 4) (cat 4 xu fun k => xs (sh.r.val - 4 + k)) ⦄ := by
  unfold link.Share.of_planes link.Point.entry
  have := hs.1
  have := hu.1
  step with alloc.slice.Slice.to_vec_spec cp.cloneInst ws (fun x _ => hcp x) as ⟨u, hu'⟩
  step as ⟨a, ha⟩
  step with shape_low h4 as ⟨l, hl⟩
  step as ⟨b, hb'⟩
  have ea : a.val = pt.coefficient.val.take 4 := by simpa [List.slice] using ha
  have eb : b.val = pt.slot.val.drop l.val := by simpa using hb'
  step with joined_spec cp hcp a b (by scalar_tac) as ⟨j, hj⟩
  refine ⟨rfl, by rw [show u.val = ws.val by rw [hu']; rfl]; exact hw, ?_⟩
  rw [hj, ea, eb, hl, show sh.n.val + 4 - sh.r.val + 4 = 4 + (sh.n.val - (sh.r.val - 4)) by omega]
  exact (hu.take (by omega)).append (hs.drop _)

theorem of_block_spec (v : Slice e.E) (ring : link.Share fq.F) (digest : link.Share fp.Fp) {a : ℕ} {p : ℕ → L}
    (h4 : 4 ≤ sh.r.val) (hn : sh.r.val ≤ sh.n.val + 4) (hb : sh.n.val ≤ 30) (hs : sh.slots.val ≤ 2 ^ 30) (hv : Pt IsL v.val a p)
    (ha : sh.n.val + 4 - sh.r.val + 6 + 6 ≤ a) :
    link.Side.of_block sh v ring digest ⦃ r => let h := sh.n.val + 4 - sh.r.val
      Pt IsL r.plane.val 8 (cat 2 p (drop (h + 6) p)) ∧ Pt IsL r.entry.val (h + 4) (drop 2 p) ∧
      r.vectors.val = 2 * ((sh.slots.val + 2 ^ (sh.r.val - 4) - 1) / 2 ^ (sh.r.val - 4)) ∧ r.ring = ring ∧ r.digest = digest ⦄ := by
  unfold link.Side.of_block
  have := hv.1
  have lb : link.LOG_BLOCKS ⦃ r => r.val = 6 ⦄ := by
    unfold link.LOG_BLOCKS
    have : planes.LOG_WORDS.val = 10 := by simp [planes.LOG_WORDS]
    step as ⟨r, hr⟩
    scalar_tac
  step with shape_high h4 hn as ⟨h, hh⟩
  step as ⟨blk, hblk⟩
  step as ⟨s, hs'⟩
  step with lb as ⟨six, hsix⟩
  step as ⟨top, htop⟩
  step as ⟨s1, hs1⟩
  have e0 : s.val = v.val.take 2 := by simpa [List.slice] using hs'
  have e1 : s1.val = (v.val.drop (h.val + 6)).take 6 := by
    rw [hs1, List.slice, show top.val - blk.val = 6 by omega, show blk.val = h.val + 6 by omega]
  step with joined_spec e.E.Insts.CoreMarkerCopy (fun _ => rfl) s s1 (by scalar_tac) as ⟨j, hj⟩
  step as ⟨s2, hs2⟩
  have e2 : s2.val = (v.val.drop 2).take (h.val + 4) := by
    rw [hs2, List.slice, show blk.val - 2 = h.val + 4 by omega]
  step with alloc.slice.Slice.to_vec_spec e.E.Insts.CoreCloneClone s2 (fun _ _ => rfl) as ⟨u, hu⟩
  step with shape_groups h4 (by omega) as ⟨gr, hgr⟩
  have : gr.val ≤ 2 ^ 30 := by
    have h0 := Nat.two_pow_pos (sh.r.val - 4)
    rw [hgr]
    refine Nat.div_le_of_le_mul ?_
    have := Nat.mul_le_mul_right (2 ^ 30 - 1) h0
    have := Nat.mul_sub_one (2 ^ (sh.r.val - 4)) (2 ^ 30)
    have := Nat.le_mul_of_pos_right (2 ^ (sh.r.val - 4)) (show 0 < 2 ^ 30 by norm_num)
    omega
  step as ⟨k, hk⟩
  rw [← hh]
  refine ⟨?_, ?_, by rw [hk, hgr]⟩
  · rw [hj, e0, e1]
    exact (hv.take (by omega)).append ((hv.drop _).take (by omega))
  · have : u.val = s2.val := by rw [hu]; rfl
    rw [this, e2]
    exact (hv.drop _).take (by omega)

end Refine.FlatRegistered.Code
