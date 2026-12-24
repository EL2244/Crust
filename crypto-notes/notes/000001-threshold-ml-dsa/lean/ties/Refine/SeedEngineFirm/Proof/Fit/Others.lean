import Refine.SeedEngineFirm.Proof.Fit.Primes
import Refine.SeedEngine.Proof.Plan.Planes
/-! # The charts of the other rings -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.fit (At)
variable {t : keys.Terms} (W : Words64) (h : Valid t) (count : Usize) (hc : count.val < cap)

theorem row_wide (a) : rowOf (.Wide a) = a.val := by simp [rowOf, wideOf, lsOf, largeOf]
theorem row_L (a) : rowOf (.L a) = a.val.flatMap (·.val) := by simp [rowOf, wideOf, lsOf, largeOf]
theorem row_large (a) : rowOf (.Large a) = a.val.flatMap (·.val) := by simp [rowOf, wideOf, lsOf, largeOf]
theorem wide_start {far a} {H U : U32} (S : Setting t far a H.val U.val) (near : ¬ far) {β : Type} {f : small.Small → alloc.vec.Vec Usize → U8 → U64 → Result β} {post : β → Prop}
    (k : ∀ e all label x, IsSmall e (degreeOf t) → nats all.deref.val = listed H.val → label.val < 2 ^ degreeOf t →
      (∀ n, digits (zetaL (degreeOf t) n) label.val = (pointAt t a).l n) → Large.IsP x (pointAt t a).g → f e all label x ⦃ post ⦄) :
    (do let e ← keys.Terms.small t; let all ← program.members H; let (label, x) ← firm.fit.point_wide t a; f e all label x) ⦃ post ⦄ := by
  step with small_spec t S.valid as ⟨e, he⟩
  step as ⟨all, ha⟩
  step with point_wide_spec S.valid a (S.reads.near near) as ⟨l, x, h1, h2, h3⟩
  exact k e all l x he (by simpa using ha) h1 h2 h3

/-! ## The large prime -/
def Long (len : ℕ) (d : store.Data) (u : ℕ → Large.Fp) : Prop := wordsOf d = [] ∧ flatOf d = [] ∧ Cells Large.IsP (rowOf d) len u
theorem Long.congr {len} (d u v) (h : Long len d u) (e : ∀ i < len, u i = v i) : Long len d v := ⟨h.1, h.2.1, h.2.2.congr e⟩
include W hc in
theorem differs_long {ring : program.Ring} (hr : ring = .Large ∨ ring = .Large6) {len} (hl : len < 2 ^ 60) (a b u v) (ha : Long len a u) (hb : Long len b v) :
    firm.fit.differs ring count a b ⦃ Gap (fun i => u i ≠ v i) len True ⦄ := by
  refine spec_mono (differs_row W (by rcases hr with rfl | rfl <;> simp) (by rcases hr with rfl | rfl <;> simp) hc hl ⟨ha.1, ha.2.1, ha.2.2.1⟩
    ⟨hb.1, hb.2.1, hb.2.2.1⟩) fun r k => k.gap fun i hi => not_congr ?_
  have x := ha.2.2.2 i hi
  have y := hb.2.2.2 i hi
  rw [show counted ring = 64 by rcases hr with rfl | rfl <;> rfl, Nat.mod_eq_of_lt (b := 2 ^ 64) (UScalar.hBounds _),
    Nat.mod_eq_of_lt (b := 2 ^ 64) (UScalar.hBounds _), ← x.2, ← y.2]
  exact ⟨fun e => by rw [Large.resP, e]; rfl, Large.cast_P_inj x.1 y.1⟩
theorem six_cells {r : List U64} {o : List large.Six} {n u} (hr : Cells Large.IsP r (6 * n) u)
    (ho : o.map (·.val) = (List.range (r.length / 6)).map fun i => (r.drop (6 * i)).take 6) :
    Cells Large.IsSix o n fun i => joinOn (AdjoinRoot.of _) Large.genS 6 fun c => u (6 * i + c) := by
  rw [hr.1, Nat.mul_div_cancel_left _ (by decide)] at ho
  have lo : o.length = n := by simpa using congrArg List.length ho
  refine ⟨lo, fun i hi => Large.isSix_of (fun c => u (6 * i + c)) (fun c hc => ?_) rfl⟩
  have := List.getElem_of_eq ho (i := i) (by simpa [lo] using hi)
  rw [List.getElem_map, List.getElem_map, List.getElem_range] at this
  rw [getElem!_pos o i (by omega), this, show ((r.drop (6 * i)).take 6)[c]! = r[6 * i + c]! by simp [List.getElem!_eq_getElem?_getD, hc]]
  exact hr.2 _ (place_lt hi hc)
def readG : Reading t .Large count.val Large.Fp Large.Fp := ⟨Large.pointP, (·.g), .id _, 0, 1, Vec.larges, .large, free_one, one_pos,
  apart_nat (by decide) (sizes h).1, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, nofun⟩⟩
def readSix : Reading t .Large6 count.val Large.Fp Large.Six := ⟨Large.pointP, (·.g), AdjoinRoot.of _, Large.genS, 6, Vec.large6s, .large6,
  Rings.coeffs_zero Large.monic_Six Large.degree_Six, by decide, apart_nat (by decide) (sizes h).1, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => .rfl,
  fun _ _ _ => rfl, fun _ => ⟨rfl, nofun⟩⟩
def chartG : Chart t .Large count Large.Fp := (readG h count).chart count.val (one_mul _).symm True (Long count.val) Long.congr
  (fun d y v k => by
    obtain ⟨a, rfl, rfl, h1, h2⟩ := v.large k
    refine ⟨fun p => Large.resP a.val[p]!, ⟨rfl, rfl, by rw [row_wide]; exact ⟨h1, fun i _ => ⟨Large.redP_get h2 i, rfl⟩⟩⟩, fun i hi => ?_⟩
    rw [of_one count _ _ rfl]; exact getD_map Large.resP (by omega))
  (fun a H U d v S h0 hd => by
    simp only [firm.fit.through, firm.fit.through_wide, bind_tc_ok, if_true]
    refine wide_start S nofun fun e all label x he ha _ _ hx => ?_
    step with through_large_spec S all.deref ha d h0 (len := count.val) (by scalar_tac) x hx (hd.imp fun _ _ k => k.2.2) as ⟨r, hr⟩
    rw [of_one count _ _ rfl]
    exact ⟨rfl, map_cells hr⟩)
  (differs_long W count hc (.inl rfl) (by have := cap_eq; omega))
def chartSix : Chart t .Large6 count Large.Fp := (readSix h count).chart (6 * count.val) rfl True (Long (6 * count.val)) Long.congr
  (fun d y v k => by
    obtain ⟨a, rfl, rfl, h1, h2⟩ := v.large6 k
    refine ⟨_, ⟨rfl, rfl, by rw [row_large]; exact cells_flat Large.resP h1 (by decide) fun b hb x hx => ⟨h2 b hb x hx, rfl⟩⟩, fun i hi => ?_⟩
    refine (getD_map Large.elSix (by omega)).trans ((Large.elSix_sum _).trans (sum_congr rfl fun c hc => ?_))
    rw [← flat_at a.val (by omega) (mem_range.1 hc)]; rfl)
  (fun a H U d v S h0 hd => by
    have := umax W
    have := cap_eq
    simp only [firm.fit.through, firm.fit.through_wide, bind_tc_ok, if_true]
    refine wide_start S nofun fun e all label x he ha _ _ hx => ?_
    step with through_large_spec S all.deref ha d h0 (len := 6 * count.val) (by omega) x hx (hd.imp fun _ _ k => k.2.2) as ⟨r, hr⟩
    step as ⟨z, hz⟩
    step as ⟨z1, hz1⟩
    step with Large.elementsP_spec z1.deref as ⟨o, ho⟩
    rw [deref_val, hz1, hz] at ho
    have k := map_cells (good := fun a : large.Six => Large.RedP a.val) (rd := Large.elSix) (six_cells hr ho)
    exact ⟨rfl, k.1, k.2.1, k.2.2⟩)
  (differs_long W count hc (.inr rfl) (by have := cap_eq; omega))

/-! ## Bits and K -/
def readK : Reading t .K count.val K K := ⟨pointE (degreeOf t), (·.k), .id _, 0, 1, Vec.ks, .k, free_one, one_pos, apart_E h, fun _ => rfl,
  fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, nofun⟩⟩
def readB : Reading t .Bit count.val K K := ⟨pointE (degreeOf t), (·.k), .id _, 0, 1, Vec.ks, .k, free_one, one_pos, apart_E h, fun _ => rfl,
  fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, nofun⟩⟩
def chartK : Chart t .K count K := (readK h count).chart count.val (one_mul _).symm True (fun d u => ∃ a, d = .K a ∧ Cells (elK · = ·) a.val count.val u)
  (fun _ _ _ ⟨a, e, k⟩ c => ⟨a, e, k.congr c⟩)
  (fun d y v k => by
    obtain ⟨a, rfl, rfl, h1⟩ := v.k k
    refine ⟨fun p => elK a.val[p]!, ⟨a, rfl, h1, fun i _ => rfl⟩, fun i hi => ?_⟩
    rw [of_one count _ _ rfl]; exact getD_map elK (by omega))
  (fun a H U d v S h0 hd => by
    simp only [firm.fit.through, bind_tc_ok, Bool.false_eq_true, if_false]
    step as ⟨all, ha⟩
    step with through_k_spec S all.deref (by simpa using ha) d nofun count (v := v) (hd.imp fun _ _ ⟨_, e, k⟩ => e ▸ k) as ⟨r, hr⟩
    rw [of_one count _ _ rfl]
    exact ⟨rfl, hr.1, map_of_get hr.1 hr.2⟩)
  (by rintro _ _ u v ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact differs_K W hc a b ha hb)
theorem getD_range {R : Type} [Zero R] (u : ℕ → R) (n i : ℕ) : ((List.range n).map u).getD i 0 = if i < n then u i else 0 := by
  split <;> simp [List.getD_eq_getElem?_getD, *]
def chartB : Chart t .Bit count K := (readB h count).chart count.val (one_mul _).symm True
  (fun d u => ∃ a, d = .Words a ∧ Planes (degreeOf t) (degreeOf t) count.val a.val ((List.range count.val).map u))
  (fun _ _ _ ⟨a, e, k⟩ c => ⟨a, e, by rwa [← List.map_congr_left fun i hi => c i (List.mem_range.1 hi)]⟩)
  (fun d y v k => by
    obtain ⟨a, rfl, -, h1⟩ := v.bit k
    refine ⟨lane _ _ a.val, ⟨a, rfl, h1.lanes ▸ h1⟩, fun i hi => ?_⟩
    rw [of_one count _ _ rfl]; exact (h1.lane_getD (by omega)).symm)
  (fun a H U d v S h0 hd => by
    simp only [firm.fit.through, bind_tc_ok, Bool.false_eq_true, if_false]
    step as ⟨all, ha⟩
    step with through_bits_spec S all.deref (by simpa using ha) d nofun W count hc (v := fun l i => ((List.range count.val).map (v l)).getD i 0)
      (hd.imp fun _ _ ⟨_, e, k⟩ => e ▸ ⟨k.1, fun i hi => k.lane_getD hi⟩) as ⟨r, hr⟩
    rw [of_one count _ _ rfl]
    refine ⟨rfl, Planes.of_lanes (degree_of h).1 hr.1 (by simp) fun i hi => (hr.2 i hi).trans ?_⟩
    simp only [getD_range]
    split
    · rfl
    · simp [lagr])
  (by
    rintro _ _ u v ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    refine spec_mono (differs_planes W (degree_of h).1 hc a b ha hb) fun r k => ?_
    cases r
    · exact fun i hi => by simpa only [getD_range, if_pos hi] using k i hi
    · obtain ⟨i, hi, k⟩ := k
      exact ⟨i, hi, by simpa only [getD_range, if_pos hi] using k⟩)

end Refine.SeedEngineFirm.Proof.Fit
