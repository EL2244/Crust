import Refine.SeedEngineFirm.Proof.Vectors.WideSizes
import Refine.SeedEngine.Proof.Gr.Scaled
/-! # The covers of the bundles modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open seed_engine.firm.pads (Label)
open seed_engine.firm.crew (Crew)
open Refine.SeedEngine.Batch.Check (upto)
variable {P : Plan} {m : ℕ} {l : Load} {all : List Load}

theorem points_iff {n : Usize} {count : ℕ} {d} {f : ℕ → Lam n.val} : IsPoints m (.Z n) count d (.two n.val ((List.range count).map f)) ↔
    ∃ x, d = .Wide x ∧ x.val.length = m * count ∧ ∀ i < count, Gr.pt m count (zetaL m n.val) x.val i = f i := by
  have e (x : List U64) : pointsZ m n.val m count x = (List.range count).map (Gr.pt m count (zetaL m n.val) x) := by
    simp only [pointsZ, along, Gr.nats_at]; rfl
  refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i hi => ?_, fun h => ?_⟩
  · have := congrArg (Vec.ls n.val) h
    rw [Vec.ls_two, Vec.ls_two, e] at this
    exact (List.map_inj_left.1 this i (List.mem_range.2 hi)).symm
  · rw [e, List.map_congr_left fun i hi => h i (List.mem_range.1 hi)]
theorem root_L (hm : Degree m) {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ 64) : Gr.Root m (zetaL m n) := ⟨two_pow_L h, (zetaL_spec hm h1).1⟩

theorem add_cover_spec (W : Words64) (U : PadUnits) {e} (he : IsSmall e m) (n : Usize) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 32) {count : ℕ}
    (x : Slice U32) (a : Array U64 8#usize) (pad sum : Slice U64) (hs : sum.val.length = m * count) (hp : m * count ≤ pad.val.length)
    (hx : units n.val * (m * count) ≤ x.val.length) (hb : ∀ z ∈ x.val, z.val < 2 ^ 16) (hl : x.val.length < 2 ^ 40) :
    bundle.firm.add_cover (e, n) x a pad sum ⦃ i p s => i.val = units n.val * (m * count) ∧ p.val.length = pad.val.length ∧
      s.val.length = m * count ∧ ∀ i < count, Gr.pt m count (zetaL m n.val) s.val i = Gr.pt m count (zetaL m n.val) sum.val i +
        elZ m n.val a * along (zetaL m n.val) m fun c => wideAt n.val (m * count) ((nats x.val)[·]!) (c * count + i) ⦄ := by
  have M := umax W
  have u : units n.val = if 16 < n.val then 2 else 1 := by unfold units upto; split <;> omega
  have ls : sum.len.val = m * count := by simpa using hs
  unfold bundle.firm.add_cover bundle.firm.add_cover_loop
  refine spec_bind (index_loop _ (fun k (p : Slice U64) => p.val.length = pad.val.length ∧ ∀ j < k,
    (p.val[j]!).val = wideAt n.val (m * count) ((nats x.val)[·]!) j) (fun p => p.val.length = pad.val.length ∧ ∀ j < m * count,
    (p.val[j]!).val = wideAt n.val (m * count) ((nats x.val)[·]!) j) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro j it it' p hj en ⟨g1, g2⟩
    simp only [bundle.firm.add_cover_loop.body, en, bind_tc_ok]
    have := U.2 x n j sum.len hb
    simp only [if_neg (show sum.len.val ≠ 0 by omega), max_eq_left (show 1 ≤ sum.len.val by omega)] at this
    refine spec_bind (this (by rw [u] at hx; split at hx <;> omega) (by rw [u] at hx; split <;> simp_all <;> omega)) fun v hv => ?_
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by simp [hp', g1], fun i hi => ?_⟩
    rw [hp', Slice.set_val_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | rfl
    · rw [← g2 i q]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show j.val ≠ i by omega)]
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hv, wideAt, ls]
  · rintro it it' p en g
    simp only [bundle.firm.add_cover_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ls ▸ g⟩
  rintro p ⟨g1, g2⟩
  step as ⟨s, s1, s2⟩
  have s2 : s.val.length = m * count := by simpa [hs] using s2
  step with Gr.add_scaled_spec (root_L he.1 h1 (by omega)) he count sum s a n (fun _ => two_pow_L h2) hs s2 as ⟨y, y1, y2⟩
  step with U.1 n as ⟨i, hi⟩
  have hi : i.val = units n.val := hi
  step with Usize.mul_spec (x := i) (y := sum.len) (by rw [hi, ls]; omega) as ⟨i1, hi1⟩
  refine ⟨by rw [hi1, hi, ls], g1, y1, fun j hj => ?_⟩
  rw [y2 j hj, elZ, Gr.along_el]
  congr 2
  refine Finset.sum_congr rfl fun c hc => ?_
  have : (c + 1) * count ≤ m * count := Nat.mul_le_mul_right _ (Finset.mem_range.1 hc)
  rw [Nat.add_mul, one_mul] at this
  beta_reduce
  rw [← g2 _ (by omega), s1, ls]
  simp [List.slice, List.getElem!_eq_getElem?_getD, show c * count + j < m * count by omega]

/-- The facts on the vectors of a round that the covers read. -/
structure Round (P : Plan) (a : List program.firm.Load) (all : List Load) (σ : ℕ × ℕ) : Prop where
  loads : List.Forall₂ IsLoad a all
  wide : ∀ l ∈ all, Wide l → l.slots = σ ∧ 0 < l.count ∧ ∀ n, l.ring = .Z n → 1 ≤ n.val ∧ n.val ≤ 32
  total : coverAt (deg P) all all.length < 2 ^ 40
theorem rel_at {a : List program.firm.Load} (h : List.Forall₂ IsLoad a all) {i : ℕ} (hi : i < a.length) : IsLoad a[i] all[i]! := by
  rw [getElem!_pos all i (h.length_eq ▸ hi)]; exact List.Forall₂.get h hi _
theorem mem_at {i : ℕ} (hi : i < all.length) : all[i]! ∈ all := by rw [getElem!_pos all i hi]; exact List.getElem_mem hi
/-- Vector i holds the terms of the first u keys. -/
def Has (P : Plan) (all : List Load) (w : ℕ → Weights) (x : ℕ → ℕ → ℕ) (u i : ℕ) (d : store.Data) : Prop :=
  if Wide all[i]! then IsPoints (deg P) all[i]!.ring all[i]!.count d
    (combine all[i]!.ring all[i]!.count (range u) w fun b => coverRow P all[i]! (coverAt (deg P) all i) (x b)) else d = .None
theorem has_iff {w x u i d n} (p : all[i]!.Packed) (e : all[i]!.ring = .Z n) : Has P all w x u i d ↔
    ∃ y, d = .Wide y ∧ y.val.length = deg P * all[i]!.count ∧ ∀ j < all[i]!.count, Gr.pt (deg P) all[i]!.count (zetaL (deg P) n.val) y.val j =
      ∑ b ∈ range u, (w b).l n.val * along (zetaL (deg P) n.val) (deg P) fun c =>
        wideAt n.val (deg P * all[i]!.count) (x b) (coverAt (deg P) all i + c * all[i]!.count + j) := by
  rw [Has, if_pos ⟨p, n, e⟩, e, combine, points_iff]
  refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j hj => ?_
  simp only [coverRow, e, Vec.ls_two, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

theorem cover_all_spec (W : Words64) (U : PadUnits) {e} (he : IsSmall e (deg P)) (a : Slice program.firm.Load) {σ} (R : Round P a.val all σ)
    (v : Slice U32) (z : Array U64 8#usize) (pad : Slice U64) (out : Slice store.Data) {w x u} (hz : IsWideFactor (deg P) z (w u))
    (hv : nats v.val = (List.range (coverAt (deg P) all all.length)).map (x u)) (hb : ∀ i, x u i < 2 ^ 16)
    (hp : ∀ l ∈ all, Wide l → deg P * l.count ≤ pad.val.length)
    (ho : out.val.length = all.length ∧ ∀ i < all.length, Has P all w x u i out.val[i]!) :
    bundle.firm.cover_all e a (v, z) pad out ⦃ p o => p.val.length = pad.val.length ∧ o.val.length = all.length ∧
      ∀ i < all.length, Has P all w x (u + 1) i o.val[i]! ⦄ := by
  have M := umax W
  have la := R.loads.length_eq
  have lv : v.val.length = coverAt (deg P) all all.length := by simpa using congrArg List.length hv
  have tot := R.total
  unfold bundle.firm.cover_all bundle.firm.cover_all_loop
  refine index_loop _ (fun k (s : Slice U64 × Slice store.Data × Usize) => s.1.val.length = pad.val.length ∧ s.2.2.val = coverAt (deg P) all k ∧
    s.2.1.val.length = all.length ∧ ∀ i < all.length, Has P all w x (if i < k then u + 1 else u) i s.2.1.val[i]!) _ _ _ _ (by simp)
    ⟨rfl, rfl, ho.1, by simpa using ho.2⟩ ?_ ?_
  · rintro i it it' ⟨p, o, at'⟩ hi en ⟨g1, g2, g3, g4⟩
    have hi : i.val < a.val.length := by simpa using hi
    dsimp only at g1 g2 g3 g4
    simp only [bundle.firm.cover_all_loop.body, en, bind_tc_ok]
    step as ⟨ld, hld⟩
    have rel := hld ▸ rel_at R.loads hi
    have cur := g4 _ (la ▸ hi)
    rw [if_neg (lt_irrefl _)] at cur
    have next := coverAt_succ (m := deg P) (la ▸ hi)
    have le := coverAt_le (m := deg P) all (i.val + 1)
    refine spec_bind (show _ ⦃ (n : Usize) => ∀ k, ld.ring = .Z k → n = k ⦄ by
      unfold bundle.firm.bits; split <;> simp_all) fun n hn => ?_
    step as ⟨d, back, hd, hback⟩
    rw [getElem!_pos o.val _ (by omega), ← hd] at cur
    refine spec_bind (show _ ⦃ (r : Usize × Slice U64 × store.Data) => r.1.val = unitsOf (deg P) all[i.val]! ∧ r.2.1.val.length = p.val.length ∧
      Has P all w x (u + 1) i.val r.2.2 ⦄ from ?_) ?_
    · by_cases q : Wide all[i.val]!
      · obtain ⟨pk, k, ek⟩ := q
        obtain rfl := hn k ((load_fields rel).1 ▸ ek)
        obtain ⟨-, -, nb⟩ := R.wide _ (mem_at (la ▸ hi)) ⟨pk, _, ek⟩
        obtain ⟨y, rfl, y1, y2⟩ := (has_iff pk ek).1 cur
        rw [unitsOf_wide pk ek] at next ⊢
        simp only [bundle.firm.cover_load, uncurry_apply_pair, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
        step as ⟨s, s1, s2⟩
        have ls : s.val.length = v.val.length - at'.val := by simp [s1]
        have get : ∀ j < s.val.length, (nats s.val)[j]! = x u (at'.val + j) := fun j hj => by
          have := congrArg (·[at'.val + j]?) hv
          rw [List.getElem?_map (l := List.range _), List.getElem?_range (by omega)] at this
          rw [s1, nats, List.map_drop, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← nats, this]; rfl
        step with add_cover_spec W U he n (nb _ ek).1 (nb _ ek).2 s z p y.slice y1 (g1 ▸ hp _ (mem_at (la ▸ hi)) ⟨pk, _, ek⟩) (by omega)
          (fun t ht => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
            rw [← getElem!_pos s.val j hj, ← Residue.nats_get, get j hj]; exact hb _) (by omega) as ⟨i2, p', s', f1, f2, f3, f4⟩
        refine ⟨f1, f2, (has_iff pk ek).2 ⟨_, rfl, f3, fun j hj => ?_⟩⟩
        rw [vec_mk_val, f4 j hj, Finset.sum_range_succ, ← y2 j hj, hz.2 _ (nb _ ek).1 (by have := (nb _ ek).2; omega)]
        congr 2
        refine along_congr _ fun c hc => congrArg _ ?_
        have : (c + 1) * all[i.val]!.count ≤ deg P * all[i.val]!.count := Nat.mul_le_mul_right _ hc
        have un : units n.val = if 16 < n.val then 2 else 1 := by have := nb _ ek; unfold units upto; split <;> omega
        rw [Nat.add_mul, one_mul] at this
        rw [un] at next
        unfold wideAt
        beta_reduce
        split <;> rename_i q <;> simp only [q, if_true, if_false] at next
        · rw [get _ (by omega), get _ (by omega), g2]; simp only [Nat.add_assoc]
        · rw [get _ (by omega), g2]; simp only [Nat.add_assoc]
      · rw [Has, if_neg q] at cur
        subst cur
        exact (spec_ok _).2 ⟨(unitsOf_narrow q).symm, rfl, by rw [Has, if_neg q]⟩
    rintro ⟨i2, p', d'⟩ ⟨f1, f2, f3⟩
    dsimp only at f1 f2 f3
    simp only [uncurry_apply_pair]
    step as ⟨at1, e1⟩
    refine ⟨_, rfl, f2.trans g1, by dsimp only; omega, by simp [hback, g3], fun j hj => ?_⟩
    dsimp only
    rw [hback, Slice.set_val_eq]
    by_cases q : j = i.val
    · subst q
      rwa [if_pos (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
    · have := g4 j hj
      simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q), show j < i.val + 1 ↔ j < i.val by omega] using this
  · rintro it it' ⟨p, o, at'⟩ en ⟨g1, -, g3, g4⟩
    simp only [bundle.firm.cover_all_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g3, fun i hi => by simpa [la, hi] using g4 i hi⟩

end Refine.SeedEngineFirm.Proof.Vectors
