import Refine.FrazilRobust.Proof.Coordinator.Shadows
import Refine.SeedEngine.Proof.Large.Bytes
/-! # Sketches, the first pair that differs, and malformed accounts -/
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

open seed_engine.firm.account.sheet (Sheet)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X
/-- Sketch o in a ring, and all sketches of an answer toward n others. Sketches over P follow if w is not 0. -/
def sketchAt (n : ℕ) (x : Bytes) (ring o : ℕ) : Bytes := (x.drop (if ring = 0 then 32 * o else 32 * n + 37 * o)).take (if ring = 0 then 32 else 37)
def sketchesIn (w n : ℕ) (x : Bytes) : Option Both := ((List.range (if 0 < w then n else 0)).mapM fun o => Large.unpackP 6 (sketchAt n x 1 o)).map fun l =>
  ⟨(List.range n).map (kOf <| sketchAt n x 0 ·), l.map Large.sixFrom⟩
theorem mapM_all {α γ : Type} (f : α → Option γ) (l : List α) :
    l.mapM f = if (l.filterMap f).length = l.length then some (l.filterMap f) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := List.length_filterMap_le f l
    rcases e : f a with _ | y
    · rw [if_neg (by simp [e]; omega)]; simp [e]
    · by_cases c : (l.filterMap f).length = l.length <;> simp [e, ih, c]
theorem sketches_spec (W : Words64) (x : Slice U8) (n rings len : Usize) (w : ℕ) (hn : 0 < n.val ∧ n.val ≤ 32) (hr : rings.val = if 0 < w then 2 else 1)
    (hl : len.val = n.val * if 0 < w then 69 else 32) : coordinator.after.sketches x (n, rings, len) ⦃ o =>
      o.k.val.length + o.p.val.length ≤ 64 ∧
      (o.k.val.length + o.p.val.length = rings.val * n.val ↔ len.val ≤ x.val.length ∧ (sketchesIn w n.val (bytes x.val)).isSome) ∧
      ∀ y, len.val ≤ x.val.length → sketchesIn w n.val (bytes x.val) = some y → IsBoth o y ⦄ := by
  unfold coordinator.after.sketches coordinator.after.sketches_loop
  have M := usize_max W; have b37 := Large.bytesSix_val
  simp only [uncurry_apply_pair, story.Open.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine spec_bind (Pₘ := fun k : Usize => k.val = if len.val ≤ x.val.length then n.val else 0) (by
    split <;> [rw [spec_ok, if_pos (by scalar_tac)]; (rw [spec_ok, if_neg (by scalar_tac)]; rfl)]) fun k hk => ?_
  refine index_loop _ (fun k (o : story.Open) => elsK o.k.val = (List.range k).map (kOf <| sketchAt n.val (bytes x.val) 0 ·) ∧
    Large.elsSix o.p.val = ((List.range (if 0 < w then k else 0)).filterMap fun i => Large.unpackP 6 (sketchAt n.val (bytes x.val) 1 i)).map Large.sixFrom ∧
    Large.RedSix o.p.val) _ _ _ _ (by simp) (by simp [elsK, Large.elsSix, Large.RedSix]) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2, h3⟩
    have : len.val ≤ x.val.length ∧ i.val < n.val := by split at hk <;> omega
    have : 32 * n.val ≤ len.val := by split at hl <;> omega
    have l1 : o.k.val.length = i.val := by simpa [elsK] using congrArg List.length h1
    simp only [coordinator.after.sketches_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨s, hs, ls⟩
    step with SeedEngine.Proof.decodeK_spec s (by scalar_tac) as ⟨y, hy⟩
    rw [SeedEngineFirm.Proof.slice_bytes hs, ha, show d.val - 32 * i.val = 32 by omega, List.take_take, Nat.min_self] at hy
    step as ⟨v, hv⟩
    have k1 : elsK v.val = (List.range (i.val + 1)).map (kOf <| sketchAt n.val (bytes x.val) 0 ·) := by
      rw [hv, List.range_succ, List.map_append, ← h1]; simp [elsK, hy, sketchAt]
    split
    swap
    · have c : ¬ 0 < w := fun c => by rw [if_pos c] at hr; scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, k1, by simpa [c] using h2, h3⟩
    have c : 0 < w := by by_contra c; rw [if_neg c] at hr; scalar_tac
    rw [if_pos c] at hl h2
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨s1, hs1, ls1⟩
    have : seed_engine.large.Six.BYTES.val ≤ s1.val.length := by rw [hs1, List.length_drop, ha3, ha1, ha2, b37]; omega
    step as ⟨s2, hs2, _⟩
    have e2 : bytes s2.val = sketchAt n.val (bytes x.val) 1 i.val := by
      rw [SeedEngineFirm.Proof.slice_bytes hs2, hs1, bytes_drop, ha3, ha1, ha2, b37]; rfl
    have l2 : o.p.val.length ≤ i.val := by
      rw [show o.p.val.length = _ by simpa [Large.elsSix] using congrArg List.length h2]
      simpa using List.length_filterMap_le _ (List.range i.val)
    unfold coordinator.after.take_six
    rw [bind_assoc]
    step with Large.decodeSix_spec W as ⟨z, hz⟩
    rw [e2] at hz
    rcases SeedEngine.Proof.Take.cases hz with ⟨rfl, e⟩ | ⟨s, _, rfl, e, rfl⟩
    · simp only [bind_tc_ok, spec_ok]
      exact ⟨_, rfl, k1, by simpa [c, List.range_succ, e] using h2, h3⟩
    · step as ⟨u, hu⟩
      refine ⟨_, rfl, k1, by simpa [c, List.range_succ, e, hu, Large.elsSix, Large.elSix] using h2, fun z m => ?_⟩
      rcases List.mem_append.1 (hu ▸ m) with m | m
      · exact h3 z m
      · rw [List.mem_singleton.1 m]
        exact fun y k => Large.unpackP_lt e _ (List.mem_map_of_mem k)
  · rintro it it' o e ⟨h1, h2, h3⟩
    simp only [coordinator.after.sketches_loop.body, e, bind_tc_ok, spec_ok]
    have l1 : o.k.val.length = k.val := by simpa [elsK] using congrArg List.length h1
    have l2 := congrArg List.length h2
    have l3 := List.length_filterMap_le (fun i => Large.unpackP 6 (sketchAt n.val (bytes x.val) 1 i)) (List.range (if 0 < w then k.val else 0))
    simp only [Large.elsSix, List.length_map, List.length_range] at l2 l3
    rw [← l2] at l3
    refine ⟨_, rfl, by split at hk <;> split at l3 <;> omega, ?_, fun y c ey => ?_⟩
    · by_cases c : len.val ≤ x.val.length
      · rw [if_pos c] at hk
        rw [hk] at l1 l2 l3
        rw [sketchesIn, mapM_all, ← l2, List.length_range, l1, hr, Option.isSome_map, and_iff_right c, Option.isSome_ite]
        split <;> omega
      · rw [if_neg c] at hk
        exact ⟨fun k => by rw [hr] at k; split at k <;> split at l3 <;> omega, fun k => absurd k.1 c⟩
    · rw [if_pos c] at hk
      obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 ey
      rw [mapM_all, Option.ite_none_right_eq_some] at ez
      exact ⟨by rw [both, h1, h2, hk, Option.some.inj ez.2], h3⟩
/-- The ends of a pair, the ring and both sketches. -/
def IsApart (x : (Usize × Usize) × Usize × Array (alloc.vec.Vec U8) 2#usize) (y : ℕ × ℕ × ℕ × Bytes × Bytes) : Prop :=
  (x.1.1.val, x.1.2.val, x.2.1.val, owned x.2.2.val) = (y.1, y.2.1, y.2.2.1, [y.2.2.2.1, y.2.2.2.2])
def pairAt (A : List ℕ) (got : Got) (ring : ℕ) (e : ℕ × ℕ) : ℕ × ℕ × ℕ × Bytes × Bytes :=
  (A[e.1]!, A[e.2]!, ring, sketchAt (A.length - 1) (got.at A[e.1]!) ring (e.2 - 1), sketchAt (A.length - 1) (got.at A[e.2]!) ring e.1)
theorem differ_spec (W : Words64) (all : Slice Usize) {A} (hall : nats all.val = A) (hA : A.length ≤ 32) (ring a b : Usize) (ab : a.val < b.val)
    (hb : b.val < A.length) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (r2 : ring.val < 2)
    (hl : ∀ j ∈ A, j < got.val.length ∧ (A.length - 1) * (32 + 37 * ring.val) ≤ ((gotIn got.val).at j).length) :
    coordinator.after.differ all (ring, a, b) got ⦃ o => Option.Rel IsApart o
      ([pairAt A (gotIn got.val) ring.val (a.val, b.val)].find? fun a => a.2.2.2.1 ≠ a.2.2.2.2) ⦄ := by
  unfold coordinator.after.differ
  have M := usize_max W
  have la : all.val.length = A.length := by simp [← hall]
  have ea := map_at! hall a.val (by omega)
  have eb := map_at! hall b.val (by omega)
  obtain ⟨a1, a2⟩ := hl _ (mem_getElem! (show a.val < _ by omega))
  obtain ⟨b1, b2⟩ := hl _ (mem_getElem! hb)
  simp only [uncurry_apply_pair]
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  step as ⟨m1, hm1⟩
  have r01 : ring.val = 0 ∧ n.val = 32 ∨ ring.val = 1 ∧ n.val = 37 := by
    rcases (show ring.val = 0 ∨ ring.val = 1 by omega) with e | e <;> simp [hn, e, story.SKETCH_BYTES, Large.bytesSix_val]
  have : m1.val * ring.val ≤ 1024 := by rcases r01 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> scalar_tac
  step as ⟨f, hf⟩
  have part (j : Usize) (hj : j.val < got.val.length) (o : Usize) (ho : o.val + 1 < A.length)
      (k : (A.length - 1) * (32 + 37 * ring.val) ≤ ((gotIn got.val).at j.val).length) (s : Slice U8) (hs : bytes s.val = (gotIn got.val).at j.val)
      {γ : Type} (K : Slice U8 → Result γ) (post)
      (h : ∀ u, bytes u.val = sketchAt (A.length - 1) ((gotIn got.val).at j.val) ring.val o.val → K u ⦃ post ⦄) : (do
        let i5 ← n * o
        let i6 ← f + i5
        let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := i6 }
        let u ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s2 { «end» := n }
        K u) ⦃ post ⦄ := by
    rw [← hs, bytes_length] at k
    have em : m.val = A.length - 1 := by scalar_tac
    have : n.val * o.val ≤ 2048 ∧ f.val + n.val * o.val + n.val ≤ s.val.length := by
      rcases r01 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at k hf <;> rw [e'] <;> omega
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨s2, hs2, _⟩
    have : n.val ≤ s2.val.length := by rw [hs2, List.length_drop]; omega
    step as ⟨u, hu, _⟩
    refine h u ?_
    rw [SeedEngineFirm.Proof.slice_bytes hu, hs2, bytes_drop, hs, h6, h5, hf, hm1, em, sketchAt]
    rcases r01 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e']
  step as ⟨j, hj⟩
  rw [← hj] at ea
  step with bytes_spec got.deref j (by rw [deref_val]; omega) as ⟨s, hs⟩
  step as ⟨o, ho⟩
  refine part j (by omega) o (by omega) (ea ▸ a2) s (by rwa [deref_val] at hs) _ _ fun u hu => ?_
  step as ⟨l, hl⟩
  rw [← hl] at eb
  step with bytes_spec got.deref l (by rw [deref_val]; omega) as ⟨s', hs'⟩
  refine part l (by omega) a (by omega) (eb ▸ b2) s' (by rwa [deref_val] at hs') _ _ fun v hv => ?_
  rw [slice_eq, bind_tc_ok, pairAt, ← ea, ← eb, ← ho, ← hu, ← hv]
  by_cases c : u.val = v.val
  · rw [if_pos (decide_eq_true c), spec_ok, List.find?_cons_of_neg (by simp [c])]
    exact .none
  rw [if_neg (mt of_decide_eq_true c), List.find?_cons_of_pos (by simpa using c)]
  step as ⟨j', hj'⟩
  step as ⟨l', hl'⟩
  step as ⟨u', hu'⟩
  step as ⟨v', hv'⟩
  exact .some (by simp [IsApart, owned, hj, hj', hl, hl', hu', hv'])
theorem grid : ∀ R < 3, ∀ m < 18, ((List.range (R * m * m)).map fun k => (k / (m * m), k / m % m, k % m)).filter (fun x => x.2.1 < x.2.2) =
    (List.range R).flatMap fun ring => (pairsOf (List.range m)).map (ring, ·) := by decide +kernel
theorem apart_spec (W : Words64) (all : Slice Usize) {A} (hall : nats all.val = A) (hA : 0 < A.length ∧ A.length < 18) (rings : Usize) (r3 : rings.val < 3)
    (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hl : ∀ j ∈ A, j < got.val.length ∧ (A.length - 1) * (32 + 37 * (rings.val - 1)) ≤ ((gotIn got.val).at j).length) :
    coordinator.after.apart all rings got ⦃ o => Option.Rel IsApart o (((List.range rings.val).flatMap fun ring =>
      (pairsOf (List.range A.length)).map (pairAt A (gotIn got.val) ring)).find? fun a => a.2.2.2.1 ≠ a.2.2.2.2) ⦄ := by
  unfold coordinator.after.apart coordinator.after.apart_loop
  have M := usize_max W
  have la : all.len.val = A.length := by simp [← hall]
  dsimp only
  generalize all.len = m at la
  rw [← la] at hA ⊢
  have : rings.val * m.val ≤ 2 * 17 := Nat.mul_le_mul (by omega) (by omega)
  have : rings.val * m.val * m.val ≤ 2 * 17 * 17 := Nat.mul_le_mul this (by omega)
  have : m.val * m.val ≤ 17 * 17 := Nat.mul_le_mul (by omega) (by omega)
  have : 0 < m.val * m.val := Nat.mul_pos hA.1 hA.1
  step as ⟨i, hi⟩
  have : i.val * m.val ≤ 2 * 17 * 17 := by rwa [hi]
  step as ⟨n, hn⟩
  refine over_loop (List.range n.val) _ (fun k o => Option.Rel IsApart o ((((k.map fun k => (k / (m.val * m.val), k / m.val % m.val, k % m.val)).filter
    fun x => x.2.1 < x.2.2).map fun x => pairAt A (gotIn got.val) x.1 x.2).find? fun a => a.2.2.2.1 ≠ a.2.2.2.2)) _ _ _ (by simp) .none ?_ ?_
  · intro k it it' o hk e h
    have hk' : k.val < rings.val * m.val * m.val := by simpa [hn, hi] using hk
    simp only [coordinator.after.apart_loop.body, e, bind_tc_ok]
    step as ⟨q, hq⟩
    step as ⟨ring, hring⟩
    step as ⟨q1, hq1⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [List.getElem_range, List.map_append, List.filter_append, List.map_append, List.find?_append, List.map_singleton, ← hq, ← hring, ← hq1, ← ha, ← hb]
    rw [← hq] at h
    split
    swap
    · rw [List.filter_cons_of_neg (by simp; scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
    rw [List.filter_cons_of_pos (by simp; scalar_tac)]
    generalize List.find? _ (List.map _ (List.filter _ _)) = y at h ⊢
    cases h with
    | some h => exact (spec_ok _).2 ⟨_, rfl, .some h⟩
    | none =>
      have rl : ring.val < rings.val := by rw [hring, hq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc]; exact hk')
      refine spec_bind (differ_spec W all hall (by omega) ring a b (by scalar_tac) (by rw [hb, ← la]; exact Nat.mod_lt _ hA.1) got (by omega)
        (fun j c => ⟨(hl j c).1, le_trans (Nat.mul_le_mul_left _ (by omega)) (hl j c).2⟩)) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
  · intro it it' o e h
    simp only [coordinator.after.apart_loop.body, e, bind_tc_ok, spec_ok]
    rw [hn, hi, grid _ r3 _ hA.2, List.map_flatMap] at h
    exact ⟨_, rfl, by simpa only [List.map_map, Function.comp_def] using h⟩
theorem mem_pairsOf {l : List ℕ} (h : l.Pairwise (· < ·)) {e} (m : e ∈ pairsOf l) : e.1 < e.2 ∧ e.2 ∈ l := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_append.1 m with m | m
    · obtain ⟨b, k, rfl⟩ := List.mem_map.1 m
      exact ⟨h.1 b k, by simp [k]⟩
    · exact ⟨(ih h.2 m).1, by simp [(ih h.2 m).2]⟩

end Refine.FrazilRobust.Proof.Bureau
