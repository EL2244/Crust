import Refine.NunatakCores.Proof.Batch.Code
import Refine.NunatakCores.Statement.Forms
import Refine.NunatakCores.Proof.Profile
import Refine.NunatakCores.Proof.Values
import Refine.NunatakCores.Proof.Keys
import Refine.NunatakCores.Proof.View.Place
import Refine.SeedEngine.Proof.Plan.Calls
/-! # Lists of residues and products with the matrix -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open Fips204 (Rq ntt)
open Refine.Mldsa (IsMatrix AllRed vq rq)

theorem nonce_val : profile.NONCE.val = 1280 := by unfold profile.NONCE; rfl
theorem core_val : profile.CORE.val = 1536 := by unfold profile.CORE; rfl
theorem eighth_val : batch.EIGHTH.val = 7332865 := by unfold batch.EIGHTH; rfl
theorem sixteenth_val : batch.SIXTEENTH.val = 7856641 := by unfold batch.SIXTEENTH; rfl
theorem inverse_of {a b : Fq} (h : a * b = 1) : Ring.inverse a = b := by
  rw [← mul_one (Ring.inverse a), ← h, ← mul_assoc, Ring.inverse_mul_cancel a (IsUnit.of_mul_eq_one b h), one_mul]
theorem eighth_eq : eighth = ((7332865 : ℕ) : Fq) := inverse_of (by decide +kernel)
theorem sixteenth_eq : sixteenth = ((7856641 : ℕ) : Fq) := inverse_of (by decide +kernel)

/-! ## Lists by place -/
/-- The n words lie under q, and word i holds f i. -/
def At (v : List U32) (n : ℕ) (f : ℕ → Fq) : Prop := v.length = n ∧ ∀ i < n, (v[i]!).val < q ∧ res v[i]! = f i
theorem map_res_get (v : List U32) (i : ℕ) : (v.map res)[i]! = res v[i]! := by
  by_cases h : i < v.length
  · simp [h]
  · rw [getElem!_neg (v.map res) i (by simpa using h), getElem!_neg v i h]; rfl
theorem nats_get {ty} (v : List (UScalar ty)) (i : ℕ) : (nats v)[i]! = (v[i]!).val := by
  by_cases h : i < v.length
  · simp [nats, h]
  · rw [getElem!_neg (nats v) i (by simpa using h), getElem!_neg v i h]; cases ty <;> rfl
theorem red_get {v : List U32} (h : Red v) (i : ℕ) : (v[i]!).val < q := by
  by_cases c : i < v.length
  · rw [getElem!_pos v i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg v i c]; decide
theorem At.red {v n f} (h : At v n f) : Red v := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← getElem!_pos v i hi]; exact (h.2 i (h.1 ▸ hi)).1
theorem At.of {v : List U32} (h : Red v) : At v v.length fun i => res v[i]! := ⟨rfl, fun i _ => ⟨red_get h i, rfl⟩⟩
theorem At.congr {v n f g} (h : At v n f) (e : ∀ i < n, f i = g i) : At v n g := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem At.holds {v n f} {l : List Fq} (h : At v n f) (hl : l.length = n) (e : ∀ i < n, l[i]! = f i) : HoldsQ v l :=
  ⟨h.red, List.ext_getElem (by rw [List.length_map, h.1, hl]) fun i h1 h2 => by
    rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, map_res_get, e i (hl ▸ h2), (h.2 i (hl ▸ h2)).2]⟩
theorem HoldsQ.at {v : List U32} {l : List Fq} (h : HoldsQ v l) : At v l.length fun i => l[i]! :=
  ⟨by rw [← h.2, List.length_map], fun i _ => ⟨red_get h.1 i, by rw [← map_res_get, h.2]⟩⟩
theorem HoldsQ.length {v : List U32} {l : List Fq} (h : HoldsQ v l) : v.length = l.length := h.at.1
theorem At.set {v n f} (h : At v n f) {i : ℕ} {x : U32} {y : Fq} (hx : x.val < q) (e : (x.val : Fq) = y) :
    At (v.set i x) n fun k => if k = i then y else f k := by
  refine ⟨by rw [List.length_set, h.1], fun k hk => ?_⟩
  have hl : k < v.length := h.1 ▸ hk
  rw [getElem!_pos _ k (by simpa using hl), List.getElem_set]
  dsimp only
  by_cases c : k = i
  · rw [if_pos c.symm, if_pos c]; exact ⟨hx, e⟩
  · rw [if_neg (Ne.symm c), if_neg c, ← getElem!_pos v k hl]; exact h.2 k hk
theorem At.drop {v n f} (h : At v n f) (a : ℕ) : At (v.drop a) (n - a) fun i => f (a + i) := by
  refine ⟨by rw [List.length_drop, h.1], fun i hi => ?_⟩
  have hl : a + i < v.length := by have := h.1; omega
  rw [getElem!_pos _ i (by simp; omega), List.getElem_drop, ← getElem!_pos v _ hl]
  exact h.2 _ (by omega)
theorem At.append {v w n m f g} (h : At v n f) (k : At w m g) : At (v ++ w) (n + m) fun i => if i < n then f i else g (i - n) := by
  refine ⟨by rw [List.length_append, h.1, k.1], fun i hi => ?_⟩
  have e1 := h.1
  have e2 := k.1
  rw [getElem!_pos _ i (by simp; omega)]
  dsimp only
  by_cases c : i < n
  · rw [List.getElem_append_left (by omega), if_pos c, ← getElem!_pos v i (by omega)]; exact h.2 i c
  · rw [List.getElem_append_right (by omega), if_neg c, ← getElem!_pos w _ (by omega), e1]; exact k.2 _ (by omega)
theorem At.take {v n f} (h : At v n f) {a : ℕ} (ha : a ≤ n) : At (v.take a) a f := by
  refine ⟨by rw [List.length_take, h.1]; omega, fun i hi => ?_⟩
  have hl : i < v.length := by have := h.1; omega
  rw [getElem!_pos _ i (by simp; omega), List.getElem_take, ← getElem!_pos v _ hl]
  exact h.2 _ (by omega)
theorem At.get {v n f} (h : At v n f) {i : ℕ} {hi : i < v.length} : v[i].val < q ∧ (v[i].val : Fq) = f i := by
  rw [← getElem!_pos v i hi]; exact h.2 i (h.1 ▸ hi)

theorem zip_get (f : Fq → Fq → Fq) (a b : List Fq) {i : ℕ} (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b)[i]! = f a[i]! b[i]! := by
  rw [getElem!_pos _ i (by simp; omega), List.getElem_zipWith, getElem!_pos a i ha, getElem!_pos b i hb]
theorem plus_get (a b : List Fq) {i : ℕ} (ha : i < a.length) (hb : i < b.length) : (plus a b)[i]! = a[i]! + b[i]! := zip_get _ a b ha hb
theorem minus_get (a b : List Fq) {i : ℕ} (ha : i < a.length) (hb : i < b.length) : (minus a b)[i]! = a[i]! - b[i]! := zip_get _ a b ha hb
theorem scaled_get (c : Fq) (a : List Fq) {i : ℕ} (ha : i < a.length) : (scaled c a)[i]! = c * a[i]! := by simp [scaled, ha]
@[simp] theorem plus_length (a b : List Fq) : (plus a b).length = min a.length b.length := by simp [plus]
@[simp] theorem minus_length (a b : List Fq) : (minus a b).length = min a.length b.length := by simp [minus]
@[simp] theorem scaled_length (c : Fq) (a : List Fq) : (scaled c a).length = a.length := by simp [scaled]
@[simp] theorem asQ_length (a : List ℕ) : (asQ a).length = a.length := by simp [asQ]
@[simp] theorem flat_length {n : ℕ} (v : Vector Rq n) : (flat v).length = 256 * n := by simp [flat]
theorem flat_get {n : ℕ} (v : Vector Rq n) {l : ℕ} (h : l < 256 * n) : (flat v)[l]! = place v l := by simp [flat, h]
theorem runs_length {α : Type} (n m : ℕ) (f : ℕ → List α) (h : ∀ k, (f k).length = m) : ((List.range n).flatMap f).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [h, Nat.succ_mul]
theorem runs_get {α : Type} [Inhabited α] (n m : ℕ) (f : ℕ → List α) (h : ∀ k, (f k).length = m) {i : ℕ} (hi : i < n * m) :
    ((List.range n).flatMap f)[i]! = (f (i / m))[i % m]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl := runs_length n m f h
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [Nat.succ_mul] at hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, getElem!_pos _ i (by rw [List.length_append, hl, h]; exact hi)]
    by_cases c : i < n * m
    · rw [List.getElem_append_left (by omega), ← getElem!_pos _ i (by omega), ih c]
    · have e1 : i / m = n := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; exact hi)
      have e2 : i % m = i - n * m := by have := Nat.div_add_mod i m; rw [e1, Nat.mul_comm] at this; omega
      rw [List.getElem_append_right (by omega), e1, e2, getElem!_pos _ _ (by rw [h]; omega)]
      simp only [hl]
/-- A w on one attempt. -/
def mulA (A : Mat) (w : Vector Rq 5) : Vector Rq 6 := (Fips204.matrixVectorNTT A (w.map ntt)).map Fips204.intt
theorem times_length (A : Mat) (v : List Fq) : (times A v).length = v.length / 1280 * 1536 := runs_length _ _ _ fun _ => flat_length _
theorem times_get (A : Mat) (v : List Fq) {i : ℕ} (h : i < v.length / 1280 * 1536) :
    (times A v)[i]! = place (mulA A (polysAt 5 v (i / 1536))) (i % 1536) := by
  rw [times, runs_get _ 1536 _ (fun _ => flat_length _) h, flat_get _ (by omega)]; rfl
theorem polysAt_flat {n : ℕ} (w : Vector Rq n) : polysAt n (flat w) 0 = w := by
  rw [polysAt, byPlace_congr (g := place w) fun l hl => by rw [Nat.mul_zero, Nat.zero_add, flat_get _ hl], byPlace_place]

/-! ## The calls -/
@[step] theorem polys_spec (N : Usize) (v : Slice U32) (hv : 256 * N.val ≤ v.val.length) (hr : Red v.val) :
    batch.polys N v ⦃ r => AllRed r.val N.val ∧ vq r.val N.val = polysAt N.val (v.val.map res) 0 ⦄ := by
  unfold batch.polys batch.polys_loop
  have hmax := v.property
  refine spec_mono (fill_loop _ (fun i (a : Mldsa.Poly) => ∀ j < 256, a.val[j]! = v.val[256 * i + j]!) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    unfold batch.polys_loop.body
    simp only [e, bind_tc_ok, lift, Array.to_slice_mut]
    step as ⟨a, back, ha, hb⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨s1, e1, l1⟩
    have hl : s1.val.length = 256 := by rw [e1, List.slice_length]; omega
    have hl' : a.to_slice.length = s1.length := by simp [hl]
    step as ⟨s2, e2⟩
    refine ⟨a.from_slice s2, fun j hj => ?_, by rw [hb]⟩
    rw [e2, Array.from_slice_val _ _ hl, e1, getElem!_pos _ j (by rw [← e1]; omega), getElem!_pos _ _ (by omega)]
    simp [List.slice, h1]
  · intro it it' x e
    unfold batch.polys_loop.body
    simp [e]
  · rintro r ⟨h, -⟩
    have key : ∀ l < 256 * N.val, wordAt r.val l = (v.val[l]!).val := fun l hl => by
      rw [wordAt, h _ (by simp) (by omega) _ (by omega), Nat.div_add_mod]
    refine ⟨allUnder_iff.2 ⟨r.property.ge, fun l hl => key l hl ▸ red_get hr l⟩, ?_⟩
    rw [vq_eq, polysAt]
    exact byPlace_congr fun l hl => by rw [key l hl, Nat.mul_zero, Nat.zero_add, map_res_get]; rfl

theorem add_times_at {A : Mat} (a : mldsa.ring.Matrix) (v : Array Mldsa.Poly 5#usize) (t : Slice U32) {n : ℕ} {f : ℕ → Fq} (ha : IsMatrix a A)
    (hv : AllRed v.val 5) (ht : 1536 ≤ n) (hr : At t.val n f) :
    batch.add_times a v t ⦃ r => At r.val n fun i => if i < 1536 then f i + place (mulA A (vq v.val 5)) i else f i ⦄ := by
  unfold batch.add_times
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (Mldsa.times_spec a A _ _ ha (by simpa using hv) (by simp)) fun s ⟨s1, s2, s3⟩ => ?_
  have hs : s.val.length = 6 := by simpa using s3.1
  generalize hw : (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice s = w
  have ew : w.val = s.val := by rw [← hw, Array.from_slice_val _ _ hs]
  refine spec_bind (Pₘ := fun r : Slice U32 => At r.val n fun i => if i < 1536 then f i + place (mulA A (vq v.val 5)) i else f i) ?_ fun r h => ?_
  · unfold batch.add_times_loop
    refine index_loop _ (fun k (r : Slice U32) => At r.val n fun i => if i < k then f i + place (mulA A (vq v.val 5)) i else f i) _ _ _ _
      (by simp) (hr.congr (by simp)) ?_ ?_
    · intro l it it' x hl e h
      rw [core_val] at hl
      have hx := h.1
      unfold batch.add_times_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨y, hy⟩
      refine read_place w l (by simpa using hl) fun z hz => ?_
      obtain ⟨y1, y2⟩ := h.get (i := l.val) (hi := by omega)
      have z1 : z.val < q := by rw [hz, ew]; exact (allUnder_iff.1 s1).2 _ hl
      refine spec_bind (Mldsa.add_spec y z (hy ▸ y1) z1) fun u ⟨u1, u2⟩ => ?_
      step as ⟨x', hx'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hx', Slice.set_val_eq]
      refine (h.set u1 u2).congr fun k _ => ?_
      by_cases c : k = l.val
      · rw [if_pos c, if_pos (by omega), hy, y2, if_neg (by omega), hz, ew, ← place_vq _ (n := 6) hl, s2, c]; simp [mulA]
      · rw [if_neg c]; split_ifs <;> first | rfl | omega
    · intro it it' x e h
      unfold batch.add_times_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, core_val ▸ h⟩
  · step
    exact h

theorem At.patched {r : List U32} {t : List U32} {u : List Fq} {g : ℕ → Fq} (ht : 1536 ≤ t.length) (hu : u.length = 1536)
    (hg : ∀ i < 1536, u[i]! = g i) (h : At r t.length fun i => if i < 1536 then res t[i]! + g i else res t[i]!) :
    HoldsQ r (plus ((t.map res).take 1536) u ++ (t.map res).drop 1536) := by
  have l1 : (plus ((t.map res).take 1536) u).length = 1536 := by simp [hu]; omega
  refine h.holds (by rw [List.length_append, l1]; simp; omega) fun i hi => ?_
  rw [getElem!_pos _ i (by rw [List.length_append, l1]; simp; omega)]
  by_cases c : i < 1536
  · rw [List.getElem_append_left (by omega), if_pos c, ← getElem!_pos _ i (by omega), plus_get _ _ (by simp; omega) (by omega), hg i c,
      getElem!_pos _ i (by simp; omega), List.getElem_take, List.getElem_map, getElem!_pos t i hi]
  · rw [List.getElem_append_right (by omega), if_neg c, List.getElem_drop, List.getElem_map, getElem!_pos t i hi]
    congr 2; omega
/-- The first 1,536 words take A v, and the others stay. -/
@[step] theorem add_times_spec {A : Mat} (a : mldsa.ring.Matrix) (v : Array Mldsa.Poly 5#usize) (t : Slice U32) (ha : IsMatrix a A)
    (hv : AllRed v.val 5) (ht : 1536 ≤ t.val.length) (hr : Red t.val) :
    batch.add_times a v t ⦃ r => HoldsQ r.val (plus ((t.val.map res).take 1536) (times A (flat (vq v.val 5))) ++ (t.val.map res).drop 1536) ⦄ :=
  spec_mono (add_times_at a v t ha hv ht (At.of hr)) fun _ h => h.patched ht (by simp [times_length]) fun i hi => by
    rw [times_get _ _ (by simpa using hi), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, polysAt_flat]

theorem add_rounding_at {A : Mat} (a : mldsa.ring.Matrix) (g : Slice U8) (centres t : Slice U32) (c : ℕ → ℤ) {n : ℕ} {f : ℕ → Fq}
    (ha : IsMatrix a A) (hg : 1280 ≤ g.val.length) (hc : 1280 ≤ centres.val.length) (hcr : Red centres.val)
    (hcc : ∀ l < 1280, res centres.val[l]! = c l) (ht : 1536 ≤ n) (hr : At t.val n f) :
    batch.add_rounding a g centres t ⦃ r => At r.val n fun i =>
      if i < 1536 then f i + place (mulA A (byPlace 5 fun l => eighth * ((g.val[l]!).val : ℕ) + c l)) i else f i ⦄ := by
  unfold batch.add_rounding
  refine spec_bind (Pₘ := fun v : Array Mldsa.Poly 5#usize => ∀ l < 1280, wordAt v.val l < q ∧
    (wordAt v.val l : Fq) = eighth * ((g.val[l]!).val : ℕ) + c l) ?_ fun v h => ?_
  · unfold batch.add_rounding_loop
    refine index_loop _ (fun k (v : Array Mldsa.Poly 5#usize) => ∀ l < k, wordAt v.val l < q ∧
      (wordAt v.val l : Fq) = eighth * ((g.val[l]!).val : ℕ) + c l) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro l it it' x hl e h
      rw [nonce_val] at hl
      unfold batch.add_rounding_loop.body
      simp only [e, bind_tc_ok, lift]
      step as ⟨y, hy⟩
      have y1 : (UScalar.cast .U32 y).val = y.val := by simp
      refine spec_bind (Mldsa.mul_spec _ _ (by rw [y1]; exact y.hBounds.trans (by decide)) (by rw [eighth_val]; decide)) fun u ⟨u1, u2⟩ => ?_
      step as ⟨z, hz⟩
      have z1 : z = centres.val[l.val]! := by rw [hz, getElem!_pos]
      refine spec_bind (Mldsa.add_spec u z u1 (z1 ▸ red_get hcr _)) fun w ⟨w1, w2⟩ => ?_
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step as ⟨b, back, hb, hback⟩
      step as ⟨b', hb'⟩
      refine ⟨_, rfl, fun k hk => ?_⟩
      rw [wordAt_set (l := l.val) (by simpa using hl) hi hj hb hback hb']
      by_cases c' : k = l.val
      · rw [if_pos c', w2, u2, y1, eighth_val, ← eighth_eq, c', ← hcc _ hl, ← z1, hy, getElem!_pos g.val _ (by omega), mul_comm]
        exact ⟨w1, rfl⟩
      · rw [if_neg c']; exact h k (by omega)
    · intro it it' x e h
      unfold batch.add_rounding_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, nonce_val ▸ h⟩
  · have e : vq v.val 5 = byPlace 5 fun l => eighth * ((g.val[l]!).val : ℕ) + c l := by
      rw [vq_eq]; exact byPlace_congr fun l hl => (h l hl).2
    rw [← e]
    exact add_times_at a v t ha (allUnder_iff.2 ⟨v.property.ge, fun l hl => (h l hl).1⟩) ht hr
theorem rounding_length (A : Mat) (g : List ℕ) (c : ℕ → ℤ) : (rounding A g c).length = g.length / 1280 * 1536 := by
  rw [rounding, times_length, List.length_mapIdx]
theorem rounding_get (A : Mat) (g : List ℕ) (c : ℕ → ℤ) {i : ℕ} (h : i < g.length / 1280 * 1536) : (rounding A g c)[i]! =
    place (mulA A (byPlace 5 fun l => eighth * (g[1280 * (i / 1536) + l]! : ℕ) + c l)) (i % 1536) := by
  rw [rounding, times_get _ _ (by simpa using h), polysAt]
  refine congrArg (fun w => place (mulA A w) _) (byPlace_congr fun l hl => ?_)
  have : 1280 * (i / 1536) + l < g.length := by omega
  rw [getElem!_pos _ _ (by simpa using this), List.getElem_mapIdx, getElem!_pos g _ this, show (256 * 5 * (i / 1536) + l) % 1280 = l by omega]
@[step] theorem add_rounding_spec {A : Mat} (a : mldsa.ring.Matrix) (g : Slice U8) (centres t : Slice U32) (c : ℕ → ℤ) (ha : IsMatrix a A)
    (hg : 1280 ≤ g.val.length) (hc : 1280 ≤ centres.val.length) (hcr : Red centres.val) (hcc : ∀ l < 1280, res centres.val[l]! = c l)
    (ht : 1536 ≤ t.val.length) (hr : Red t.val) :
    batch.add_rounding a g centres t ⦃ r =>
      HoldsQ r.val (plus ((t.val.map res).take 1536) (rounding A ((nats g.val).take 1280) c) ++ (t.val.map res).drop 1536) ⦄ := by
  have hl : ((nats g.val).take 1280).length = 1280 := by simp; omega
  refine spec_mono (add_rounding_at a g centres t c ha hg hc hcr hcc ht (At.of hr)) fun _ h => h.patched ht (by rw [rounding_length, hl]) fun i hi => ?_
  rw [rounding_get _ _ _ (by rw [hl]; exact hi), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  refine congrArg (fun w => place (mulA A w) _) (byPlace_congr fun l hl' => ?_)
  rw [Nat.mul_zero, Nat.zero_add, getElem!_pos _ l (by omega), List.getElem_take, ← getElem!_pos _ l (by simp; omega), nats_get]

end Refine.NunatakCores.Prep
