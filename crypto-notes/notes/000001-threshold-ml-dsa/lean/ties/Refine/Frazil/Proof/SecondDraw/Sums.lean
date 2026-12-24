import Refine.Frazil.Proof.SecondDraw.Kernels
import Refine.Mldsa.Proof.Scalar
/-! # Points less masks, and replies plus masks -/
noncomputable section
namespace Refine.Frazil.Second
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.SeedEngine.Batch (bitK lanesOf)
open Refine.Mldsa (read)
open Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.Frazil.Sources (lend lendZ)
variable [X : Ext]

omit X in
theorem small32 (x : U64) (h : x.val < q) : (UScalar.cast .U32 x).val = x.val := by simp only [q] at h; scalar_tac
omit X in
theorem at_residues {M n i : ℕ} (f : ℕ → ZMod M) (h : i < n) : (residues n f)[i]! = (f i).val := by
  rw [getElem!_pos _ _ (by simpa [residues] using h)]; simp [residues]

theorem less_spec (x : Slice U32) (masks : Slice U64) (hx : Red x.val) (hm : ∀ m ∈ masks.val, m.val < q) (h : x.val.length ≤ masks.val.length) :
    fixed.less x masks ⦃ r => nats r.val = residues x.val.length fun i => ((nats x.val)[i]! - (nats masks.val)[i]! : Fq) ⦄ := by
  unfold fixed.less fixed.less_loop
  step as ⟨v, hv, lv⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = x.val.length ∧
    ∀ i < k, nth r.val i = ((nats x.val)[i]! - (nats masks.val)[i]! : Fq).val) _ _ _ _ (by simp) ⟨by simpa using lv, by simp⟩ ?_ ?_
  · rintro i it it' y hi nx ⟨l, p⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [fixed.less_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have lb := hm b (hb ▸ List.getElem_mem _)
    refine spec_bind (Refine.Mldsa.sub_spec a _ (hx a (ha ▸ List.getElem_mem _)) (by rwa [small32 b lb])) fun c hc => ?_
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, l], fun j hj => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega)]
    split
    · subst j
      rw [show (nats x.val)[i.val]! = a.val from ha ▸ nth_get hi, show (nats masks.val)[i.val]! = b.val from hb ▸ nth_get (by omega),
        ← small32 b lb, ← Nat.mod_eq_of_lt hc.1]
      exact val_of_cast hc.2
    · exact p j (by omega)
  · rintro it it' y nx ⟨l, p⟩
    simp only [fixed.less_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, nats_ext (by simp [residues, l]) fun i hi => by rw [at_residues _ (l ▸ hi), p i (by simpa [← l] using hi)]⟩

theorem put_sums_at (out x : Slice U32) (masks : Slice U64) (hx : Red x.val) (hm : ∀ i < x.val.length, nth masks.val i < q)
    (h : x.val.length ≤ masks.val.length) (ho : x.val.length ≤ out.val.length) : fixed.put_sums out x masks ⦃ r => r.val.length = out.val.length ∧
      ∀ i, nth r.val i = if i < x.val.length then ((nats masks.val)[i]! + (nats x.val)[i]! : Fq).val else nth out.val i ⦄ := by
  unfold fixed.put_sums fixed.put_sums_loop
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = out.val.length ∧
    ∀ i, nth r.val i = if i < k then ((nats masks.val)[i]! + (nats x.val)[i]! : Fq).val else nth out.val i) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' y hi nx ⟨l, p⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [fixed.put_sums_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨b, hb⟩
    step as ⟨a, ha⟩
    have eb : (nats masks.val)[i.val]! = b.val := hb ▸ nth_get (by omega)
    have lb : b.val < q := eb ▸ hm _ hi
    refine spec_bind (Refine.Mldsa.add_spec _ a (by rwa [small32 b lb]) (hx a (ha ▸ List.getElem_mem _))) fun c hc => ?_
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, l], fun j => ?_⟩
    rw [hs, Slice.set_val_eq, nth_set (by omega)]
    split
    · subst j
      rw [if_pos (Nat.lt_succ_self _), show (nats x.val)[i.val]! = a.val from ha ▸ nth_get hi, eb, ← small32 b lb, ← Nat.mod_eq_of_lt hc.1]
      exact val_of_cast hc.2
    · rw [p j]; exact if_congr (by omega) rfl rfl
  · rintro it it' y nx h
    simp only [fixed.put_sums_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

omit X in
theorem three_parts {l : List U32} {a : List ℕ} {f n : ℕ} {g : ℕ → Fq} (hl : l.length = a.length) (hn : f + n ≤ a.length)
    (h : ∀ i < a.length, nth l i = if f ≤ i ∧ i < f + n then (g (i - f)).val else a[i]!) :
    nats l = a.take f ++ residues n g ++ a.drop (f + n) := by
  have lr : (residues n g).length = n := by simp [residues]
  refine nats_ext (by simp [lr]; omega) fun i hi => ?_
  rw [h i (hl ▸ hi)]
  by_cases c1 : i < f
  · rw [if_neg (by omega), List.append_assoc, List.getElem!_append_left _ _ _ (by simp; omega)]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, c1]
  by_cases c2 : i < f + n
  · rw [if_pos (by omega), List.getElem!_append_left _ _ _ (by simp [lr]; omega), List.getElem!_append_right _ _ _ (by simp; omega),
      show i - (a.take f).length = i - f by simp; omega, at_residues _ (by omega)]
  · rw [if_neg (by omega), List.getElem!_append_right _ _ _ (by simp [lr]; omega), List.getElem!_drop]
    congr 1; simp [lr]; omega

omit X in
theorem moveSums_holds : MoveSums := by
  intro X x masks hx hm
  have lt : ∀ i < masks.val.length, nth masks.val i < q := fun i hi => by rw [nth_get hi]; exact hm _ (List.getElem_mem _)
  refine ⟨fun h => ⟨less_spec x masks hx hm h, fun out ho => spec_mono (put_sums_at out x masks hx (fun i hi => lt i (by omega)) h ho) fun r ⟨l, p⟩ => ?_⟩,
    fun lanes f h32 hf hv hl => ?_⟩
  · have := three_parts (l := r.val) (a := nats out.val) (f := 0) (n := x.val.length)
      (g := fun i => ((nats masks.val)[i]! + (nats x.val)[i]! : Fq)) (by simpa using l) (by simpa using ho) fun i _ => by simpa using p i
    simpa using this
  have big := usize_big
  unfold fixed.put_lanes fixed.put_lanes_loop
  refine spec_mono (Refine.SeedEngine.Proof.Gr.each_loop _ (fun s (v : alloc.vec.Vec U32) => nats v.val = (nats (lanes.val[s]!).val).take f.val ++
    residues x.val.length (fun i => ((nats masks.val)[1280 * (s + 1) + f.val + i]! + (nats x.val)[i]! : Fq)) ++
    (nats (lanes.val[s]!).val).drop (f.val + x.val.length)) _ lanes (by simp) ?_ ?_) fun r ⟨l, p, _⟩ => ?_
  · rintro s it it' y hs nx l e
    have hs : s.val < lanes.val.length := by simpa using hs
    have lv : (lanes.val[s.val]!).val.length = 1280 := hv _ (by rw [getElem!_pos lanes.val _ hs]; exact List.getElem_mem _)
    simp only [fixed.put_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, places_spec]
    step as ⟨v, back, ev, hback⟩
    have ev : v = lanes.val[s.val]! := by rw [← e, ev, getElem!_pos]
    refine spec_bind (from_mut v f (by rw [ev, lv]; omega)) fun ⟨s1, back1⟩ ⟨f1, f2⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e3 : i3.val = 1280 * (s.val + 1) + f.val := by rw [e3, e2, e1]
    step as ⟨s2, h2, l2⟩
    have l2 : s2.val.length = masks.val.length - i3.val := l2
    have l1 : s1.val.length = 1280 - f.val := by rw [f1, List.length_drop, ev, lv]
    refine spec_bind (put_sums_at s1 x s2 hx (fun i hi => by rw [h2, nth_drop]; exact lt _ (by omega)) (by omega) (by omega)) fun s3 ⟨l3, p3⟩ =>
      (spec_ok _).2 ⟨back1 s3, ?_, by rw [hback]⟩
    refine three_parts (by rw [f2, List.length_setSlice!, ev, nats_length]) (by rw [nats_length, lv]; omega) fun i hi => ?_
    rw [f2, nth_back (by rw [l3, l1, ev, lv]) (by rw [ev, lv]; omega)]
    split
    · rw [if_neg (by omega), ev]
    · rw [p3]
      by_cases c : i < f.val + x.val.length
      · rw [if_pos (by omega), if_pos (by omega), show (nats s2.val)[i - f.val]! = _ from h2 ▸ nth_drop _ _ _, e3]
      · rw [if_neg (by omega), if_neg (by omega), f1, nth_drop, ev, show f.val + (i - f.val) = i by omega]
  · rintro it it' y nx
    simp only [fixed.put_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · refine List.ext_getElem (by simp [l]) fun s h1 h2 => ?_
    have hs : s < lanes.val.length := by simpa using h2
    have := p s (by simpa using hs)
    rw [getElem!_pos r.val s (by omega), getElem!_pos lanes.val s hs] at this
    simpa using this

end Refine.Frazil.Second
