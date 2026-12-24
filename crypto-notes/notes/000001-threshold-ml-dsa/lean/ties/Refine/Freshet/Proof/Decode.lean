import Refine.Freshet.Proof.DecodePoints
/-! # decode.rs -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Polynomial ControlFlow
open Refine.RangeKeys (fq Red)
open Refine.RangeKeys (sidx vempty vpush add_q mul_q fq_get nats_get)
variable {s : Setting} {x : setting.Setting}

@[step] theorem evaluate_spec (p : Slice U32) (a : U32) (hp : Red p.val) (ha : a.val < q) :
    decode.evaluate p a ⦃ r => r.val < q ∧ (r.val : Fq) = (polyOf p.val).eval (a.val : Fq) ⦄ := by
  unfold decode.evaluate decode.evaluate_loop
  refine index_loop _ (fun i (y : U32) => y.val < q ∧ (polyOf p.val).eval (a.val : Fq) =
    ∑ j ∈ Finset.range (p.val.length - i), (p.val[j]!.val : Fq) * (a.val : Fq) ^ j + y.val * (a.val : Fq) ^ (p.val.length - i))
    _ _ _ _ (by simp) ⟨by decide, by simp [polyOf, eval_finsetSum]⟩ ?_ ?_
  · rintro i it it' y hi hn ⟨y1, y2⟩
    have hi : i.val < p.val.length := by simpa using hi
    unfold decode.evaluate_loop.body
    simp only [hn, bind_tc_ok]
    step with mul_q y a y1 ha as ⟨u, u1, u2⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have ek : k.val = p.val.length - (i.val + 1) := by scalar_tac
    step with sidx as ⟨v, hv⟩
    step with add_q u v u1 (hv ▸ hp.get _) as ⟨w, w1, w2⟩
    refine ⟨_, rfl, w1, ?_⟩
    rw [y2, ← ek, show p.val.length - i.val = k.val + 1 by omega, Finset.sum_range_succ, w2, u2, hv]
    ring
  · rintro it it' y hn ⟨y1, y2⟩
    unfold decode.evaluate_loop.body
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, y1, by rw [y2]; simp⟩

theorem Stage.sizes {n : ℕ} {high low earlier factor : Fq[X]} (h : Stage n high low earlier factor) :
    size low < size high ∧ size high ≤ n + 1 ∧ 0 < size factor ∧ size factor ≤ n + 1 := by
  have := size_lt.2 h.rises
  have := size_le_succ high
  have := size_le_succ factor
  have := h.sum
  exact ⟨size_lt.2 h.falls, by omega, by omega, by omega⟩

theorem Tight.getLast {l : List U32} (h : Tight l) : l.getLast? ≠ some 0#u32 := fun c => by
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 c
  have e := h.2
  have := size_le t
  rw [polyOf_zero, List.length_append, List.length_singleton] at e
  omega

theorem euclid_stops {b : ℕ} {high low earlier factor : Fq[X]} (h : 2 * low.natDegree ≤ b) :
    ∀ k, euclid b k high low earlier factor = (low, factor)
  | 0 => rfl
  | k + 1 => by rw [euclid, if_neg (by omega)]

theorem nearest_loop_spec (P : Slice U32) (d : Usize) (a b e f : alloc.vec.Vec U32) (hP : P.val.length ≤ 128) (hd : d.val ≤ 128)
    (ha : Tight a.val) (hb : Tight b.val) (he : Red e.val) (hf : Tight f.val)
    (h : Stage P.val.length (polyOf a.val) (polyOf b.val) (polyOf e.val) (polyOf f.val)) {k : ℕ} (hk : (polyOf b.val).natDegree ≤ k) :
    decode.nearest_loop P d a b e f ⦃ r => Tight r.1.val ∧ Tight r.2.val ∧ r.1.val.length ≤ 128 ∧ 0 < r.2.val.length ∧
      (polyOf r.1.val, polyOf r.2.val) =
        euclid (P.val.length + d.val) k (polyOf a.val) (polyOf b.val) (polyOf e.val) (polyOf f.val) ⦄ := by
  have big := usize_big
  unfold decode.nearest_loop
  generalize hr : euclid _ _ _ _ _ _ = goal
  refine loop.spec_decr_nat (fun t => t.2.1.val.length) (fun t => Tight t.1.val ∧ Tight t.2.1.val ∧ Red t.2.2.1.val ∧ Tight t.2.2.2.val ∧
    Stage P.val.length (polyOf t.1.val) (polyOf t.2.1.val) (polyOf t.2.2.1.val) (polyOf t.2.2.2.val) ∧
    ∃ k, (polyOf t.2.1.val).natDegree ≤ k ∧
      euclid (P.val.length + d.val) k (polyOf t.1.val) (polyOf t.2.1.val) (polyOf t.2.2.1.val) (polyOf t.2.2.2.val) = goal)
    _ _ (a, b, e, f) ?_ (by dsimp only; exact ⟨ha, hb, he, hf, h, k, hk, hr⟩)
  clear ha hb he hf h hk hr
  rintro ⟨a, b, e, f⟩ ⟨ha, hb, he, hf, h, k, hk, hr⟩
  dsimp only at ha hb he hf h hk hr ⊢
  obtain ⟨s1, s2, s3, s4⟩ := h.sizes
  rw [← ha.2] at s1 s2
  rw [← hb.2] at s1
  rw [← hf.2] at s3 s4
  unfold decode.nearest_loop.body
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨m, hm⟩
  split
  · have c : P.val.length + d.val + 2 < 2 * b.val.length := by scalar_tac
    have b0 := hb.ne_zero (by omega)
    have eb := hb.2.trans (size_of_ne b0)
    step with divide_spec a b.deref ha (by simpa using hb) (by simp; omega) (by omega) as ⟨u, a', u1, a1, u2, a2⟩
    rw [deref_val] at u2 a2
    have lu : u.val.length ≤ 130 := by rw [u1.2, u2, size_div b0, ← ha.2]; omega
    step with less_product_spec e.deref u.deref f.deref (by simpa using he) (by simpa using u1.1) (by simpa using hf.1)
      (by simp; omega) as ⟨z, z1, z2⟩
    simp only [deref_val] at z2
    have st := h.next b0
    rw [← u2, ← a2, ← z2] at st
    have lt := st.sizes.1
    rw [← a1.2, ← hb.2] at lt
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [euclid, if_pos (by omega), ← u2, ← a2, ← z2] at hr
    have := natDegree_mod_lt (polyOf a.val) (q := polyOf b.val) (by omega)
    exact ⟨hb, a1, hf.1, z1, st, ⟨k, by rw [a2]; omega, hr⟩, lt⟩
  · have c : 2 * b.val.length ≤ P.val.length + d.val + 2 := by scalar_tac
    have : 2 * (polyOf b.val).natDegree ≤ P.val.length + d.val := by
      by_cases z : polyOf b.val = 0
      · simp [z]
      · have := hb.2.trans (size_of_ne z); omega
    exact (WP.spec_ok _).2 ⟨hb, hf, by dsimp only; omega, s3, by rw [← hr, euclid_stops this]⟩

@[step] theorem nearest_spec (h : SettingIs x s) (P y : Slice U32) (d : Usize) (hn : (nats P.val).Nodup) (hP : nats P.val ⊆ s.parties)
    (hl : y.val.length = P.val.length) (hy : Red y.val) (hd : d.val ≤ s.n) :
    decode.nearest x P y d ⦃ r => r.map (polyOf ·.val) = nearest (nats P.val) (fq y.val) d.val ∧
      ∀ p ∈ r, Red p.val ∧ p.val.length ≤ d.val + 1 ∧ p.val.getLast? ≠ some 0#u32 ⦄ := by
  have big := usize_big
  have hs := h.ok.2
  have few : P.val.length ≤ s.n := by simpa [Setting.parties, nats] using (hn.subperm hP).length_le
  have ev : (fun k : ℕ => ((nats P.val)[k]! : Fq)) = wordAt P.val := funext fun k => by rw [nats_get, wordAt]
  have ey : (fun k : ℕ => (fq y.val)[k]!) = wordAt y.val := funext fun k => by rw [fq_get, wordAt]
  have el : (nats P.val).length = P.val.length := by simp [nats]
  have inj := points_injOn hn fun a ha => ⟨(mem_parties.1 (hP ha)).1, (mem_parties.1 (hP ha)).2.trans hs⟩
  rw [ev, el] at inj
  have st := start_stage inj (wordAt y.val)
  unfold decode.nearest nearest
  rw [vanishing_eq, ev, ey, el]
  step with vanishing_spec P (fun a ha => party_lt h (hP (List.mem_map.2 ⟨a, ha, rfl⟩))) (by omega) as ⟨a, a1, a2⟩
  step with interpolate_spec h P y hP hl hy (by omega) as ⟨b, b1, b2⟩
  step with vpush as ⟨f, f1, f2⟩
  have ef : polyOf f.val = 1 := by simp [f1, polyOf_one]
  rw [newton_eq _ inj] at b2
  rw [← a2, ← b2, ← ef, ← polyOf_nil] at st
  rw [← a2, ← b2]
  have top := st.sum
  step with nearest_loop_spec P d a b (alloc.vec.Vec.new U32) f (by omega) (by omega) a1 b1 (by simp)
    ⟨by simp [f1, Red], by rw [ef]; simp [f1, size]⟩ st (k := P.val.length) ((natDegree_le_natDegree st.falls.le).trans (by omega))
    as ⟨u, v, u1, v1, u2, v2, e⟩
  rw [ef] at e
  step with divide_spec u v.deref u1 (by simpa using v1) (by simpa using v2) (by omega) as ⟨z, w, z1, w1, z2, w2⟩
  rw [deref_val] at z2 w2
  have e' : euclid (P.val.length + d.val) P.val.length (polyOf a.val) (polyOf b.val) 0 1 = (polyOf u.val, polyOf v.val) := e.symm
  simp only [e', ← z2, ← w2, vempty, bind_tc_ok]
  have deg : z.val.length ≤ d.val + 1 ↔ (polyOf z.val).natDegree ≤ d.val := by
    by_cases c : polyOf z.val = 0
    · rw [z1.2, c]; simp
    · rw [z1.2, size_of_ne c]; omega
  by_cases c : w.val = []
  · rw [if_pos (by simp [c])]
    step as ⟨m, hm⟩
    split
    · have : z.val.length ≤ d.val + 1 := by scalar_tac
      exact (WP.spec_ok _).2 ⟨by simp [c, deg.1 this], fun p hp => by cases hp; exact ⟨z1.1, this, z1.getLast⟩⟩
    · have : ¬ z.val.length ≤ d.val + 1 := by scalar_tac
      exact (WP.spec_ok _).2 ⟨by simp [← deg, this], by simp⟩
  · rw [if_neg (by simp [c])]
    exact (WP.spec_ok _).2 ⟨by simp [w1.ne_zero (List.length_pos_iff.2 c)], by simp⟩

theorem decoder (s : Setting) : Decoder s := fun _ h =>
  ⟨evaluate_spec, fun P y d hn hP hl hy hd => nearest_spec h P y d hn hP hl hy hd⟩

end Refine.Freshet
