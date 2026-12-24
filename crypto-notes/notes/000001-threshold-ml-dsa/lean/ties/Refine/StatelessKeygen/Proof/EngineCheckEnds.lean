import Refine.StatelessKeygen.Proof.EngineCheckFit
import Refine.StatelessKeygen.Proof.EngineProofBase
import Refine.StatelessKeygen.Proof.WriteBase
/-! # Ends on the fitted line -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Check

theorem line_slice (a b : ℕ) (u v : List U32) (x : Fq) (m n : ℕ) :
    line a (vals (u.slice m n)) b (vals (v.slice m n)) x = ((line a (vals u) b (vals v) x).drop m).take (n - m) := by
  simp only [line, vals, List.slice, List.map_take, List.map_drop, List.take_zipWith, List.drop_zipWith]
theorem Low.slice {u : List U32} (h : Low u) (m n : ℕ) : Low (u.slice m n) :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
theorem meets_spec (pair : Std.Array Usize 2#usize) (a b : Usize) (u v : Slice U32) (k h : Usize) (ep : pair.val = [a, b])
    (ha : a.val < 4) (hb : b.val < 4) (hh : h.val < 4) (hk : k.val < 4) (lu : 48 * (k.val + 1) ≤ u.val.length)
    (lv : v.val.length = u.val.length) (hu : Low u.val) (hv : Low v.val) :
    engine.meets pair u v k h ⦃ r => r = true ↔ EndsMeet a.val (vals u.val) b.val (vals v.val) h.val k.val ⦄ := by
  have big := usize_big
  unfold engine.meets
  step as ⟨c1, e1⟩
  step as ⟨lo, elo⟩
  step as ⟨c2, e2⟩
  step as ⟨i2, ei2⟩
  step as ⟨c3, e3⟩
  step as ⟨hi, ehi⟩
  have elo : lo.val = 48 * k.val := by rw [elo, e1]
  have ehi : hi.val = 48 * k.val + 48 := by rw [ehi, ei2, e2, e3]
  step as ⟨s, es⟩
  step as ⟨s1, es1, l1⟩
  step as ⟨s2, es2, l2⟩
  step as ⟨t, et⟩
  step as ⟨x, lx, ex⟩
  step with interpolate_two s t x a b s1 s2 (by rw [es]; simpa using ep) (by rw [et]; rfl) ha hb (es1 ▸ hu.slice _ _)
    (es2 ▸ hv.slice _ _) lx as ⟨y, ly, ey, ny⟩
  have ny : y.val.length = 48 := by simp only [Slice.length] at l1 l2; omega
  step as ⟨w, ew, lw⟩
  have nw : w.val.length = 3 := by simpa [ny] using congrArg List.length ew
  have at' (j : ℕ) (hj : j < 3) : elem (w.val[j]'(by omega)) =
      element ((line a.val (vals u.val) b.val (vals v.val) (point h.val))[·]!) (3 * k.val + j) := by
    have := congrArg (·[j]?) ew
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show j < w.val.length by omega), Option.map_some, ny, first,
      List.getElem?_range (show j < 48 / 16 by omega), Option.some.injEq] at this
    rw [this, ey, es1, es2, line_slice, ex, elo, ehi]
    refine K.mk_congr fun i hi => ?_
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    congr 2; omega
  step as ⟨f0, ef0⟩
  step as ⟨f1, ef1⟩
  step with fq_mul_spec f0 f1 (lw _ (ef0 ▸ List.getElem_mem _)) (lw _ (ef1 ▸ List.getElem_mem _)) as ⟨f2, lf2, ef2⟩
  step as ⟨f3, ef3⟩
  step with fq_eq_spec f2 f3 lf2 (lw _ (ef3 ▸ List.getElem_mem _)) as ⟨r, er⟩
  rw [er, ef2, ef0, ef1, ef3]
  have a0 := at' 0 (by omega); have a1 := at' 1 (by omega); have a2 := at' 2 (by omega)
  simp only [Nat.add_zero] at a0
  exact Iff.of_eq (congrArg₂ Eq (congrArg₂ (· * ·) a0 a1) a2)
theorem failed_on_spec (pv : Slice Usize) (pair : Std.Array Usize 2#usize) (a b : Usize) (u v : Slice U32)
    (ep : pair.val = [a, b]) (ha : a.val < 4) (hb : b.val < 4) (h4 : ∀ h ∈ pv.val, h.val < 4) (hu : Low u.val) (hv : Low v.val) :
    engine.failed_on pv pair u v ⦃ r => r.map (nats ·.val) =
      (if pv.val.length ≤ 4 ∧ u.val.length = 48 * pv.val.length ∧ v.val.length = u.val.length then
        some (((nats pv.val).zipIdx.filter fun h => ¬ EndsMeet a.val (vals u.val) b.val (vals v.val) h.1 h.2).map (·.1))
      else none) ∧ ∀ l ∈ r, l.val.length ≤ 4 ∧ ∀ h ∈ l.val, h.val < 4 ⦄ := by
  have p4 := parties
  have big := usize_big
  unfold engine.failed_on
  refine choose (fun c => (spec_ok _).2 ⟨by rw [if_neg (by scalar_tac)]; rfl, by simp⟩) fun c => ?_
  have l4 : pv.val.length ≤ 4 := by scalar_tac
  step as ⟨e48, he⟩
  step as ⟨n, hn⟩
  refine choose (fun d => (spec_ok _).2 ⟨by rw [if_neg (by scalar_tac)]; rfl, by simp⟩) fun d => ?_
  refine choose (fun f => (spec_ok _).2 ⟨by rw [if_neg (by scalar_tac)]; rfl, by simp⟩) fun f => ?_
  have lu : u.val.length = 48 * pv.val.length := by scalar_tac
  have lv : v.val.length = u.val.length := by scalar_tac
  have : engine.failed_on_loop ⟨0#usize, pv.len⟩ pv pair u v (alloc.vec.Vec.new Usize) ⦃ o => nats o.val =
      ((nats pv.val).zipIdx.filter fun h => ¬ EndsMeet a.val (vals u.val) b.val (vals v.val) h.1 h.2).map (·.1) ∧
      o.val.length ≤ 4 ∧ ∀ h ∈ o.val, h.val < 4 ⦄ := by
    unfold engine.failed_on_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = ((nats (pv.val.take k)).zipIdx.filter fun h =>
      ¬ EndsMeet a.val (vals u.val) b.val (vals v.val) h.1 h.2).map (·.1) ∧ o.val.length ≤ k ∧ ∀ h ∈ o.val, h.val < 4)
      _ _ _ _ (by simp) ⟨by simp [nats], by simp, by simp⟩ ?_ ?_
    · rintro k it it' o hk e ⟨h1, h2, h3⟩
      have hk : k.val < pv.val.length := by simpa using hk
      simp only [engine.failed_on_loop.body, e, bind_tc_ok]
      step as ⟨h, eh⟩
      have mh := h4 h (eh ▸ List.getElem_mem hk)
      step with meets_spec pair a b u v k h ep ha hb mh (by omega) (by omega) lv hu hv as ⟨m, em⟩
      have next : (nats (pv.val.take (k.val + 1))).zipIdx = (nats (pv.val.take k.val)).zipIdx ++ [(h.val, k.val)] := by
        rw [take_next _ hk, nats_append, List.zipIdx_append, ← eh]; simp [nats]; omega
      refine choose (fun c => (spec_ok _).2 ⟨_, rfl, ?_, by omega, h3⟩) fun c => ?_
      · rw [next, List.filter_append, List.filter_singleton, h1]; simp [em.1 c]
      step as ⟨h', eh'⟩
      step as ⟨o', eo⟩
      refine ⟨_, rfl, ?_, by rw [eo]; simp; omega, fun x hx => ?_⟩
      · rw [next, List.filter_append, List.filter_singleton, eo, nats_append, h1, eh', ← eh]; simp [mt em.2 c, nats]
      · rw [eo, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        exacts [h3 x hx, eh' ▸ eh ▸ mh]
    · rintro it it' o e ⟨h1, h2, h3⟩
      simp only [engine.failed_on_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simp at h2; omega, h3⟩
  step with this as ⟨o, h1, h2, h3⟩
  exact ⟨by rw [if_pos ⟨l4, lu, lv⟩, ← h1]; rfl, by rintro _ ⟨⟩; exact ⟨h2, h3⟩⟩

end Refine.StatelessKeygen
