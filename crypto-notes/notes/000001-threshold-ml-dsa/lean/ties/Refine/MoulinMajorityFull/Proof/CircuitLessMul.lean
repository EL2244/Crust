import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Program
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Moulin.Fp} {c : Program} {m : Prog}

theorem multiply_spec (h : Is c m) (f : m.Fine pts) {z : List (ℕ × ℕ)} (xs ys : alloc.vec.Vec U32)
    (hx : nats xs.val = z.map (·.1)) (hy : nats ys.val = z.map (·.2))
    (free : ∀ y ∈ z, (y.1 < m.wires ∧ m.wait y.1 = false) ∧ y.2 < m.wires ∧ m.wait y.2 = false)
    (t : m.PreTake false z.length) (fit : m.Fits (4 * z.length)) (hc : m.Spare z.length) :
    ∃ x1 c1 y1 c2 w c3, c.list xs.deref = ok (x1, c1) ∧ c1.list ys.deref = ok (y1, c2) ∧ c2.times x1 y1 = ok (w, c3) ∧
      Is c3 (m.multiply z).2 ∧ Ext c c3 ∧ wv w = Wv.run (m.multiply z).1 z.length := by
  have ex : xs.deref.val.map (·.val) = z.map (·.1) := (congrArg _ (deref_val xs)).trans hx
  have ey : ys.deref.val.map (·.val) = z.map (·.2) := (congrArg _ (deref_val ys)).trans hy
  obtain ⟨f1, f2⟩ := fit
  obtain ⟨⟨x1, c1⟩, e1, i1, w1, t1⟩ := spec_imp_exists (list_spec h xs.deref (by rw [ex]; simp only [PreList, List.length_map]; omega))
  rw [ex] at i1 w1
  obtain ⟨⟨y1, c2⟩, e2, i2, w2, t2⟩ := spec_imp_exists (list_spec i1 ys.deref (by
    rw [ey]; simp only [PreList, list, List.length_map, List.length_append]; omega))
  rw [ey] at i2 w2
  have a1 := list_adds f (z.map (·.1))
  have a2 := list_adds a1.fine (z.map (·.2))
  have hx' : (m.list (z.map (·.1))).2.Has _ z.length fun ys i => m.val ys (z.getD i 0).1 :=
    list_has (by simp) fun i hi => by simpa [Val, hi] using (free _ (List.getElem_mem hi)).1.1
  have hy' : ((m.list (z.map (·.1))).2.list (z.map (·.2))).2.Has _ z.length fun ys i => m.val ys (z.getD i 0).2 :=
    list_has (by simp) fun i hi => by simpa [Val, hi, list] using (free _ (List.getElem_mem hi)).2.1
  have rx : ¬ (m.list (z.map (·.1))).2.Waits (m.list (z.map (·.1))).1 := list_ready fun w hw => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw; exact (free y hy).1.2
  have ry : ¬ ((m.list (z.map (·.1))).2.list (z.map (·.2))).2.Waits ((m.list (z.map (·.1))).2.list (z.map (·.2))).1 :=
    list_ready fun w hw => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw; exact (free y hy).2.2
  have t' : ((m.list (z.map (·.1))).2.list (z.map (·.2))).2.PreTake false (m.list (z.map (·.1))).1.len := by rw [hx'.len]; exact t
  obtain ⟨⟨w, c3⟩, e3, i3, w3, t3⟩ := spec_imp_exists (times_spec i2 (w1.ext t2) w2 t' (fresh a2.fine t') (hx'.len.trans hy'.len.symm)
    ⟨(hx'.grows a2.grows).made, hy'.made, (none_ready _).1, hx'.ready a2.grows rx, ry, (none_ready _).2⟩
    (by rw [hx'.len]; show m.wires + _ < _; omega) (by have := hc.1; show m.count < _; omega)
    (by rw [hx'.len]; exact ⟨by have := hc.1; show m.count + _ < _; omega, hc.2⟩))
  refine ⟨x1, c1, y1, c2, w, c3, e1, e2, e3, i3, (t1.trans t2).trans t3, ?_⟩
  rw [← w3.1, times_base, hx'.len]; rfl
end Refine.MoulinMajorityFull.Circ
