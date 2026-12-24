import Refine.MoulinMajorityFull.Proof.CircuitCalls
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Prog
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {pts : Bool → ℕ → Fp} {m : Prog} {n : ℕ} {x : Wv} {f : Ys → ℕ → Fp}

theorem fine_start (follows : Bool) (pts : Bool → ℕ → Fp) {signs : ℕ} {d : Bool → ℕ} (h : signs ≤ d false) :
    (start follows pts signs d).Fine pts := by
  refine ⟨Nat.lt_succ_self _, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun b => by cases b <;> simp [start, h], by simp [start], fun c hc => ?_,
    by simp [start], fun _ => rfl⟩
  simp only [start, List.mem_map, List.mem_range] at hc ⊢
  obtain ⟨k, hk, rfl⟩ := hc
  simp; omega
theorem Fine.testSquares (h : m.Fine pts) : m.testSquares.Fine pts := by
  unfold Prog.testSquares
  split
  · exact h
  · next e => exact { h with bare := fun e' => absurd e' e }
theorem rooted_squares (l : 0 < m.landed) (s : m.signs ≤ m.dealt false ∧ m.signs < 2 ^ 31) : m.testSquares.Rooted ∧
    (m.follows = false → ∀ i < m.signs, m.testSquares.sign pts i = (sqrtLow (m.values.getD i 0))⁻¹ * pts false i) := by
  unfold Prog.testSquares
  split
  · next e => exact ⟨⟨l, fun e' => by simp [e] at e', s⟩, fun e' => by simp [e] at e'⟩
  · exact ⟨⟨l, fun _ => by simp, s⟩, fun _ i hi => by simp [sign, hi]⟩
theorem take_calls (h : m.Fine pts) {b : Bool} (t : m.PreTake b n) : m.Grows (m.take b n).2 0 ∧ (m.take b n).2.Fine pts ∧
    (m.take b n).2.claims = m.claims ∧ (m.take b n).2.Has (m.take b n).1 n (fun _ => after (m.taken b) (pts b)) ∧
    ¬ (m.take b n).2.Waits (m.take b n).1 := by
  obtain ⟨g, f⟩ := take_spend h t
  have g' : m.Grows (m.take b n).2 0 := { Grows.refl m 0 with taken := g.taken, used := fun _ h => .inl h }
  obtain ⟨a, c⟩ := h.has_dealt b t
  exact ⟨g', { h with taken := f.taken, unused := fun c k h1 h2 => h.unused c k ((g.taken c).trans h1) h2 }, rfl, a.grows g', a.ready g' c⟩
theorem keep_adds (h : m.Fine pts) (v : List Fp) : Adds pts m (m.keep v).2 0 := by
  unfold keep
  split
  · exact h.adds 0
  · next e => exact ⟨{ Grows.refl m 0 with kept := List.prefix_append .. }, { h with bare := fun e' => absurd e' e }, rfl, rfl⟩
theorem tie_calls (h : m.Fine pts) (t : m.PreTake true n) (hx : m.Has x n f) :
    m.Grows (m.tie x).2 (2 * n) ∧ (m.tie x).2.Fine pts ∧ (m.tie x).1.2 = ((m.taken true, m.taken true + n), m.count, m.count + n) ∧
    (m.tie x).2.Has (m.tie x).1.1 n (fun ys => below n fun i => pts true (m.taken true + i) + ys (m.count + i)) ∧
    ∀ ys, Steps pts ys m (m.tie x).2 [maskedOpen true n [] (f ys)]
      [.done (below n fun i => pts true (m.taken true + i) + ys (m.count + i))] := by
  obtain rfl := hx.len
  obtain ⟨a, b, c, d, e⟩ := masked_calls (per := 0) (o := some x) h t (has_none m 0) (has_none m 0) hx
  exact ⟨a, b, c, d.congr fun _ _ hi => by simp [below, hi], fun ys => (e ys).masked (by simp [lanesOf])⟩
theorem concat_adds (h : m.Fine pts) (l : List Wv) : Adds pts m (m.concat l).2 (l.map (·.len)).sum := by
  refine (list_adds h (l.flatMap (·.all m.lists))).mono ?_
  simp [List.length_flatMap, Wv.all]
theorem concat_ready {l : List Wv} (h : ∀ v ∈ l, ¬ m.Waits v) : ¬ (m.concat l).2.Waits (m.concat l).1 :=
  list_ready fun w hw => let ⟨v, hv, e⟩ := List.mem_flatMap.1 hw; ready_all (h v hv) w e
end Refine.MoulinMajorityFull.Prog
