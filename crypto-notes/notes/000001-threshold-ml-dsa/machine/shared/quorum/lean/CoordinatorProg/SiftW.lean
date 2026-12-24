import MoulinProg.LPolyA
import Moulin.Enc
/-! The algebra of the method of Welch and Berlekamp. -/
namespace Threshold.JPf
open MM Threshold.Moulin Classical
variable {F : Type} [Lean.Grind.Field F] {d k e f : Nat} {X Y : Nat → F} {N W N' W' g : F → F}
theorem poly_mul {a b : Nat} (h : IsPoly (a + 1) g) (h' : IsPoly b W) {c : Nat} (hc : b ≠ 0 → a + b ≤ c) : IsPoly c fun z => g z * W z := by
  cases b with
  | zero => exact (IsPoly.zero c).congr fun z => by rw [h'.eq_zero z]; grind
  | succ b => exact (h.mul h').mono (hc nofun)
theorem poly_root {b : Nat} {a : F} (h : IsPoly b W) (h0 : W a = 0) : ∃ V, IsPoly (b - 1) V ∧ ∀ z, W z = (z - a) * V z := by
  obtain ⟨cs, l, v⟩ := h
  refine ⟨_, (IsPoly.of_list (pdiv cs a)).mono (by rw [length_pdiv]; omega), fun z => ?_⟩
  have := peval_pdiv cs a z
  rw [← v a, h0, ← v z] at this; grind
/-- Two independent pairs (N, W) with N = Y W at the first k points, and the bounds e and f on their degrees. -/
structure Two (d k : Nat) (X Y : Nat → F) (N W N' W' : F → F) (e f : Nat) : Prop where
  one : IsPoly (e + 1) N ∧ IsPoly (e + 1 - d) W
  two : IsPoly (f + 1) N' ∧ IsPoly (f + 1 - d) W'
  on : ∀ i, i < k → N (X i) = Y i * W (X i) ∧ N' (X i) = Y i * W' (X i)
  det : ∀ z, (∀ i, i < k → z ≠ X i) → N z * W' z - N' z * W z ≠ 0
  sum : e + f = k + d
theorem Two.init : Two d 0 X Y (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 d :=
  ⟨⟨.const .., .zero _⟩, ⟨.zero _, (IsPoly.const 0 1).mono (by omega)⟩, nofun, fun _ _ z => Lean.Grind.Field.zero_ne_one (α := F) (by grind), rfl⟩
theorem Two.symm (h : Two d k X Y N W N' W' e f) : Two d k X Y N' W' N W f e :=
  ⟨h.two, h.one, fun i hi => (h.on i hi).symm, fun z a b => h.det z a (by grind), by have := h.sum; omega⟩
theorem Two.step (h : Two d k X Y N W N' W' e f) {r r' : F} (hr : r = N (X k) - Y k * W (X k)) (hr' : r' = N' (X k) - Y k * W' (X k))
    (h0 : r ≠ 0) (hc : r' = 0 ∨ e ≤ f) : Two d (k + 1) X Y (fun z => (z - X k) * N z) (fun z => (z - X k) * W z)
      (fun z => r * N' z - r' * N z) (fun z => r * W' z - r' * W z) (e + 1) f := by
  have l : IsPoly (1 + 1) fun z : F => z - X k := IsPoly.id.sub (.const ..)
  refine ⟨⟨poly_mul l h.one.1 fun _ => by omega, poly_mul l h.one.2 fun _ => by omega⟩, ?_, fun i hi => ?_, fun z a b => ?_, by have := h.sum; omega⟩
  · rcases hc with c | c
    · exact ⟨(h.two.1.smul r).congr fun z => by rw [c]; grind, (h.two.2.smul r).congr fun z => by rw [c]; grind⟩
    · exact ⟨(h.two.1.smul r).sub ((h.one.1.mono (by omega)).smul r'), (h.two.2.smul r).sub ((h.one.2.mono (by omega)).smul r')⟩
  · by_cases c : i = k
    · subst c; constructor <;> grind
    · obtain ⟨a, b⟩ := h.on i (by omega)
      constructor <;> grind
  · have u := h.det z fun i hi => a i (by omega)
    have v := a k (by omega)
    have : (z - X k) * (r * (N z * W' z - N' z * W z)) = 0 := by grind
    grind
theorem two_end {pt y : Place → F} {G : List Place} (hG : Distinct pt G) (h0 : ∀ i ∈ G, pt i ≠ 0)
    (h : Two d G.length (fun k => pt G[k]!) (fun k => y G[k]!) N W N' W' e f) (le : e ≤ f) (hg : IsPoly (d + 1) g) {q : Place → Bool}
    (hq : ∀ i, q i = true → y i = g (pt i)) (hc : G.length + d < 2 * (G.filter q).length) : ∀ i ∈ G, (W (pt i) ≠ 0 ↔ y i = g (pt i)) := by
  have s := h.sum
  have on : ∀ i ∈ G, N (pt i) = y i * W (pt i) ∧ N' (pt i) = y i * W' (pt i) := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    have := h.on k hk
    rwa [getElem!_pos G k hk] at this
  have det := h.det 0 fun i hi z => h0 _ (lp_pos_mem hi) z.symm
  have eN : ∀ z, N z = g z * W z := h.one.1.eq_of_pts (poly_mul hg h.one.2 fun _ => by omega) (hG.filter q) (by omega) fun i hi => by
    rw [(on i (List.mem_filter.1 hi).1).1, hq i (List.mem_filter.1 hi).2]
  have to : ∀ i ∈ G, W (pt i) ≠ 0 → y i = g (pt i) := fun i hi z => by
    have a := (on i hi).1
    rw [eN] at a; grind
  refine fun i hi => ⟨to i hi, fun a z => ?_⟩
  obtain ⟨V, v1, v2⟩ := poly_root h.one.2 z
  have Q : IsPoly (f + 1) fun z => g z * W' z - N' z := (poly_mul hg h.two.2 fun _ => by omega).sub h.two.1
  have b := (poly_mul Q v1 (c := G.length) fun _ => by omega).eq_zero_of_pts hG (Nat.le_refl _) (fun j hj => by
    by_cases c : y j = g (pt j)
    · have := (on j hj).2; grind
    · have n : pt j ≠ pt i := fun u => c (hG.inj j hj i hi u ▸ a)
      have u := v2 (pt j)
      rw [Classical.byContradiction fun u => c (to j hj u)] at u
      have : V (pt j) = 0 := by grind
      grind) 0
  rw [eN, v2] at det
  grind
end Threshold.JPf
