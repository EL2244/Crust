import Refine.Yedoma.Proof.Adders.Column
/-! # An addition in the clear -/
namespace Refine.Yedoma.Proof
open yedoma Reading Columns
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S}

theorem carried_succ (shape : ℕ → ℕ × ℕ) (width : ℕ) (top : gates.Top) (i : ℕ) : carried shape width top (i + 1) =
    (carries top (width - i) ((shape i).1 + (carried shape width top i).1 + ((carried shape width top i).2 / 2 + (shape i).2) % 2),
      (carried shape width top i).2 / 2 + (shape i).2) := by cases top <;> rfl
theorem carries_le (top : gates.Top) (left size : ℕ) : carries top left size ≤ size / 2 := by
  cases top <;> simp only [carries] <;> (repeat' split) <;> omega
theorem weight_live (x : List (Member W)) (l : ℕ) : V.weight ((Gates.live x).map .Is) l + Gates.ones x = V.weight x l := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have one : (1 : ZMod 2).val = 1 := rfl
    cases a <;> simp only [Gates.live, Gates.ones, List.filterMap_cons, List.countP_cons, List.map_cons, weight_cons, value_zero,
      value_one, value_is, ZMod.val_zero, one] at ih ⊢ <;> simp <;> omega
theorem of_live {x : List (Member W)} {a} (h : a ∈ (Gates.live x).map .Is) : a ∈ x ∧ IsVector a := by
  obtain ⟨w, m, rfl⟩ := List.mem_map.1 h
  obtain ⟨b, m, e⟩ := List.mem_filterMap.1 m
  cases b <;> cases e
  exact ⟨m, w, rfl⟩
theorem number_concat (x : List (Member W)) (a l) : V.number (x ++ [a]) l = V.number x l + 2 ^ x.length * (V.value a l).val := by
  simp [number, Nat.ofDigits_append]
theorem number_lt (x : List (Member W)) (l) : V.number x l < 2 ^ x.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := x.map fun a => (V.value a l).val) (by omega) fun d m => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 m
    exact ZMod.val_lt _
  simpa [number] using this
theorem weight_ones (k l : ℕ) : V.weight (.replicate k .One) l = k := by
  have one : (1 : ZMod 2).val = 1 := rfl
  simp [weight, one]

/-- An addition, with its price in units. -/
theorem add_units {n : ℕ} (C : Units G V n) (u : V.World) (columns : List (List (Member W))) (width : ℕ) (top : gates.Top) (m : ℕ) :
    let left := carried (shapeOf columns) width top
    m ≤ 100 → (∀ x ∈ columns, x.length ≤ m ∧ V.Fits u n x) →
    (top = .Whole → 0 < width → (shapeOf columns (width - 1)).1 + (left (width - 1)).1 + (left width).2 % 2 ≤ 2) →
    V.Gives (width * (38 * m + 29)) u (G.add columns width top) fun y u' =>
      y.1.length = width ∧ V.Fits u' n y.1 ∧ V.Fits u' n y.2 ∧
      (∀ i < width, 0 < (shapeOf columns i).1 + (left i).1 → IsVector y.1[i]!) ∧
      (∃ up, up.length = (left width).1 ∧ (∀ a ∈ up, IsVector a) ∧ y.2 = up ++ .replicate ((left width).2 / 2) .One) ∧
      V.Each u' n fun l => V.number y.1 l = V.total columns width l % 2 ^ width ∧
        (top = .Spilled → V.number y.1 l + 2 ^ width * V.weight y.2 l = V.total columns width l) := by
  intro left hm hc hw
  have col (i : ℕ) : (columns.getD i []).length ≤ m ∧ V.Fits u n (columns.getD i []) := by
    by_cases h : i < columns.length
    · rw [List.getD_eq_getElem _ _ h]; exact hc _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  unfold Gates.add
  refine C.bind (C.foldlM (k := 38 * m + 29) (fun i (y : List (Member W) × List (Member W) × ℕ) u' =>
    y.1.length = i ∧ V.Fits u' n y.1 ∧ V.Fits u' n y.2.1 ∧ (∀ a ∈ y.2.1, IsVector a) ∧ y.2.1.length = (left i).1 ∧ y.2.2 = (left i).2 ∧
    y.2.1.length ≤ m ∧ (∀ j < i, 0 < (shapeOf columns j).1 + (left j).1 → IsVector y.1[j]!) ∧
    V.Each u' n fun l => V.number y.1 l + 2 ^ i * (V.weight y.2.1 l + y.2.2 / 2) ≡ V.total columns i l [MOD 2 ^ width] ∧
      (top = .Spilled → V.number y.1 l + 2 ^ i * (V.weight y.2.1 l + y.2.2 / 2) = V.total columns i l))
    ⟨rfl, by simp, by simp, by simp, rfl, rfl, by simp, by simp, fun _ l _ => by simp [number, weight, total, Nat.ModEq]⟩ ?_) (by simp) ?_
  · rintro i hi ⟨out, up, count⟩ u1 a1 ⟨n1, g1, g2, m1, n2, n3, n4, m2, e⟩
    simp only [List.length_range] at hi
    simp only [List.getElem_range] at n1 g1 g2 m1 n2 n3 n4 m2 e ⊢
    obtain ⟨c1, c2⟩ := col i
    generalize hx : columns.getD i [] = x at c1 c2
    have sh : shapeOf columns i = ((Gates.live x).length, Gates.ones x) := by rw [← hx]; rfl
    have ll : (Gates.live x).length ≤ m := (List.length_filterMap_le ..).trans c1
    have nx := carried_succ (shapeOf columns) width top i
    change left (i + 1) = (carries top (width - i) (_ + (left i).1 + ((left i).2 / 2 + _) % 2), (left i).2 / 2 + _) at nx
    rw [sh, ← n2, ← n3] at nx
    generalize hk : count / 2 + Gates.ones x = k at nx
    have tn : (decide (k % 2 = 1)).toNat = k % 2 := by rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [e]
    have ln : ((Gates.live x).map gates.Bit.Is ++ up).length = (Gates.live x).length + up.length := by simp
    refine C.bind (column_holds C (n := n) _ (decide (k % 2 = 1)) (width - i) top (by omega) (fun t h => ?_)
      (fits_append.2 ⟨(a1.fits c2).sub fun _ m => (of_live m).1, g2⟩) fun a m => ?_) (by omega) ?_
    · have := hw t (by omega)
      rw [show width - 1 = i by omega, sh, ← n2, show width = i + 1 by omega] at this
      have k' : (left width).2 = k := by rw [show left width = left (i + 1) by congr 1; omega, nx]
      rw [show width = i + 1 by omega] at k'
      rw [ln, tn]; dsimp only at this; omega
    · rcases List.mem_append.1 m with m | m
      exacts [(of_live m).2, m1 a m]
    rintro ⟨d, c⟩ u2 a2 ⟨o1, o2, o3, o4, o5, o6⟩
    rw [ln, tn] at o4
    have le := carries_le top (width - i) ((Gates.live x).length + up.length + k % 2)
    dsimp only at o1 o2 o3 o4 o5 o6
    refine C.pure ⟨by simp [n1], fits_append.2 ⟨a2.fits g1, o1⟩, o2, o3, by rw [nx]; exact o4, by rw [nx], by dsimp only; omega,
      fun j hj p => ?_, fun ag l hl => ?_⟩
    · dsimp only
      by_cases q : j < i
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos out j (by omega)]
        exact m2 j q p
      · have ej : j = i := by omega
        rw [ej, sh, ← n2] at p
        rw [ej, ← n1]
        simpa using o5 (by intro h; rw [h, List.length_nil] at ln; dsimp only at p; omega)
    · obtain ⟨e1, e2⟩ := e (a2.agrees ag) l hl
      obtain ⟨e3, e4⟩ := o6 ag l hl
      have w := weight_live (V := V) x l
      rw [weight_append, tn] at e3 e4
      have tot : V.total columns (i + 1) l = V.total columns i l + 2 ^ i * V.weight x l := by
        rw [total, Finset.sum_range_succ, hx]; rfl
      have new : V.number (out ++ [d]) l + 2 ^ (i + 1) * (V.weight c l + k / 2) =
          V.number out l + 2 ^ i * (2 * (k / 2)) + 2 ^ i * ((V.value d l).val + 2 * V.weight c l) := by
        rw [number_concat, n1]; ring
      have old : V.number out l + 2 ^ i * (2 * (k / 2)) + 2 ^ i * (V.weight ((Gates.live x).map .Is) l + V.weight up l + k % 2) =
          V.number out l + 2 ^ i * (V.weight up l + count / 2) + 2 ^ i * V.weight x l := by
        rw [add_assoc (V.number out l), add_assoc (V.number out l), ← mul_add, ← mul_add]; congr 2; omega
      dsimp only
      rw [new, tot]
      refine ⟨?_, fun t => by rw [e4 t, old, e2 t]⟩
      have := e3.mul_left' (c := 2 ^ i)
      rw [← pow_add, show i + (width - i) = width by omega] at this
      exact ((this.add_left _).trans (by rw [old])).trans (e1.add_right _)
  · rintro ⟨out, up, count⟩ u1 - ⟨n1, g1, g2, m1, n2, n3, -, m2, e⟩
    simp only [List.length_range] at n1 g1 g2 m1 n2 n3 m2 e ⊢
    refine C.pure ⟨n1, g1, fits_append.2 ⟨g2, by simp [Fits]⟩, m2, ⟨up, n2, m1, by rw [n3]⟩, fun ag l hl => ?_⟩
    obtain ⟨e1, e2⟩ := e ag l hl
    have lt := number_lt (V := V) out l
    rw [n1] at lt
    refine ⟨?_, fun t => by rw [weight_append, weight_ones]; exact e2 t⟩
    rw [← e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

theorem add_holds : AddHolds := fun _ _ _ _ _ C u n columns width top m hm hc hw =>
  (add_units (C.units n) u columns width top m hm hc hw).lift (by
    have := Nat.mul_le_mul_left width (show 38 * m + 29 ≤ 16 * (3 * m + 2) by omega)
    rw [Nat.mul_left_comm] at this
    omega)

end Refine.Yedoma.Proof
