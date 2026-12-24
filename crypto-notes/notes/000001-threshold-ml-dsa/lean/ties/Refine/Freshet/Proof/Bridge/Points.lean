import Refine.Freshet.Statement.Prepare.Bridge
import Refine.Freshet.Proof.Base
import Refine.RangeKeys.Proof.Game.Dealing
/-! # The bases of a dealer and the polynomials through them -/
noncomputable section
namespace Refine.Freshet.Prepare.Sharing
open Common Rust Classical Spec Polynomial _root_.Freshet Finset
open Refine.RangeKeys (interpolant get_inj list_ext! range_map_get cut_get append_get! take_get! drop_get! cast_inj q_val
  lagrange_length cut_length)
open Refine.RangeKeys.Bridge (blend_get blend_length small_nodup points_get ofFn_get)
open Refine.RangeKeys.Spec (Vals cut inner lagrange points blend)
variable {g : Group} {s : Setting}

theorem followers_facts (hs : g.s.Ok) (i : ℕ) :
    (g.followers i).length = g.s.f ∧ (g.followers i).Nodup ∧ ∀ x ∈ g.followers i, 1 ≤ x ∧ x ≤ g.s.n := by
  obtain ⟨a, b, c, d, -⟩ := hs.sizes
  refine ⟨by simp [Group.followers], List.nodup_range.map_on fun x hx y hy e => ?_, fun x hx => ?_⟩
  · have hx := List.mem_range.1 hx; have hy := List.mem_range.1 hy
    have := Nat.ModEq.add_left_cancel' i (Nat.succ_injective e : (i + x) % g.s.n = (i + y) % g.s.n)
    exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have := Nat.mod_lt (i + j) (show 0 < g.s.n by omega); omega
theorem streams_iff (hs : g.s.Ok) {i m : ℕ} (hi : i ∈ g.s.parties) (hm : m ∈ g.s.parties) :
    g.Streams i m ↔ ∃ j < g.s.f, (i + j) % g.s.n + 1 = m := by
  obtain ⟨a, b, c, d, -⟩ := hs.sizes
  rw [mem_parties] at hi hm
  have md : ∀ x, x < 2 * g.s.n → x % g.s.n = if x < g.s.n then x else x - g.s.n := fun x hx => by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Group.Streams
  rw [md _ (by omega)]
  constructor
  · intro h
    refine ⟨(if m + g.s.n - i < g.s.n then m + g.s.n - i else m + g.s.n - i - g.s.n) - 1, by omega, ?_⟩
    rw [md _ (by split <;> omega)]; split_ifs at h ⊢ <;> omega
  · rintro ⟨j, hj, e⟩
    rw [md _ (by omega)] at e; split_ifs at e ⊢ <;> omega
theorem zero_nodup {S : List ℕ} (hd : S.Nodup) (h : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 128) : ((0 : Fq) :: points S).Nodup := by
  have := small_nodup (S := 0 :: S) (List.nodup_cons.2 ⟨fun c => by have := h 0 c; omega, hd⟩) fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact (h x hx).2
  simpa [points] using this
theorem slots_nodup (hs : s.Ok) {S : List ℕ} (hd : S.Nodup) (h : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 128) : (slotPoints s ++ points S).Nodup := by
  obtain ⟨-, -, -, -, -, -, k, -⟩ := hs.sizes
  refine List.nodup_append.2 ⟨List.nodup_range.map_on fun x hx y hy e => ?_, small_nodup hd fun x hx => (h x hx).2, ?_⟩
  · have hx := List.mem_range.1 hx; have hy := List.mem_range.1 hy
    have := (cast_inj (by rw [q_val]; omega) (by rw [q_val]; omega)).1 (neg_inj.1 e)
    omega
  · intro a ha b hb e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have hu := List.mem_range.1 hu; have := h x hx
    have z : ((u + 1 + x : ℕ) : Fq) = (0 : ℕ) := by rw [Nat.cast_add, ← e, slot, add_neg_cancel, Nat.cast_zero]
    have := (cast_inj (by rw [q_val]; omega) (by rw [q_val]; omega)).1 z
    omega
theorem slotPoints_length (s : Setting) : (slotPoints s).length = s.slots := by simp [slotPoints]
theorem points_length (S : List ℕ) : (points S).length = S.length := List.length_map _
theorem lowBase_facts (hs : g.s.Ok) (i : ℕ) : (g.lowBase i).Nodup ∧ (g.lowBase i).length = g.s.f + 1 := by
  obtain ⟨a, b, c⟩ := followers_facts hs i
  exact ⟨zero_nodup b fun x hx => ⟨(c x hx).1, (c x hx).2.trans hs.2⟩, by rw [Group.lowBase, List.length_cons, points_length, a]⟩
theorem highBase_facts (hs : g.s.Ok) (i : ℕ) : (g.highBase i).Nodup ∧ (g.highBase i).length = g.s.degree + 1 := by
  obtain ⟨a, b, c⟩ := followers_facts hs i
  obtain ⟨-, -, -, -, -, -, -, -, k, -⟩ := hs.sizes
  exact ⟨slots_nodup hs b fun x hx => ⟨(c x hx).1, (c x hx).2.trans hs.2⟩,
    by rw [Group.highBase, List.length_append, points_length, a, slotPoints_length]; omega⟩

/-- The polynomial through the values of the rows at one place. -/
theorem blend_poly {base : Vals} (hd : base.Nodup) {n : ℕ} (hn : base.length = n + 1) (rows : List Vals) (m : ℕ) :
    ∃ L : Fq[X], L.natDegree ≤ n ∧ (∀ j < n + 1, L.eval base[j]! = (rows[j]!)[m]!) ∧
      ∀ z a k len, k < len → a + k = m → (blend rows (lagrange base z) a len)[k]! = L.eval z := by
  obtain ⟨L, h1, h2, h3⟩ := interpolant base ((List.range (n + 1)).map fun j => (rows[j]!)[m]!) hd n hn
  refine ⟨L, h1, fun j hj => by rw [h2 j hj, range_map_get _ hj], fun z a k len hk e => ?_⟩
  rw [blend_get _ _ _ hk, ← h3, Refine.RangeKeys.Spec.inner, e]
  exact sum_congr rfl fun j hj => by rw [range_map_get _ (by simpa [hn] using hj)]
/-- At a point of the base the weights pick the row of that point. -/
theorem blend_at {base : Vals} (hd : base.Nodup) (rows : List Vals) {j : ℕ} (hj : j < base.length) :
    blend rows (lagrange base base[j]!) 0 rows[j]!.length = rows[j]! := by
  refine list_ext! (blend_length ..) fun k hk => ?_
  rw [blend_length] at hk
  obtain ⟨L, -, h2, h3⟩ := blend_poly hd (n := base.length - 1) (by omega) rows k
  rw [h3 _ _ _ _ hk (Nat.zero_add _), h2 j (by omega)]
/-- The weights of toCoefficients give the coefficients of a polynomial from its values. -/
theorem coeff_eq {P : Vals} (hd : P.Nodup) {L : Fq[X]} (hL : L.natDegree < P.length) {e : ℕ} (he : e < P.length) :
    ∑ j ∈ range P.length, ((toCoefficients P)[e]!)[j]! * L.eval P[j]! = L.coeff e := by
  have inj : Set.InjOn (P[·]!) (range P.length : Finset ℕ) := fun i hi j hj e =>
    get_inj hd (by simpa using hi) (by simpa using hj) e
  have := Lagrange.eq_interpolate (f := L) inj (by rw [card_range]; exact degree_le_natDegree.trans_lt (by exact_mod_cast hL))
  conv_rhs => rw [this, Lagrange.interpolate_apply, finsetSum_coeff]
  refine sum_congr rfl fun j hj => ?_
  rw [toCoefficients, range_map_get _ he, range_map_get _ (mem_range.1 hj), coeff_C_mul, mul_comm]

theorem inner_comm {a b : Vals} (h : a.length = b.length) : inner a b = inner b a := by
  rw [Refine.RangeKeys.Spec.inner, Refine.RangeKeys.Spec.inner, h]
  exact sum_congr rfl fun _ _ => mul_comm ..
/-- With the values at A fixed, the values at B and the values at the points z determine one another. -/
theorem values_bijective {A B v : Vals} {f : ℕ} {z : Fin f → Fq} (hA : 0 < A.length) (hv : v.length = A.length) (hB : B.length = f)
    (nd : (A ++ B).Nodup) (nz : (A ++ List.ofFn z).Nodup) :
    Function.Bijective fun (y : Fin f → Fq) c => inner (v ++ List.ofFn y) (lagrange (A ++ B) (z c)) := by
  refine Finite.injective_iff_bijective.1 fun y y' e => ?_
  have hn : (A ++ B).length = A.length + f - 1 + 1 := by rw [List.length_append]; omega
  obtain ⟨L, h1, h2, h3⟩ := interpolant _ (v ++ List.ofFn y) nd _ hn
  obtain ⟨L', h1', h2', h3'⟩ := interpolant _ (v ++ List.ofFn y') nd _ hn
  have hl : (A ++ List.ofFn z).length = A.length + f := by simp
  have : L = L' := by
    refine eq_of_natDegree_lt_card_of_eval_eq L L' (f := fun j : Fin (A.length + f) => (A ++ List.ofFn z)[j.val]!)
      (fun i j e => Fin.ext (get_inj nz (i.isLt.trans_eq hl.symm) (j.isLt.trans_eq hl.symm) e)) (fun j => ?_) (by simp; omega)
    have hj := j.isLt
    rw [append_get!]
    split
    · rename_i c
      have a := h2 j (by omega); have b := h2' j (by omega)
      rw [append_get!, append_get!, if_pos c, if_pos (c.trans_eq hv.symm)] at a b
      rw [a, b]
    · have := congrFun e ⟨j - A.length, by omega⟩
      rw [ofFn_get z ⟨j - A.length, by omega⟩, ← h3, ← h3', inner_comm (by simp [hv, hB]), inner_comm (b := v ++ _) (by simp [hv, hB])]
      exact this
  funext c
  have hc := c.isLt
  have a := h2 (A.length + c) (by omega); have b := h2' (A.length + c) (by omega)
  rw [append_get! v, if_neg (by omega), hv, Nat.add_sub_cancel_left, ofFn_get] at a b
  rw [← a, ← b, this]
theorem points_ofFn {f : ℕ} (C : Fin f → ℕ) : points (List.ofFn C) = List.ofFn fun c => (C c : Fq) := List.map_ofFn ..
theorem hides_all : Hides := fun g i C hs _ inj hC => by
  obtain ⟨a, -, -⟩ := followers_facts hs i
  have nd : (List.ofFn C).Nodup := List.nodup_ofFn.2 inj
  have sm : ∀ x ∈ List.ofFn C, 1 ≤ x ∧ x ≤ 128 := fun x hx => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
    have := mem_parties.1 (hC c); have := hs.2; omega
  refine ⟨fun v => values_bijective (A := [0]) (v := [v]) (z := fun c => (C c : Fq)) (by simp) rfl ((points_length _).trans a)
    (lowBase_facts hs i).1 (points_ofFn C ▸ zero_nodup nd sm), fun v => ?_⟩
  exact values_bijective (z := fun c => (C c : Fq)) (by have := hs.sizes; rw [slotPoints_length]; omega)
    (by rw [slotPoints_length, List.length_ofFn]) (by rw [points_length, a]) (highBase_facts hs i).1 (points_ofFn C ▸ slots_nodup hs nd sm)

end Refine.Freshet.Prepare.Sharing
