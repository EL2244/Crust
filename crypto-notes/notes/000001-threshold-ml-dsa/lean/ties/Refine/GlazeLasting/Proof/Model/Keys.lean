import Refine.GlazeLasting.Statement.Model
import Refine.GlazeLasting.Proof.Model.Lane
noncomputable section
namespace Refine.GlazeLasting.Model
open Classical Finset Polynomial
open Common (Bytes)
open Trees

theorem cast_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (a : ZQ) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b Q).1 h
  have hq : 2 ^ 64 < Q := by unfold Q; norm_num
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
theorem nodes_inj (first n : ℕ) (h : first + n ≤ 64) : Set.InjOn (fun j => ((first + j : ℕ) : ZQ)) (range n : Finset ℕ) := by
  intro a ha b hb e
  have ha := mem_range.1 (mem_coe.1 ha); have hb := mem_range.1 (mem_coe.1 hb)
  have := cast_inj (by omega) (by omega) e; omega
theorem through_eval {first n j : ℕ} (h : first + n ≤ 64) (hj : j < n) (v : List ZQ) :
    (Code.through first n v).eval ((first + j : ℕ) : ZQ) = v.getD j 0 := by
  have := Lagrange.eval_interpolate_at_node (s := range n) (v := fun j => ((first + j : ℕ) : ZQ)) (i := j) (fun j => v.getD j 0)
    (nodes_inj first n h) (mem_range.2 hj)
  exact this
theorem through_degree {first n : ℕ} (h : first + n ≤ 64) (v : List ZQ) : (Code.through first n v).degree < n := by
  have := Lagrange.degree_interpolate_lt (v.getD · 0) (nodes_inj first n h)
  rwa [card_range] at this
theorem xor_one (x : ℕ) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  split
  · next h => exact Nat.xor_one_of_even (Nat.even_iff.2 h)
  · next h => exact Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega))

theorem known_eq (N : Names) (c b Δ : ℕ) (root path : Bytes) (hΔ : Δ < 2 ^ b)
    (hp : ∀ l < b, (path.drop (32 * l)).take 32 = node N c root (l + 1) (Δ / 2 ^ (b - (l + 1)) ^^^ 1)) :
    ∀ l ≤ b, ∀ i < 2 ^ l, i ≠ Δ / 2 ^ (b - l) → known N c b Δ path l i = node N c root l i := by
  intro l
  induction l with
  | zero => intro _ i hi ne; exact absurd (by rw [Nat.sub_zero, Nat.div_eq_of_lt hΔ]; omega) ne
  | succ l ih =>
    intro hl i hi ne
    simp only [known, if_neg ne]
    split
    · next e => rw [hp l (by omega), e]
    · next e =>
      rw [node, ih (by omega) (i / 2) (by rw [pow_succ] at hi; omega)]
      intro h
      have e2 : Δ / 2 ^ (b - l) = Δ / 2 ^ (b - (l + 1)) / 2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
      generalize Δ / 2 ^ (b - (l + 1)) = on at *
      have x := xor_one on
      split at x <;> omega

theorem keys : Keys := by
  intro V
  refine ⟨fun P label n ⟨hn, hd, hc⟩ => ⟨by simp [text], fun p hp => ?_⟩, fun F K ⟨hl, hk⟩ => ⟨fun first R hR => ⟨?_, fun p hp => ?_⟩, fun place t hp => ⟨?_, fun p hp' => ?_⟩⟩⟩
  · have hp : p < n := by simpa [text] using hp
    funext c
    obtain ⟨hΔ, hpath⟩ := hc c c.isLt
    simp only [text, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp, Option.map_some, Option.getD_some, Pi.sub_apply,
      Pi.mul_apply, Verifier.digit, hn, hd] at hΔ hpath ⊢
    rw [mul_sum, ← sum_sub_distrib, eq_comm, ← sum_erase (a := V.digits[c.val]?.getD default) _ (by ring), eq_comm]
    refine sum_congr rfl fun x hx => ?_
    have hx := mem_erase.1 hx
    rw [known_eq _ _ _ _ _ _ hΔ hpath _ le_rfl x (mem_range.1 hx.2) (by simpa using hx.1)]; ring
  · simp [Verifier.takeRows, Fresh.putRows]; omega
  · have hp : p < K.length := by simpa [Verifier.takeRows] using hp
    have len : (F.putRows first R).2.length / 31 = R.length := by simp [Fresh.putRows, List.length_flatMap]
    rw [Verifier.takeRows, len]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some]
    have old := hk p hp
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at old
    split
    · next h =>
      have d : ∀ c : Fin 31, (F.putRows first R).2[31 * (p - first) + c.val]?.getD default = (R[p - first]! - F.values[p]!) c := by
        intro c
        have := flat_get R.length 31 (fun (r i : ℕ) => (List.ofFn (n := 31) (R[r]! - F.values[first + r]!) : List ZQ).getD i default) ([] : List ZQ) (l := p - first) (s := c.val) (by omega) c.isLt
        have e : ∀ v : Cols, (List.range 31).map (fun i => (List.ofFn v).getD i default) = List.ofFn v := fun v =>
          List.ext_getElem (by simp) fun i h1 h2 => by simp only [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem _ _ h2
        simp only [e, List.append_nil, show first + (p - first) = p by omega] at this
        rw [mul_comm, ← List.getElem!_eq_getElem?_getD]
        refine this.trans ?_
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      have v : (F.putRows first R).1.values[p]?.getD default = R[p - first]! := by
        simp only [Fresh.putRows, List.getElem!_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        simp [min_eq_left (show first ≤ F.values.length by omega)]
      funext c
      have t : (F.putRows first R).1.tags = F.tags := rfl
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, d, v, old, t]
      simp only [List.getElem!_eq_getElem?_getD]; ring
    · next h =>
      rw [old]; congr 2
      simp only [Fresh.putRows]
      by_cases h1 : p < first
      · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]; congr 2; simp; omega
  · simp [Verifier.takeCover, Fresh.putCover, hl]
  · have hp' : p < K.length := by simpa [Verifier.takeCover] using hp'
    by_cases e : p = place
    · subst e
      funext c
      have old := congrFun (hk p hp) c
      have hv : p < F.values.length := by omega
      simp only [Verifier.takeCover, Fresh.putCover, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hp, List.getElem?_set_self hv,
        Option.getD_some, Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at old ⊢
      rw [old]
      generalize F.values[p]?.getD default = u
      split
      · next h =>
        have : Code.complete (List.ofFn u) t c = u c := by
          rw [Code.complete, Code.extend, Code.atCols, through_eval (by norm_num) (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h, List.getElem?_ofFn, dif_pos c.isLt]; rfl
        rw [this]; ring
      · next h =>
        rw [List.getElem?_drop, show 22 + (c.val - 22) = c.val by omega, List.getElem?_ofFn, dif_pos c.isLt]
        simp only [Option.getD_some, Pi.sub_apply, Fin.eta]; ring
    · simp only [Verifier.takeCover, Fresh.putCover, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
      simpa only [List.getElem!_eq_getElem?_getD] using hk p hp'

end Refine.GlazeLasting.Model
