import Refine.GyreHelped.Proof.OracleTie
import Refine.GyreHelped.Proof.Exists
/-! # Reads on both sides, and what they cost -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

variable {N : ℕ} {C : Finset (Fin N)}

/-- The count of digests in a table. -/
def digs (T : Table N) : ℕ∞ := {z | T (.dig z) ≠ none}.encard
/-- The points of `G` in the table at which a seed that is still to be drawn could fall. -/
def pend (U : Tab (Spot.V (C := C))) : ℕ∞ :=
  {y : Bytes × {j // j ∉ C} × F11 | U (.pub (.head (lockInp y.1 y.2.1.1 y.2.2))) ≠ none ∧ U (.seed y.1 y.2.1) = none}.encard
def εq : ℝ≥0∞ := ((q : ℝ≥0∞) ^ 11)⁻¹
def δd (D : ℕ) : ℝ≥0∞ := D * (2 ^ 512)⁻¹
/-- The potential, with `c` digests and `a` calls of the forger still to come. -/
def pot (D c a : ℕ) (U : Tab (Spot.V (C := C))) : ℝ≥0∞ := pend U * εq + a * εq + c * δd D

variable {L : Name → List (Fin N)} {ids : List Name} {T : Table N} {U : Tab (Spot.V (C := C))} {m : Layer.State lock N} {D c a : ℕ}
theorem pot_mono {c' a'} {U' : Tab (Spot.V (C := C))} (h : pend U' ≤ pend U) (hc : c' ≤ c) (ha : a' ≤ a) : pot D c' a' U' ≤ pot D c a U := by
  unfold pot; gcongr
theorem pend_other {z : Spot C} (h : ∀ y : Inp, y.1 = label "lock" → z ≠ .pub (.head y)) (v : z.V) : pend (update U z (some v)) ≤ pend U := by
  refine Set.encard_le_encard fun y ⟨h1, h2⟩ => ⟨by rwa [update_of_ne (h _ rfl).symm] at h1, ?_⟩
  by_cases t : Spot.seed y.1 y.2.1 = z
  · subst t; rw [update_self] at h2; cases h2
  · rwa [update_of_ne t] at h2
theorem pend_head [Wide] (hN : N ≤ 1024) (z : Inp) (v : Head) : pend (update U (.pub (.head z)) (some v)) ≤ pend U + 1 := by
  refine le_trans (Set.encard_le_encard (t := _ ∪ {y | lockInp y.1 y.2.1.1 y.2.2 = z}) fun y ⟨h1, h2⟩ => ?_)
    ((Set.encard_union_le _ _).trans (add_le_add le_rfl (Set.encard_le_one_iff.2 fun x y hx hy => ?_)))
  · by_cases t : lockInp y.1 y.2.1.1 y.2.2 = z
    · exact .inr t
    · exact .inl ⟨by rwa [update_of_ne (by simpa using t)] at h1, by rwa [update_of_ne (by simp)] at h2⟩
  · obtain ⟨a, b, c⟩ := lockInp_inj hN (hx.trans hy.symm)
    exact Prod.ext a (Prod.ext (Subtype.ext b) c)
/-- A value of `G` under a seed that has been drawn adds nothing. -/
theorem pend_sown [Wide] (hN : N ≤ 1024) {d} {j : {j // j ∉ C}} (h : U (.seed d j) ≠ none) (g v) :
    pend (update U (.pub (.head (lockInp d j.1 g))) (some v)) ≤ pend U := by
  refine Set.encard_le_encard fun y ⟨h1, h2⟩ => ?_
  rw [update_of_ne (by simp)] at h2
  refine ⟨?_, h2⟩
  rwa [update_of_ne] at h1
  intro t
  obtain ⟨a, b, -⟩ := lockInp_inj hN (Point.head.inj (Spot.pub.inj t))
  exact h (by rw [← a, ← Subtype.ext b]; exact h2)
theorem pend_seed {d} {j : {j // j ∉ C}} (h : U (.seed d j) = none) (v) :
    pend (update U (.seed d j) (some v)) + {g | U (.pub (.head (lockInp d j.1 g))) ≠ none}.encard ≤ pend U := by
  rw [← (show Injective fun g : F11 => (d, j, g) from fun _ _ t => by simpa using t).encard_image, pend, ← Set.encard_union_eq]
  · refine Set.encard_le_encard ?_
    rintro y (⟨h1, h2⟩ | ⟨g, hg, rfl⟩)
    · rw [update_of_ne (by simp)] at h1
      refine ⟨h1, ?_⟩
      by_cases t : Spot.seed y.1 y.2.1 = .seed d j
      · rwa [t]
      · rwa [update_of_ne t] at h2
    · exact ⟨hg, h⟩
  · refine Set.disjoint_right.2 ?_
    rintro _ ⟨g, -, rfl⟩ ⟨-, h2⟩
    simp at h2
theorem digs_put (T : Table N) (z : Point) (v) : digs (update T z (some v)) ≤ digs T + (isDig z).toNat := by
  rcases z with z | z | z
  · refine (Set.encard_le_encard (t := insert z _) fun y hy => ?_).trans (Set.encard_insert_le _ _)
    by_cases t : y = z
    · exact .inl t
    · exact .inr (by rwa [Set.mem_setOf_eq, update_of_ne (by simpa using t)] at hy)
  all_goals exact (Set.encard_le_encard fun y hy => by rwa [Set.mem_setOf_eq, update_of_ne (by simp)] at hy).trans le_self_add
/-- A fresh digest meets one in the table with chance at most `D/2^512`. -/
theorem clash_le (h : digs T ≤ D) : mean (unif Dig) (fun v => ind (¬ ∀ y, T (.dig y) ≠ some v)) ≤ δd D := by
  have := mean_unif_set ((fun y => (T (.dig y)).getD 0) '' {z | T (.dig z) ≠ none}) D ((Set.encard_image_le _ _).trans h)
  rw [card_Dig, div_eq_mul_inv] at this
  refine le_trans (mean_mono _ fun v _ => ind_mono fun t => ?_) this
  obtain ⟨y, t⟩ := not_forall.1 t
  exact ⟨y, by simp [not_not.1 t], by simp [not_not.1 t]⟩
theorem noClash_put (c : NoClash T) {z v} (h : ∀ y, T (.dig y) ≠ some v) : NoClash (update T (.dig z) (some v)) := fun y y' w a b => by
  by_cases t : y = z <;> by_cases t' : y' = z
  · rw [t, t']
  · subst t
    rw [update_self] at a
    rw [update_of_ne (by simpa using t'), ← Option.some.inj a] at b
    exact absurd b (h _)
  · subst t'
    rw [update_self] at b
    rw [update_of_ne (by simpa using t), ← Option.some.inj b] at a
    exact absurd a (h _)
  · rw [update_of_ne (by simpa using t)] at a
    rw [update_of_ne (by simpa using t')] at b
    exact c _ _ _ a b

/-- Equal values, tied tables, and room for `c` more digests. -/
def Read {α : Type} (L : Name → List (Fin N)) (ids : List Name) (m : Layer.State lock N) (D c : ℕ) (T : Table N)
    (r : α × Tab (Spot.V (C := C))) (r' : α × Table N) : Prop :=
  r.1 = r'.1 ∧ Tie L ids r'.2 r.2 m ∧ digs r'.2 + c ≤ D ∧ Grows T r'.2

variable [Wide] (hN : N ≤ 1024)
include hN
theorem look_step (h : Tie L ids T U m) {z : Point} (free : ∀ y, z = .head y → ∀ x, ¬ Names T ids x y)
    (hD : digs T + (c + (isDig z).toNat : ℕ) ≤ D) :
    Pays (Read L ids m D c T) (pot D (c + (isDig z).toNat) (a + (isLock z).toNat) U) (peek Spot.law (.pub z) U) (look z T)
      fun r => pot D c a r.2 := by
  have e := h.at_free free
  have small : digs T + c ≤ D := le_trans (by gcongr; exact_mod_cast Nat.le_add_right _ _) hD
  rw [look_eq]
  rcases k : T z with _ | v
  swap
  · rw [peek_some _ (e.trans k), peek_some _ k]
    exact .pure ⟨rfl, h, small, .refl _⟩ (pot_mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  rw [peek_none _ (e.trans k), peek_none _ k]
  have room (v) : digs (update T z (some v)) + c ≤ D := by
    refine le_trans ?_ hD
    grw [digs_put, Nat.cast_add, add_assoc, add_comm (c : ℕ∞)]
  have put (v) (n : NoClash (update T z (some v))) := h.put k v n fun y t x n => absurd n (free y t x)
  rcases z with z | z | z
  · refine (Pays.draw (Φ := fun _ => pot D c a U) (unif Dig) (fun v => ∀ y, T (.dig y) ≠ some v) ?_).bind ?_
    · rw [mean_add_const]
      grw [clash_le (le_self_add.trans small)]
      simp only [pot, isDig, isLock, Bool.toNat_true, Bool.toNat_false, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact le_of_eq (by ring)
    · rintro v _ ⟨rfl, ok⟩
      exact .pure ⟨rfl, put v (noClash_put h.clash ok), room v, .update T k v⟩ (pot_mono (pend_other (by simp) _) le_rfl le_rfl)
  · refine (Pays.of_sim (Sim.refl _)).bind ?_
    rintro v _ rfl
    refine .pure ⟨rfl, put v (noClash_other h.clash rfl _), room v, .update T k v⟩ ?_
    by_cases l : z.1 = label "lock"
    · simp only [pot, isLock, l, decide_true, Bool.toNat_true, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      grw [pend_head hN]
      simp only [ENat.toENNReal_add, ENat.toENNReal_one, add_mul, one_mul, isDig, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      exact le_of_eq (by ring)
    · exact pot_mono (pend_other (fun y t s => l (by rw [Point.head.inj (Spot.pub.inj s)]; exact t)) _) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · refine (Pays.of_sim (Sim.refl _)).bind ?_
    rintro v _ rfl
    exact .pure ⟨rfl, put v (noClash_other h.clash rfl _), room v, .update T k v⟩
      (pot_mono (pend_other (by simp) _) (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem read_step {α : Type} (h : Tie L ids T U m) (p : Reading N α) {k} (h1 : p.Calls isDig k) (h2 : p.Calls isLock 0)
    (hD : digs T + (c + k : ℕ) ≤ D) :
    Pays (Read L ids m D c T) (pot D (c + k) a U) ((pub p).serve (peek Spot.law) U) (p.serve look T) fun r => pot D c a r.2 := by
  rw [pub, serve_via]
  simp only [serve_call]
  refine (Pays.serve (o := isDig) (o' := isLock) (Inv := fun k l U T' => l = 0 ∧ Tie L ids T' U m ∧ digs T' + (c + k : ℕ) ≤ D ∧ Grows T T')
    (Ψ := fun k _ U => pot D (c + k) a U) (E := pot D c a) ?_ (fun _ _ _ => pot_mono le_rfl (Nat.le_add_right _ _) le_rfl) p h1 h2
    ⟨rfl, h, hD, .refl _⟩).imp fun r r' ⟨e, k, _, _, t, s, g⟩ =>
      ⟨⟨e, t, le_trans (by gcongr; exact_mod_cast Nat.le_add_right _ _) s, g⟩, le_rfl⟩
  rintro z U T' k l hk hl ⟨rfl, t, s, g⟩
  have no : isLock z = false := by simpa using hl
  have e : c + k = c + (k - (isDig z).toNat) + (isDig z).toNat := by omega
  have := look_step (a := a) (c := c + (k - (isDig z).toNat)) (D := D) hN t (z := z) (fun y w x n => by
    obtain ⟨d, -, rfl⟩ := names_iff.1 n
    simp [w, isLock, lockInp] at no) (e ▸ s)
  rw [no, Bool.toNat_false, add_zero, ← e] at this
  exact this.imp fun r r' ⟨a, b, c, d⟩ => ⟨⟨a, by simp, b, c, fun z v k => d z v (g z v k)⟩, le_rfl⟩
end Refine.GyreHelped
