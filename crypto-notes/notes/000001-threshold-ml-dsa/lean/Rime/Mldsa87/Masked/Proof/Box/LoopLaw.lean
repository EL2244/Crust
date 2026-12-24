import Rime.Mldsa87.Masked.Proof.Box.LoopBase
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
open Rime.Mldsa87.Constants (onCoset)
open Rime.Constants (Within)
open scoped ENNReal
variable {F : Frame} {A : Mat} {g : Table} {star key : Vec 8 Fq} {a : Try F.t} {e : ℝ≥0∞}

theorem avg_coset {D : PMF Pair} (h : Within e (D.map (image A)) (unif _)) (t : Vec 8 Fq) (χ : Vec 8 Fq → Pair → ℝ≥0∞) :
    let l := avg D fun Z => χ (image A Z - t) Z
    let r := avg (unif (Vec 8 Fq)) fun w => avg (onCoset A D (w + t)) (χ w)
    l ≤ e * r ∧ r ≤ e * l := by
  intro l r
  have e1 : l = avg (D.map (image A)) fun u => avg (onCoset A D u) (χ (u - t)) := by
    refine (avg_given D (image A) _).trans (congrArg _ (funext fun u => ?_))
    have ne : ∃ x, image A x = u ∧ D x ≠ 0 := by
      by_contra k; push Not at k
      have z : D.map (image A) u = 0 := by
        rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun x => by split_ifs with q; exacts [k x q.symm, rfl]
      have := (h u).2
      rw [z, mul_zero, nonpos_iff_eq_zero] at this
      exact (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype u) this
    exact le_antisymm (avg_mono_on fun x hx => by rw [given_mem ne hx]) (avg_mono_on fun x hx => by rw [given_mem ne hx])
  have e2 : r = avg (unif _) fun u => avg (onCoset A D u) (χ (u - t)) := by
    rw [avg_shift t]; simp only [add_sub_cancel_right, r]
  rw [e1, e2]
  exact ⟨avg_le_of_le (fun u => (h u).1) _, avg_le_of_le (fun u => (h u).2) _⟩
variable (F A g star key a)
def Flat (e : ℝ≥0∞) : Prop := ∀ c, Within e ((a.law F c).map (image A)) (unif _)
def cosetAt (w : Vec 8 Fq) (o : Fin 8 → Out) (J : Fin 8) : PMF Pair :=
  onCoset A (a.law F (ch g o J)) (w + a.target F star (ch g o J))
def both (ψ : Vec 8 Fq → (Fin 8 → Out) → ℝ≥0∞) : ℝ≥0∞ := avg (unif (Vec 8 Fq)) fun w => avg (unif (Fin 8 → Out)) (ψ w)
variable {F A g star key a}
theorem avg_round (h : Flat F A a e) (ψ : Fin 8 → Vec 8 Fq → (Fin 8 → Out) → Pair → ℝ≥0∞) :
    let l := avg (roundLaw F g a) fun t => ψ t.1 (t.w F A g star a) t.2.2 t.2.1
    let r := both fun w o => avg (unif (Fin 8)) fun J => avg (cosetAt F A g star a w o J) (ψ J w o)
    l ≤ e * r ∧ r ≤ e * l := by
  intro l r
  have e1 : l = avg (unif (Fin 8)) fun J => avg (unif (Fin 8 → Out)) fun o => avg (a.law F (ch g o J)) fun Z =>
      ψ J (image A Z - a.target F star (ch g o J)) o Z := by
    simp only [l, roundLaw, avg_bind', avg_map, avg_prod]
    refine congrArg _ (funext fun J => ?_)
    rw [← avg_update J]
    refine congrArg _ (funext fun out => ?_)
    rw [avg_comm]
    simp only [Round.w, ch, update_self]
  have e2 : r = avg (unif (Fin 8)) fun J => avg (unif (Fin 8 → Out)) fun o => avg (unif (Vec 8 Fq)) fun w =>
      avg (cosetAt F A g star a w o J) (ψ J w o) := by
    rw [avg_comm (unif (Fin 8))]
    exact (avg_comm _ _ _).trans (congrArg _ (funext fun o => avg_comm _ _ _))
  rw [e1, e2]
  constructor <;> rw [← avg_mul] <;> refine avg_mono fun J => ?_ <;> rw [← avg_mul] <;> refine avg_mono fun o => ?_
  exacts [(avg_coset (h _) _ fun w => ψ J w o).1, (avg_coset (h _) _ fun w => ψ J w o).2]
variable (F A g star key a) (s : Cover) (φ : Option Kept → ℝ≥0∞)
def part : ℝ≥0∞ := both fun w o => (pk F A g key a w o).elim 0 fun J =>
  avg (cosetAt F A g star a w o J) fun Z => φ (some (keptAt F A g key a s w o (some Z)))
def rest : ℝ≥0∞ := both fun w o => if (pk F A g key a w o).isSome then 0 else φ (some (keptAt F A g key a s w o none))
def hit : ℝ≥0∞ := avg (roundLaw F g a) fun t =>
  if t.Hit F A g star key a then φ (some (keptAt F A g key a s (t.w F A g star a) t.2.2 (some t.2.1))) else 0
def pickRate : ℝ≥0∞ := both fun w o => if (pk F A g key a w o).isSome then 1 else 0
def hitRate : ℝ≥0∞ := avg (roundLaw F g a) fun t => if t.Hit F A g star key a then 1 else 0
def missRate : ℝ≥0∞ := avg (roundLaw F g a) fun t => if t.Hit F A g star key a then 0 else 1
theorem hit_miss : hitRate F A g star key a + missRate F A g star key a = 1 := by
  rw [hitRate, missRate, ← avg_add]
  exact (congrArg _ (funext fun t => by split_ifs <;> simp)).trans (avg_const _ 1)
theorem part_one : part F A g star key a s (fun _ => 1) = pickRate F A g key a :=
  congrArg both (funext fun w => funext fun o => by cases pk F A g key a w o <;> simp [avg_const])
variable {F A g star key a}
theorem hit_part (h : Flat F A a e) :
    8 * hit F A g star key a s φ ≤ e * part F A g star key a s φ ∧ part F A g star key a s φ ≤ e * (8 * hit F A g star key a s φ) := by
  have := avg_round (g := g) (star := star) h fun J w o Z =>
    if pk F A g key a w o = some J then φ (some (keptAt F A g key a s w o (some Z))) else 0
  have e1 : part F A g star key a s φ = 8 * both fun w o => avg (unif (Fin 8)) fun J => avg (cosetAt F A g star a w o J) fun Z =>
      if pk F A g key a w o = some J then φ (some (keptAt F A g key a s w o (some Z))) else 0 := by
    rw [part, both, both, ← avg_mul]
    refine congrArg _ (funext fun w => ?_)
    rw [← avg_mul]
    refine congrArg _ (funext fun o => ?_)
    rw [← avg_one_of]
    refine congrArg _ (congrArg _ (funext fun J => ?_))
    split_ifs
    exacts [rfl, (avg_zero _).symm]
  have e2 : hit F A g star key a s φ = avg (roundLaw F g a) fun t => if pk F A g key a (t.w F A g star a) t.2.2 = some t.1 then
      φ (some (keptAt F A g key a s (t.w F A g star a) t.2.2 (some t.2.1))) else 0 := by
    unfold hit Round.Hit
    exact congrArg _ (funext fun t => by split_ifs <;> rfl)
  rw [e1, e2]
  exact ⟨(mul_le_mul_right this.1 _).trans_eq (mul_left_comm ..), (mul_le_mul_right this.2 _).trans_eq (mul_left_comm ..)⟩
theorem rates (h : Flat F A a e) : 8 * hitRate F A g star key a ≤ e * pickRate F A g key a ∧
    pickRate F A g key a ≤ e * (8 * hitRate F A g star key a) := by
  rw [← part_one F A g star key a fun _ => none]; exact hit_part (fun _ => none) (fun _ => 1) h
def geo (x : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range n, x ^ i
theorem geo_succ (x : ℝ≥0∞) (n : ℕ) : geo x (n + 1) = 1 + x * geo x n := by
  simp only [geo, Finset.sum_range_succ', pow_succ', Finset.mul_sum, pow_zero, add_comm]
theorem geo_sum {x y : ℝ≥0∞} (h : y + x = 1) (n : ℕ) : y * geo x n + x ^ n = 1 := by
  induction n with
  | zero => simp [geo]
  | succ n ih => rw [geo_succ, mul_add, mul_one, mul_left_comm, pow_succ', add_assoc, ← mul_add, ih, mul_one, h]
variable (G : Bytes → Out)
theorem avg_again (h0 : φ none = 0) (n : ℕ) : avg (fixed G (again F A (some g) star key a .kept n s)) φ =
    hit F A g star key a s φ * geo (missRate F A g star key a) n := by
  induction n with
  | zero => rw [again, fixed_ret, avg_pure, h0]; simp [geo]
  | succ n ih =>
    rw [show Write.kept = how false from rfl, again_succ, avg_bind', geo_succ, mul_add, mul_one, mul_left_comm, ← ih, mul_comm (missRate ..),
      missRate, ← avg_mul, hit, ← avg_add]
    refine congrArg _ (funext fun t => ?_)
    split_ifs
    · simp [avg_pure]
    · simp [Round.after, how]
theorem avg_loop (h0 : φ none = 0) : avg (fixed G (attempt F A (some g) star key a (.loop .kept) true s)) φ = rest F A g key a s φ +
    pickRate F A g key a * (hit F A g star key a s φ * geo (missRate F A g star key a) F.tries) := by
  rw [show Write.kept = how false from rfl, attempt_loop, ← avg_again s φ G h0, mul_comm (pickRate ..), pickRate, rest]
  simp only [both, avg_bind', ← avg_mul, ← avg_add]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
  cases (pk F A g key a w o).isSome <;> simp [avg_pure, how]
theorem avg_plain : avg (fixed G (attempt F A (some g) star key a .plain true s)) φ =
    rest F A g key a s φ + part F A g star key a s φ := by
  rw [attempt_plain, rest, part]
  simp only [both, avg_bind', ← avg_add]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
  cases pk F A g key a w o <;> simp [avg_pure, avg_map, cosetAt]
theorem attempt_false : fixed G (attempt F A (some g) star key a .plain false s) =
    fixed G (attempt F A (some g) star key a (.loop .kept) false s) := by
  rw [show Write.kept = how false from rfl, attempt_loop, attempt_plain]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
  cases pk F A g key a w o <;> simp
theorem attempt_le (h : Flat F A a e) (he : 1 ≤ e) (h0 : φ none = 0) (ok : Bool) :
    (∀ c : ℝ≥0∞, 1 ≤ c → e ^ 2 ≤ c * (1 - missRate F A g star key a ^ F.tries) → c ≠ ⊤ →
      avg (fixed G (attempt F A (some g) star key a .plain ok s)) φ ≤
        c * avg (fixed G (attempt F A (some g) star key a (.loop .kept) ok s)) φ) ∧
    avg (fixed G (attempt F A (some g) star key a (.loop .kept) ok s)) φ ≤
      e ^ 2 * avg (fixed G (attempt F A (some g) star key a .plain ok s)) φ := by
  have e2 : 1 ≤ e ^ 2 := one_le_pow₀ he
  cases ok
  · rw [attempt_false]
    exact ⟨fun c hc _ _ => le_mul_of_one_le_left' hc, le_mul_of_one_le_left' e2⟩
  rw [avg_loop s φ G h0, avg_plain]
  obtain ⟨p1, p2⟩ := hit_part (g := g) (star := star) (key := key) s φ h
  obtain ⟨r1, r2⟩ := rates (g := g) (star := star) (key := key) h
  have sum := geo_sum (hit_miss F A g star key a) F.tries
  have u : 1 - missRate F A g star key a ^ F.tries = hitRate F A g star key a * geo (missRate F A g star key a) F.tries :=
    ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top (sum ▸ le_add_self)) sum.symm
  have u1 : hitRate F A g star key a * geo (missRate F A g star key a) F.tries ≤ 1 := sum ▸ le_self_add
  rw [u]
  generalize geo (missRate F A g star key a) F.tries = S at *
  generalize hitRate F A g star key a = y at *
  generalize hit F A g star key a s φ = x at *
  generalize part F A g star key a s φ = p at *
  generalize pickRate F A g key a = π at *
  refine ⟨fun c hc k ct => ?_, ?_⟩ <;> rw [mul_add] <;> refine add_le_add (le_mul_of_one_le_left' ‹_›) ?_
  · have et : e ≠ ⊤ := by
      rintro rfl
      exact ENNReal.mul_ne_top ct (ne_top_of_le_ne_top ENNReal.one_ne_top u1) (top_le_iff.1 (by simpa using k))
    refine (ENNReal.mul_le_mul_iff_right (a := e ^ 2) (zero_lt_one.trans_le e2).ne' (ENNReal.pow_ne_top et)).1 ?_
    calc e ^ 2 * p ≤ c * (y * S) * (e * (8 * x)) := mul_le_mul' k p2
      _ = c * (e * x * S) * (8 * y) := by ring
      _ ≤ c * (e * x * S) * (e * π) := mul_le_mul_right r1 _
      _ = _ := by ring
  · calc π * (x * S) ≤ e * (8 * y) * (x * S) := mul_le_mul_left r2 _
      _ = e * (8 * x) * (y * S) := by ring
      _ ≤ e * (e * p) * 1 := mul_le_mul' (mul_le_mul_right p1 _) u1
      _ = _ := by ring
end Rime.Mldsa87.MaskedForm.Core
