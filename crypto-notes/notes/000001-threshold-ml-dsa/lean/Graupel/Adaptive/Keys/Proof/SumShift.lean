import Graupel.Adaptive.Keys.Statement.Layers
import Graupel.Adaptive.Whole.Proof.SumTied
/-! # After influenced keys: requests for sums on shares with added vectors -/
noncomputable section
namespace Graupel.Falls.Sums.Offset
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Adaptive.After (shift gain known)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
attribute [local irreducible] each
variable {k : Kind} {n : ℕ} {key : RQ} (v : Party → RQ)

/-- The added vectors move each phase by a known amount, so the errors stay. -/
theorem good_shift {y : Family k} {t} (h : Good n key k y t) : Good n key k (shift v y) (t + gain v y) := by
  obtain ⟨hn, x, hx, sum⟩ := h
  refine ⟨hn, fun i => { x i with t := t i + gain v y i, offset := fun j => v j + (x i).offset j },
    fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.1, rfl, fun j u => ?_⟩, le_of_eq_of_le (sum_congr rfl fun i _ => congrArg (· ^ 2) ?_) sum⟩
  · refine Eq.trans ?_ ((hx i).2.2.2.2 j (u + v j)); simp only [Opening.part, add_assoc]
  obtain ⟨-, m, S, e, part⟩ := hx i
  have d : Opening.phase key { x i with t := t i + gain v y i, offset := fun j => v j + (x i).offset j } =
      (x i).phase key + ∑ j ∈ y.S, (y.part j (v j) i - y.part j 0 i) := by
    simp only [← part, ← S, Opening.phase, Opening.part, map_add, map_sum, zero_add, add_sub_add_right_eq_sub, sum_sub_distrib]
    abel
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ∀ a b : ZQ, a = (x i).phase key → b = ∑ j ∈ y.S, (y.part j (v j) i - y.part j 0 i) →
      ((a + b).val : ℝ) = a.val + b.val - Q * z := by
    refine ⟨(((x i).phase key).val + (∑ j ∈ y.S, (y.part j (v j) i - y.part j 0 i)).val) / Q, ?_⟩
    rintro a b rfl rfl
    rw [ZMod.val_add, eq_sub_iff_add_eq, ← Nat.cast_add, ← Int.natCast_div, Int.cast_natCast, ← Nat.cast_mul, ← Nat.cast_add,
      ← Nat.cast_add, Nat.mod_add_div]
  have q0 : (Q : ℝ) ≠ 0 := NeZero.ne _
  simp only [Opening.error]
  rw [d, hz _ _ rfl rfl, gain, e, m]
  generalize (((x i).phase key).val : ℝ) = a, ((∑ j ∈ y.S, (y.part j (v j) i - y.part j 0 i)).val : ℝ) = b
  rw [show t i + k.m * (b / Q) - k.m * ((a + b - Q * z) / Q) = t i - k.m * (a / Q) + k.m * z by field_simp; ring]
  by_cases m0 : (k.m : ℝ) = 0
  · simp [m0]
  · rw [add_div, mul_div_cancel_left₀ _ m0, round_add_intCast]; push_cast; ring_nf

/-- A program read through routines r, over two hosts whose states φ joins. -/
theorem val_route {Q Z μ μ' α : Type} {V : Q → Type} {R : Z → Type} {H : (x : Z) → μ → PMF (R x × μ)} {H' : (x : Q) → μ' → PMF (V x × μ')}
    {r : (x : Q) → Prog Z R (V x)} (φ : μ' → μ) (h : ∀ x F s, val H F (r x) (φ s) = val H' (fun a s => F a (φ s)) (call x) s)
    (F : α → μ → ℝ≥0∞) (p : Prog Q V α) : ∀ s, val H F (p.via r) (φ s) = val H' (fun a s => F a (φ s)) p s := by
  induction p with
  | ret a => exact fun s => (val_ret ..).trans (val_ret H' (fun a s => F a (φ s)) a s).symm
  | draw q f ih => exact fun s => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x f ih =>
    refine fun s => (val_bind ..).trans ((h ..).trans ((Up.val_call ..).trans (Eq.trans ?_ (val_ask ..).symm)))
    exact congrArg _ (funext fun (a : V x × μ') => ih a.1 a.2)
variable (n key)
/-- Each request that meets the caps is shifted, and a share is shown with its vector. -/
def reroute : (y : Ask ⊕ Place) → Over (Two Ask.Reply Place.Ans y)
  | .inl (.close k y t) => if Good n key k y t then ask (.close k (shift v y) (t + gain v y)) else pure 0
  | .inl (.corrupt i) => (fun (r : RQ × Tab Place.Ans) => (r.1 + v i, r.2)) <$> ask (.corrupt i)
  | .inr z => call (Sum.inr z)
/-- The vectors that the real box gave, with shifted requests. -/
def shifts (l : List Sums.Given) : List Sums.Given := l.map fun a => { a with y := shift v a.y }
theorem shows_shifts (i : Party) : ∀ (l : List Sums.Given) (W), shows i (shifts v l) W = shows i l W
  | [], _ => rfl
  | _ :: l, _ => shows_shifts i l _
variable (E : Evaluator) {α : Type}
/-- The real box on the shares f, read through the route, is the real box on the shares f + v. -/
theorem val_real (f : Party → RQ) (F) (p : Over α) (T C l W) :
    val (withCoins (realBox E n key f)) F (p.via (reroute n key v)) (T, C, shifts v l, W) =
      val (withCoins (realBox E n key (f + v))) (fun a s => F a (s.1, s.2.1, shifts v s.2.2.1, s.2.2.2)) p (T, C, l, W) := by
  refine val_route (fun (s : Tab Place.Ans × Finset Party × List Sums.Given × Tab Place.Ans) => (s.1, s.2.1, shifts v s.2.2.1, s.2.2.2))
    ?_ F p (T, C, l, W)
  rintro ((⟨k, y, t⟩ | i) | z) F ⟨T, C, l, W⟩
  · refine Eq.trans ?_ (val_left ..).symm
    simp only [reroute, realBox]
    split_ifs with g
    · refine (val_left ..).trans ?_
      rw [realBox, if_pos (good_shift v g), avg_map, avg_map]; rfl
    · exact (val_pure ..).trans (Eq.symm (avg_pure ..))
  · refine (val_map ..).trans ((val_left _ (Ask.corrupt i) ..).trans (Eq.trans ?_ (val_left _ (Ask.corrupt i) ..).symm))
    simp only [realBox, avg_pure, shows_shifts]
    simp only [shifts, List.map_map]; rfl
  · exact (val_right ..).trans (Eq.symm (val_right ..))
/-- The simulator, read through the route. -/
def moved : (x : Ask) → Held → PMF (x.Reply × Held)
  | .close k y t, s => if Good n key k y t then simBox E n key (.close k (shift v y) (t + gain v y)) s else .pure (0, s)
  | .corrupt i, s => (simBox E n key (.corrupt i) s).map fun r => ((r.1.1 + v i, r.1.2), r.2)
theorem val_sim (F) (p : Over α) (s) :
    val (withCoins (simBox E n key)) F (p.via (reroute n key v)) s = val (withCoins (moved n key v E)) F p s := by
  refine val_route id ?_ F p s
  rintro ((⟨k, y, t⟩ | i) | z) F ⟨T, s⟩
  · refine Eq.trans ?_ (val_left ..).symm
    simp only [reroute, moved]
    split_ifs with g
    exacts [val_left .., (val_pure ..).trans (Eq.symm (avg_pure ..))]
  · refine (val_map ..).trans ((val_left _ (Ask.corrupt i) ..).trans (Eq.trans ?_ (val_left _ (Ask.corrupt i) ..).symm))
    exact Eq.symm (avg_map ..)
  · exact (val_right ..).trans (Eq.symm (val_right ..))
variable {n key E}
theorem val_close {y : Family k} {t} (good : Good n key k y t) {s : Held} {C} (e : ∀ j, s.share j = none ↔ j ∉ C) (T F) :
    val (withCoins (moved n key v E)) F (ask (.close k y t)) (T, s) = mean (known v s y (y.S \ C)) fun e =>
      mean (each k.n fun i => k.veil (t i + e.2 i)) fun c => mean (each k.n fun i => gauss (k.rest (y.S \ C)) (c i)) fun r =>
        F (fun i => r i % k.m) (T, s.add (shift v y) (y.S \ C) e.1 fun i => r i - c i) := by
  refine (val_left ..).trans ?_
  rw [moved, if_pos good]
  refine (val_left ..).symm.trans ((Sums.val_close (good_shift v good) e T F).trans (Eq.trans ?_ (mean_map ..).symm))
  simp only [Pi.add_apply, add_assoc, add_comm (gain v y _)]; rfl
/-- A sum with no hidden part and integer plaintexts z. -/
theorem val_plain {y : Family k} {z : Fin k.n → ℤ} (good : Good n key k y fun i => z i) (bare : ∀ c, k.veil c = .pure c)
    {s : Held} {C} (e : ∀ j, s.share j = none ↔ j ∉ C) (ne : (y.S \ C).Nonempty) (T F) :
    val (withCoins (moved n key v E)) F (ask (.close k y fun i => z i)) (T, s) = mean (known v s y (y.S \ C)) fun e =>
      mean (each k.n fun i => gauss (k.rest (y.S \ C)) (e.2 i)) fun r =>
        F (fun i => (r i + z i) % k.m) (T, s.add (shift v y) (y.S \ C) e.1 fun i => r i - e.2 i) := by
  rw [val_close v good e]
  refine congrArg _ (funext fun e => ?_)
  simp only [bare, Lock.each_pmf_pure, mean_pure, add_comm (z _ : ℝ), each_shift (rest_ne ne), Pi.add_apply, Int.cast_add, add_sub_add_right_eq_sub]
/-- A part of the nonce, whose hidden part is an integer z. -/
theorem val_nonce {y : Family k} {t} (good : Good n key k y t) (whole : ∀ c, k.veil c = (gauss k.hidden c).map Int.cast)
    {s : Held} {C} (e : ∀ j, s.share j = none ↔ j ∉ C) (ne : (y.S \ C).Nonempty) (s₀ : Held) (e₀ : s.share = s₀.share) (T F) :
    val (withCoins (moved n key v E)) F (ask (.close k y t)) (T, s) = mean (known v s₀ y (y.S \ C)) fun e =>
      mean (each k.n fun i => gauss k.hidden (t i + e.2 i)) fun z => mean (each k.n fun i => gauss (k.rest (y.S \ C)) ((0 : Fin k.n → ℝ) i)) fun r =>
        F (fun i => (r i + z i) % k.m) (T, s.add (shift v y) (y.S \ C) e.1 fun i => r i - (0 : Fin k.n → ℝ) i) := by
  rw [val_close v good e, show known v s y (y.S \ C) = known v s₀ y (y.S \ C) by unfold known Held.known; rw [e₀]]
  refine congrArg _ (funext fun e => ?_)
  simp only [whole, Lock.each_pmf_map, mean_map]
  refine congrArg _ (funext fun z => ?_)
  have := each_shift (rest_ne (k := k) ne) 0 z fun r => F (fun i => r i % k.m) (T, s.add (shift v y) (y.S \ C) e.1 fun i => r i - z i)
  simpa only [Pi.zero_apply, zero_add, Pi.add_apply, Int.cast_add, add_sub_cancel_right, sub_zero] using this
end Graupel.Falls.Sums.Offset
