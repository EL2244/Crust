import Refine.Nilas.Proof.Seeded.BoxEarly
import Refine.Nilas.Proof.Seeded.BoxMidTop
import Refine.Nilas.Proof.Seeded.BoxEndTop
/-! # Two steps lead from the real box to the ideal one -/
noncomputable section
namespace Refine.Nilas.Seeded
open Common Common.Hop Rust Classical Function Refine.Nilas.Code
open Rime.Keygen.Shown (any tabled late_le)

theorem own_none {Q α Q' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer Unit R α Unit R' Bool) (o : Q → Bool)
    (c : Q' ⊕ L.Z → Bool) (first : ∀ i, Law.Calls c (L.first i) 0) (step : ∀ x s, ¬ o x → Law.Calls c (L.host x s) 0)
    (last : ∀ a s, Law.Calls c (L.last a s) 0) (B : Unit → Prog Q R α) : L.Own o c B 0 := by
  have mine (p : Prog Q R α) : ∀ s k, L.Mine o c p s k := by
    induction p with
    | ret a => exact fun s k => Law.calls_mono (last a s) (Nat.zero_le _)
    | draw q f ih => exact fun s k b _ => ih b s k
    | ask x f ih =>
      intro s k; by_cases hx : o x = true
      · exact (if_pos hx).mpr fun r => ih r s k
      · exact (if_neg hx).mpr (Law.spends_of_calls (k := 0) (step x s hx) (Nat.zero_le _) fun r m _ => ih r.1 r.2 m)
  exact fun i => Law.spends_of_calls (k := 0) (first i) le_rfl fun y m _ => mine _ _ _
def isAsk {K : ℕ} {X : Type} : Keyed.Call Dig (any (H := Fin K) (X := X)) → Bool | .ask .. => true | _ => false
theorem card_dig : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, show (256 : ℝ) = 2 ^ 8 by norm_num,
    ← pow_mul]
/-- One step through a layer whose own calls ask nothing. -/
theorem one_step {K : ℕ} {X : Type} (L : Layer Unit Ask.Reply Bool Unit (Keyed.Call.Reply (N := Dig) (fun _ : X => Fresh)
    (any (H := Fin K))) Bool) (s : L.σ) (pro : L.Profile Ask.isAsk isAsk fun k => max k 1)
    (B : Caller Ask.Reply) (own : L.Own Ask.isAsk (onBelow isAsk) B 0) (v : Gains) (hv : v.Bounds Ask.isAsk B) :
    Near ((Keyed.early any fun _ => unif Fresh).chance (L.run B)) ((tabled fun _ => unif Fresh).chance (L.run B))
      (v.hideX 1 0 (K / 2 ^ 512)) (v.hideE 1 0 (K / 2 ^ 512) + K ^ 2 / (2 * 2 ^ 512)) := by
  have pass := (Hop.passes _ _ _ _ _ _ _ _ L _ _ _ pro).1 ⟨s⟩ B v 0 own hv
  have := Hop.keys Dig (Fin K) X (fun _ => Fresh) any (fun _ => unif Fresh) K (L.run B) _
    (fun x => (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)) (by convert pass using 2 with x; cases x <;> rfl)
  rw [card_dig, Fintype.card_fin] at this
  refine le_trans this (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (late_le _ _) _)) _)

variable (weak : Bool) (K : ℕ)
theorem profile1 : (L1 weak K).Profile Ask.isAsk isAsk fun k => max k 1 := fun x s hx => by
  rcases x with ⟨b, z⟩ | _ | _ | _ <;> try cases hx
  refine ⟨_, rfl, fun k => ?_⟩
  split
  · exact weigh_below rfl (le_max_left ..)
  · exact weigh_side _ (le_max_right ..)
theorem profile2 : (L2 weak K).Profile Ask.isAsk isAsk fun k => max k 1 := fun x s hx => by
  rcases x with ⟨_ | _, z⟩ | _ | _ | _ <;> try cases hx
  all_goals refine ⟨_, rfl, fun k => ?_⟩
  · dsimp only
    split
    · split
      · split
        · trivial
        · exact ⟨le_max_right .., fun _ => trivial⟩
      · exact ⟨le_max_right .., fun _ => trivial⟩
    · exact ⟨le_max_right .., fun _ => trivial⟩
  · split
    · exact weigh_below rfl (le_max_left ..)
    · exact ⟨le_max_right .., fun _ => trivial⟩
theorem own1 (B : Caller Ask.Reply) : (L1 weak K).Own Ask.isAsk (onBelow isAsk) B 0 := by
  refine own_none (L1 weak K) _ _ (fun _ => trivial) (fun x s hx => ?_) (fun _ _ => trivial) B
  rcases x with _ | _ | _ | _
  · exact (hx rfl).elim
  all_goals simp only [L1, host1]; split
  · exact ⟨le_rfl, fun _ _ _ => trivial⟩
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem calls_showAll (ls : List ℕ) (l : List (ℕ × Dig)) : Law.Calls (onBelow isAsk) (showAll K ls l) 0 := by
  induction ls generalizing l with
  | nil => trivial
  | cons ℓ ls ih =>
    rw [showAll]; split
    · exact ⟨le_rfl, fun _ => ih _⟩
    · exact ih _
theorem own2 (B : Caller Ask.Reply) : (L2 weak K).Own Ask.isAsk (onBelow isAsk) B 0 := by
  refine own_none (L2 weak K) _ _ (fun _ => trivial) (fun x s hx => ?_) (fun _ _ => trivial) B
  rcases x with _ | _ | _ | _
  · exact (hx rfl).elim
  all_goals simp only [L2, host2]; split
  · refine ⟨le_rfl, fun _ => ?_⟩
    split
    · exact ⟨le_rfl, fun _ _ _ => trivial⟩
    · exact fun _ _ => trivial
  · trivial
  · split
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  · trivial
  · exact ⟨le_rfl, fun _ => calls_add (n := 0) (m := 0) (p := showAll K _ _) (calls_showAll K _ _) fun _ => trivial⟩
  · trivial

theorem near_twice {a b c d x e : ℝ} (h1 : Near a b x e) (hb : b ≤ c) (h2 : Near c d x e) (d0 : 0 ≤ d) (c0 : 0 ≤ c)
    (x0 : 0 ≤ x) (e0 : 0 ≤ e) : Near a d (2 * x) (2 * e) := by
  have k : √(c + e) ≤ √(d + 2 * e) + x := by
    have m : √(d + e) ≤ √(d + 2 * e) := Real.sqrt_le_sqrt (by linarith)
    have s1 := Real.sq_sqrt (show 0 ≤ d + e by linarith)
    have s2 := Real.sq_sqrt (show 0 ≤ d + 2 * e by linarith)
    have s3 := Real.sq_sqrt c0
    have n1 := Real.sqrt_nonneg c
    have n2 := Real.sqrt_nonneg (d + e)
    have h : √c ≤ √(d + e) + x := h2
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_self_le_mul_self n1 h, mul_le_mul_of_nonneg_left m x0]
  have h : √a ≤ √(b + e) + x := h1
  have m : √(b + e) ≤ √(c + e) := Real.sqrt_le_sqrt (by linarith)
  show √a ≤ √(d + 2 * e) + 2 * x
  linarith
theorem nested_of (mid : MidLe) (fin : EndLe) : Nested := fun weak K B v hv => by
  intro μ hX hE
  have h1 := one_step (L1 weak K) ⟨[], [], []⟩ (profile1 weak K) B (own1 weak K B) v hv
  have h2 := one_step (L2 weak K) ⟨⟨[], [], []⟩, [], []⟩ (profile2 weak K) B (own2 weak K B) v hv
  have h := near_twice h1 (mid weak K B) h2 (chance_nonneg ..) (chance_nonneg ..) hX (add_nonneg hE (by positivity))
  rw [earlyEq]
  refine le_trans h (add_le_add_left (Real.sqrt_le_sqrt (add_le_add (fin weak K B) (le_of_eq ?_))) _)
  rw [mul_add, ← div_div, div_right_comm, mul_div_cancel₀ _ two_ne_zero]
theorem nested : Nested := nested_of midLe endLe
end Refine.Nilas.Seeded
