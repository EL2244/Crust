import Refine.MoulinMajority.Proof.Decode.Arith
import MoulinMajority.Proof.RunCopyJudgeEq
/-! # One field beside a pair of fields -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Finset Polynomial
variable {G : MoulinMajority.Setup} {ρ n t : ℕ} {σ : ℕ → MoulinMajority.Party G}

theorem Committee.injOn (R : Committee G ρ n t σ) : Set.InjOn σ (Icc 1 n : Finset ℕ) := fun a ha b hb e => by
  rw [← R.point a ha, e, R.point b hb]
theorem Committee.at_home (R : Committee G ρ n t σ) {s : ℕ} (h : s ∈ Icc 1 n) : σ s ∈ G.members ρ := R.on ▸ mem_image_of_mem _ h
theorem Committee.mem_map (R : Committee G ρ n t σ) {l : List ℕ} (hl : ∀ s ∈ l, s ∈ Icc 1 n) {s : ℕ} (h : s ∈ Icc 1 n) :
    σ s ∈ l.map σ ↔ s ∈ l := by
  refine ⟨fun hm => ?_, List.mem_map_of_mem⟩
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
  exact R.injOn (hl a ha) h e ▸ ha

structure Half (K : Type) [_root_.Field K] where
  down : MoulinMajority.Twin →+* K
  up : K →+ MoulinMajority.Twin
  back : ∀ y, down (up y) = y
  mul : ∀ x y, up (down x * y) = x * up y
def halfP : Half Moulin.Fp := ⟨RingHom.fst _ _, AddMonoidHom.inl _ _, fun _ => rfl, fun _ _ => by ext <;> simp⟩
def halfQ : Half Common.Fq := ⟨RingHom.snd _ _, AddMonoidHom.inr _ _, fun _ => rfl, fun _ _ => by ext <;> simp⟩
variable {K : Type} [_root_.Field K] (H : Half K)

theorem Half.curve_up {f : ℕ} {a : K[X]} (ha : a.natDegree ≤ f) (w : ℕ → MoulinMajority.Twin) (s : ℕ) :
    MoulinMajority.curve f (fun k => H.up (a.coeff k) + w k) s = H.up (a.eval (s : K)) + MoulinMajority.curve f w s := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ha), map_sum, MoulinMajority.curve, MoulinMajority.curve, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_add, smul_eq_mul, ← H.mul, map_pow, map_natCast, mul_comm]
def Half.drop (f : ℕ) (c w : ℕ → MoulinMajority.Twin) : K[X] := ∑ k ∈ range (f + 1), C (H.down (c k - w k)) * X ^ k
theorem Half.drop_degree (f : ℕ) (c w : ℕ → MoulinMajority.Twin) : (H.drop f c w).natDegree ≤ f :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.1 hk))
theorem Half.drop_eval {f : ℕ} {c w : ℕ → MoulinMajority.Twin} {s : ℕ} {y : K} (h : MoulinMajority.curve f c s = H.up y + MoulinMajority.curve f w s) :
    (H.drop f c w).eval (s : K) = y := by
  have : H.down (MoulinMajority.curve f c s - MoulinMajority.curve f w s) = y := by rw [h, add_sub_cancel_right, H.back]
  rw [← this, MoulinMajority.curve, MoulinMajority.curve, ← sum_sub_distrib, map_sum, Half.drop, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [← smul_sub, smul_eq_mul, map_mul, map_pow, map_natCast, eval_mul, eval_C, eval_pow, eval_X, mul_comm]

theorem off_congr {v : MoulinMajority.Party G → MoulinMajority.Twin} {c c' : ℕ → MoulinMajority.Twin} (h : ∀ k ≤ G.f ρ, c k = c' k) (s : List (MoulinMajority.Party G)) :
    MoulinMajority.off ρ v c s = MoulinMajority.off ρ v c' s := List.filter_congr fun i _ => by simp only [MoulinMajority.curve_congr'' h]
variable (R : Committee G ρ n t σ) {S : List ℕ} (hS : ∀ s ∈ S, s ∈ Icc 1 n) {v : MoulinMajority.Party G → MoulinMajority.Twin} {u : ℕ → K} {w : ℕ → MoulinMajority.Twin}
  (hv : ∀ s ∈ S, v (σ s) = H.up (u s) + MoulinMajority.curve (G.f ρ) w s)
include R hS hv
theorem off_up {a : K[X]} (ha : a.natDegree ≤ G.f ρ) {Z : List ℕ} (hZ : Z ⊆ S) :
    MoulinMajority.off ρ v (fun k => H.up (a.coeff k) + w k) (Z.map σ) = (offK a u Z).map σ := by
  rw [MoulinMajority.off, offK, List.filter_map]
  congr 1
  refine List.filter_congr fun s hs => ?_
  simp only [Function.comp, R.point s (hS s (hZ hs)), H.curve_up ha, hv s (hZ hs), ne_eq, add_left_inj, decide_eq_decide]
  exact not_congr ⟨fun e => by rw [← H.back (a.eval _), e, H.back], fun e => by rw [e]⟩
theorem fit_half {Y : List ℕ} (hY : Y ⊆ S) : (MoulinMajority.fit G.point (Y.map σ).toFinset (G.f ρ) v).isSome ↔ Fits (G.f ρ) Y u := by
  rw [MoulinMajority.fit_isSome]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨H.drop (G.f ρ) c w, H.drop_degree _ _ _, fun s hs => H.drop_eval ?_⟩
    rw [← hv s (hY hs), hc _ (List.mem_toFinset.2 (List.mem_map_of_mem hs)), R.point s (hS s (hY hs))]
  · rintro ⟨a, ha, h⟩
    refine ⟨fun k => H.up (a.coeff k) + w k, fun j hj => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    rw [R.point s (hS s (hY hs)), H.curve_up ha, h s hs, hv s (hY hs)]
theorem decode_half {Y : List ℕ} (hY : Y ⊆ S) (hd : Y.Nodup) :
    (MoulinMajority.decode ρ v (Y.map σ) = none ∧ decodeK (G.f ρ) u Y = none) ∨ ∃ c a, MoulinMajority.decode ρ v (Y.map σ) = some c ∧
      decodeK (G.f ρ) u Y = some a ∧ ∀ Z, Z ⊆ S → MoulinMajority.off ρ v c (Z.map σ) = (offK a u Z).map σ := by
  have key : (G.f ρ < (Y.map σ).length ∧ ∃ c, (MoulinMajority.off ρ v c (Y.map σ)).length ≤ ((Y.map σ).length - G.f ρ - 1) / 2) ↔
      (G.f ρ < Y.length ∧ ∃ a : K[X], a.natDegree ≤ G.f ρ ∧ (offK a u Y).length ≤ (Y.length - G.f ρ - 1) / 2) := by
    rw [List.length_map]
    refine and_congr_right fun _ => ⟨fun ⟨c, hc⟩ => ⟨H.drop (G.f ρ) c w, H.drop_degree _ _ _, le_trans ?_ hc⟩,
      fun ⟨a, ha, h⟩ => ⟨_, by rwa [off_up H R hS hv ha hY, List.length_map]⟩⟩
    rw [MoulinMajority.off, offK, List.filter_map, List.length_map]
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun s hs h => ?_
    simp only [Function.comp, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h ⊢
    intro e
    exact h (H.drop_eval (by rw [← hv s (hY hs), ← e, R.point s (hS s (hY hs))]))
  unfold MoulinMajority.decode decodeK
  by_cases h : G.f ρ < Y.length ∧ ∃ a : K[X], a.natDegree ≤ G.f ρ ∧ (offK a u Y).length ≤ (Y.length - G.f ρ - 1) / 2
  · refine .inr ⟨_, _, dif_pos (key.2 h), dif_pos h, fun Z hZ => ?_⟩
    obtain ⟨ha, hr⟩ := h.2.choose_spec
    rw [← off_up H R hS hv ha hZ]
    have := MoulinMajority.near_unique R.ok (hd.map_on fun a ha b hb e => R.injOn (hS a (hY ha)) (hS b (hY hb)) e)
      (fun i hi => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hi; exact R.at_home (hS s (hY hs)))
      (key.2 h).1 (key.2 h).2.choose_spec (c' := fun k => H.up (h.2.choose.coeff k) + w k)
      (by rwa [off_up H R hS hv ha hY, List.length_map, List.length_map])
    exact off_congr this _
  · exact .inl ⟨dif_neg (fun x => h (key.1 x)), dif_neg h⟩
end Refine.Moulin.Plan
