import Refine.MoulinCore.Proof.Fips.Math
open Common
/-! # SampleInBall byte by byte -/
noncomputable section
namespace Refine.Moulin.Fips
open Rust moulin_core
open Shared.Games Function

def sign (t : ℕ → Fin 256) (i : ℕ) : ℤ := if (t ((i - 207) / 8)).val.testBit ((i - 207) % 8) then -1 else 1
def ballStep (t : ℕ → Fin 256) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j (sign t s.2), s.2 + 1) else s
/-- The coefficients and the next place after n bytes from byte 8 on. -/
def ballRun (t : ℕ → Fin 256) : ℕ → (ℕ → ℤ) × ℕ
  | 0 => (fun _ => 0, 207)
  | n + 1 => ballStep t (ballRun t n) (t (8 + n))
theorem ballRun_fold (t : ℕ → Fin 256) (n : ℕ) :
    ballRun t n = ((List.range' 8 n).map t).foldl (ballStep t) (fun _ => 0, 207) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range'_concat, List.map_append, List.foldl_append, ← ih, Nat.one_mul]; rfl
theorem ballRun_still (t : ℕ → Fin 256) {n : ℕ} (h : (ballRun t n).2 = 256) : ∀ k, ballRun t (n + k) = ballRun t n
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, ballRun, ballRun_still t h k, ballStep, if_neg (by omega)]
theorem ballRun_end (t : ℕ → Fin 256) {n m : ℕ} (h : (ballRun t n).2 = 256) (h' : (ballRun t m).2 = 256) : ballRun t n = ballRun t m := by
  rcases le_total n m with le | le
  · rw [← Nat.add_sub_cancel' le, ballRun_still t h]
  · rw [← Nat.add_sub_cancel' le, ballRun_still t h']
theorem rest_eq (t : ℕ → Fin 256) : (List.ofFn fun i : Fin 256 => t i).drop 8 = (List.range' 8 248).map t :=
  List.ext_getElem (by simp only [List.length_drop, List.length_ofFn, List.length_map, List.length_range']) fun i _ _ => by
    simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Nat.one_mul]
/-- SampleInBall is the run over 248 bytes. -/
theorem ball_eq (t : ℕ → Fin 256) (k : Fin 256) : sampleInBall (fun i => t i) k = (ballRun t 248).1 k := by
  rw [sampleInBall, rest_eq, ballRun_fold]
  refine congrFun (congrArg Prod.fst (List.foldl_ext _ _ _ ?_)) _
  rintro ⟨c, i⟩ j -
  rw [ballStep]
  split_ifs with h
  · have : (Fin.ofNat 256 ((i - 207) / 8)).val = (i - 207) / 8 := Nat.mod_eq_of_lt (by omega)
    simp only [if_pos h, sign, this]
  · exact if_neg h
theorem count_eq (t : ℕ → Fin 256) : ((List.ofFn fun i : Fin 256 => t i).drop 8 |>.foldl
    (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) 207) = (ballRun t 248).2 := by
  rw [rest_eq, ballRun_fold]
  refine List.foldl_hom Prod.snd (init := (fun _ => 0, 207)) fun s j => ?_
  rw [ballStep]
  split_ifs <;> rfl

theorem ballRun_inv (t : ℕ → Fin 256) (n : ℕ) : 207 ≤ (ballRun t n).2 ∧ (ballRun t n).2 ≤ 256 ∧
    (∀ k, (ballRun t n).1 k = 0 ∨ (ballRun t n).1 k = 1 ∨ (ballRun t n).1 k = -1) ∧ (∀ k, (ballRun t n).2 ≤ k → (ballRun t n).1 k = 0) ∧
    ∑ k ∈ Finset.range 256, (ballRun t n).1 k ^ 2 = (ballRun t n).2 - 207 := by
  induction n with
  | zero => simp [ballRun]
  | succ n ih =>
    rw [ballRun, ballStep]
    generalize ballRun t n = s at ih
    generalize t (8 + n) = j
    obtain ⟨c, i⟩ := s
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    split_ifs with h
    swap; · exact ⟨h1, h2, h3, h4, h5⟩
    dsimp only at *
    have hs : sign t i = 1 ∨ sign t i = -1 := by rw [sign]; split_ifs <;> simp
    refine ⟨by omega, by omega, fun k => ?_, fun k hk => ?_, ?_⟩
    · simp only [update_apply]; split_ifs
      exacts [.inr hs, h3 _, h3 _]
    · rw [update_of_ne (by omega), update_of_ne (by omega), h4 k (by omega)]
    · have sq (f : ℕ → ℤ) (a : ℕ) (ha : a < 256) (x : ℤ) :
          ∑ k ∈ Finset.range 256, update f a x k ^ 2 = ∑ k ∈ Finset.range 256, f k ^ 2 - f a ^ 2 + x ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 ha), ← Finset.add_sum_erase _ (f · ^ 2) (Finset.mem_range.2 ha), update_self,
          Finset.sum_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]]
        ring
      have one : sign t i ^ 2 = 1 := by rcases hs with e | e <;> simp [e]
      have same : update c i (c j) j = c j := by rw [update_apply]; split_ifs <;> rfl
      rw [sq _ _ j.isLt, sq _ _ h.1, h5, h4 i le_rfl, one, same]
      push_cast; ring
theorem ball_entry (o : Out) (k : Fin 256) : sampleInBall o k = 0 ∨ sampleInBall o k = 1 ∨ sampleInBall o k = -1 := by
  have e : o = fun i : Fin 256 => wide o i := funext fun i => (wide_val o i).symm
  rw [e, ball_eq]
  exact (ballRun_inv _ _).2.2.1 k
theorem ball_weight (o : Out) (h : ((List.ofFn o).drop 8 |>.foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) 207) = 256) :
    ∑ k, sampleInBall o k ^ 2 = 49 := by
  have e : o = fun i : Fin 256 => wide o i := funext fun i => (wide_val o i).symm
  rw [e] at h ⊢
  rw [count_eq] at h
  have := (ballRun_inv (wide o) 248).2.2.2.2
  rw [h, Finset.sum_range] at this
  simp only [ball_eq]
  exact this
end Refine.Moulin.Fips
