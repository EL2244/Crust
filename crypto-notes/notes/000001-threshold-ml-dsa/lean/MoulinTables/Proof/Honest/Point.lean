import MoulinTables.Proof.Honest.Format
import Common.Tools.GaussMass

/-! # One point at which all tests pass: the ranking, the candidate zero and the format -/
noncomputable section
namespace MoulinTables.Honest
open Common Common.KeyOnly Function Classical
open Finset hiding image
open MoulinCores (Chal commitment Valid signature)
open Moulin (Digits phase bucket offsetBy column ranked score)
variable {p : Profile}

/-! ## The ranking -/
theorem sorted_injective {n : ℕ} (le : Fin (n + 1) → Fin (n + 1) → Bool) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : ((List.finRange (n + 1)).mergeSort le).getD i 0 = ((List.finRange (n + 1)).mergeSort le).getD j 0) : i = j := by
  have l : ((List.finRange (n + 1)).mergeSort le).length = n + 1 := by simp
  have d : ((List.finRange (n + 1)).mergeSort le).Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange _)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
  exact (d.getElem_inj_iff).1 h
theorem sorted_head {n : ℕ} (f : Fin (n + 1) → ℤ) (h : ∀ k, f 0 ≤ f k) :
    ((List.finRange (n + 1)).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k').getD 0 0 = 0 := by
  have s := List.pairwise_mergeSort (le := fun k k' : Fin (n + 1) => decide (f k < f k' ∨ f k = f k' ∧ k ≤ k'))
    (fun a b c x y => by simp only [decide_eq_true_eq, Fin.le_def] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.le_def]; omega) (List.finRange (n + 1))
  have m : (0 : Fin (n + 1)) ∈ (List.finRange (n + 1)).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k' := by simp
  generalize (List.finRange (n + 1)).mergeSort (fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k') = l at s m
  cases l with
  | nil => rfl
  | cons a l =>
    rcases List.mem_cons.1 m with e | e
    · exact e.symm
    · have := (List.pairwise_cons.1 s).1 0 e
      have := h a
      simp only [decide_eq_true_eq, Fin.le_def, Fin.val_zero] at *
      exact Fin.ext (by show a.val = 0; omega)
theorem ranked_injective (A : Mat) (w : Digits) : Injective (ranked A w) := fun i j h =>
  Fin.ext (sorted_injective (n := 8191) _ (by omega) (by omega) h)
theorem score_nonneg (w : Digits) : 0 ≤ score w := sum_nonneg fun _ _ => sq_nonneg _
/-- An offset number 0 with the score 0 comes first. -/
theorem ranked_zero {A : Mat} {w : Digits} (h : score (offsetBy A w 0) = 0) : ranked A w 0 = 0 := by
  have := sorted_head (n := 8191) (fun k => score (offsetBy A w k)) fun k => h.le.trans (score_nonneg _)
  unfold ranked; exact this

/-! ## Small digits -/
theorem phase_near (x : Fq) : ∃ m : ℕ, (((2 ^ 15 * x.val + q) / (2 * q) : ℕ) : ZMod (2 ^ 14)) = m ∧
    |2 * (q : ℤ) * (m : ℤ) - 2 ^ 15 * (x.val : ℤ)| ≤ (q : ℤ) := ⟨_, rfl, by rw [abs_le]; simp only [q]; omega⟩
/-- Four rounded values whose sum is small give a small digit. -/
theorem four_small (a b c e : Vec 6 Fq) (i) {ε : ℤ} (h : (a + b + c + e) i = ε) (hε : |ε| ≤ 52000) :
    ∃ m : ℤ, |m| ≤ 104 ∧ (phase a + phase b + phase c + phase e) i = m := by
  obtain ⟨m₁, e₁, b₁⟩ := phase_near (a i); obtain ⟨m₂, e₂, b₂⟩ := phase_near (b i)
  obtain ⟨m₃, e₃, b₃⟩ := phase_near (c i); obtain ⟨m₄, e₄, b₄⟩ := phase_near (e i)
  have d : ((q : ℕ) : ℤ) ∣ (a i).val + (b i).val + (c i).val + (e i).val - ε := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id]
    rw [← h]; simp
  obtain ⟨t, ht⟩ := d
  refine ⟨m₁ + m₂ + m₃ + m₄ - 16384 * t, ?_, ?_⟩
  · simp only [q, abs_le] at *; push_cast at *; omega
  · simp only [Pi.add_apply, phase, e₁, e₂, e₃, e₄]; push_cast
    rw [show (16384 : ZMod (2 ^ 14)) = 0 from by decide +kernel]; ring
theorem small_digit {x : ZMod (2 ^ 14)} {m : ℤ} (hm : |m| ≤ 104) (h : x = m) :
    (((x + 512).val / 1024 : ℕ) : ZMod 16) = 0 ∧ max 0 ((122 : ℤ) - 512 + |((x.val + 512) % 1024 : ℕ) - (512 : ℤ)|) = 0 := by
  rw [abs_le] at hm
  have a : ((x + 512).val : ℤ) = m + 512 := by
    rw [h, show ((m : ZMod (2 ^ 14)) + 512) = ((m + 512 : ℤ) : ZMod (2 ^ 14)) by push_cast; rfl, ZMod.val_intCast]; push_cast; omega
  have b : (x.val : ℤ) = m % 16384 := by rw [h, ZMod.val_intCast]; rfl
  refine ⟨by rw [show (x + 512).val / 1024 = 0 by omega]; rfl, max_eq_left ?_⟩
  have : |(((x.val + 512) % 1024 : ℕ) : ℤ) - 512| ≤ 104 := by rw [abs_le]; omega
  omega

/-! ## The point -/
/-- The shift zero. -/
def still : Plus := fun _ => 4
theorem still_int : modq still.int = 0 := funext fun _ => by simp [modq, Plus.int, still]
/-- The sums of an attempt with the total noise `(-o₀, 0)` and the mask `μ`. -/
def quiet (A : Mat) (μ : Vec 5 Fq) : Sums := (-offset 0 - μ, A.app μ)
theorem digits_small {r T : ℕ} (hr : 11 ≤ r) (hT : T ≤ 25) : q * T / 2 ^ (r + 1) ≤ 51150 :=
  (Nat.div_le_div (Nat.mul_le_mul_left q hT) (Nat.pow_le_pow_right two_pos (show 12 ≤ r + 1 by omega)) (by norm_num)).trans (by norm_num [q])

/-- At this point the offset of rank 0 is number 0, and its candidate is 0. -/
theorem quiet_candidate (hp : p.rank = ranked) {r : ℕ} (hr : 11 ≤ r) {A : Mat} {μ : Vec 5 Fq} {d : List (Vec 6 Fq)} (hT : d.length ≤ 25)
    (hd : d.sum = (quiet A μ).2) {w : Digits} (hw : w = committed r A (quiet A μ).1 d) :
    p.chosen A w still 0 = 0 ∧ p.candidate A w still 0 = 0 := by
  have small (i) : ∃ m : ℤ, |m| ≤ 104 ∧ offsetBy A (w + phase (A.app (modq still.int))) 0 i = m := by
    obtain ⟨ε, hε, e⟩ := digits_near r i d
    have := digits_small hr hT
    rw [offsetBy, hw, committed]
    refine four_small _ _ _ _ i (ε := ε) ?_ (hε.trans (by omega))
    have o := congrFun (app_offset A 0) i
    have z : A.app (quiet A μ).1 i = -A.app (offset 0) i - A.app μ i := by
      rw [quiet, app_sub, ← zero_sub, app_sub, app_zero]; simp
    simp only [Pi.add_apply] at o ⊢
    rw [e, hd, z, still_int, app_zero, add_assoc, ← o, quiet]; simp only [Pi.zero_apply]; ring
  have r0 : p.chosen A w still 0 = 0 := by
    rw [Profile.chosen, hp]
    exact ranked_zero (sum_eq_zero fun i _ => by obtain ⟨m, a, b⟩ := small i; rw [(small_digit a b).2]; rfl)
  refine ⟨r0, funext fun i => ?_⟩
  obtain ⟨m, a, b⟩ := small i
  show bucket (offsetBy A _ (p.chosen A w still 0)) i = 0
  rw [r0]; exact (small_digit a b).1

theorem firstRank_zero {c : Fin 16 → Chal} (h : Admitted (c 0)) : firstRank c = some 0 := by
  rw [firstRank, List.finRange_succ, List.find?_cons_of_pos (by simpa using h)]

section
variable (hp : p.rank = ranked) {r : ℕ} (hr : 11 ≤ r) {H : Bytes → Out} {key : Key} {V : Vault p} {l : Listing p} {x : Position}
  {d : List (Vec 6 Fq)} (hT : d.length ≤ 25) (hd : d.sum = (quiet key.1.2 (V.nonces x.attempt).mask).2)
  (hw : x.commit = committed r key.1.2 (quiet key.1.2 (V.nonces x.attempt).mask).1 d)
include hp hr hT hd hw
theorem quiet_chal : chalAt H key l x still 0 = sampleInBall (H (commitment H key.pub.pk l.msg 0)) := by
  rw [chalAt, hashAt, (quiet_candidate hp hr hT hd hw).2]
theorem quiet_rank (hc : Admitted (sampleInBall (H (commitment H key.pub.pk l.msg 0)))) : firstRank (chalAt H key l x still) = some 0 :=
  firstRank_zero (by rwa [quiet_chal hp hr hT hd hw])
/-- The tests of the format hold. -/
theorem quiet_formed (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) : let s := quiet key.1.2 (V.nonces x.attempt).mask
    Formed key V (digitError r d.length) x (chalAt H key l x still 0) s (sigAt H key V l x still 0 s) := by
  intro s
  obtain ⟨r0, c0⟩ := quiet_candidate hp hr hT hd hw
  set c := chalAt H key l x still 0 with hc
  have z : (V.nonces x.attempt).mask + modq (scale c key.2.1) + s.1 + modq still.int + offset 0 = modq (scale c key.2.1) := by
    rw [still_int]; simp only [s, quiet]; abel
  have σ : sigAt H key V l x still 0 s = signature key.pub (hashAt H key l x still 0) c 0 (modq (scale c key.2.1)) := by
    rw [sigAt, Profile.assemble, ← hc]
    exact congrArg₂ _ c0 (by rw [show p.chosen key.pub.1.2 x.commit still 0 = 0 from r0]; exact z)
  have gap : size (centred (modq (scale c (low key.pub.2) - scale c key.2.2))) ≤ 200704 + 196 :=
    (size_centred_modq _).trans ((size_sub_le _ _).trans (add_le_add (size_scale_challenge_int _ (size_low_le _)) (size_scale_challenge_int _ h2)))
  have low0 : size (lowBits 0) = 0 := Nat.le_zero.1 (size_le_iff.2 fun i => (by decide +kernel : (decompose 0).2.natAbs ≤ 0))
  have high0 : highBits 0 = 0 := funext fun i => (by decide +kernel : useHint false 0 = 0)
  rw [σ]
  refine ⟨((size_centred_modq _).trans (size_scale_challenge_int _ h1)).trans_lt (by norm_num), ?_, ?_⟩
  · have := digits_small hr hT
    rw [show s.2 - key.1.2.app (V.nonces x.attempt).mask = 0 from sub_self _, sub_zero, digitError]; omega
  · have e := point key c 0 0 0 0 0
    simp only [app_zero, add_zero, zero_add, sub_zero] at e
    have hb := highBits_stable (w := 0) (s := modq (scale c (low key.pub.2) - scale c key.2.2)) (by omega)
    rw [zero_add, high0, ← e] at hb
    have : (signature key.pub (hashAt H key l x still 0) c 0 (modq (scale c key.2.1))).h = fun _ => false := funext fun i => by
      simp only [signature, decide_eq_false_iff_not, not_not]; exact congrFun hb i
    rw [this]; simp [weight]
end

end MoulinTables.Honest
