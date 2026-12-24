-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyCheckFold`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckRound
open Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
abbrev masks : _root_.Cost.Rep (ℕ → Kp) := lower 4100 four
abbrev sums : _root_.Cost.Rep Sums := table four
def pieces (R : Fold) (n : ℕ) : ℕ := min R.len ((n + R.size - 1) / R.size)
def Stops (R : Fold) (C : Pairing) (n : ℕ) : Prop := ∀ k, n ≤ k → k < R.len * R.size → xy C k = 0
theorem pieces_le (R : Fold) (n : ℕ) : pieces R n * R.size ≤ n + R.size :=
  (Nat.mul_le_mul_right _ (min_le_right ..)).trans ((Nat.div_mul_le_self ..).trans (by omega))
theorem sum_pieces {R : Fold} {C : Pairing} (h : Stops R C n) (f : ℕ → Kp × Kp → Kp) (hf : ∀ j, f j 0 = 0) (e : a < R.size) :
    ∑ j ∈ range R.len, f j (xy C (j * R.size + a)) = ∑ j ∈ range (pieces R n), f j (xy C (j * R.size + a)) := by
  refine (sum_subset (range_subset_range.2 (min_le_left ..)) fun j g g' => ?_).symm
  rw [mem_range] at g g'
  have h1 := Nat.mul_le_mul_right R.size (show (n + R.size - 1) / R.size ≤ j by omega)
  have h2 := Nat.lt_div_mul_add (a := n + R.size - 1) (show 0 < R.size by omega)
  have h3 := Nat.mul_le_mul_right R.size (show j + 1 ≤ R.len from g)
  rw [Nat.succ_mul] at h3
  rw [h _ (by omega) (by omega), hf]
def crossed (W : ℕ → Fp) (J S : ℕ) (C : Pairing) : Kp :=
  ∑ n ∈ range S, (∑ j ∈ range J, W j • C.x (j * S + n)) * (∑ j ∈ range J, W j • C.y (j * S + n))
theorem masked_eq {R : Fold} {C : Pairing} (h : Stops R C n) (ρ : ℕ → Kp) (m : ℕ) : R.masked C ρ m =
    crossed (fun a => if a < R.len then weightP R.len R.at (R.at (if m < R.first then m else m + 1)) a else 0) (pieces R n) R.size C - ρ m := by
  simp only [Fold.masked, Fold.H, Fold.ext, Check.through, weightAt_map, crossed]
  refine congrArg (· - ρ m) (sum_congr rfl fun a e => congrArg₂ _ ?_ ?_)
  · refine (sum_pieces h (fun j z => weightP _ _ _ j • z.1) (by simp) (mem_range.1 e)).trans (sum_congr rfl fun j g => ?_)
    rw [if_pos ((mem_range.1 g).trans_le (min_le_left ..))]; rfl
  · refine (sum_pieces h (fun j z => weightP _ _ _ j • z.2) (by simp) (mem_range.1 e)).trans (sum_congr rfl fun j g => ?_)
    rw [if_pos ((mem_range.1 g).trans_le (min_le_left ..))]; rfl
theorem loops_le {J S N : ℕ} (h : J * S ≤ N) : S * (J * a + b) ≤ N * a + S * b := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm S J]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
theorem crossed_made : Made 3000 fun g => ∀ E (W : ℕ → Fp) (J S : ℕ) (C : Pairing) u₁ u₂ u₃ u₄, Has (table fp) W u₁ → Has (upto 2049) J u₂ →
    Has (upto 2048) S u₃ → Has pairing C u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (crossed W J S C) four g (S * (J * 43200 + 620000) + 20) := by
  apply Exists.intro; refine ⟨fun E W J S C u₁ u₂ u₃ u₄ _ hJ hS _ => ?_, ?_⟩
  · have e₁ := hJ.out.2; have e₂ := hS.out.2
    have h1 := fun (i : Held (upto 2048)) (q : Held (sized (wd 8) : _root_.Cost.Rep (Fin 8))) (j : Held (upto 2049)) =>
      Ev.le (n := 410) (ev_pair (seekAs E (pair (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) i.w) q.w) j.w) (W j.a) fp)
        (ev_val4 (seek E _ (C.x (j.a * S + i.a))) (seek E _ q.a))) (by decide +kernel)
    have h2 := fun (i : Held (upto 2048)) (q : Held (sized (wd 8) : _root_.Cost.Rep (Fin 8))) (j : Held (upto 2049)) =>
      Ev.le (n := 410) (ev_pair (seekAs E (pair (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) i.w) q.w) j.w) (W j.a) fp)
        (ev_val4 (seek E _ (C.y (j.a * S + i.a))) (seek E _ q.a))) (by decide +kernel)
    have hn := fun w w' => (⟨_, 9, rfl, ⟨hJ.out.1, le_rfl⟩, le_rfl⟩ : Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) w) w') J (upto J)
      (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9)
    have h3 := fun i : Held (upto 2048) => ev_four (x := ∑ j ∈ range J, W j • C.x (j * S + i.a)) fun q =>
      (ev_dot (hn i.w q.w) (by omega) fun j _ => h1 i q ⟨j.a, j.w, j.ok.1, j.ok.2.trans e₁⟩).as fun _ p => by simpa [map_sum] using p
    have h4 := fun i : Held (upto 2048) => ev_four (x := ∑ j ∈ range J, W j • C.y (j * S + i.a)) fun q =>
      (ev_dot (hn i.w q.w) (by omega) fun j _ => h2 i q ⟨j.a, j.w, j.ok.1, j.ok.2.trans e₁⟩).as fun _ p => by simpa [map_sum] using p
    have : S.size ≤ 12 := Nat.size_le.2 (by omega)
    refine (ev_sum (r := four) (N := S) (⟨_, 3, rfl, ⟨hS.out.1, le_rfl⟩, le_rfl⟩ : Ev E (pair (pair (pair u₁ u₂) u₃) u₄) S (upto S) (.comp .snd .fst) 3)
      fun i _ => call2 (f := (· * ·)) (mul4.spec E) (h3 ⟨i.a, i.w, i.ok.1, i.ok.2.trans e₂⟩) (h4 ⟨i.a, i.w, i.ok.1, i.ok.2.trans e₂⟩)).le ?_
    rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_left S (by omega)) (by omega)
  · exact Sized.out.trans (by decide +kernel)
scoped instance {R : Fold} [h : Ev E v (min R.len ((n + R.size - 1) / R.size)) (sized b) c m] [h' : Ev E v R rounding c' m'] :
    Ev E v (pieces R n) (upto 2049) c m := h.upto ((min_le_left ..).trans (let ⟨_, _, _, u, _⟩ := h'.out; u.1.2))
theorem folded_xy (R : Fold) (C : Pairing) (ρ : ℕ → Kp) (τ : Sums) (r : Kp) (n : ℕ) : xy (R.folded C ρ τ r) n = if n < R.size then
    (∑ j ∈ range R.len, weightAt (range R.len) R.at j r * C.x (j * R.size + n),
      ∑ j ∈ range R.len, weightAt (range R.len) R.at j r * C.y (j * R.size + n)) else 0 := by
  simp only [xy, Fold.folded]; split_ifs <;> rfl
def openedBy (R : Fold) (ρ : ℕ → Kp) (τ : Sums) (y : Kp) (n : ℕ) : Kp :=
  if n < R.first then nth τ n + ρ n else if n = R.first then y else nth τ (n - 1) + ρ (n - 1)
theorem foldedXY_made : Made 6000 fun g => ∀ E N (R : Fold) (C : Pairing) ρ τ (r : Kp) (n : ℕ) u₁ u₂ u₃ u₄, Has rounding R u₁ →
    Has pairing C u₂ → Has (table four) (fun a => if a < R.len then weightAt (range R.len) R.at a r else 0) u₃ → Has (upto 2049) (pieces R n) u₄ →
    n ≤ N → Stops R C n → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (xy (R.folded C ρ τ r)) (table (_root_.Cost.both four four)) g (N * 1082400 + 2 ^ 32) := by
  apply Exists.intro; refine ⟨fun E N R C ρ τ r n u₁ u₂ u₃ u₄ hR _ hW hJ e st => ?_, ?_⟩
  · have e₁ := hJ.out.2; have e₂ : R.size ≤ 2048 := hR.out.2.1.2
    have h1 := fun (z : Held (table four : _root_.Cost.Rep (ℕ → Kp))) (i : Held (upto 2048)) (j : Held (upto 2049)) =>
      Ev.le (n := 524700) (seekAs E (pair (pair (pair (pair (pair u₁ u₂) z.w) u₄) i.w) j.w) (z.a j.a * C.x (j.a * R.size + i.a)) four) (by decide +kernel)
    have h2 := fun (z : Held (table four : _root_.Cost.Rep (ℕ → Kp))) (i : Held (upto 2048)) (j : Held (upto 2049)) =>
      Ev.le (n := 524700) (seekAs E (pair (pair (pair (pair (pair u₁ u₂) z.w) u₄) i.w) j.w) (z.a j.a * C.y (j.a * R.size + i.a)) four) (by decide +kernel)
    have hn := fun w => (⟨_, 3, rfl, ⟨hJ.out.1, le_rfl⟩, le_rfl⟩ : Ev E (pair (pair (pair (pair u₁ u₂) u₃) u₄) w) (pieces R n) (upto (pieces R n))
      (.comp .snd .fst) 3)
    have s₁ : (pieces R n).size ≤ 12 := Nat.size_le.2 (by omega)
    have s₂ : R.size.size ≤ 12 := Nat.size_le.2 (by omega)
    have h3 := fun (i : Held (upto 2048)) => Ev.le (n := pieces R n * 541200 + 13)
      (ev_sum (r := four) (f := fun j => (if j < R.len then weightAt (range R.len) R.at j r else 0) * C.x (j * R.size + i.a)) (hn i.w) fun j _ => h1 ⟨_, u₃, hW.out⟩ i ⟨j.a, j.w, j.ok.1, j.ok.2.trans e₁⟩) (by
        rw [Nat.add_assoc]; exact sum_le (by omega) le_rfl)
    have h4 := fun (i : Held (upto 2048)) => Ev.le (n := pieces R n * 541200 + 13)
      (ev_sum (r := four) (f := fun j => (if j < R.len then weightAt (range R.len) R.at j r else 0) * C.y (j * R.size + i.a)) (hn i.w) fun j _ => h2 ⟨_, u₃, hW.out⟩ i ⟨j.a, j.w, j.ok.1, j.ok.2.trans e₁⟩) (by
        rw [Nat.add_assoc]; exact sum_le (by omega) le_rfl)
    have h5 : R.size * (pieces R n * 1082400 + 110) + 30 ≤ N * 1082400 + 2 ^ 32 :=
      (Nat.add_le_add_right (loops_le (pieces_le R n)) _).trans (by omega)
    refine (ev_table (N := R.size) (r := _root_.Cost.both four four) (Ev.le (n := 20) ((seek E _ R.size).as fun _ u => ⟨u.1, le_rfl⟩) (by decide +kernel))
      (fun i l => (ev_pair (h3 ⟨i.a, i.w, i.ok.1, i.ok.2.trans e₂⟩) (h4 ⟨i.a, i.w, i.ok.1, i.ok.2.trans e₂⟩)).as fun _ q => ?_)
      fun i l => by rw [folded_xy, if_neg (not_lt.2 l)]; exact Blank.out).le (le_trans (by
        rw [Nat.add_assoc]; exact sum_le (by omega) le_rfl) h5)
    have a1 := sum_pieces st (fun j z => weightAt (range R.len) R.at j r * z.1) (by simp) l
    have a2 := sum_pieces st (fun j z => weightAt (range R.len) R.at j r * z.2) (by simp) l
    have a3 (f : ℕ → Kp) : ∑ j ∈ range (pieces R n), weightAt (range R.len) R.at j r * f j =
        ∑ j ∈ range (pieces R n), (if j < R.len then weightAt (range R.len) R.at j r else 0) * f j :=
      sum_congr rfl fun j g => by rw [if_pos ((mem_range.1 g).trans_le (min_le_left ..))]
    simp only [xy] at a1 a2; rw [folded_xy, if_pos l, a1, a2, a3, a3]; exact q
  · exact Sized.out.trans (by decide +kernel)
theorem folded_made : Made 30000 fun g => ∀ E N (R : Fold) (C : Pairing) (ρ : ℕ → Kp) (τ : Sums) (r : Kp) (n : ℕ) u₁ u₂ u₃ u₄ u₅ u₆,
    Has rounding R u₁ → Has pairing C u₂ → Has masks ρ u₃ → Has sums τ u₄ → Has four r u₅ → Has (upto (2 ^ 22)) n u₆ → n ≤ N → Stops R C n →
    Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆) (R.folded C ρ τ r) pairing g (N * 1082400 + 3 * 2 ^ 37) := by
  apply Exists.intro; refine ⟨fun E N R C ρ τ r n u₁ u₂ u₃ u₄ u₅ u₆ _ _ _ _ _ _ e st => ?_, ?_⟩
  · have w0 := fun {k c m} M (l : M ≤ 4099) (h : Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆) k (upto M) c m) =>
      use4 (seek E _ R.at) (h.as (r' := upto 4099) fun _ u => ⟨u.1, u.2.trans l⟩) (seek E _ r)
      (use2 (seek E _ R.at) h fun _ _ p₁ p₂ => unders_made.spec E M _ _ _ _ l ⟨p₁⟩ ⟨p₂⟩)
      fun _ _ _ _ p₁ p₂ p₃ p₄ => weights_made.spec E _ _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    have h2 := use4 (Ev.le (n := 20) (seek E _ R) (by decide +kernel)) (Ev.le (n := 20) (seek E _ C) (by decide +kernel))
      (Ev.le (n := 5 * 2 ^ 34) (w0 2049 (by omega) (seek E _ R.len)) (by decide +kernel)) (Ev.le (n := 2000) (seek E _ (pieces R n)) (by decide +kernel))
      fun _ _ _ _ p₁ p₂ p₃ p₄ => foldedXY_made.spec E N R C ρ τ r n _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ e st
    have h3 := fun z : Held (_root_.Cost.both (table four : _root_.Cost.Rep (ℕ → Kp)) four) =>
      ev_sum (N := 4098) (n := R.len + R.len - 1) (f := fun i => z.a.1 i * openedBy R ρ τ z.a.2 i)
        (seekUp E (pair (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆) z.w) _ 4098) fun i _ => by unfold openedBy; exact seekAs E _ _ four
    have h4 := Ev.le (n := 9 * 2 ^ 35) ((ev_pair (w0 4098 (by omega) (seekUp E _ (R.len + R.len - 1) 4098))
      (seekAs E _ (C.z - ∑ m ∈ Ico R.first (R.len - 1), (nth τ m + ρ m)) four)).keep (y := (R.folded C ρ τ r).z) fun u p =>
      (h3 ⟨_, u, p⟩).as fun _ q => by
        dsimp only at q; rw [← two_mul] at q
        rwa [sum_congr rfl fun i l => show (if i < 2 * R.len - 1 then weightAt (range (2 * R.len - 1)) R.at i r else 0) * openedBy R ρ τ _ i =
          weightAt (range (2 * R.len - 1)) R.at i r • R.opened C ρ τ i by rw [if_pos (mem_range.1 l)]; rfl] at q) (by decide +kernel)
    exact (ev_pairing h2 h4).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Early
