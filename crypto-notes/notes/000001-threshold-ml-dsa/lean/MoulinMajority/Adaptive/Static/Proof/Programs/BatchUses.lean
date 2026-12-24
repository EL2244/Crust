-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.BatchUses`.
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeNum
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
namespace Prog
open Classical Finset Shared.Games Moulin.Proof
variable {α β : Type}

theorem uses_block (e cx : ℕ → Affine) :
    (nonceBlock e cx).Uses (fun _ => True) 2 11264 22528 22528 (fun b => if b then 0 else 11264) := by
  unfold nonceBlock
  refine (Program.Uses.bind (s₁ := 1) (s₂ := 1) (w := 11264) (cl₁ := 11264) (cl₂ := 11264) (pr₁ := 11264) (pr₂ := 11264)
    (m₁ := fun b => if b then 0 else 11264) (m₂ := 0) ?_).mono (by norm_num) le_rfl (by norm_num) (by norm_num)
    (fun b => by cases b <;> simp) fun _ h => h
  exact uses_times fun _ => (uses_tell (p := [_]) fun _ => trivial).mono le_rfl le_rfl le_rfl (by simp)
    (fun _ => le_rfl) fun _ h => h

theorem uses_seq {p : Program Affine α} {f : α → Program Affine β} {last : β → Prop} {l₁ : α → Prop} {s₁ s₂ w cl₁ cl₂ pr₁ pr₂ : ℕ}
    {m₁ m₂ : Bool → ℕ} (hp : p.Uses l₁ s₁ w cl₁ pr₁ m₁) (hf : ∀ a, l₁ a → (f a).Uses last s₂ w cl₂ pr₂ m₂) :
    (p >>= f).Uses last (s₁ + s₂) w (cl₁ + cl₂) (pr₁ + pr₂) (m₁ + m₂) :=
  Program.Uses.bind (hp.mono le_rfl le_rfl le_rfl le_rfl (fun _ => le_rfl) hf)

theorem uses_join (stage : List (ℕ × ℕ)) (m : ℕ → Affine) {n : ℕ}
    (hn : (stage.flatMap fun s => ((List.range 128).filter fun x => 0 < x ∧ x &&& s.1 = x).product
      ((List.range 128).filter fun x => 0 < x ∧ x &&& s.2 = x)).length = n) :
    (monomials stage m).Uses (fun _ => True) 1 n n n (fun b => if b then 0 else n) := by
  unfold monomials
  refine Program.Uses.mono (Program.Uses.bind (s₁ := 1) (s₂ := 0) (w := n) (cl₁ := n) (cl₂ := 0) (pr₁ := n) (pr₂ := 0)
    (m₁ := fun b => if b then 0 else n) (m₂ := 0) ?_) le_rfl le_rfl le_rfl le_rfl (fun b => by cases b <;> simp)
    fun _ h => h
  exact (uses_times fun _ => trivial).mono le_rfl hn.le hn.le hn.le (fun b => by cases b; exact hn.le; exact le_rfl)
    fun _ _ => trivial
theorem join_one : ([(96, 24), (6, 1)].flatMap fun s : ℕ × ℕ => ((List.range 128).filter fun x => 0 < x ∧ x &&& s.1 = x).product
      ((List.range 128).filter fun x => 0 < x ∧ x &&& s.2 = x)).length = 12 := by decide
theorem join_two : ([(120, 7)].flatMap fun s : ℕ × ℕ => ((List.range 128).filter fun x => 0 < x ∧ x &&& s.1 = x).product
      ((List.range 128).filter fun x => 0 < x ∧ x &&& s.2 = x)).length = 105 := by decide

theorem uses_hot (x : Num Affine) : x.oneHot.Uses (fun _ => True) 2 105 117 117 (fun b => if b then 0 else 117) := by
  unfold Num.oneHot
  refine Program.Uses.mono (Program.Uses.bind (last := fun _ => True) (s₁ := 2) (s₂ := 0) (w := 105) (cl₁ := 117)
    (cl₂ := 0) (pr₁ := 117) (pr₂ := 0) (m₁ := fun b => if b then 0 else 117) (m₂ := 0) ?_) le_rfl le_rfl le_rfl le_rfl
    (fun b => by cases b <;> simp) fun _ h => h
  refine Program.Uses.mono (Program.Uses.bind (last := fun _ => True) (s₁ := 1) (s₂ := 1) (w := 105) (cl₁ := 12)
    (cl₂ := 105) (pr₁ := 12) (pr₂ := 105) (m₁ := fun b => if b then 0 else 12) (m₂ := fun b => if b then 0 else 105) ?_)
    le_rfl le_rfl le_rfl le_rfl (fun b => by cases b <;> simp) fun _ _ => trivial
  exact (uses_join _ _ join_one).mono le_rfl (by norm_num) le_rfl le_rfl (fun _ => le_rfl) fun a _ => uses_join _ _ join_two

theorem uses_fold_plain {L : List ℕ} {p : ℕ → Program Affine α} {s : ℕ} {w c : ℕ → ℕ}
    (h : ∀ i ∈ L, (p i).Uses (fun _ => True) s (w i) (c i) (c i) (fun b => if b then 0 else c i)) :
    ((L.map p).foldr (fun (x : Program Affine α) (y : Program Affine (List α)) => (fun z : α × List α => z.1 :: z.2) <$> x.par y)
      (pure [])).Uses (fun _ => True) s (L.map w).sum (L.map c).sum (L.map c).sum
      (fun b => if b then 0 else (L.map c).sum) := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Program.uses_map_iff]
    have := (h i (by simp)).par (ih fun j hj => h j (by simp [hj]))
    refine this.mono le_rfl (by simp) (by simp) (by simp) (fun b => by cases b <;> simp) fun _ _ => trivial
theorem uses_all_plain [Zero α] {n s : ℕ} {p : ℕ → Program Affine α} {w c : ℕ → ℕ}
    (h : ∀ i < n, (p i).Uses (fun _ => True) s (w i) (c i) (c i) (fun b => if b then 0 else c i)) :
    (all n p).Uses (fun _ => True) s ((List.range n).map w).sum ((List.range n).map c).sum ((List.range n).map c).sum
      (fun b => if b then 0 else ((List.range n).map c).sum) := by
  unfold all
  rw [Program.uses_map_iff]
  exact (uses_fold_plain (L := List.range n) fun i hi => h i (List.mem_range.1 hi)).mono le_rfl le_rfl le_rfl le_rfl
    (fun _ => le_rfl) fun _ _ => trivial
theorem sum_periodic (f : ℕ → ℕ) (K : ℕ) : ((List.range (15 * K)).map fun n => f (n % 15)).sum =
    K * ((List.range 15).map f).sum := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 15 * (K + 1) = 15 * K + 15 by ring, List.range_add, List.map_append, List.sum_append, ih, List.map_map]
    have : ((List.range 15).map ((fun n => f (n % 15)) ∘ (15 * K + ·))) = (List.range 15).map f := by
      refine List.map_congr_left fun j hj => ?_
      simp only [Function.comp, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
      rw [Nat.mod_eq_of_lt (List.mem_range.1 hj)]
    rw [this]; ring

theorem uses_less23 (x : Num Affine) (k : ℕ) (hx : x.g = 23) :
    (x.less k).Uses (fun _ => True) 5 22 41 41 (fun b => if b then 0 else 41) := by
  have := uses_less x k (last := fun _ => True) fun _ => trivial
  rw [hx, roundsCost_22.2.2] at this
  exact this
theorem uses_less22 (x : Num Affine) (k : ℕ) (hx : x.g = 22) :
    (x.less k).Uses (fun _ => True) 5 21 39 39 (fun b => if b then 0 else 39) := by
  have := uses_less x k (last := fun _ => True) fun _ => trivial
  rw [hx, roundsCost_22.1] at this
  exact this
theorem sum_tests (K : ℕ) : ((List.range (15 * K)).map fun n => (fun j => if j < 13 then 41 else 39) (n % 15)).sum = 611 * K := by
  exact (sum_periodic (fun j => if j < 13 then 41 else 39) K).trans (by rw [show ((List.range 15).map fun j => if j < 13 then 41 else 39).sum = 611 by rfl]; ring)
theorem sum_widths (K : ℕ) : ((List.range (15 * K)).map fun n => (fun j => if j < 13 then 22 else 21) (n % 15)).sum = 328 * K := by
  exact (sum_periodic (fun j => if j < 13 then 22 else 21) K).trans (by rw [show ((List.range 15).map fun j => if j < 13 then 22 else 21).sum = 328 by rfl]; ring)

set_option maxHeartbeats 1000000 in
theorem uses_coins (K : ℕ) (hK : K ≤ 32) (b : ℕ → ℕ → Affine) :
    (noiseAndMasks K b).Uses (fun o => ∀ i, K ≤ i → o i = none) 7 (2 ^ 20) (1409 * K) (1165 * K)
      (fun b => if b then 242 * K else 1165 * K) := by
  unfold noiseAndMasks
  refine (uses_seq (s₁ := 1) (s₂ := 6) (w := 2 ^ 20) (cl₁ := 320 * K) (cl₂ := 1089 * K) (pr₁ := 320 * K) (pr₂ := 845 * K)
    (m₁ := fun b => if b then 0 else 320 * K) (m₂ := fun b => if b then 242 * K else 845 * K) (l₁ := fun _ => True) ?_ ?_).mono
    le_rfl le_rfl (by omega) (by omega) (fun b => by cases b <;> simp; all_goals omega) fun _ h => h
  · exact (uses_all fun i _ => uses_paired (g := 320) fun _ => trivial).mono le_rfl (by omega) (by omega) (by omega)
      (fun b => by cases b <;> simp; all_goals omega) fun _ _ => trivial
  intro p _
  dsimp only
  refine (uses_seq (s₁ := 5) (s₂ := 1) (w := 2 ^ 20) (cl₁ := 845 * K) (cl₂ := 244 * K) (pr₁ := 845 * K) (pr₂ := 0)
    (m₁ := fun b => if b then 0 else 845 * K) (m₂ := fun b => if b then 242 * K else 0) (l₁ := fun _ => True) ?_ ?_).mono
    le_rfl le_rfl (by omega) (by omega) (fun b => by cases b <;> simp) fun _ h => h
  · refine (Program.Uses.par (uses_all_plain (s := 5) (w := fun n => (fun j => if j < 13 then 22 else 21) (n % 15))
      (c := fun n => (fun j => if j < 13 then 41 else 39) (n % 15)) ?_)
      ((uses_all (l := fun _ _ => True) fun k _ => uses_hot _).mono (s' := 5) (by norm_num) le_rfl le_rfl le_rfl
        (fun _ => le_rfl) fun _ _ => trivial)).mono le_rfl ?_ ?_ ?_ ?_ fun _ _ => trivial
    · intro n _
      beta_reduce
      by_cases h : n % 15 < 13
      · simp only [h, ↓reduceIte]
        exact uses_less23 _ _ (by rfl)
      · simp only [h, ↓reduceIte]
        exact uses_less22 _ _ (by rfl)
    · rw [sum_widths]; omega
    · rw [sum_tests]; omega
    · rw [sum_tests]; omega
    · intro b; cases b <;> simp [sum_tests]; all_goals omega
  rintro ⟨lt, hot⟩ -
  dsimp only
  refine (uses_seq (s₁ := 1) (s₂ := 0) (w := 2 ^ 20) (cl₁ := 244 * K) (cl₂ := 0) (pr₁ := 0) (pr₂ := 0)
    (m₁ := fun b => if b then 242 * K else 0) (m₂ := 0) (l₁ := fun _ => True) ?_ ?_).mono
    le_rfl le_rfl (by omega) (by omega) (fun b => by cases b <;> simp) fun _ h => h
  · refine (Program.Uses.par (uses_good (last := fun _ => True) fun _ => trivial)
      (uses_all (l := fun _ _ => True) fun k _ => uses_masked (kept := true) fun _ => trivial)).mono le_rfl ?_ ?_ ?_ ?_
      fun _ _ => trivial
    · omega
    · omega
    · simp
    · intro b; cases b <;> simp; all_goals omega
  rintro ⟨y, tied⟩ -
  intro i hi
  exact if_neg (not_lt.2 hi)

theorem uses_all_masked {n c L : ℕ} {kept : Bool} {P : ℕ → Pairs Affine} {v : ℕ → ℕ → Affine} (hL : ∀ i, (P i).length = L) :
    (all n fun i => maskedOpen kept c (P i) (v i)).Uses (fun _ => True) 1 (n * c) (n * c) (n * (c * L))
      (n • fun b => if some kept = some b then c else 0) :=
  (uses_all (l := fun _ _ => True) fun i _ => (uses_masked fun _ => trivial).mono le_rfl le_rfl le_rfl (by rw [hL i])
    (fun _ => le_rfl) fun _ _ => trivial).mono le_rfl le_rfl le_rfl le_rfl (fun _ => le_rfl) fun _ _ => trivial

set_option maxHeartbeats 1000000 in
theorem uses_batching (r : Row) (e : ℕ → Affine) (K : ℕ) (live : ℕ → ℕ) (hK : K ≤ 32) :
    (batchProgram r (cell true) e K live).Uses (fun out => ∀ τ, (out.revealed τ).isSome → τ < K ∧ ∀ g < 2816, ∃ y, ∀ v : Dealt,
      out.shared (.nonce τ) g v = v true (2816 * live τ + g) + y) 7 (2 ^ 21) (7297 * K) (9613 * K)
      (fun b => if b then 498 * K else 3981 * K) := by
  unfold batchProgram
  refine (uses_seq (s₁ := 7) (s₂ := 0) (w := 2 ^ 21) (cl₁ := 7297 * K) (cl₂ := 0) (pr₁ := 9613 * K) (pr₂ := 0)
    (m₁ := fun b => if b then 498 * K else 3981 * K) (m₂ := 0) (l₁ := fun z => (z.1.2.1 = fun i => below 2816 fun g =>
      after (2816 * live i) (cell true) g + z.1.1 i g • (1 : Affine)) ∧ ∀ i, K ≤ i → z.2 i = none) ?_ ?_).mono
    le_rfl le_rfl le_rfl le_rfl (fun b => by cases b <;> simp) fun _ h => h
  · refine (Program.Uses.par (s := 7) (w₁ := 2 ^ 20) (w₂ := 2 ^ 20) (cl₁ := K / 4 * 22528 + 256 * K)
      (pr₁ := K / 4 * 22528 + 2816 * K) (m₁ := fun b => if b then 256 * K else K / 4 * 11264) (l₁ := fun z => z.2.1 = fun i => below 2816 fun g =>
      after (2816 * live i) (cell true) g + z.1 i g • (1 : Affine)) ?_ (uses_coins K hK _)).mono le_rfl (by norm_num) ?_ ?_ ?_
      fun _ h => h
    · refine (uses_seq (s₁ := 2) (s₂ := 1) (w := 2 ^ 20) (cl₁ := K / 4 * 22528) (cl₂ := 256 * K) (pr₁ := K / 4 * 22528)
        (pr₂ := 2816 * K) (m₁ := fun b => if b then 0 else K / 4 * 11264) (m₂ := fun b => if b then 256 * K else 0)
        (l₁ := fun _ => True) ?_ ?_).mono (by norm_num) le_rfl le_rfl le_rfl (fun b => by cases b <;> simp) fun _ h => h
      · exact (uses_all (l := fun _ _ => True) fun b _ => uses_block _ _).mono le_rfl (by omega) le_rfl le_rfl
          (fun b => by cases b <;> simp) fun _ _ => trivial
      intro y _
      refine (uses_seq (s₁ := 1) (s₂ := 0) (w := 2 ^ 20) (cl₁ := 256 * K) (cl₂ := 0) (pr₁ := 2816 * K) (pr₂ := 0)
        (m₁ := fun b => if b then 256 * K else 0) (m₂ := 0) (l₁ := fun _ => True) ?_ ?_).mono le_rfl le_rfl le_rfl le_rfl
        (fun b => by cases b <;> simp) fun _ h => h
      · refine (uses_all_masked (n := K) (c := 256) (L := 11) (kept := true) fun i => by simp).mono le_rfl
          ?_ ?_ ?_ ?_ fun _ _ => trivial
        · omega
        · omega
        · omega
        · intro b; cases b <;> simp; all_goals omega
      intro u _
      exact rfl
    · omega
    · omega
    · intro b; cases b <;> simp; all_goals omega
  rintro ⟨⟨shown, nx, u⟩, coin⟩ ⟨hnx, hcoin⟩
  try simp only at hnx hcoin
  intro τ hτ
  have hc : (coin τ).isSome := by simpa using hτ
  have hK' : τ < K := by
    by_contra h
    rw [hcoin τ (not_lt.1 h)] at hc
    exact absurd hc (by simp)
  refine ⟨hK', fun g hg => ⟨shown τ g, fun v => ?_⟩⟩
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hc
  show (coin τ).elim 0 (fun _ => nx τ) g v = _
  rw [hc', hnx]
  simp [below, hg, after, cell]
  exact mul_one _
end Prog
end MoulinMajority.Adaptive
