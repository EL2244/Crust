import MoulinHelped.Adaptive.Proof.SolveRules
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchUses
/-! # Where the outputs of a batch lie among the kept values -/
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
namespace Patch
open Prog

theorem moves_open {mask : Option Bool} {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} : (openRelations mask n p v).Moves :=
  fun _ h => by cases h
theorem plain_pairs (K : ℕ) (f : ℕ → ℕ → Affine) : (all K fun i => paired 320 (f i)).Plain :=
  (uses_all (l := fun _ _ => True) fun i _ => uses_paired (g := 320) fun _ => trivial).plain (by simp)
theorem moves_pairs {K : ℕ} (hK : 0 < K) (f : ℕ → ℕ → Affine) : (all K fun i => paired 320 (f i)).Moves :=
  moves_all hK (Program.Moves.map moves_open)
theorem moves_hot (x : Num Affine) : x.oneHot.Moves := by
  unfold Num.oneHot monomials
  exact Program.Moves.bind (Program.Moves.bind (Program.Moves.bind (Program.Moves.map moves_open)))
attribute [local irreducible] Num.less Num.oneHot in
theorem plain_tests (K : ℕ) (x : ℕ → Num Affine) (c : ℕ → ℕ) (g : ℕ → Num Affine) (z : ℕ → Num Affine) (hx : ∀ n, (x n).g = 23)
    (hg : ∀ n, (g n).g = 22) : ((all (15 * K) fun n => if n % 15 < 13 then (x n).less (c n) else (g n).less Moulin.P).par
      (all (2 * K) fun k => (z k).oneHot)).Plain := by
  refine (Program.Uses.par (uses_all_plain (s := 5) (w := fun _ => 22) (c := fun _ => 41) fun n _ => ?_)
    ((uses_all (l := fun _ _ => True) fun k _ => uses_hot _).mono (s' := 5) (by norm_num) le_rfl le_rfl le_rfl
      (fun _ => le_rfl) fun _ _ => trivial)).plain (by simp)
  split_ifs
  · exact uses_less23 _ _ (hx n)
  · exact (uses_less22 _ _ (hg n)).mono le_rfl (by norm_num) (by norm_num) (by norm_num) (fun b => by cases b <;> simp) fun _ h => h

attribute [local irreducible] Num.less Num.oneHot in
theorem waits_noise {K : ℕ} (hK : 0 < K) (b : ℕ → ℕ → Affine) : (noiseAndMasks K b).Waits 2 := by
  unfold noiseAndMasks
  refine Program.Plain.waits_bind (plain_pairs K _) (moves_pairs hK _) fun p => ?_
  dsimp only
  refine Program.Plain.waits_bind (plain_tests K _ _ _ _ (fun _ => rfl) fun _ => rfl)
    (Program.Moves.par_right (moves_all (by omega) (moves_hot _))) fun a => ?_
  unfold Program.Waits
  trivial
attribute [local irreducible] Num.less Num.oneHot in
theorem lays_noise (K : ℕ) (b : ℕ → ℕ → Affine) (n : ℕ) : (noiseAndMasks K b).Lays n fun _ coin =>
    ∀ i x, coin i = some x → i < K ∧ ∃ k, k / 2 = i ∧ Cells (n + 121 * k) 121 x := by
  unfold noiseAndMasks
  refine Program.Plain.bind_lays (plain_pairs K _) fun p => ?_
  dsimp only
  refine Program.Plain.bind_lays (plain_tests K _ _ _ _ (fun _ => rfl) fun _ => rfl) ?_
  rintro ⟨lt, hot⟩
  dsimp only
  refine Program.Lays.bind ((Program.Lays.par_right ((uses_good (last := fun _ => True) fun _ => trivial).plain rfl)
    lays_all_masked).mono ?_)
  rintro m ⟨y, tied⟩ ⟨-, h, -⟩ i x hx
  dsimp only at hx h
  split_ifs at hx with hi
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hx
  have hm := List.mem_of_find?_eq_some hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact ⟨hi, k, by omega, h k (by omega)⟩
theorem one_linear (U : Dealt) : (1 : Affine).linear U = 0 := rfl
theorem cell_linear (b : Bool) (n : ℕ) (U : Dealt) : (cell b n).linear U = U b n := rfl

theorem lays_batch (r : Row) (e : ℕ → Affine) {K : ℕ} (live : ℕ → ℕ) (hK : 0 < K) (hK' : K ≤ 32) :
    (batchProgram r (cell true) e K live).Lays (5632 * K + 2816) fun _ out => ∃ (shown : ℕ → ℕ → Fp) (u : ℕ → ℕ → Affine) (coin : ℕ → Option (ℕ → Affine)),
      (∀ i < K, Cells (5632 * K + 2816 + 256 * i) 256 (u i)) ∧
      (∀ i x, coin i = some x → i < K ∧ ∃ k, k / 2 = i ∧ Cells (5888 * K + 2816 + 121 * k) 121 x) ∧
      out = ⟨fun i => (coin i).map fun _ => shown i, fun
        | .keyMask => below 2816 (after (5632 * K) (cell true))
        | .nonce i => (coin i).elim 0 fun _ => below 2816 fun g => after (2816 * live i) (cell true) g + shown i g • (1 : Affine)
        | .cross i => (coin i).elim 0 fun _ => u i
        | .noise i => (coin i).getD 0 | .macKeys => below (4 + 1284 * K) (after (6130 * K + 2816) (cell true)) | _ => 0⟩ := by
  unfold batchProgram
  refine Program.Lays.bind ((Program.Lays.par_then (s := 2) (n₁ := 5888 * K + 2816) (u := fun _ => True) (w := 2 ^ 20)
    (cl := K / 4 * 22528 + 256 * K) (pr := K / 4 * 22528 + 2816 * K) (m := fun b => if b then 256 * K else K / 4 * 11264)
    (l₁ := fun z => (z.2.1 = fun i => below 2816 fun g => after (2816 * live i) (cell true) g + z.1 i g • (1 : Affine)) ∧
      ∀ i < K, Cells (5632 * K + 2816 + 256 * i) 256 (z.2.2 i)) ?_ (waits_noise hK _) ?_ (lays_noise K _ _)).mono ?_)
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
    trivial
  · refine Program.Plain.bind_lays ((uses_all (l := fun _ _ => True) fun b _ => uses_block _ _).plain (by simp)) fun y => ?_
    refine Program.Lays.bind (lays_all_masked.mono ?_)
    rintro m u ⟨hm, h, -⟩
    exact ⟨by omega, rfl, h⟩
  rintro m ⟨⟨shown, nx, u⟩, coin⟩ ⟨⟨hnx, hu⟩, hcoin⟩
  dsimp only at hnx hu hcoin
  subst hnx
  exact ⟨shown, u, coin, hu, hcoin, rfl⟩

theorem laidBatch : LaidBatch := by
  intro r e K c live hc h4 h32 nd len lt
  refine (lays_batch r e _ (by omega) h32).mono ?_
  rintro m out ⟨shown, u, coin, hu, hcoin, rfl⟩ total U hs hU hV x k
  have off {x} (h : sizeBatch c (fun i => (coin i).map fun _ => shown i) x = 0) : (0 : Fp) = (total x k).1 := (hs x k (h.trans_le (Nat.zero_le k))).symm
  cases x with
  | keyMask =>
    by_cases hk : k < 2816
    · simp only [below, if_pos hk, after, cell_linear]
      rw [hU _ (by omega), keptBatch, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · simp only [below, if_neg hk]
      exact (hs .keyMask k (not_lt.1 hk)).symm
  | nonce τ =>
    rcases hc : coin τ with _ | x
    · simp only [hc, Option.elim]
      exact off (by simp [sizeBatch, hc])
    have hτ := (hcoin τ x hc).1
    by_cases hk : k < 2816
    · have hτ' : τ < live.length := by omega
      have e : live.getD τ 0 = live[τ] := List.getD_eq_getElem _ _ hτ'
      have mem : live[τ] ∈ live := List.getElem_mem hτ'
      have := lt _ mem
      simp only [hc, Option.elim, below, if_pos hk, after, AffineMap.add_linear, AffineMap.smul_linear, LinearMap.add_apply,
        LinearMap.smul_apply, cell_linear, one_linear, smul_zero, add_zero, e]
      rw [hU _ (by omega), keptBatch, if_pos (by omega), show (2816 * live[τ] + k) / 2816 = live[τ] by omega, if_pos mem,
        nd.idxOf_getElem _ hτ', show (2816 * live[τ] + k) % 2816 = k by omega]
    · simp only [hc, Option.elim, below, if_neg hk]
      exact (hs (.nonce τ) k (by simp [sizeBatch, hc]; omega)).symm
  | cross τ =>
    rcases hc : coin τ with _ | x
    · simp only [hc, Option.elim]
      exact off (by simp [sizeBatch, hc])
    have hτ := (hcoin τ x hc).1
    simp only [hc, Option.elim, (hu τ hτ).linear]
    split_ifs with hk
    · rw [hU _ (by omega), keptBatch, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show (5632 * K + 2816 + 256 * τ + k - (5632 * K + 2816)) / 256 = τ by omega,
        show (5632 * K + 2816 + 256 * τ + k - (5632 * K + 2816)) % 256 = k by omega]
    · exact (hs (.cross τ) k (by simp [sizeBatch, hc]; omega)).symm
  | noise τ =>
    rcases hc : coin τ with _ | x
    · simp only [hc, Option.getD_none]
      exact off (by simp [sizeBatch, hc])
    obtain ⟨hτ, c, hc2, hx⟩ := hcoin τ x hc
    simp only [hc, Option.getD_some, hx.linear]
    split_ifs with hk
    · rw [hU _ (by omega), keptBatch, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show (5888 * K + 2816 + 121 * c + k - (5888 * K + 2816)) / 242 = τ by omega,
        show (5888 * K + 2816 + 121 * c + k - (5888 * K + 2816)) % 121 = k by omega]
    · exact (hs (.noise τ) k (by simp [sizeBatch, hc]; omega)).symm
  | macKeys =>
    rw [← hc]
    by_cases hk : k < c
    · simp only [below, if_pos hk, after, cell_linear]
      exact hV k hk
    · simp only [below, if_neg hk]
      exact (hs .macKeys k (not_lt.1 hk)).symm
  | _ => exact off rfl
end Patch
end MoulinHelped.Adaptive
