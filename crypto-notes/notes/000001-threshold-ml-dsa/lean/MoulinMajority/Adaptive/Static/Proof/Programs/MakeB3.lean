-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.MakeB3`.
import MoulinMajority.Adaptive.Static.Proof.Programs.HelpHot
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeB2
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {v : Dealt}

def fbit (j : ℕ) : ℕ := if j < 552 then j else j + 124
def testVal (B : ℕ → ℕ → Bool) (n : ℕ) : Fp :=
  if n % 15 < 13 then (if numB B (n / 15) (46 * min (n % 15) 11) 46 < th (Fin.ofNat 13 (n % 15)) then 1 else 0)
  else (if gateB B (2 * (n / 15) + n % 15 - 13) < Moulin.P then 1 else 0)
def gateN (b p : ℕ → ℕ → Affine) (k : ℕ) : Num Affine :=
  ⟨22, after (676 + 44 * (k % 2)) (b (k / 2)), after (276 + 22 * (k % 2)) (p (k / 2))⟩

theorem truth_nil (w : ℕ → Affine) (j : ℕ) : (claimAt (some true) [] w j).truth v = read v (w j) := by
  simp [Relation.truth, claimAt, onPoints]
theorem length_joinAll_eq (Ys : ℕ → List (List Fp)) (n L : ℕ) (hn : 0 < n) (h : ∀ i < n, (Ys i).length = L) :
    (joinAll Ys n).length = L := by
  unfold joinAll
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ_eq_map, List.foldr_cons, length_joinFlights, h 0 (by omega)]
  refine max_eq_left (length_foldr_join' Ys L [] (by simp) _ fun i hi => ?_)
  simp only [List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  exact (h _ (by omega)).le
theorem read_add (x y : Affine) : read v (x + y) = read v x + read v y := rfl
theorem getD6 (L1 L2 L3 : List (List Fp)) (h1 : L1.length = 1) (h2 : L2.length = 5) :
    (L1 ++ (L2 ++ (L3 ++ []))).getD 6 [] = L3.getD 0 [] := by
  rw [List.getD_append_right _ _ _ _ (by omega), h1, List.getD_append_right _ _ _ _ (by omega), h2, List.append_nil]
theorem sem_all_tied (m n : ℕ) (W : ℕ → ℕ → Affine) :
    (all m fun k => maskedOpen true n [] (W k)).Sem v fun ys P f => ∃ (Ys : ℕ → List (List Fp)) (Ps : ℕ → Prop),
      ys = joinAll Ys m ∧ (P ↔ ∀ k < m, Ps k) ∧
      (∀ k < m, (Ys k).length = 1 ∧ Ps k ∧ (∀ j < n, read v (f k j) = read v (W k j)) ∧ ∀ j ≥ n, f k j = 0) ∧
      ∀ k ≥ m, f k = 0 :=
  (sem_all (l := fun k ys P t => ys.length = 1 ∧ P ∧ (∀ j < n, read v (t j) = read v (W k j)) ∧ ∀ j ≥ n, t j = 0)
    fun k _ => sem_masked fun t ys X hX _ ht h0 => ⟨rfl, hX, fun j hj => (ht j hj).trans (truth_nil _ _), h0⟩).mono
    fun ys P P' f hP h => by
      obtain ⟨Ys, Ps, h1, h2, h3, h4⟩ := h
      exact ⟨Ys, Ps, h1, hP.symm.trans h2, h3, h4⟩
attribute [local irreducible] Num.less Num.oneHot in
theorem semCoins' : SemCoins := by
  intro K b B v hK4 hK32 hb
  unfold noiseAndMasks
  refine Program.Sem.bind ((sem_all (l := fun i ys P (r : ℕ → Affine) => ys.length = 1 ∧ P ∧
      (∀ j < 320, read v (r j) = read v (b i (fbit (2 * j + 1))) * read v (b i (fbit (2 * j)))) ∧ ∀ j ≥ 320, r j = 0)
      fun i _ => sem_times fun r ys X hX hl hr h0 => ⟨rfl, hX, hr, h0⟩).mono fun ys P P' p hP hp => ?_)
  obtain ⟨Yp, Pp, rfl, hPp, hpv, hp0⟩ := hp
  refine Program.Sem.bind ((Program.Sem.par
    (sem_all (l := fun n ys P (z : Affine) => ys.length = 5 ∧ P ∧ read v z = testVal B n) fun n hn => ?_)
    (sem_all (l := fun k ys P (h : ℕ → Affine) => ys.length = 2 ∧ P ∧
      ∀ j, read v (h j) = hotV (fun s => read v (hotM (gateN b p k) s)) j)
      fun k hk => sem_hot _ fun hh ys X hX hl hv => ⟨hl, hX, hv⟩)).mono fun ys2 P2 P2' z hP2 hz => ?_)
  · have hi : n / 15 < K := by omega
    have hbit : ∀ i < K, ∀ j < 764, read v (b i j) = ((B i j).toNat : Fp) := hb
    show (if n % 15 < 13 then Num.less ⟨23, after (46 * min (n % 15) 11) (b (n / 15)), after (23 * min (n % 15) 11) (p (n / 15))⟩
      (th (Fin.ofNat 13 (n % 15))) else (gateN b p (2 * (n / 15) + n % 15 - 13)).less Moulin.P).Sem v _
    split_ifs with hu
    · refine sem_less _ _ fun z ys X hX hl hv => ⟨by simpa [roundLens] using congrArg List.length hl, hX, ?_⟩
      rw [hv]
      unfold testVal
      rw [if_pos hu]
      have hm : min (n % 15) 11 ≤ 11 := min_le_right _ _
      refine less_B _ (by norm_num) (by simpa using numB_lt B (n / 15) (46 * min (n % 15) 11) 46)
        (by simpa using Up.th_lt (Fin.ofNat 13 (n % 15))) (fun j hj => ?_) (fun i' hi' => ?_)
      · simp only [after]
        rw [hbit _ hi _ (by simp at hj; omega), testBit_numB B _ _ 46 j (by simpa using hj)]
      · simp only [after]
        have hi'' : i' < 23 := by simpa using hi'
        rw [(hpv _ hi).2.2.1 _ (by omega), fbit, fbit, if_pos (by omega), if_pos (by omega)]
        congr 3 <;> ring
    · refine sem_less _ _ fun z ys X hX hl hv => ⟨by simpa [roundLens, gateN] using congrArg List.length hl, hX, ?_⟩
      rw [hv]
      unfold testVal
      rw [if_neg hu]
      set k := 2 * (n / 15) + n % 15 - 13 with hkdef
      have hk2 : k / 2 = n / 15 := by omega
      have he : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
      refine less_B _ (by simp [gateN]) (by simpa [gateN, gateB] using numB_lt B (k / 2) (676 + 44 * (k % 2)) 44)
        (by simpa [gateN] using Up.P_lt) (fun j hj => ?_) (fun i' hi' => ?_)
      · simp only [gateN, after]
        simp only [gateN] at hj
        rw [hbit _ (by omega) _ (by omega), gateB, testBit_numB B _ _ 44 j (by omega)]
      · simp only [gateN, after]
        simp only [gateN] at hi'
        rw [(hpv _ (by omega)).2.2.1 _ (by omega), fbit, fbit, if_neg (by omega), if_neg (by omega)]
        congr 3 <;> ring
  · obtain ⟨lt, hot⟩ := z
    obtain ⟨ys₁, ys₂, P₁, P₂, rfl, hP12, ⟨Yt, Pt, rfl, hPt, htv, ht0⟩, ⟨Yh, Ph, rfl, hPh, hhv, hh0⟩⟩ := hz
    refine Program.Sem.bind ((Program.Sem.par
      (sem_good (last := fun ys X (y : ℕ → Fp) => ys = [(List.range (2 * K)).map y] ∧
        (X ↔ ∀ k < 2 * K, y k = read v (lt (15 * (k / 2) + 13 + k % 2))) ∧ (∀ k < 2 * K, y k = 0 ∨ y k = 1))
        fun y X hX h01 h0 => ⟨rfl, hX, h01⟩)
      (sem_all_tied _ _ _)).mono
      fun ys3 P3 P3' w hP3 hw => ?_)
    obtain ⟨y, tied⟩ := w
    obtain ⟨ys₄, ys₅, P₄, P₅, rfl, hP45, ⟨rfl, hX4, h01⟩, ⟨Yd, Pd, rfl, hPd, hdv, hd0⟩⟩ := hw
    dsimp only at hX4 h01 hdv hd0 htv ht0 hhv hh0 ⊢
    have hbit : ∀ i < K, ∀ j < 764, read v (b i j) = ((B i j).toNat : Fp) := hb
    have hlen1 : (joinAll Yp K).length = 1 := length_joinAll_eq Yp K 1 (by omega) fun i hi => (hpv i hi).1
    have hlen2 : (joinFlights (joinAll Yt (15 * K)) (joinAll Yh (2 * K))).length = 5 := by
      rw [length_joinFlights, length_joinAll_eq Yt (15 * K) 5 (by omega) fun i hi => (htv i hi).1,
        length_joinAll_eq Yh (2 * K) 2 (by omega) fun i hi => (hhv i hi).1]; rfl
    have hlen3 : (joinFlights [(List.range (2 * K)).map y] (joinAll Yd (2 * K))).length = 1 := by
      rw [length_joinFlights, length_joinAll_eq Yd (2 * K) 1 (by omega) fun i hi => (hdv i hi).1]; rfl
    have hgood : ∀ k < 2 * K, goodOf (joinAll Yp K ++ (joinFlights (joinAll Yt (15 * K)) (joinAll Yh (2 * K)) ++ (joinFlights [List.map y (List.range (2 * K))] (joinAll Yd (2 * K)) ++ []))) k = y k := fun k hk => by
      unfold goodOf
      rw [getD6 _ _ _ hlen1 hlen2, getD_joinFlights, show ([List.map y (List.range (2 * K))].getD 0 [] : List Fp) =
        List.map y (List.range (2 * K)) from rfl, List.getD_append _ _ _ _ (by simpa using hk)]
      simp [hk]
    have hsel : ∀ i < K, selOf (joinAll Yp K ++ (joinFlights (joinAll Yt (15 * K)) (joinAll Yh (2 * K)) ++ (joinFlights [List.map y (List.range (2 * K))] (joinAll Yd (2 * K)) ++ []))) i = [2 * i, 2 * i + 1].find? (y · = 1) := fun i hi => by
      unfold selOf
      exact List.find?_congr fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rw [hgood _ (by omega)]
    have hgt : ∀ k < 2 * K, read v (lt (15 * (k / 2) + 13 + k % 2)) = if gateB B k < Moulin.P then 1 else 0 := fun k hk => by
      rw [(htv _ (by omega)).2.2]
      unfold testVal
      rw [if_neg (by omega), show 2 * ((15 * (k / 2) + 13 + k % 2) / 15) + (15 * (k / 2) + 13 + k % 2) % 15 - 13 = k by omega]
    have hPtot : ((True ∧ P3') ∧ P2') ∧ P' ↔ ∀ k < 2 * K, y k = if gateB B k < Moulin.P then 1 else 0 := by
      rw [← hP3, hP45, hX4, hPd, ← hP2, hP12, hPt, hPh, ← hP, hPp]
      constructor
      · rintro ⟨⟨⟨-, h, -⟩, -⟩, -⟩ k hk; exact (h k hk).trans (hgt k hk)
      · intro h
        exact ⟨⟨⟨trivial, fun k hk => (h k hk).trans (hgt k hk).symm, fun k hk => (hdv k hk).2.1⟩,
          fun n hn => (htv n hn).2.1, fun k hk => (hhv k hk).2.1⟩, fun i hi => (hpv i hi).2.1⟩
    refine ⟨by simp only [List.length_append, List.length_nil, hlen1, hlen2, hlen3]; omega,
      fun k hk => by rw [hgood k hk]; exact h01 k hk, fun i => ?_, ?_, ?_⟩
    · beta_reduce
      by_cases hi : i < K
      · rw [if_pos hi, Option.isSome_map, hsel i hi]; exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
      · rw [if_neg hi]; simp [hi]
    · rw [hPtot]
      exact forall₂_congr fun k hk => by rw [hgood k hk]
    · intro hP' i f hf k
      have hy := hPtot.1 hP'
      beta_reduce at hf
      by_cases hi : i < K
      · rw [if_pos hi] at hf
        obtain ⟨sel, hsel', rfl⟩ := Option.map_eq_some_iff.1 hf
        have hmem := List.mem_of_find?_eq_some hsel'
        have hys := List.find?_some hsel'
        have hsel2 : sel < 2 * K ∧ sel / 2 = i := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
        have hy1 : y sel = 1 := by simpa using hys
        have hglt : gateB B sel < Moulin.P := by
          have := hy sel hsel2.1
          rw [hy1] at this
          by_contra h
          rw [if_neg h] at this
          exact one_ne_zero this
        unfold coinVal
        rw [hsel i hi, hsel']
        simp only [Option.elim]
        by_cases hk0 : k = 0
        · subst hk0
          have hval : read v (Num.val (Num.mk 22 (after (676 + 44 * (sel % 2)) (b (sel / 2)))
              (after (276 + 22 * (sel % 2)) (p (sel / 2))))) = ((gateB B sel : ℕ) : Fp) := by
            unfold Num.val gateB numB
            rw [read_sum]
            push_cast
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [read_smul]
            simp only [after]
            have : sel % 2 < 2 := Nat.mod_lt _ (by norm_num)
            rw [hbit _ (by omega) _ (by simp at hj; omega)]
          have h0v := (hdv sel hsel2.1).2.2.1 0 (by norm_num)
          dsimp only at h0v
          rw [if_pos rfl, h0v, read_add, read_add, hval, read_sum, read_sum, hsel2.2]
          have hL : ∀ u < 13, testVal B (15 * i + u) =
              if numB B i (46 * min u 11) 46 < th (Fin.ofNat 13 u) then 1 else 0 := fun u hu => by
            unfold testVal
            rw [show (15 * i + u) % 15 = u by omega, show (15 * i + u) / 15 = i by omega, if_pos hu]
          rw [← gn_val B i (fun u => testVal B (15 * i + u)) hL]
          have s1 : ∑ u ∈ range 13, read v ((2 : Fp) ^ (31 + min u 11) • lt (15 * i + u)) =
              ∑ u ∈ range 13, (2 : Fp) ^ (31 + min u 11) * testVal B (15 * i + u) :=
            Finset.sum_congr rfl fun u hu => by rw [read_smul, (htv _ (by simp at hu; omega)).2.2]
          have s2 : ∑ j ∈ range 124, read v ((2 : Fp) ^ (j % 31) • b i (552 + j)) =
              ∑ j ∈ range 124, (2 : Fp) ^ (j % 31) * ((B i (552 + j)).toNat : Fp) :=
            Finset.sum_congr rfl fun j hj => by rw [read_smul, hbit _ hi _ (by simp at hj; omega)]
          rw [s1, s2]
        · rw [if_neg hk0]
          by_cases hk121 : k < 121
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [(hdv sel hsel2.1).2.2.1 (j + 1) hk121]
            show read v (hot sel j) = _
            rw [(hhv sel hsel2.1).2.2 j]
            have he : sel % 2 < 2 := Nat.mod_lt _ (by norm_num)
            have hgb : ∀ j' < 44, read v ((gateN b p sel).bits j') = (((gateB B sel).testBit j').toNat : Fp) :=
              fun j' hj' => by
                simp only [gateN, after]
                rw [hbit _ (by omega) _ (by omega), gateB, testBit_numB B _ _ 44 j' hj']
            have hgp : ∀ i' < 22, read v ((gateN b p sel).pairs i') =
                read v ((gateN b p sel).bits (2 * i' + 1)) * read v ((gateN b p sel).bits (2 * i')) := fun i' hi' => by
              simp only [gateN, after]
              rw [(hpv _ (by omega)).2.2.1 _ (by omega), fbit, fbit, if_neg (by omega), if_neg (by omega)]
              congr 3 <;> ring
            rw [hot_val' (gateN b p sel) (N := gateB B sel) (by simpa [gateB] using numB_lt B (sel / 2) (676 + 44 * (sel % 2)) 44)
              rfl hgb hgp j (by omega)]
            unfold hotOf
            rw [show j + 1 - 1 = j by omega, ZMod.val_cast_of_lt hglt]
            simp [show j < 120 by omega]
          · rw [(hdv sel hsel2.1).2.2.2 k (by omega)]
            unfold hotOf
            rw [if_neg (by omega)]
            rfl
      · rw [if_neg hi] at hf
        exact absurd hf (by simp)
end MoulinMajority.Adaptive.Prog
