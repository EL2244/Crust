-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.BatchSem`.
import Moulin.Proof.Signer.Whole.GadgetTry
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchSemDefs
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeSem
open Moulin Moulin.Proof Moulin.Proof.Nonce
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

theorem neg_one_ne_one' : (-1 : Fp) ≠ 1 := fun h => Up.two_ne (by linear_combination -h)
theorem sign_isOne {x : Fp} (h : x = 1 ∨ x = -1) : ((sign (isOne x) : ℤ) : Fp) = x := by
  rcases h with rfl | rfl
  · simp [isOne, sign]
  · simp [isOne, sign, neg_one_ne_one']
theorem bit_isOne {x : Fp} (h : x = 1 ∨ x = -1) : (2 : Fp)⁻¹ * (1 + x) = ((isOne x).toNat : Fp) := by
  rcases h with rfl | rfl
  · simp only [isOne, decide_true, Bool.toNat_true, Nat.cast_one]
    rw [show (1 : Fp) + 1 = 2 by norm_num, inv_mul_cancel₀ Up.two_ne]
  · simp only [isOne, neg_one_ne_one', decide_false, Bool.toNat_false, Nat.cast_zero]
    ring
theorem blockOf_fst (E : ℕ → Fp) (b : ℕ) (g : Fin 11264) : (blockOf E b).1 g = isOne (E (247808 * b + 236544 + g)) := rfl
theorem blockOf_snd (E : ℕ → Fp) (b : ℕ) (g : Fin 11264) : (blockOf E b).2 g =
    (fun i : Fin 14 => isOne (E (247808 * b + 11264 * i + g)), fun i : Fin 7 => isOne (E (247808 * b + 11264 * (14 + i) + g))) := rfl
theorem coord_val (E : ℕ → Fp) (hE : ∀ n < 247808, E n = 1 ∨ E n = -1) (h : Fin 11264) :
    (2 : Fp)⁻¹ * ∑ i : Fin 14, (M i : Fp) * E (11264 * i + h) + ((2 : Fp)⁻¹ * ∑ i : Fin 14, (V i : Fp) *
      E (11264 * i + h)) * ∑ j ∈ Ico 14 21, (2 : Fp)⁻¹ * (1 + E (11264 * j + h)) = (tv ((blockOf E 0).2 h) : Fp) := by
  rw [← Up.coordinate, blockOf_snd]
  have h1 : ∀ i : Fin 14, (sign (isOne (E (247808 * 0 + 11264 * i + h))) : Fp) = E (11264 * i + h) := fun i => by
    rw [Nat.mul_zero, Nat.zero_add]; exact sign_isOne (hE _ (by have := i.2; have := h.2; omega))
  have h2 : ∑ j ∈ Ico 14 21, (2 : Fp)⁻¹ * (1 + E (11264 * j + h)) =
      ∑ i : Fin 7, ((isOne (E (247808 * 0 + 11264 * (14 + i) + h))).toNat : Fp) := by
    rw [Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => (2 : Fp)⁻¹ * (1 + E (11264 * (14 + i) + h)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.mul_zero, Nat.zero_add]
    exact bit_isOne (hE _ (by have := i.2; have := h.2; omega))
  simp only [h1, h2, smul_eq_mul]

def readLin (v : Dealt) : Affine →ₗ[Fp] Fp where
  toFun := read v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem readSum {v : Dealt} {ι : Type} (s : Finset ι) (f : ι → Affine) : read v (∑ i ∈ s, f i) = ∑ i ∈ s, read v (f i) :=
  map_sum (readLin v) f s
theorem readSmul {v : Dealt} (c : Fp) (x : Affine) : read v (c • x) = c * read v x := (readLin v).map_smul c x
theorem readAdd {v : Dealt} (x x' : Affine) : read v (x + x') = read v x + read v x' := rfl
theorem readZero {v : Dealt} : read v (0 : Affine) = 0 := rfl
theorem readOne {v : Dealt} : read v (1 : Affine) = 1 := rfl
theorem readBit {v : Dealt} (x : Affine) : read v (bit x) = (2 : Fp)⁻¹ * (1 + read v x) := by
  unfold bit; rw [readSmul, readAdd, readOne]

theorem truth_one_pair (v : Dealt) (a b w : ℕ → Affine) (g : ℕ) :
    (claimAt none [(a, b)] w g).truth v = read v (a g) * read v (b g) + read v (w g) := by
  simp only [Relation.truth, claimAt, onPoints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
set_option maxHeartbeats 2000000 in
theorem sem_block (e cx : ℕ → Affine) (v : Dealt) (E : ℕ → Fp) (he : ∀ n < 247808, read v (e n) = E n)
    (hE : ∀ n < 247808, E n = 1 ∨ E n = -1) :
    (nonceBlock e cx).Sem v fun ys P y => ys.length = 2 ∧ ys.getD 1 [] = (List.range 11264).map y ∧ (∀ g ≥ 11264, y g = 0) ∧
      (P ↔ ∀ g < 11264, y g = (Block.nonce (blockOf E 0) (.ofNat _ g) : Fp) - read v (cx g)) := by
  unfold nonceBlock
  refine Program.Sem.bind (sem_times fun r ys X hX hlen hr hr0 => sem_tell fun y X' hX' hy0 => ?_)
  refine ⟨by simp only [List.length_append, List.length_singleton], by simp only [List.singleton_append, List.getD_cons_succ,
    List.getD_cons_zero], hy0, ?_⟩
  rw [hX', and_iff_left hX]
  refine forall₂_congr fun g hg => Iff.of_eq (congrArg _ ?_)
  rw [truth_one_pair]
  have hB : read v ((-cx) g) = -read v (cx g) := rfl
  have hA : read v (∑ h : Fin 11264, (Hd (.ofNat 11264 g) h : Fp) • ((fun (w : Fin 14 → ℤ) (g : ℕ) =>
      (2 : Fp)⁻¹ • ∑ i : Fin 14, (w i : Fp) • e (11264 * i + g)) M h + r h)) =
      ∑ h : Fin 11264, (Hd (.ofNat 11264 g) h : Fp) * (tv ((blockOf E 0).2 h) : Fp) := by
    rw [readSum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [readSmul, readAdd, hr h h.2, ← coord_val E hE h]
    beta_reduce
    simp only [readSmul, readSum, readBit]
    have e1 : ∀ i : Fin 14, read v (e (11264 * i + h)) = E (11264 * i + h) := fun i =>
      he _ (by have := i.2; have := h.2; omega)
    have e2 : ∀ j ∈ Ico 14 21, read v (e (11264 * j + h)) = E (11264 * j + h) := fun j hj => by
      simp only [Finset.mem_Ico] at hj; exact he _ (by have := h.2; omega)
    simp only [e1]
    rw [Finset.sum_congr rfl (fun j hj => by rw [e2 j hj] : ∀ j ∈ Ico 14 21,
      (2 : Fp)⁻¹ * (1 + read v (e (11264 * j + h))) = (2 : Fp)⁻¹ * (1 + E (11264 * j + h)))]
  have hN : (Block.nonce (blockOf E 0) (.ofNat 11264 g) : Fp) =
      E (236544 + g) * ∑ h : Fin 11264, (Hd (.ofNat 11264 g) h : Fp) * (tv ((blockOf E 0).2 h) : Fp) := by
    unfold Block.nonce
    push_cast
    rw [blockOf_fst, sign_isOne (hE _ (by simp only [Fin.val_ofNat]; omega))]
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hg, Nat.mul_zero, Nat.zero_add]
  rw [show read v (after (11264 * 21) e g) = E (236544 + g) from he (11264 * 21 + g) (by omega)]
  linear_combination E (236544 + g) * hA + hB - hN

def nonceAt (E : ℕ → Fp) (i : ℕ) : ℕ → Fp := flat (modP (Proof.slice (Block.nonce (blockOf E (i / 4))) (.ofNat 4 i)))
theorem sem_forall {v : Dealt} {β : Type} (p : Program Affine β) {last : List (List Fp) → Prop → β → Prop}
    (h : ∀ ys P b, last ys P b) : p.Sem v last := by
  induction p generalizing last with
  | done b => exact h _ _ _
  | fail => trivial
  | step c k ih => intro r _; exact ih r fun _ _ _ => h _ _ _
theorem read_signBit {y : MoulinMajority.Vals} {v : Dealt} {n : ℕ} (h : progSignAt y v n = 1 ∨ progSignAt y v n = -1) :
    read v (bit (signsOf y n)) = ((isOne (progSignAt y v n)).toNat : Fp) := by
  rw [readBit]; exact bit_isOne h

theorem goodOf_join {ys₁ ys₂ : List (List Fp)} (h : ys₁.length ≤ 3) (k : ℕ) : goodOf (joinFlights ys₁ ys₂) k = goodOf ys₂ k := by
  have h6 : ys₁.getD 6 [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  unfold goodOf; rw [getD_joinFlights, h6, List.nil_append]
theorem selOf_join {ys₁ ys₂ : List (List Fp)} (h : ys₁.length ≤ 3) (i : ℕ) : selOf (joinFlights ys₁ ys₂) i = selOf ys₂ i := by
  unfold selOf; simp only [goodOf_join h]
theorem tellOf_join {ys₁ ys₂ : List (List Fp)} {K b g : ℕ} (h : (ys₁.getD 1 []).length = 11264 * (K / 4)) (hb : b < K / 4)
    (hg : g < 11264) : tellOf (joinFlights ys₁ ys₂) b g = (ys₁.getD 1 []).getD (11264 * b + g) 0 := by
  unfold tellOf; rw [getD_joinFlights, List.getD_append _ _ _ _ (by rw [h]; nlinarith)]
theorem zOf_at {K : ℕ} (ys : List (List Fp)) (E : ℕ → Fp) {τ : ℕ} (hτ : τ < 32) :
    (zOf K ys E (.ofNat 8 (τ / 4))).1 = blockOf E (τ / 4) ∧
    (zOf K ys E (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ) = (coinOf K E τ, (((selOf ys τ).elim 0 (gateVal K E) : ℕ) : Fp)) := by
  have h8 : ((Fin.ofNat 8 (τ / 4) : Fin 8) : ℕ) = τ / 4 := by simp only [Fin.val_ofNat]; omega
  have h4 : ((Fin.ofNat 4 τ : Fin 4) : ℕ) = τ % 4 := by simp only [Fin.val_ofNat]
  have hτ' : 4 * (τ / 4) + τ % 4 = τ := Nat.div_add_mod τ 4
  unfold zOf
  exact ⟨by simp only [h8], by simp only [h4, h8, hτ']⟩

theorem blockOf_shift (E : ℕ → Fp) (b : ℕ) : blockOf (fun n => E (247808 * b + n)) 0 = blockOf E b := by
  unfold blockOf
  refine Prod.ext (funext fun g => ?_) (funext fun g => Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
    simp only <;> congr 2 <;> ring
theorem flatten_blocks {f : ℕ → ℕ → Fp} (m : ℕ) : ∀ n, (((List.range n).map fun b => (List.range m).map (f b)).flatten).length = m * n ∧
    ∀ b < n, ∀ g < m, (((List.range n).map fun b => (List.range m).map (f b)).flatten).getD (m * b + g) 0 = f b g := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      List.length_map, List.length_range, ih.1]
    refine ⟨by ring, fun b hb g hg => ?_⟩
    by_cases hbn : b < n
    · rw [List.getD_append _ _ _ _ (by rw [ih.1]; nlinarith)]; exact ih.2 b hbn g hg
    · have hb' : b = n := by omega
      subst hb'
      rw [List.getD_append_right _ _ _ _ (by rw [ih.1]; omega), ih.1, show m * b + g - m * b = g by omega,
        List.getD_eq_getElem _ _ (by simp [hg])]
      simp

theorem truth_range (v : Dealt) (mask : Option Bool) (n : ℕ) (F G : ℕ → ℕ → Affine) (w : ℕ → Affine) (k : ℕ) :
    (claimAt mask ((List.range n).map fun b => (F b, G b)) w k).truth v =
      ∑ b ∈ range n, read v (F b k) * read v (G b k) + read v (w k) := by
  simp only [Relation.truth, claimAt, onPoints, List.map_map]
  congr 1
theorem read_slot (v : Dealt) (x : ℕ → Affine) (b k : ℕ) : read v (slot x b k) = slot (fun j => read v (x j)) b k := by
  unfold slot ntt; rw [readSum]; exact Finset.sum_congr rfl fun i _ => readSmul _ _

theorem foldr_join_le (Ys : ℕ → List (List Fp)) (m : ℕ) {L : List ℕ} (h : ∀ i ∈ L, (Ys i).length ≤ m)
    {acc : List (List Fp)} (ha : acc.length ≤ m) : (L.foldr (fun i acc => joinFlights (Ys i) acc) acc).length ≤ m := by
  induction L with
  | nil => exact ha
  | cons i L ih =>
    rw [List.foldr_cons, length_joinFlights]
    exact max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

set_option maxRecDepth 20000 in
theorem nonceAt_lt (E : ℕ → Fp) (i g : ℕ) (hg : g < 2816) :
    nonceAt E i g = (Block.nonce (blockOf E (i / 4)) (.ofNat 11264 (2816 * (i % 4) + g)) : Fp) := by
  unfold nonceAt flat
  split_ifs with h
  · simp only [nth, dif_pos h, modP, Proof.slice]
    congr 2; ext; simp only [Fin.val_ofNat]; omega
  · simp only [nth, dif_pos (show g - 1280 < 6 * 256 by omega), modP, Proof.slice]
    congr 2; ext; simp only [Fin.val_ofNat]; omega
theorem nonceAt_ge (E : ℕ → Fp) (i g : ℕ) (hg : 2816 ≤ g) : nonceAt E i g = 0 := by
  unfold nonceAt flat
  rw [if_neg (by omega)]
  simp only [nth, dif_neg (show ¬ g - 1280 < 1536 by omega)]
theorem below_at {S : Type} [AddCommGroup S] [Module Fp S] [One S] {n i : ℕ} {x : ℕ → S} :
    below n x i = if i < n then x i else 0 := rfl

theorem semBatch_of (hc : SemCoins) : SemBatch := by
  intro r y K live v hK4 hK h4 hl
  by_cases hE : ∀ n < 62716 * K, progSignAt y v n = 1 ∨ progSignAt y v n = -1
  swap
  · exact sem_forall _ fun _ _ _ h => absurd h hE
  unfold batchProgram
  refine Program.Sem.bind ((Program.Sem.par (l₁ := fun ys P (z : (ℕ → ℕ → Fp) × (ℕ → ℕ → Affine) × (ℕ → ℕ → Affine)) =>
    ys.length ≤ 3 ∧ (ys.getD 1 []).length = 11264 * (K / 4) ∧
    (P ↔ ∀ b < K / 4, ∀ g < 11264, (ys.getD 1 []).getD (11264 * b + g) 0 =
      (Block.nonce (blockOf (progSignAt y v) b) (.ofNat 11264 g) : Fp) - v true (2816 * live (4 * b + g / 2816) + g % 2816)) ∧
    (P → (∀ i < K, ∀ g, read v (z.2.1 i g) = nonceAt (progSignAt y v) i g) ∧ ∀ i < K, ∀ k, read v (z.2.2 i k) =
      below 256 (fun k => ∑ b ∈ range 11, scaleOf r b * slot (nonceAt (progSignAt y v) i) b k * slot (mOf K v) b (255 - k)) k))
    ?_ (hc K _ (bitAt K (progSignAt y v)) v (by omega) hK fun i hi j hj => read_signBit (hE _ (by omega)))).mono ?_)
  · refine Program.Sem.bind ((sem_all (l := fun b ys P (yb : ℕ → Fp) => ys.length = 2 ∧
      ys.getD 1 [] = (List.range 11264).map yb ∧ (∀ g ≥ 11264, yb g = 0) ∧ (P ↔ ∀ g < 11264, yb g =
        (Block.nonce (blockOf (progSignAt y v) b) (.ofNat _ g) : Fp) - v true (2816 * live (4 * b + g / 2816) + g % 2816)))
      fun b hb => ?_).mono ?_)
    · refine (sem_block _ _ v (fun n => progSignAt y v (247808 * b + n)) (fun n hn => rfl) (fun n hn => hE _ ?_)).mono
        fun ys P P' yb hPP' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ?_⟩
      · have : b < K / 4 := hb
        omega
      · rw [← hPP', h4, blockOf_shift]; rfl
    · intro ys P P' yv hPP' ⟨Ys, Ps, hys, hP, hlb, hy0⟩
      dsimp only
      refine Program.Sem.bind ((sem_all (l := fun i ys X (ru : ℕ → Affine) => ys.length = 1 ∧ X ∧ (∀ k ≥ 256, ru k = 0) ∧
        ∀ k < 256, read v (ru k) = ∑ b ∈ range 11, scaleOf r b * slot (fun j => read v (below 2816 (fun g =>
          after (2816 * live i) (cell true) g + below 2816 (after (2816 * (i % 4)) (yv (i / 4))) g • (1 : Affine)) j)) b k *
          slot (fun j => read v (after (5632 * K) (cell true) j)) b (255 - k))
        fun i hi => sem_masked fun ru ysm X hX hlen hr hr0 => ⟨rfl, hX, hr0, fun k hk => ?_⟩).mono ?_)
      · rw [hr k hk, truth_range]
        simp only [readSmul, read_slot, Pi.zero_apply, readZero, add_zero]
      · intro ys' P'' P''' ru hPP'' ⟨Ys', Ps', hys', hP', hlu, hu0⟩
        have hK1 : 0 < K / 4 := by omega
        have hget : ys.getD 1 [] = ((List.range (K / 4)).map fun b => (List.range 11264).map (yv b)).flatten := by
          rw [hys, getD_joinAll]
          exact congrArg List.flatten (List.map_congr_left fun i hi => (hlb i (List.mem_range.1 hi)).2.1)
        have hfb := flatten_blocks (f := yv) 11264 (K / 4)
        have hlen2 : 1 < ys.length := by
          by_contra hc
          have : ys.getD 1 [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [this] at hget
          have := congrArg List.length hget
          rw [hfb.1] at this
          simp at this; omega
        have hle : ys.length ≤ 2 := by
          rw [hys]; unfold joinAll
          exact foldr_join_le _ _ (fun i hi => (hlb i (List.mem_range.1 hi)).1.le) (Nat.zero_le _)
        have hle' : ys'.length ≤ 1 := by
          rw [hys']; unfold joinAll
          exact foldr_join_le _ _ (fun i hi => (hlu i (List.mem_range.1 hi)).1.le) (Nat.zero_le _)
        have hget' : (ys ++ (ys' ++ [])).getD 1 [] = ys.getD 1 [] := List.getD_append _ _ _ _ hlen2
        have hPu : P''' := hPP''.1 (hP'.2 fun i hi => (hlu i hi).2.1)
        have hyv : P' ↔ ∀ b < K / 4, ∀ g < 11264, yv b g = (Block.nonce (blockOf (progSignAt y v) b) (.ofNat 11264 g) : Fp) -
            v true (2816 * live (4 * b + g / 2816) + g % 2816) := by
          rw [← hPP', hP]
          exact forall₂_congr fun b hb => (hlb b hb).2.2.2
        refine ⟨by simp only [List.length_append, List.length_nil]; omega, by rw [hget', hget, hfb.1], ?_, ?_⟩
        · rw [and_iff_right (And.intro trivial hPu), hyv, hget', hget]
          exact forall₂_congr fun b hb => forall₂_congr fun g hg => by rw [hfb.2 b hb g hg]
        · rintro ⟨-, hP'⟩
          have hy := hyv.1 hP'
          have hnx : ∀ i < K, ∀ g, read v (below 2816 (fun g => after (2816 * live i) (cell true) g +
              below 2816 (after (2816 * (i % 4)) (yv (i / 4))) g • (1 : Affine)) g) = nonceAt (progSignAt y v) i g := by
            intro i hi g
            by_cases hg : g < 2816
            · rw [below_at, if_pos hg, readAdd, readSmul, readOne, mul_one, below_at, if_pos hg, nonceAt_lt _ _ _ hg]
              show v true (2816 * live i + g) + yv (i / 4) (2816 * (i % 4) + g) = _
              have h1 := hy (i / 4) (by omega) (2816 * (i % 4) + g) (by omega)
              have e1 : (2816 * (i % 4) + g) / 2816 = i % 4 := by omega
              have e2 : (2816 * (i % 4) + g) % 2816 = g := by omega
              have e3 : 4 * (i / 4) + i % 4 = i := by omega
              rw [h1, e1, e2, e3]
              ring
            · rw [below_at, if_neg hg, nonceAt_ge _ _ _ (by omega)]; rfl
          refine ⟨hnx, fun i hi k => ?_⟩
          show read v (ru i k) = _
          by_cases hk : k < 256
          · rw [(hlu i hi).2.2.2 k hk, below_at, if_pos hk]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hb' : b < 11 := Finset.mem_range.1 hb
            rw [show (fun j => read v (below 2816 (fun g => after (2816 * live i) (cell true) g +
              below 2816 (after (2816 * (i % 4)) (yv (i / 4))) g • (1 : Affine)) j)) = nonceAt (progSignAt y v) i from
              funext fun j => hnx i hi j]
            refine congrArg (scaleOf r b * slot (nonceAt (progSignAt y v) i) b k * ·) ?_
            unfold slot ntt
            refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
            show v true (5632 * K + (256 * b + j)) = mOf K v (256 * b + j)
            unfold mOf; rw [if_pos (by have := j.2; omega)]
          · rw [(hlu i hi).2.2.1 k (by omega), below_at, if_neg hk]; rfl
  · intro ys P P' z hPP' hpar
    obtain ⟨ys₁, ys₂, P₁, P₂, rfl, hP, ⟨t1, t2, t3, t4⟩, ⟨c1, c2, c3, c4, c5⟩⟩ := hpar
    obtain ⟨⟨shown, nx, u⟩, coin⟩ := z
    intro _
    simp only [List.append_nil]
    have hsel : ∀ i, selOf (joinFlights ys₁ ys₂) i = selOf ys₂ i := selOf_join t1
    have htold : ∀ τ, toldOf K (joinFlights ys₁ ys₂) τ ↔ toldOf K ys₂ τ := fun τ => by unfold toldOf; rw [hsel]
    have hcoinK : ∀ τ, (coin τ).isSome → τ < K := fun τ h => ((c3 τ).1 h).1
    refine ⟨fun k hk => by rw [goodOf_join t1]; exact c2 k hk, fun τ => ?_, ?_, ?_⟩
    · simp only [Option.isSome_map]
      rw [htold, c3]; rfl
    · rw [and_iff_right trivial, ← hPP', hP, t3, c4]
      unfold CondB
      refine and_congr (forall₂_congr fun b hb => forall₂_congr fun g hg => by rw [tellOf_join t2 hb hg]) ?_
      refine forall₂_congr fun k hk => ?_
      rw [goodOf_join t1]; rfl
    · rintro ⟨-, hP'⟩ x k
      have hP12 := hP.1 (hPP'.2 hP')
      obtain ⟨hv1, hv2⟩ := t4 hP12.1
      have hv3 := c5 hP12.2
      have hK32 : K ≤ 32 := hK
      cases x with
      | keyMask =>
        show read v (below 2816 (after (5632 * K) (cell true)) k) = mOf K v k
        unfold below mOf; split_ifs <;> rfl
      | nonce τ =>
        dsimp only [withSpare]
        show read v ((coin τ).elim 0 (fun _ => nx τ) k) = batchFirst r _ _ _ (.nonce τ) k
        by_cases hc : (coin τ).isSome
        · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hc
          have hτ := hcoinK τ hc
          have ht : toldOf K (joinFlights ys₁ ys₂) τ := (htold τ).2 ((c3 τ).1 hc)
          simp only [batchFirst, ht, if_true, hf, Option.elim]
          rw [hv1 τ hτ k, (zOf_at _ _ (by omega)).1]; rfl
        · have hn : coin τ = none := Option.not_isSome_iff_eq_none.1 hc
          have ht : ¬ toldOf K (joinFlights ys₁ ys₂) τ := fun h => hc ((c3 τ).2 ((htold τ).1 h))
          simp only [batchFirst, ht, hn, Option.elim]; rfl
      | cross τ =>
        dsimp only [withSpare]
        show read v ((coin τ).elim 0 (fun _ => u τ) k) = batchFirst r _ _ _ (.cross τ) k
        by_cases hc : (coin τ).isSome
        · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hc
          have hτ := hcoinK τ hc
          have ht : toldOf K (joinFlights ys₁ ys₂) τ := (htold τ).2 ((c3 τ).1 hc)
          simp only [batchFirst, ht, if_true, hf, Option.elim]
          rw [hv2 τ hτ k, (zOf_at _ _ (by omega)).1]; rfl
        · have hn : coin τ = none := Option.not_isSome_iff_eq_none.1 hc
          have ht : ¬ toldOf K (joinFlights ys₁ ys₂) τ := fun h => hc ((c3 τ).2 ((htold τ).1 h))
          simp only [batchFirst, ht, hn, Option.elim]; rfl
      | noise τ =>
        dsimp only [withSpare]
        show read v ((coin τ).getD 0 k) = batchFirst r _ _ _ (.noise τ) k
        by_cases hc : (coin τ).isSome
        · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hc
          have hτ := hcoinK τ hc
          have ht : toldOf K (joinFlights ys₁ ys₂) τ := (htold τ).2 ((c3 τ).1 hc)
          simp only [batchFirst, ht, if_true, hf, Option.getD_some]
          rw [hv3 τ f hf k, (zOf_at _ _ (by omega)).2, hsel]
          unfold coinVal
          cases k with
          | zero => rfl
          | succ j => rfl
        · have hn : coin τ = none := Option.not_isSome_iff_eq_none.1 hc
          have ht : ¬ toldOf K (joinFlights ys₁ ys₂) τ := fun h => hc ((c3 τ).2 ((htold τ).1 h))
          simp only [batchFirst, ht, hn, Option.getD_none]; rfl
      | macKeys =>
        show read v (below (4 + 1284 * K) (after (6130 * K + 2816) (cell true)) k) =
          below (4 + 1284 * K) (spareOf (6130 * K + 2816) (4 + 1284 * K) v) k
        unfold spareOf below
        split_ifs <;> rfl
      | tagTest => exact Eq.symm (if_neg (by omega))
      | _ => rfl
end MoulinHelped.Adaptive.Prog
