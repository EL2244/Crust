-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.BatchReads`.
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeReads
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
namespace Prog
open Classical Finset Shared.Games Moulin.Proof
variable {A B : Submodule Fp Affine}

theorem elim_mem {C : Submodule Fp Affine} {a : Affine} {f : ℕ → Affine} (ha : a ∈ C) (hf : ∀ i, f i ∈ C) (o : Option ℕ) :
    o.elim a f ∈ C := by
  cases o
  · exact ha
  · exact hf _

theorem reads_block (e cx : ℕ → Affine) (h1 : (1 : Affine) ∈ A) (he : ∀ n < 247808, e n ∈ A) (hc : ∀ g < 11264, cx g ∈ A) :
    (nonceBlock e cx).Reads (fun _ _ _ => True) A B := by
  have hh : ∀ (w : Fin 14 → ℤ) (g : ℕ), g < 11264 →
      (2 : Fp)⁻¹ • ∑ i, (w i : Fp) • e (11264 * i + g) ∈ A := fun w g hg =>
    A.smul_mem _ (A.sum_mem fun j _ => A.smul_mem _ (he _ (by omega)))
  unfold nonceBlock
  refine Program.Reads.bind (reads_times (fun i hi => ⟨hh _ _ hi, A.sum_mem fun j hj => mem_bit h1 (he _ ?_)⟩)
    fun C D made hC _ hm => reads_tell (fun i hi => ⟨C.neg_mem (hC (hc i hi)), fun z hz => ?_⟩) fun _ _ _ _ _ => trivial)
  · simp only [Finset.mem_Ico] at hj; omega
  · simp only [List.mem_singleton] at hz
    subst hz
    constructor
    · show e (11264 * 21 + i) ∈ C
      have : 11264 * 21 + i < 247808 := by omega
      exact hC (he _ this)
    · dsimp only
      apply C.sum_mem
      intro h _
      apply C.smul_mem
      apply C.add_mem
      · exact hC (hh _ _ h.2)
      · exact hm _

theorem join_lt (stage : List (ℕ × ℕ)) (i : ℕ) :
    let sets := stage.flatMap fun s => ((List.range 128).filter fun x => 0 < x ∧ x &&& s.1 = x).product
      ((List.range 128).filter fun x => 0 < x ∧ x &&& s.2 = x)
    (sets.getD i 0).1 < 128 ∧ (sets.getD i 0).2 < 128 := by
  intro sets
  rw [List.getD_eq_getElem?_getD]
  cases e : sets[i]? with
  | none => exact ⟨by norm_num, by norm_num⟩
  | some z =>
    obtain ⟨z1, z2⟩ := z
    have hz := List.mem_of_getElem? e
    simp only [sets, List.mem_flatMap] at hz
    obtain ⟨s, _, hs⟩ := hz
    have hs' := List.mem_product.1 hs
    simp only [List.mem_filter, List.mem_range] at hs'
    exact ⟨hs'.1.1, hs'.2.1⟩
theorem reads_join (stage : List (ℕ × ℕ)) (m : ℕ → Affine) (hm : ∀ x < 128, m x ∈ A) :
    (monomials stage m).Reads (fun C _ f => ∀ x < 128, f x ∈ C) A B := by
  unfold monomials
  exact Program.Reads.bind (reads_times (fun i _ => ⟨hm _ (join_lt stage i).1, hm _ (join_lt stage i).2⟩)
    fun C D p hC _ hp x hx => elim_mem (hC (hm x hx)) hp _)
theorem reads_hot (x : Num Affine) (h1 : (1 : Affine) ∈ A) (hb : ∀ i < 44, x.bits i ∈ A) (hp : ∀ i < 22, x.pairs i ∈ A) :
    x.oneHot.Reads (fun C _ f => ∀ j, f j ∈ C) A B := by
  have hm : ∀ s < 128, (if s = 0 then 1 else if s = 6 then x.pairs 19 else if s = 24 then x.pairs 20 else if s = 96 then x.pairs 21
      else x.bits (37 + s.log2)) ∈ A := by
    intro s hs
    split_ifs
    · exact h1
    · exact hp _ (by norm_num)
    · exact hp _ (by norm_num)
    · exact hp _ (by norm_num)
    · have : s.log2 < 7 := (Nat.log2_lt (by omega)).2 (by omega)
      exact hb _ (by omega)
  unfold Num.oneHot
  refine Program.Reads.bind (Program.Reads.bind ((reads_join _ _ hm).mono le_rfl le_rfl fun C D C' D' f hC _ hf => ?_))
  exact (reads_join _ f fun s hs => hC (hf s hs)).mono le_rfl le_rfl fun E F E' F' g hE _ hg j =>
    E'.sum_mem fun s hs => E'.smul_mem _ (hE (hg s (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)))

theorem grows_all : Grows (fun (C : Submodule Fp Affine) (_ : Submodule Fp Affine) (r : ℕ → Affine) => ∀ j, r j ∈ C) :=
  fun _ _ _ _ _ hC _ h j => hC (h j)
theorem grows_mem : Grows (fun (C : Submodule Fp Affine) (_ : Submodule Fp Affine) (z : Affine) => z ∈ C) :=
  fun _ _ _ _ _ hC _ h => hC h
theorem grows_allOf {γ : Type} {n : ℕ} {l : ℕ → Submodule Fp Affine → Submodule Fp Affine → γ → Prop} (g : ∀ i < n, Grows (l i)) :
    Grows (fun C D (f : ℕ → γ) => ∀ i < n, l i C D (f i)) :=
  fun _ _ _ _ _ hC hD h i hi => g i hi _ _ _ _ _ hC hD (h i hi)
theorem grows_kept : Grows (fun (_ : Submodule Fp Affine) (D : Submodule Fp Affine) (r : ℕ → Affine) => ∀ j, r j ∈ D) :=
  fun _ _ _ _ _ _ hD h j => hD (h j)

set_option maxHeartbeats 1000000 in
theorem reads_coins (K : ℕ) (b : ℕ → ℕ → Affine) (h1 : (1 : Affine) ∈ A) (hb : ∀ i < K, ∀ j < 764, b i j ∈ A) :
    (noiseAndMasks K b).Reads (fun _ D o => (∀ i, K ≤ i → o i = none) ∧ ∀ i f, o i = some f → ∀ k, f k ∈ D) A B := by
  unfold noiseAndMasks
  refine Program.Reads.bind (((reads_all (l := fun _ C _ r => ∀ j, r j ∈ C) (fun i hi => reads_times (n := 320)
    (fun j hj => ⟨hb i hi _ ?_, hb i hi _ ?_⟩) fun C D r hC _ hr => hr) fun _ _ => grows_all).grows le_rfl le_rfl).mono
    le_rfl le_rfl fun C D C' D' p hC hD ⟨hAC, _, hp⟩ => ?_)
  · split_ifs <;> omega
  · split_ifs <;> omega
  have hp' : ∀ i < K, ∀ j, p i j ∈ C' := fun i hi j => hC (hp i hi j)
  have hA : A ≤ C' := hAC.trans hC
  dsimp only
  refine Program.Reads.bind (((Program.Reads.par (reads_all (l := fun _ C _ z => z ∈ C) (fun n hn => ?_) fun _ _ => grows_mem)
    (reads_all (l := fun _ C _ f => ∀ j, f j ∈ C) (fun k hk => reads_hot _ (hA h1) (fun i hi => hA (hb _ (by omega) _ (by omega)))
      fun i hi => hp' _ (by omega) _) fun _ _ => grows_all) (grows_allOf fun _ _ => grows_mem)
    (grows_allOf fun _ _ => grows_all)).grows le_rfl le_rfl).mono le_rfl le_rfl
    fun E F E' F' z hE hF ⟨hCE, _, hlt, hhot⟩ => ?_)
  · split
    · exact reads_less _ _ (hA h1) (fun i hi => hA (hb _ (by omega) _ (by simp only at hi; omega))) fun i hi => hp' _ (by omega) _
    · exact reads_less _ _ (hA h1) (fun i hi => hA (hb _ (by omega) _ (by simp only at hi; omega))) fun i hi => hp' _ (by omega) _
  obtain ⟨lt, hot⟩ := z
  have hA' : A ≤ E' := hA.trans (hCE.trans hE)
  have hlt' : ∀ n < 15 * K, lt n ∈ E' := fun n hn => hE (hlt n hn)
  have hhot' : ∀ k < 2 * K, ∀ j, hot k j ∈ E' := fun k hk j => hE (hhot k hk j)
  have hp'' : ∀ i < K, ∀ j, p i j ∈ E' := fun i hi j => hE (hCE (hp' i hi j))
  dsimp only
  refine Program.Reads.bind ((Program.Reads.par (reads_good (last := fun _ _ _ => True) (fun k hk => hlt' _ (by omega))
    fun _ _ _ _ _ => trivial) (reads_all (l := fun _ _ D r => ∀ j, r j ∈ D) (fun k hk => reads_masked (kept := true)
      (fun j hj => ⟨?_, by simp⟩) fun C D r _ _ _ hk' => hk' rfl) fun _ _ => grows_kept)
    (fun _ _ _ _ _ _ _ _ => trivial) (grows_allOf fun _ _ => grows_kept)).mono le_rfl le_rfl
    fun G H G' H' z hG hH ⟨_, htied⟩ => ?_)
  · cases j with
    | zero =>
      refine E'.add_mem (E'.add_mem (E'.sum_mem fun u hu => E'.smul_mem _ (hlt' _ ?_))
        (E'.sum_mem fun j hj => E'.smul_mem _ (hA' (hb _ (by omega) _ ?_)))) (mem_val' _ fun j hj => hA' (hb _ (by omega) _ ?_))
      · simp only [Finset.mem_range] at hu; omega
      · simp only [Finset.mem_range] at hj; omega
      · simp only at hj; omega
    | succ j => exact hhot' _ hk _
  obtain ⟨y, tied⟩ := z
  refine ⟨fun i hi => if_neg (by omega), fun i f hf k => ?_⟩
  dsimp only at hf
  split_ifs at hf with hi
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hf
    have hc' := List.mem_of_find?_eq_some hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    exact hH (htied c (by omega) k)

theorem elim_mem' {C : Submodule Fp Affine} {γ : Type} {a : ℕ → Affine} {f : γ → ℕ → Affine} {k : ℕ} (ha : a k ∈ C)
    (hf : ∀ c, f c k ∈ C) (o : Option γ) : o.elim a f k ∈ C := by
  cases o
  · exact ha
  · exact hf _
theorem mem_slot' {C : Submodule Fp Affine} {x : ℕ → Affine} {b : ℕ} (h : ∀ i : Fin 256, x (256 * b + i) ∈ C) (k : ℕ) :
    slot x b k ∈ C := mem_ntt (fun i => h i) _
theorem mem_data {n : Bool → ℕ} {b : Bool} {k : ℕ} (h : k < n b) : cell b k ∈ dataSub n :=
  Submodule.subset_span (Or.inr ⟨b, k, h, rfl⟩)
theorem one_data {n : Bool → ℕ} : (1 : Affine) ∈ dataSub n := Submodule.subset_span (Or.inl rfl)
theorem data_mono {n n' : Bool → ℕ} (h : ∀ b, n b ≤ n' b) : dataSub n ≤ dataSub n' :=
  Submodule.span_mono (Set.union_subset_union_right _ fun _ ⟨b, k, hk, e⟩ => ⟨b, k, hk.trans_le (h b), e⟩)

set_option maxHeartbeats 1000000 in
theorem reads_batching (r : Row) (y : MoulinMajority.Vals) (K : ℕ) (live : ℕ → ℕ) (hK4 : 4 ≤ K) (hl : ∀ i, live i < 2 * K) :
    (batchProgram r (cell true) (signsOf y) K live).Reads
      (fun _ B out => ∀ x k, out.shared x k ∈ B ⊔ spareSub (6130 * K + 2816) (6130 * K + 2816 + (4 + 1284 * K)))
      (dataSub fun b => if b then 5632 * K + 2816 else 62716 * K) (dataSub fun b => if b then 5632 * K + 2816 else 0) := by
  set A₀ := dataSub fun b => if b then 5632 * K + 2816 else 62716 * K
  set B₀ := dataSub fun b => if b then 5632 * K + 2816 else 0
  have h1 : (1 : Affine) ∈ A₀ := one_data
  have hBA : B₀ ≤ A₀ := data_mono fun b => by cases b <;> simp
  have hs : ∀ n < 62716 * K, signsOf y n ∈ A₀ := fun n hn => A₀.smul_mem _ (mem_data (by simpa using hn))
  have hkept : ∀ n < 5632 * K + 2816, cell true n ∈ B₀ := fun n hn => mem_data (by simpa using hn)
  have hcx : ∀ i g, g < 2816 → after (2816 * live i) (cell true) g ∈ B₀ := fun i g hg => hkept _ (by have := hl i; omega)
  have hm : ∀ n < 2816, after (5632 * K) (cell true) n ∈ B₀ := fun n hn => hkept _ (by omega)
  have g₁ : Grows (fun (_ : Submodule Fp Affine) (D : Submodule Fp Affine) (z : (ℕ → ℕ → Fp) × (ℕ → ℕ → Affine) × (ℕ → ℕ → Affine)) =>
      (∀ i < K, ∀ k, z.2.2 i k ∈ D) ∧ ∀ i k, z.2.1 i k ∈ B₀) := fun _ _ _ _ _ _ hD h => ⟨fun i hi k => hD (h.1 i hi k), h.2⟩
  have g₂ : Grows (fun (_ : Submodule Fp Affine) (D : Submodule Fp Affine) (o : ℕ → Option (ℕ → Affine)) =>
      (∀ i, K ≤ i → o i = none) ∧ ∀ i f, o i = some f → ∀ k, f k ∈ D) :=
    fun _ _ _ _ _ _ hD h => ⟨h.1, fun i f hf k => hD (h.2 i f hf k)⟩
  unfold batchProgram
  refine Program.Reads.bind (((Program.Reads.par (l₁ := fun _ D z => (∀ i < K, ∀ k, z.2.2 i k ∈ D) ∧ ∀ i k, z.2.1 i k ∈ B₀)
    (l₂ := fun _ D o => (∀ i, K ≤ i → o i = none) ∧ ∀ i f, o i = some f → ∀ k, f k ∈ D) ?_
    (reads_coins K _ h1 fun i hi j hj => mem_bit h1 (hs _ (by omega)))
    g₁ g₂).grows
    le_rfl le_rfl).mono le_rfl le_rfl fun C D C' D' z hC hD ⟨_, hBD, ⟨hu, hnx'⟩, hcn, hcoin⟩ => ?_)
  · refine Program.Reads.bind (((reads_all (l := fun _ _ _ _ => True) (fun b hb => reads_block _ _ h1 (fun n hn => hs _ ?_)
      fun g hg => hBA (hkept _ ?_)) fun _ _ _ _ _ _ _ _ _ _ => trivial).grows le_rfl le_rfl).mono le_rfl le_rfl
      fun C D C' D' yv hC hD ⟨hAC, _, _⟩ => ?_)
    · omega
    · have := hl (4 * b + g / 2816); omega
    · dsimp only
      refine Program.Reads.bind ((reads_all (l := fun _ _ D r => ∀ j, r j ∈ D) (fun i hi => reads_masked (kept := true)
        (fun k hk => ⟨C'.zero_mem, fun z hz => ?_⟩) fun C D r _ _ _ hk => hk rfl) fun _ _ => grows_kept).mono le_rfl le_rfl
        fun E F E' F' u _ hF hu => ⟨fun i hi k => hF (hu i hi k), fun i k => mem_below (fun g hg =>
          B₀.add_mem (hcx i g hg) (B₀.smul_mem _ one_data)) k⟩)
      simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨b, hb, rfl⟩ := hz
      refine ⟨C'.smul_mem _ (mem_slot' (fun j => hC (hAC (hBA (mem_below (fun g hg =>
        B₀.add_mem (hcx i g hg) (B₀.smul_mem _ one_data)) _)))) _), mem_slot' (fun j => hC (hAC (hBA (hm _ ?_)))) _⟩
      have := j.2; omega
  obtain ⟨⟨shown, nx, u⟩, coin⟩ := z
  simp only at hu hnx' hcn hcoin
  intro x k
  by_cases hx : x = .macKeys
  · subst hx
    exact Submodule.mem_sup_right (mem_below (fun i hi => mem_spare (k := 6130 * K + 2816 + i) (by omega) (by omega)) k)
  refine Submodule.mem_sup_left ?_
  cases x with
  | macKeys => exact absurd rfl hx
  | keyMask => exact hD (hBD (mem_below (fun j hj => hm j hj) k))
  | nonce i => exact elim_mem' (D'.zero_mem) (fun _ => hD (hBD (hnx' i k))) (coin i)
  | cross i =>
    show (coin i).elim 0 (fun _ => u i) k ∈ D'
    cases hci : coin i with
    | none => exact D'.zero_mem
    | some f =>
      have hi : i < K := by
        by_contra h
        rw [hcn i (not_lt.1 h)] at hci
        exact absurd hci (by simp)
      exact hD (hu i hi k)
  | noise i =>
    show (coin i).getD 0 k ∈ D'
    cases hci : coin i with
    | none => exact D'.zero_mem
    | some f => exact hD (hcoin i f hci k)
  | _ => exact D'.zero_mem
end Prog
end MoulinHelped.Adaptive
