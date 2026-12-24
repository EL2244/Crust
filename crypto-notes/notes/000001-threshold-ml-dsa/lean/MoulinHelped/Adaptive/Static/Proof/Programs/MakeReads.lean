-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.MakeReads`.
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeShape
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable (r : Row) {C : Submodule Fp Affine}

theorem mem_ntt {a : Fin 256 → Affine} (h : ∀ i, a i ∈ C) (k : Fin 256) : ntt a k ∈ C :=
  C.sum_mem fun i _ => C.smul_mem _ (h i)
theorem mem_intt {a : Fin 256 → Affine} (h : ∀ i, a i ∈ C) (k : Fin 256) : intt a k ∈ C :=
  C.smul_mem _ (C.sum_mem fun i _ => C.smul_mem _ (h i))
theorem mem_slot {x : ℕ → Affine} (h : ∀ i, x i ∈ C) (b k : ℕ) : slot x b k ∈ C := mem_ntt (fun _ => h _) _
theorem mem_below {n : ℕ} {x : ℕ → Affine} (h : ∀ i < n, x i ∈ C) (i : ℕ) : below n x i ∈ C := by
  unfold below; split
  · exact h i ‹_›
  · exact C.zero_mem
theorem mem_bit {x : Affine} (h1 : (1 : Affine) ∈ C) (h : x ∈ C) : bit x ∈ C := C.smul_mem _ (C.add_mem h1 h)

theorem reads_gram (s : ℕ → Affine) {A B : Submodule Fp Affine} (hs : ∀ i, s i ∈ A) :
    (gram r s).Reads (fun C D z => (∀ i, z.1 i ∈ C ∧ z.1 i ∈ D) ∧ z.2 ∈ C) A B := by
  unfold gram
  refine Program.Reads.bind (reads_masked (fun i _ => ⟨A.zero_mem, fun z hz => ?_⟩) fun C D half hC hD hr hk => ?_)
  · simp only [List.mem_map, List.mem_range] at hz
    obtain ⟨b, _, rfl⟩ := hz
    exact ⟨A.smul_mem _ (mem_slot hs _ _), mem_slot hs _ _⟩
  · have hg : ∀ i, (below 128 fun i => intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)) i ∈ C ∧
        (below 128 fun i => intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)) i ∈ D :=
      fun i => ⟨mem_below (fun _ _ => mem_intt (fun _ => hr _) _) i, mem_below (fun _ _ => mem_intt (fun _ => hk rfl _) _) i⟩
    refine Program.Reads.bind (reads_masked (fun i _ => ⟨C.zero_mem, fun z hz => ?_⟩) fun C' D' x hC' hD' hx _ => ?_)
    · simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨j, _, rfl⟩ := hz
      exact ⟨C.smul_mem _ (hg _).1, C.smul_mem _ (hg _).1⟩
    · exact ⟨fun i => ⟨hC' (hg i).1, hD' (hg i).2⟩, hx 0⟩
theorem mem_segments (x : Num Affine) (k : ℕ) (h1 : (1 : Affine) ∈ C) (hb : ∀ j < 2 * x.g, x.bits j ∈ C)
    (hp : ∀ j < x.g, x.pairs j ∈ C) : ∀ z ∈ x.segments k, z.1 ∈ C ∧ z.2 ∈ C := by
  intro z hz
  simp only [Num.segments, List.mem_map, List.mem_reverse, List.mem_range] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  have b0 := hb (2 * i) (by omega); have b1 := hb (2 * i + 1) (by omega); have p0 := hp i hi
  constructor <;> simp only [onDigit] <;>
    exact C.add_mem (C.add_mem (C.add_mem (C.smul_mem _ h1) (C.smul_mem _ b0)) (C.smul_mem _ b1)) (C.smul_mem _ p0)
theorem mem_val' (x : Num Affine) (h : ∀ j < 2 * x.g, x.bits j ∈ C) : x.val ∈ C :=
  C.sum_mem fun j hj => C.smul_mem _ (h j (Finset.mem_range.1 hj))
theorem mem_getD {l : List (Affine × Affine)} (h : ∀ z ∈ l, z.1 ∈ C ∧ z.2 ∈ C) (j : ℕ) :
    (l.getD j 0).1 ∈ C ∧ (l.getD j 0).2 ∈ C := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[j]? with
  | none => exact ⟨C.zero_mem, C.zero_mem⟩
  | some z => exact h z (List.mem_of_getElem? e)

theorem reads_keyTest (c : ℕ → Num Affine) (x : ℕ → Affine) {A B : Submodule Fp Affine} (h1 : (1 : Affine) ∈ A)
    (hb : ∀ i, ∀ j < 2 * (c i).g, (c i).bits j ∈ A) (hp : ∀ i, ∀ j < (c i).g, (c i).pairs j ∈ A) (hx : ∀ i, x i ∈ A) :
    (keyTest r c x).Reads (fun _ D bits => ∀ i, bits i ∈ D) A B := by
  unfold keyTest
  refine Program.Reads.bind (reads_tell (fun i _ => ⟨A.add_mem (hx i) (mem_val' _ (hb i)), by simp⟩) fun C D o hC hD => ?_)
  refine Program.Reads.bind (((reads_all (l := fun _ C _ (l : ℕ → Affine × Affine) => ∀ j, (l j).1 ∈ C ∧ (l j).2 ∈ C)
    (fun n _ => ?_) fun n _ => ?_).grows le_rfl le_rfl).mono le_rfl le_rfl fun C' D' C'' D'' l hC' hD' hl' => ?_)
  · refine Program.Reads.map ((reads_rounds 4 (mem_segments _ _ (hC h1) (fun j hj => hC (hb _ j hj))
      fun j hj => hC (hp _ j hj))).mono le_rfl le_rfl fun C₁ D₁ C₂ D₂ l hC₁ _ h j => ?_)
    exact ⟨hC₁ (mem_getD h j).1, hC₁ (mem_getD h j).2⟩
  · exact fun _ _ _ _ _ hC _ h j => ⟨hC (h j).1, hC (h j).2⟩
  · obtain ⟨hCC', -, hl⟩ := hl'
    have h1' : (1 : Affine) ∈ C'' := hC' (hCC' (hC h1))
    refine reads_masked (fun i hi => ⟨?_, fun z hz => ?_⟩) fun C₃ D₃ bits _ hD₃ _ hk i => hk rfl i
    · have a0 := hl (2 * i) (by omega); have a1 := hl (2 * i + 1) (by omega)
      refine C''.add_mem (C''.sub_mem (hC' (a0 0).1) (hC' (a1 0).1)) ?_
      split_ifs
      · exact h1'
      · exact C''.zero_mem
    · have a0 := hl (2 * i) (by omega); have a1 := hl (2 * i + 1) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨hC' (a0 0).2, hC' (a0 1).1⟩
      · exact ⟨C''.neg_mem (hC' (a1 0).2), hC' (a1 1).1⟩

attribute [local irreducible] Num.less in
theorem reads_gate (b : ℕ → Affine) {A B : Submodule Fp Affine} (h1 : (1 : Affine) ∈ A) (hb : ∀ i < 44, b i ∈ A) :
    (gateProg b).Reads (fun C _ z => ∀ i, z.1 i ∈ C) A B := by
  unfold gateProg
  refine Program.Reads.bind (reads_times (fun i hi => ⟨hb _ (by omega), hb _ (by omega)⟩) fun C D p hC hD hp => ?_)
  refine Program.Reads.bind (((reads_less ⟨22, b, p⟩ P (hC h1) (fun i hi => hC (hb i hi)) fun i _ => hp i).grows
    le_rfl le_rfl).mono le_rfl le_rfl fun C' D' C'' D'' lt hC' hD' hlt => ?_)
  exact Program.Reads.bind (reads_good (fun i _ => hC' hlt.2.2) fun C₃ D₃ y hC₃ _ => fun i => hC₃ (hC' (hlt.1 (hp i))))
theorem reads_trits (n : ℕ) (a : ℕ → Affine) {A B : Submodule Fp Affine} (ha : ∀ i < n, a i ∈ A) :
    (trits n a).Reads (fun C _ t => ∀ i, t i ∈ C) A B := by
  unfold trits
  refine Program.Reads.bind (reads_times (fun i hi => ⟨ha i hi, ha i hi⟩) fun C D sq hC hD hsq => ?_)
  refine Program.Reads.bind (reads_tell (fun i hi => ⟨C.zero_mem, fun z hz => ?_⟩) fun C' D' y hC' hD' => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    exact ⟨hC (ha i hi), hsq i⟩
  · refine Program.Reads.bind ?_
    unfold need
    split
    · exact mem_below fun i hi => C'.smul_mem _ (C'.sub_mem (C'.smul_mem _ (hC' (hC (ha i hi)))) (C'.smul_mem _ (hC' (hsq i))))
    · trivial

attribute [local irreducible] Num.less trits in
theorem reads_making (y : MoulinMajority.Vals) : (keygenProgram r (cell true) (signsOf y)).Reads (fun _ B out => ∀ x k, out.shared x k ∈ B ⊔ spareSub 10147 13171)
    (dataSub fun b => if b then 5665 else 30984) (dataSub fun b => if b then 5665 else 0) := by
  set A := dataSub fun b => if b then 5665 else 30984 with hAdef
  set B := dataSub fun b => if b then 5665 else 0 with hBdef
  have h1 : (1 : Affine) ∈ A := Submodule.subset_span (Or.inl rfl)
  have he : ∀ n < 30984, signsOf y n ∈ A := fun n hn =>
    A.smul_mem _ (Submodule.subset_span (Or.inr ⟨false, n, by simpa using hn, rfl⟩))
  have hk : ∀ n < 33, cell true n ∈ B := fun n hn => Submodule.subset_span (Or.inr ⟨true, n, by simp; omega, rfl⟩)
  have ha : ∀ i < 5632, after 33 (cell true) i ∈ A := fun n hn => Submodule.subset_span (Or.inr ⟨true, 33 + n, by simp; omega, rfl⟩)
  have hb : ∀ i < 30984, bit (signsOf y i) ∈ A := fun i hi => mem_bit h1 (he _ (by omega))
  unfold keygenProgram
  refine Program.Reads.bind (((Program.Reads.par
    (l₁ := fun C D (z : (ℕ → Affine) × (ℕ → Affine) × Affine) => (∀ i, z.1 i ∈ D) ∧ (∀ i, z.2.1 i ∈ C ∧ z.2.1 i ∈ D) ∧ z.2.2 ∈ C)
    (l₂ := fun C D z => ∀ c < 6, ∀ i, (z c).1 i ∈ C) ?_
    (reads_all (l := fun _ C _ (z : (ℕ → Affine) × Fp) => ∀ i, z.1 i ∈ C)
      (fun c _ => reads_gate _ h1 fun i hi => hb _ (by omega)) fun _ _ _ _ _ _ _ hC _ h i => hC (h i))
    (fun _ _ _ _ _ hC hD h => ⟨fun i => hD (h.1 i), fun i => ⟨hC (h.2.1 i).1, hD (h.2.1 i).2⟩, hC h.2.2⟩)
    fun _ _ _ _ _ hC _ h c hc i => hC (h c hc i)).grows
      le_rfl le_rfl).mono le_rfl le_rfl fun C D C₁ D₁ z hC hD hz => ?_)
  · refine Program.Reads.bind (((reads_trits 5632 _ ha).grows le_rfl le_rfl).mono le_rfl le_rfl fun C D C₁ D₁ t hC hD ht => ?_)
    have hs : ∀ i, (3 : Fp) • t (2 * i) + t (2 * i + 1) ∈ C₁ := fun i => hC (C.add_mem (C.smul_mem _ (ht.2.2 _)) (ht.2.2 _))
    refine Program.Reads.par (l₁ := fun C D (t : ℕ → Affine) => ∀ i, t i ∈ D)
      (reads_masked (fun i hi => ⟨?_, by simp⟩) fun C D t _ _ _ htk => fun i => htk rfl i) (reads_gram r _ hs)
      (fun _ _ _ _ _ _ hD h i => hD (h i)) fun _ _ _ _ _ hC hD h => ⟨fun i => ⟨hC (h.1 i).1, hD (h.1 i).2⟩, hC h.2⟩
    split_ifs
    · exact hs i
    · exact C₁.sum_mem fun j hj => C₁.smul_mem _ (hC (ht.1 (hb _ (by have := Finset.mem_range.1 hj; omega))))
  · obtain ⟨⟨tied, gm, x1⟩, gates⟩ := z
    obtain ⟨hAC, hBD, ⟨htied, hgm, hx1⟩, hgates⟩ := hz
    show (need _ >>= fun _ => _).Reads _ C₁ D₁
    refine Program.Reads.bind ?_
    unfold need
    split
    · rename_i hfound
      refine Program.Reads.bind (((reads_keyTest r _ _ (hC (hAC h1)) (fun i j hj => ?_) (fun i j hj => ?_) (fun i => ?_)).grows
        le_rfl le_rfl).mono le_rfl le_rfl fun C' D' C'' D'' bits hC' hD' hbits => ?_)
      · have hc : (List.filter (fun c => decide ((gates c).2 = 1)) (List.range 6)).getD i 0 < 6 := by
          rw [List.getD_eq_getElem?_getD]
          cases e : (List.filter (fun c => decide ((gates c).2 = 1)) (List.range 6))[i]? with
          | none => simp
          | some c => simpa using (List.mem_filter.1 (List.mem_of_getElem? e)).1
        have hj' : j < 44 := by simpa using hj
        exact hC (hAC (hb _ (by omega)))
      · exact hC (hgates _ (by
          rw [List.getD_eq_getElem?_getD]
          cases e : (List.filter (fun c => decide ((gates c).2 = 1)) (List.range 6))[i]? with
          | none => simp
          | some c => simpa using (List.mem_filter.1 (List.mem_of_getElem? e)).1) j)
      · split_ifs
        · exact hC (C.smul_mem _ (hgm 0).1)
        · exact hC hx1
      · obtain ⟨_, hDD', hbits⟩ := hbits
        intro x k
        have hB'' : B ≤ D'' := hBD.trans (hD.trans (hDD'.trans hD'))
        cases x with
        | macKeys => exact Submodule.mem_sup_right (mem_below (fun i hi => mem_spare (k := 10147 + i) (by omega) (by omega)) k)
        | tagTest => exact Submodule.mem_sup_right (mem_below (fun i hi => mem_spare (k := 13115 + i) (by omega) (by omega)) k)
        | key =>
          refine Submodule.mem_sup_left ?_
          show (if k < 2816 then tied k else gm (k - 2816)) ∈ D''
          split_ifs
          · exact hD' (hDD' (hD (htied k)))
          · exact hD' (hDD' (hD (hgm _).2))
        | quotient => exact Submodule.mem_sup_left (hD' (hDD' (hD (htied _))))
        | testBits => exact Submodule.mem_sup_left (hD' (hbits k))
        | tieMask => exact Submodule.mem_sup_left (mem_below (fun i hi => hB'' (hk i (by omega))) k)
        | seedCoin => exact Submodule.mem_sup_left (mem_below (fun i hi => hB'' (hk _ (by omega))) k)
        | _ => exact Submodule.zero_mem _
    · trivial
theorem shapeMake : ShapeMake := fun r y =>
  ⟨(uses_making r _).mono (by norm_num) (by norm_num) (by norm_num) le_rfl (fun _ => le_rfl) fun _ h => h, reads_making r y⟩
end MoulinHelped.Adaptive
