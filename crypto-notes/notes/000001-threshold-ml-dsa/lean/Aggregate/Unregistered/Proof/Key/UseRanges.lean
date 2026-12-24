import Aggregate.Unregistered.Proof.Key.RowsPlaced
import Aggregate.Unregistered.Proof.Key.Sig
import Aggregate.Unregistered.Proof.Key.UseSigRun

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Use

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Unregistered.SigFull

def On (P : ℕ → Prop) (e : WordExpr) : Prop := ∀ t ∈ e.terms, P (wordOf t)

def RowOn (P : ℕ → Prop) (x : AndW) : Prop := On P x.1 ∧ On P x.2.1 ∧ On P x.2.2.1

def GenOn (P : ℕ → Prop) (g : GenRow) : Prop := ∀ e ∈ [g.a1, g.b1, g.c1, g.a2, g.b2, g.c2], On P e

section
variable {P : ℕ → Prop}

theorem reads_iff (c : CCirc) :
    (∀ j, Reads c j → P j) ↔ (∀ g ∈ c.genRows, GenOn P g) ∧ ∀ u ∈ c.units, ∀ l, On P (u.input l) := by
  constructor
  · exact fun h => ⟨fun g hg e he t ht => h _ ⟨e, Or.inl ⟨g, hg, he⟩, t, ht, rfl⟩,
      fun u hu l t ht => h _ ⟨_, Or.inr ⟨u, hu, l, rfl⟩, t, ht, rfl⟩⟩
  · rintro ⟨h1, h2⟩ j ⟨e, ⟨g, hg, he⟩ | ⟨u, hu, l, rfl⟩, t, ht, rfl⟩
    · exact h1 g hg e he t ht
    · exact h2 u hu l t ht

theorem on_kc (k : W) : On P (kc k) := by simp [On, kc]

theorem on_xor {a b : WordExpr} (ha : On P a) (hb : On P b) : On P (a ^^^ b) := fun t ht =>
  (List.mem_append.1 ht).elim (ha t) (hb t)

theorem on_wd {j : ℕ} (h : P j) : On P (wd j) := fun t ht => by
  rw [List.mem_singleton.1 ht]; exact h

theorem on_mask {e : WordExpr} (m : W) : On P (e.mask m) ↔ On P e := by
  have w : ∀ t : Term, wordOf (t.mask m) = wordOf t := fun t => by cases t <;> rfl
  simp only [On, WordExpr.mask, List.forall_mem_map, w]

theorem on_rot {e : WordExpr} (r : ℤ) : On P (e.rot r) ↔ On P e := by
  have w : ∀ (k : ℕ) (t : Term), wordOf (t.rotl k) = wordOf t := fun k t => by cases t <;> rfl
  simp only [On, WordExpr.rot, List.forall_mem_map, w]

theorem on_ren (f : ℕ → ℕ) {e : WordExpr} : On P (renE f e) ↔ On (fun j => P (f j)) e := by
  have w : ∀ t : Term, wordOf (renT f t) = f (wordOf t) := fun t => by cases t <;> rfl
  simp only [On, renE, List.forall_mem_map, w]

theorem gen_ren (f : ℕ → ℕ) {g : GenRow} : GenOn P (renG f g) ↔ GenOn (fun j => P (f j)) g := by
  simp only [GenOn, renG, List.forall_mem_cons, on_ren, List.not_mem_nil, IsEmpty.forall_iff, implies_true]

theorem row_zero : RowOn P zeroW := ⟨on_kc _, on_kc _, on_kc _⟩

theorem gen_pairUp : ∀ l : List AndW, (∀ x ∈ l, RowOn P x) → ∀ g ∈ pairUp l, GenOn P g
  | [], _ => by simp [pairUp]
  | [x], h => by
    obtain ⟨a, b, c⟩ := h x (by simp)
    simp only [pairUp, List.forall_mem_singleton, GenOn, List.forall_mem_cons]
    exact ⟨a, b, c, on_kc _, on_kc _, on_kc _⟩
  | x :: y :: rest, h => by
    obtain ⟨a, b, c⟩ := h x (by simp)
    obtain ⟨a', b', c'⟩ := h y (by simp)
    simp only [pairUp, List.forall_mem_cons]
    refine ⟨?_, gen_pairUp rest fun w hw => h w (by simp [hw])⟩
    simp only [GenOn, List.forall_mem_cons]
    exact ⟨a, b, c, a', b', c', by simp⟩

theorem row_linear {e : WordExpr} {n : ℕ} (he : On P e) (l : List AndW) (at_ : ℕ) (h : ∀ x ∈ l, RowOn P x) :
    ∀ x ∈ linearAux e n l at_, RowOn P x := by
  fun_induction linearAux e n l at_ with
  | case2 => exact h
  | case1 l at_ hat ih =>
      refine ih ?_
      rw [linStep_eq]
      dsimp only
      generalize hL : (if l.any (fun x => decide (15 ≤ lz x.2.2.2)) then l else l ++ [zeroW]) = L1
      have h1 : ∀ y ∈ L1, RowOn P y := by
        rw [← hL]
        split_ifs
        · exact h
        · exact List.forall_mem_append.2 ⟨h, List.forall_mem_singleton.2 row_zero⟩
      intro y hy
      rcases List.mem_or_eq_of_mem_set hy with g | rfl
      · exact h1 y g
      · have hx : RowOn P (L1.getD (L1.findIdx fun x => decide (15 ≤ lz x.2.2.2)) zeroW) := by
          rw [List.getD_eq_getElem?_getD]
          cases g : L1[L1.findIdx fun x => decide (15 ≤ lz x.2.2.2)]? with
          | none => exact row_zero
          | some y => exact h1 y (List.mem_of_getElem? g)
        exact ⟨hx.1, hx.2.1, on_xor hx.2.2 ((on_rot _).2 ((on_mask _).2 he))⟩

end

def PairUsed (j : ℕ) : Prop := pairB j = true

theorem termsB_on : ∀ {l : List Term}, termsB l = true → ∀ t ∈ l, PairUsed (wordOf t)
  | [], _ => by simp
  | t :: l, h => by
    unfold termsB at h
    cases e : pairB (wordOf t)
    · rw [e] at h; simp at h
    · rw [e, cond_true] at h
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact e
      · exact termsB_on h u hu

theorem rows_on {l : List AndW} (h : l.all rowB = true) : ∀ x ∈ l, RowOn PairUsed x := fun x hx => by
  have := List.all_eq_true.1 h x hx
  simp only [rowB, Bool.and_eq_true] at this
  exact ⟨termsB_on this.1, termsB_on this.2.1, termsB_on this.2.2⟩

theorem pair_ands : ∀ x ∈ ands [], RowOn PairUsed x := by
  have hf := rows_on in_floyd
  simp only [floydRows, List.forall_mem_append, List.forall_mem_cons] at hf
  obtain ⟨f1, f2, f3, f4, -⟩ := hf
  have hb : ∀ x ∈ b3Ands, RowOn PairUsed x := by
    have h1 := rows_on in_dec
    have h2 := rows_on in_count
    rw [← decodeAnds_eq] at h1
    rw [← countAnds_eq] at h2
    exact List.forall_mem_append.2 ⟨h1, h2⟩
  rw [ands, List.forall_mem_append, andsA, sL_eq]
  refine ⟨row_linear ((on_mask _).1 f4.2.2) _ _ (row_linear ((on_mask _).1 f3.2.2) _ _
    (row_linear ((on_mask _).1 f2.2.2) _ _ ?_)), hb⟩
  have h0 := rows_on in_pre
  simp only [sibAnds8, List.forall_mem_append] at h0 ⊢
  exact ⟨h0.1, ⟨⟨h0.2, rows_on in_th⟩, rows_on in_bf⟩, f1⟩

def SigIn (j : ℕ) : Prop := SigUsed j ∧ (7168 ≤ j → InL (j - 7168))

theorem sigIn_of_pair {j : ℕ} (h : PairUsed j) : SigIn (sigAt j) := by
  have h' : (j < 249 ∨ (256 ≤ j ∧ j < 6989)) ∨ (7632 ≤ j ∧ j < 8160 ∧ (j - 7632) % 96 < 32) ∨ (8160 ≤ j ∧ j < 8184) := by
    simp only [PairUsed, pairB, Bool.cond_eq_ite, Nat.blt_eq, Nat.ble_eq] at h
    split_ifs at h with h1 h2
    · simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h; omega
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      exact Or.inr (Or.inl ⟨h.1, h2, h.2⟩)
    · simp only [Nat.blt_eq] at h; omega
  rcases h' with h' | h' | h'
  · have : sigAt j < 6409 ∨ (6416 ≤ sigAt j ∧ sigAt j < 6989) := by
      unfold sigAt sigStep
      simp only
      split_ifs <;> omega
    exact ⟨by unfold SigUsed; omega, fun g => by omega⟩
  · rw [Sig.sigAt_high j (by omega)]
    exact ⟨by unfold SigUsed; omega, fun _ => Or.inl ⟨(j - 7632) / 96, by omega, by omega⟩⟩
  · rw [Sig.sigAt_high j (by omega)]
    exact ⟨by unfold SigUsed; omega, fun _ => Or.inr (by omega)⟩

theorem sig_reads : ∀ j, Reads sigCirc j → SigIn j := by
  rw [reads_iff]
  simp only [sigCirc, List.forall_mem_map]
  refine ⟨fun g hg => (gen_ren _).2 fun e he t ht => ?_, fun u hu l => (on_ren _).2 fun t ht => ?_⟩
  · rw [Sig.pair_rows] at hg
    exact sigIn_of_pair (gen_pairUp _ pair_ands g hg e he t ht)
  · rw [Sig.pair_units] at hu
    exact sigIn_of_pair (termsB_on (List.all_eq_true.1 (List.all_eq_true.1 in_units u hu) l (List.mem_finRange l)) t ht)

theorem fw_used {i : ℕ} (h : i < 563) : BlockUsed (fw i) := by
  unfold BlockUsed fw word
  split_ifs <;> omega

theorem loc_used (x : Var) (h : Rows.Valid x) : BlockUsed (loc x).1 := by
  cases x with
  | p1 a k => exact fw_used (by have := h.1; omega)
  | p2 a k => exact fw_used (by have := h.1; omega)
  | p3 a k => exact fw_used (by have := h.1; omega)
  | p4 a k => exact fw_used (by have := h.1; omega)
  | cnt j a => exact fw_used (by have := h.1; have := h.2; omega)
  | high => exact fw_used (i := 357) (by omega)
  | tk b i =>
    refine fw_used ?_
    rcases h with ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · interval_cases b <;> simp only [moves, List.getD_cons_zero, List.getD_cons_succ] <;> omega
    · simp only [moves, List.getD_cons_zero, List.getD_cons_succ]; omega
  | val b i e =>
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := Rows.places_le b
    interval_cases b
    · simp only [loc, streamWord]
      unfold BlockUsed word
      omega
    · exact fw_used (by omega)
    · exact fw_used (by omega)
    · simp only [loc]
      split_ifs <;> exact fw_used (by omega)
    · have h5 : i < 272 := h2
      simp only [loc]
      split_ifs <;> exact fw_used (by omega)
    · have h5 : i < 256 := h2
      simp only [loc]
      unfold BlockUsed word
      omega

theorem on_lin {f : ℕ → Lin} (h : ∀ p < 64, Rows.LinValid (f p)) : On BlockUsed (linWord f) := by
  intro t ht
  simp only [linWord, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨p, hp, x, hx, rfl⟩ := ht
  exact loc_used x (h p hp x hx)

theorem on_group {n : ℕ} {f : ℕ → ℕ → Con} (h : ∀ i < n, ∀ p < 64, Rows.ConValid (f i p)) :
    ∀ x ∈ group n f, RowOn BlockUsed x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have := h i (List.mem_range.1 hi)
  exact ⟨on_lin fun p hp => (this p hp).1, on_lin fun p hp => (this p hp).2.1, on_lin fun p hp => (this p hp).2.2⟩

theorem only_valid {p : Prop} [Decidable p] {c : Con} (h : p → Rows.ConValid c) : Rows.ConValid (only p c) := by
  unfold only
  split_ifs with g
  · exact h g
  · exact ⟨Rows.nil_valid, Rows.nil_valid, Rows.nil_valid⟩

open Aggregate.Circuit.Unregistered.Rows in
theorem block_ands : ∀ x ∈ blockAnds, RowOn BlockUsed x := by
  unfold blockAnds
  simp only [List.forall_mem_append, List.forall_mem_flatMap, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨on_group fun i hi p hp => c1_valid _ (by omega) _ (by omega),
    on_group fun i hi p hp => c2_valid _ (by omega) _ (by omega)⟩,
    on_group fun i hi p hp => only_valid fun g => c3_valid _ g _ (by omega)⟩,
    on_group fun i hi p hp => only_valid fun g => c4_valid _ g _ (by omega)⟩,
    fun j hj => on_group fun i hi p hp => only_valid fun g => cCnt_valid _ hj _ g⟩,
    on_group fun i hi p hp => only_valid fun _ =>
      ⟨pos_valid ⟨by omega, by omega⟩, pos_valid ⟨by omega, by omega⟩, pos_valid trivial⟩⟩,
    on_group fun i hi p hp => only_valid fun g => ⟨pos_valid trivial, pos_valid ⟨by omega, by omega⟩, nil_valid⟩⟩,
    fun b hb => on_group fun i hi p hp => only_valid fun g => cTk_valid _ hb _ g⟩,
    fun b hb => on_group fun i hi p hp => only_valid fun g => cVal_valid _ hb _ g.1 _ g.2⟩

theorem block_rows : blockCirc.genRows = pairUp blockAnds := by simp only [blockCirc]
theorem block_units : blockCirc.units = (List.range 5).map blockUnit := by simp only [blockCirc]

theorem block_reads : ∀ j, Reads blockCirc j → BlockUsed j := by
  rw [reads_iff, block_rows, block_units]
  refine ⟨gen_pairUp _ block_ands, fun u hu l => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
  have hi := List.mem_range.1 hi
  have hl := l.isLt
  simp only [blockUnit]
  split_ifs
  · exact on_wd (by unfold BlockUsed word; omega)
  · exact on_xor (on_wd (by unfold BlockUsed word; omega)) (on_kc _)
  · exact on_kc _
  · exact on_kc _
  · exact on_wd (by unfold BlockUsed word; omega)

end Aggregate.Circuit.Unregistered.Use
