import Aggregate.Outer.Proof.Oracle.Zero
import Aggregate.Outer.Statement.Chains
open Compressed

open Classical

namespace Aggregate.Iop.Chains

open Aggregate.Iop.Oracle

variable {C V : Type}

theorem NumsFR.Ok.r2_nonneg {N : NumsFR} (hN : N.Ok) : 0 ≤ N.r2 := by
  obtain ⟨-, hc, hcr, -⟩ := hN
  linarith

theorem NumsFR.Ok.bits_nonneg {N : NumsFR} (hN : N.Ok) (k : LKind) : 0 ≤ N.bits k := by
  obtain ⟨-, hc, hcr, -⟩ := hN
  cases k <;> simp only [NumsFR.bits] <;> linarith

theorem NumsFR.Ok.bits_le_r2 {N : NumsFR} (hN : N.Ok) (k : LKind) : N.bits k ≤ N.r2 := by
  obtain ⟨-, hc, hcr, -⟩ := hN
  cases k <;> simp only [NumsFR.bits] <;> linarith

noncomputable def fac (N : NumsFR) (x : ℚ) (k : LKind) : ℚ := (if k = .cv then x else 1) * N.bits k

theorem fac_nonneg {N : NumsFR} (hN : N.Ok) {x : ℚ} (hx : 0 ≤ x) (k : LKind) : 0 ≤ fac N x k := by
  unfold fac; have := hN.bits_nonneg k; split_ifs <;> positivity

noncomputable def holders [Fintype C] (S : SysFR C V) (D : DB C V) (p : S.Label) : Finset C :=
  Finset.univ.filter fun c => D c ≠ none ∧ S.field c p ≠ none

theorem count_eq_card [Fintype C] (S : SysFR C V) (D : DB C V) (p : S.Label) :
    S.count D p = (holders S D p).card := by
  unfold SysFR.count holders
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

noncomputable def cells [Fintype C] (D : DB C V) : Finset C := Finset.univ.filter fun c => D c ≠ none

theorem card_cells_le [Fintype C] {D : DB C V} {s : ℕ} (hs : D.AtMost s) : (cells D).card ≤ s := by
  have h : ((cells D : Finset C) : Set C) = {c | D c ≠ none} := by ext c; simp [cells]
  have h2 : ((cells D : Finset C) : Set C).encard ≤ s := by rw [h]; exact hs
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  exact_mod_cast h2

theorem card_fields_le [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N) (c : C)
    (F : Finset C) (hF : Set.InjOn S.label F) (dig : Bool) :
    ((F.filter fun j => S.field c (S.label j) ≠ none ∧
        (S.lkind (S.label j) = .digest ↔ dig = true)).card : ℚ) ≤ if dig then N.β else 1 := by
  set A := F.filter fun j => S.field c (S.label j) ≠ none ∧
    (S.lkind (S.label j) = .digest ↔ dig = true)
  have hinj : Set.InjOn S.label (A : Set C) :=
    hF.mono fun j hj => (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
  have hcard : A.card = (A.image S.label).card := (Finset.card_image_of_injOn hinj).symm
  have hsub : ((A.image S.label : Finset S.Label) : Set S.Label) ⊆
      {p | S.field c p ≠ none ∧ (S.lkind p = .digest ↔ dig = true)} := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact (Finset.mem_filter.mp hj).2
  have henc := Set.encard_mono hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at henc
  obtain ⟨hd, hn⟩ := hM.fields c
  cases dig
  · have h1 : {p | S.field c p ≠ none ∧ (S.lkind p = .digest ↔ false = true)} =
        {p | S.field c p ≠ none ∧ S.lkind p ≠ .digest} := by
      ext p; simp
    rw [h1] at henc
    have h2 : ((A.image S.label).card : ℕ∞) ≤ 1 := henc.trans hn
    rw [hcard]
    simp only [Bool.false_eq_true, if_false]
    exact_mod_cast h2
  · have h1 : {p | S.field c p ≠ none ∧ (S.lkind p = .digest ↔ true = true)} =
        {p | S.field c p ≠ none ∧ S.lkind p = .digest} := by
      ext p; simp
    rw [h1] at henc
    have h2 : ((A.image S.label).card : ℕ∞) ≤ N.β := henc.trans hd
    rw [hcard]
    simp only [if_true]
    exact_mod_cast h2

theorem sum_fields_le [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N) (hN : N.Ok)
    {x : ℚ} (hx : 1 ≤ x) (c : C) (F : Finset C) (hF : Set.InjOn S.label F) :
    ∑ j ∈ F.filter (fun j => S.field c (S.label j) ≠ none), fac N x (S.lkind (S.label j)) ≤
      N.β * N.r2 + x * N.cc := by
  obtain ⟨-, hc, hcr, -⟩ := id hN
  have hr : 0 ≤ N.r2 := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => S.lkind (S.label j) = .digest)]
  have hA := card_fields_le hM c F hF true
  have hB := card_fields_le hM c F hF false
  simp only [if_true, Bool.false_eq_true, if_false, iff_true, iff_false] at hA hB
  rw [Finset.filter_filter, Finset.filter_filter]
  refine add_le_add ?_ ?_
  · have h1 : ∀ j ∈ F.filter (fun j => S.field c (S.label j) ≠ none ∧
        S.lkind (S.label j) = .digest), fac N x (S.lkind (S.label j)) = N.r2 := by
      intro j hj
      rw [(Finset.mem_filter.mp hj).2.2]
      simp [fac, NumsFR.bits]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hA hr
  · have h1 : ∀ j ∈ F.filter (fun j => S.field c (S.label j) ≠ none ∧
        ¬ S.lkind (S.label j) = .digest), fac N x (S.lkind (S.label j)) ≤ x * N.cc := by
      intro j hj
      have hk := (Finset.mem_filter.mp hj).2.2
      cases h : S.lkind (S.label j)
      · exact absurd h hk
      · simp [fac, NumsFR.bits]
      · simp only [fac, NumsFR.bits, reduceCtorEq, if_false, one_mul]
        nlinarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h0 : 0 ≤ x * N.cc := by nlinarith
    exact mul_le_of_le_one_left h0 (by exact_mod_cast hB)

theorem sum_count_le [Fintype C] [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (hN : N.Ok) {x : ℚ} (hx : 1 ≤ x) (D : DB C V) (F : Finset C) (hF : Set.InjOn S.label F) :
    ∑ j ∈ F, fac N x (S.lkind (S.label j)) * S.count D (S.label j) ≤
      (cells D).card * (N.β * N.r2 + x * N.cc) := by
  have h1 : ∀ j ∈ F, fac N x (S.lkind (S.label j)) * S.count D (S.label j) =
      ∑ c ∈ cells D, if S.field c (S.label j) ≠ none then fac N x (S.lkind (S.label j)) else 0 := by
    intro j _
    rw [count_eq_card, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
    congr 3
    ext c
    simp [holders, cells]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ c ∈ cells D, (∑ j ∈ F, if S.field c (S.label j) ≠ none then
      fac N x (S.lkind (S.label j)) else 0) ≤ N.β * N.r2 + x * N.cc := by
    intro c _
    rw [← Finset.sum_filter]
    exact sum_fields_le hM hN hx c F hF
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

theorem counts_measure [Fintype C] [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (D : DB C V) (j : C) (hj : D j = none) :
    chance {u | ∃ ch, S.sys.Edge D j u ch ∧ S.last ch ≠ j} ≤
      S.count D (S.label j) * N.bits (S.lkind (S.label j)) := by
  rw [count_eq_card]
  refine chance_le_card_mul (holders S D (S.label j))
    (fun c => {u | S.field c (S.label j) = some (S.key j u)}) ?_ ?_
  · rintro u ⟨ch, ⟨hst, hb, hrd⟩, hl⟩
    obtain ⟨c, hc, hf⟩ := hM.held (D.put j u) ch j u hst hb hrd (fun h => hl h.symm)
      (DB.put_self D j u)
    have hcj : c ≠ j := by
      rintro rfl
      rw [hM.own] at hf
      cases hf
    refine ⟨c, ?_, hf⟩
    simp only [holders, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rwa [DB.put_of_ne D u hcj] at hc, by rw [hf]; simp⟩
  · intro c hc
    simp only [holders, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hc.2
    refine le_trans (chance_mono ?_) (hM.keys j k)
    intro u hu
    simp only [Set.mem_ofPred_eq, hk, Option.some.injEq] at hu ⊢
    exact hu.symm

theorem count_drop_le [Fintype C] (S : SysFR C V) (D : DB C V) (j : C) (p : S.Label) :
    S.count (D.drop j) p ≤ S.count D p := by
  rw [count_eq_card, count_eq_card]
  refine Finset.card_le_card fun c hc => ?_
  simp only [holders, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  refine ⟨fun h => hc.1 ?_, hc.2⟩
  unfold DB.drop
  by_cases e : c = j
  · subst e; simp
  · rw [Function.update_of_ne e]; exact h

theorem weight_eq (S : SysFR C V) (N : NumsFR) (x : ℚ) (D : DB C V) (ch : S.Ch) (j : C) :
    weight S N x D ch j = if j = S.last ch then N.κ * x / (x - 1) else
      fac N x (S.lkind (S.label j)) * S.count D (S.label j) := by
  unfold weight fac
  split_ifs <;> ring

theorem counts_row [Fintype C] [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (hN : N.Ok) (x : ℚ) (s : ℕ) (D' : DB C V) (ch : S.Ch) (F : Finset C) (hx : 1 < x)
    (hs : D'.AtMost s) (hst : ¬ S.sys.ST D') (hb : S.bad D' ch) (hF : ∀ j ∈ F, j ∈ S.rd D' ch) :
    ∑ j ∈ F, weight S N x (D'.drop j) ch j ≤
      (if S.last ch ∈ F then N.κ * x / (x - 1) else 0) + x * s * N.cc + N.lam' * s := by
  obtain ⟨hκ, hc, hcr, -⟩ := id hN
  have hr : 0 ≤ N.r2 := by linarith
  have hA : 0 ≤ N.κ * x / (x - 1) := div_nonneg (mul_nonneg hκ (by linarith)) (by linarith)
  have hinj : Set.InjOn S.label F := (hM.labels D' ch hst hb).mono fun j hj => hF j hj
  have hterm : ∀ j ∈ F, weight S N x (D'.drop j) ch j ≤
      (if j = S.last ch then N.κ * x / (x - 1) else 0) +
        fac N x (S.lkind (S.label j)) * S.count D' (S.label j) := by
    intro j _
    rw [weight_eq]
    have hf := fac_nonneg hN (by linarith : (0 : ℚ) ≤ x) (S.lkind (S.label j))
    have hcnt : (S.count (D'.drop j) (S.label j) : ℚ) ≤ S.count D' (S.label j) := by
      exact_mod_cast count_drop_le S D' j (S.label j)
    split_ifs
    · have : 0 ≤ fac N x (S.lkind (S.label j)) * S.count D' (S.label j) := by positivity
      linarith
    · simp only [zero_add]
      exact mul_le_mul_of_nonneg_left hcnt hf
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have h2 := sum_count_le hM hN hx.le D' F hinj
  have h3 : ((cells D').card : ℚ) ≤ s := by exact_mod_cast card_cells_le hs
  have h4 : ((cells D').card : ℚ) * (N.β * N.r2 + x * N.cc) ≤ s * (N.β * N.r2 + x * N.cc) :=
    mul_le_mul_of_nonneg_right h3 (by have : 0 ≤ x * N.cc := by nlinarith
                                      positivity)
  have h5 : (s : ℚ) * (N.β * N.r2 + x * N.cc) ≤ x * s * N.cc + N.lam' * s := by
    unfold NumsFR.lam'
    have : (0 : ℚ) ≤ s * N.cc := by positivity
    nlinarith
  split_ifs <;> linarith

theorem counts_column [Fintype C] [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (x : ℚ) (pick : DB C V → S.Ch) (D : DB C V) (j : C) (hx : 1 < x) (hj : D j = none) :
    (∀ u, S.sys.Edge D j u (pick (D.put j u)) → 0 < weight S N x D (pick (D.put j u)) j) ∧
    ∑ u : V, (if S.sys.Edge D j u (pick (D.put j u)) then
      1 / (Fintype.card V * weight S N x D (pick (D.put j u)) j) else 0) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hlast := hM.last D j hj
  unfold System.lastChance at hlast
  have hmeas := counts_measure hM D j hj
  set m : ℚ := S.count D (S.label j) * N.bits (S.lkind (S.label j)) with hm
  have hwA : 0 < N.κ → 0 < N.κ * x / (x - 1) := fun h => by positivity
  by_cases hk : S.lkind (S.label j) = .cv
  ·
    have hwB : 0 < m → 0 < x * m := fun h => by positivity
    have hwm : ∀ ch, j ≠ S.last ch → weight S N x D ch j = x * m := fun ch h => by
      rw [weight_eq, if_neg h, hm]; unfold fac; rw [if_pos hk]; ring
    have hwl : ∀ ch, j = S.last ch → weight S N x D ch j = N.κ * x / (x - 1) := fun ch h => by
      rw [weight_eq, if_pos h]
    have hκ : 0 ≤ N.κ := (chance_nonneg _).trans hlast
    have hm0 : 0 ≤ m := (chance_nonneg _).trans hmeas
    have hAcl := sum_class_le {u | ∃ ch, S.sys.Edge D j u ch ∧ S.sys.last ch = j}
      (w := N.κ * x / (x - 1)) (t := (x - 1) / x) hlast (by positivity) hwA
      (le_of_eq (by field_simp))
    have hBcl := sum_class_le {u | ∃ ch, S.sys.Edge D j u ch ∧ S.last ch ≠ j}
      (w := x * m) (t := 1 / x) hmeas (by positivity) hwB (le_of_eq (by field_simp))
    refine ⟨fun u he => ?_, ?_⟩
    · by_cases hl : j = S.last (pick (D.put j u))
      · rw [hwl _ hl]
        exact hwA ((chance_pos_of_mem (A := {u | ∃ ch, S.sys.Edge D j u ch ∧ S.sys.last ch = j})
          ⟨_, he, hl.symm⟩).trans_le hlast)
      · rw [hwm _ hl]
        exact hwB ((chance_pos_of_mem (A := {u | ∃ ch, S.sys.Edge D j u ch ∧ S.last ch ≠ j})
          ⟨_, he, fun h => hl h.symm⟩).trans_le hmeas)
    · have hone : (x - 1) / x + 1 / x = 1 := by field_simp; ring
      refine le_trans ?_ ((add_le_add hAcl hBcl).trans hone.le)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      have hA0 : 0 ≤ 1 / ((Fintype.card V : ℚ) * (N.κ * x / (x - 1))) := by positivity
      have hB0 : 0 ≤ 1 / ((Fintype.card V : ℚ) * (x * m)) := by positivity
      by_cases he : S.sys.Edge D j u (pick (D.put j u))
      · rw [if_pos he]
        by_cases hl : j = S.last (pick (D.put j u))
        · rw [hwl _ hl, if_pos (show u ∈ {u | ∃ ch, S.sys.Edge D j u ch ∧ S.sys.last ch = j} from
            ⟨_, he, hl.symm⟩)]
          split_ifs <;> linarith
        · rw [hwm _ hl, if_pos (show u ∈ {u | ∃ ch, S.sys.Edge D j u ch ∧ S.last ch ≠ j} from
            ⟨_, he, fun h => hl h.symm⟩)]
          split_ifs <;> linarith
      · rw [if_neg he]
        split_ifs <;> linarith
  ·
    have hnot : ∀ u ch, S.sys.Edge D j u ch → j ≠ S.last ch := fun u ch he h =>
      hk (h ▸ (hM.inside _ ch he.2.1).2.1)
    have hwm : ∀ ch, j ≠ S.last ch → weight S N x D ch j = m := fun ch h => by
      rw [weight_eq, if_neg h, hm]; unfold fac; rw [if_neg hk]; ring
    have hsub : {u | ∃ ch, S.sys.Edge D j u ch} ⊆ {u | ∃ ch, S.sys.Edge D j u ch ∧ S.last ch ≠ j} :=
      fun u ⟨ch, he⟩ => ⟨ch, he, fun h => hnot u ch he h.symm⟩
    have hall := (chance_mono hsub).trans hmeas
    refine ⟨fun u he => ?_, le_trans (Finset.sum_le_sum fun u _ => ?_)
      (sum_class_le {u | ∃ ch, S.sys.Edge D j u ch} (w := m) hall zero_le_one id (by rw [one_mul]))⟩
    · rw [hwm _ (hnot u _ he)]
      exact (chance_pos_of_mem (A := {u | ∃ ch, S.sys.Edge D j u ch}) ⟨_, he⟩).trans_le hall
    · by_cases he : S.sys.Edge D j u (pick (D.put j u))
      · rw [if_pos he, if_pos (show u ∈ {u | ∃ ch, S.sys.Edge D j u ch} from ⟨_, he⟩),
          hwm _ (hnot u _ he)]
      · rw [if_neg he]
        split_ifs
        · have hm0 : 0 ≤ m := (chance_nonneg _).trans hall
          positivity
        · exact le_rfl

theorem counts_clashes [Fintype C] [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (hN : N.Ok) (D : DB C V) (j : C) (s : ℕ) (hs : D.AtMost s) :
    chance {u | ∃ c v, D c = some v ∧ S.label c = S.label j ∧ S.key c v = S.key j u} ≤
      s * N.r2 := by
  have hr := hN.r2_nonneg
  have hcard : ((cells D).card : ℚ) ≤ s := by exact_mod_cast card_cells_le hs
  refine le_trans (chance_le_card_mul (cells D)
    (fun c => {u | ∃ v, D c = some v ∧ S.key c v = S.key j u}) (p := N.r2) ?_ ?_)
    (mul_le_mul_of_nonneg_right hcard hr)
  · rintro u ⟨c, v, hc, -, hk⟩
    exact ⟨c, by simp [cells, hc], v, hc, hk⟩
  · intro c hc
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (by simpa [cells] using hc)
    refine le_trans (chance_mono ?_) ((hM.keys j (S.key c v)).trans (hN.bits_le_r2 _))
    rintro u ⟨v', hv', hk⟩
    rw [hv] at hv'
    cases hv'
    exact hk.symm

theorem counts_marks [Fintype C] [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (hN : N.Ok) (D : DB C V) (ch : S.Ch) (F : Finset C) (calls : Finset C) (before : C → Set C)
    (h : ℕ) (hst : ¬ S.sys.ST D) (hb : S.bad D ch) (hF : ∀ j ∈ F, j ∈ S.rd D ch)
    (hcalls : calls.card ≤ h) (hbefore : ∀ j, before j ⊆ calls) :
    ∑ j ∈ F, mark S N (before j) j ≤ h * N.lam' ∧ F.card ≤ N.n := by
  obtain ⟨-, hc, hcr, -⟩ := id hN
  have hr : 0 ≤ N.r2 := by linarith
  have hinj : Set.InjOn S.label F := (hM.labels D ch hst hb).mono fun j hj => hF j hj
  refine ⟨?_, ?_⟩
  · have hterm : ∀ j ∈ F, mark S N (before j) j ≤
        ∑ c ∈ calls, if S.field c (S.label j) ≠ none then fac N 1 (S.lkind (S.label j)) else 0 := by
      intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold mark
      have hfac : fac N 1 (S.lkind (S.label j)) = N.bits (S.lkind (S.label j)) := by
        unfold fac; split_ifs <;> ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ (hN.bits_nonneg _)
      have hsub : {c | c ∈ before j ∧ S.field c (S.label j) ≠ none} ⊆
          ((calls.filter fun c => S.field c (S.label j) ≠ none : Finset C) : Set C) :=
        fun c hc => by simp only [Finset.coe_filter, Set.mem_ofPred_eq]; exact ⟨hbefore j hc.1, hc.2⟩
      have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at this
      exact_mod_cast this
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_comm]
    have h2 : ∀ c ∈ calls, (∑ j ∈ F, if S.field c (S.label j) ≠ none then
        fac N 1 (S.lkind (S.label j)) else 0) ≤ N.β * N.r2 + 1 * N.cc := by
      intro c _
      rw [← Finset.sum_filter]
      exact sum_fields_le hM hN le_rfl c F hinj
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold NumsFR.lam'
    have h3 : (calls.card : ℚ) ≤ h := by exact_mod_cast hcalls
    have : 0 ≤ N.β * N.r2 + 1 * N.cc := by positivity
    nlinarith
  · have h1 : ((F : Set C)).encard ≤ N.n := (Set.encard_mono fun j hj => hF j hj).trans
      (hM.size D ch hst hb)
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1

theorem counts_str [Fintype C] [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (hN : N.Ok) (D : DB C V) (j : C) (s : ℕ) (hs : D.AtMost s) :
    chance {u | S.Str D j u} ≤ s * N.r2 := by
  have hr := hN.r2_nonneg
  have hcard : ((cells D).card : ℚ) ≤ s := by exact_mod_cast card_cells_le hs
  refine le_trans (chance_le_card_mul (cells D) (fun c => {u | ∃ v, D c = some v ∧
      ((S.label c = S.label j ∧ S.key c v = S.key j u) ∨
        S.field c (S.label j) = some (S.key j u))}) (p := N.r2) ?_ ?_)
    (mul_le_mul_of_nonneg_right hcard hr)
  · rintro u ⟨c, v, hc, hor⟩
    exact ⟨c, by simp [cells, hc], v, hc, hor⟩
  · intro c hc
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (by simpa [cells] using hc)
    by_cases hl : S.label c = S.label j
    · have hf : S.field c (S.label j) = none := by rw [← hl]; exact hM.own c
      refine le_trans (chance_mono ?_) ((hM.keys j (S.key c v)).trans (hN.bits_le_r2 _))
      rintro u ⟨v', hv', hor⟩
      rw [hv] at hv'
      cases hv'
      rcases hor with ⟨-, hk⟩ | hk
      · exact hk.symm
      · rw [hf] at hk; cases hk
    · cases hf : S.field c (S.label j) with
      | none =>
        refine le_trans (chance_mono (B := ∅) ?_) (chance_empty.le.trans hr)
        rintro u ⟨v', -, ⟨hl', -⟩ | hk⟩
        · exact hl hl'
        · cases hk
      | some k =>
        refine le_trans (chance_mono ?_) ((hM.keys j k).trans (hN.bits_le_r2 _))
        rintro u ⟨v', -, ⟨hl', -⟩ | hk⟩
        · exact absurd hl' hl
        · exact (Option.some.inj hk).symm

theorem counts_enters [Fintype V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (D : DB C V) (j : C) (u : V) (hj : D j = none) (hD : ¬ S.sys.PP D) (hS : ¬ S.Str D j u)
    (hP : S.sys.PP (D.put j u)) : ∃ ch, S.sys.Edge D j u ch ∧ S.last ch = j := by
  have hst : ¬ S.sys.ST D := fun h => hD (Or.inl h)
  have hst' : ¬ S.sys.ST (D.put j u) := by
    rintro ⟨c, c', v, v', hne, hc, hc', hl, hk⟩
    by_cases h1 : c = j
    · subst h1
      rw [DB.put_self] at hc
      cases hc
      rw [DB.put_of_ne _ _ hne.symm] at hc'
      exact hS ⟨c', v', hc', Or.inl ⟨hl.symm, hk.symm⟩⟩
    · rw [DB.put_of_ne _ _ h1] at hc
      by_cases h2 : c' = j
      · subst h2
        rw [DB.put_self] at hc'
        cases hc'
        exact hS ⟨c, v, hc, Or.inl ⟨hl, hk⟩⟩
      · rw [DB.put_of_ne _ _ h2] at hc'
        exact hst ⟨c, c', v, v', hne, hc, hc', hl, hk⟩
  rcases hP with h | ⟨-, ch, hb⟩
  · exact absurd h hst'
  have hrd : j ∈ S.rd (D.put j u) ch := by
    by_contra h
    have := ((hM.lemmaL _ ch j hst' h).1).mpr hb
    rw [DB.drop_put u hj] at this
    exact hD (Or.inr ⟨hst, ch, this⟩)
  refine ⟨ch, ⟨hst', hb, hrd⟩, ?_⟩
  by_contra hl
  obtain ⟨c, hc, hf⟩ := hM.held (D.put j u) ch j u hst' hb hrd (fun h => hl h.symm)
    (DB.put_self D j u)
  have hcj : c ≠ j := by
    rintro rfl
    rw [hM.own] at hf
    cases hf
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (by rwa [DB.put_of_ne D u hcj] at hc)
  exact hS ⟨c, v, hv, Or.inr hf⟩

theorem ob_counts : ObCountsStmt := fun _ _ _ _ _ _ hM hN =>
  { measure := fun D j hj => counts_measure hM D j hj
    row := fun x s D' ch F hx hs hst hb hF => counts_row hM hN x s D' ch F hx hs hst hb hF
    column := fun x pick D j hx hj => counts_column hM x pick D j hx hj
    clashes := fun D j s _ hs => counts_clashes hM hN D j s hs
    marks := fun D ch F calls before h hst hb hF hc hbf =>
      counts_marks hM hN D ch F calls before h hst hb hF hc hbf
    str := fun D j s _ hs => counts_str hM hN D j s hs
    enters := fun D j u hj hD hS hP => counts_enters hM D j u hj hD hS hP }

end Aggregate.Iop.Chains
