import Aggregate.Outer.Proof.Chains.Counts
import Aggregate.Outer.Proof.Quantum.Core
import Aggregate.Outer.Proof.Quantum.Measured
import Aggregate.Outer.Proof.Quantum.RootSums
open Aggregate.Iop.Chains Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

open Aggregate.Iop.Chains

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

noncomputable def z1 (N : NumsFR) (q h : ℕ) : ℝ := √(h * (h * N.lam' + N.n * q * N.r2))

noncomputable def obParams (N : NumsFR) (q h : ℕ) (a e : ℝ) : Params where
  r2 := N.r2
  r := √N.r2
  gLo := √N.κ + √((q + h) * N.cc)
  gHi := √0 + √((q + h) * N.cc)
  lamB := N.lam'
  a := a
  e := e
  e0 := e * z1 N q h / zFR N q h
  e3 := e * (√N.r2 * √(h * q)) / zFR N q h
  e4 := e * (√N.r2 * h / √2) / zFR N q h
  μ3 := q * N.r2 / (e * (√N.r2 * √(h * q)) / zFR N q h)
  μ _ := (h * N.lam' + N.n * q * N.r2) / (e * z1 N q h / zFR N q h)
  μ4 i := i * N.r2 / (e * (√N.r2 * h / √2) / zFR N q h)

noncomputable def obWt (S : SysFR C V) (N : NumsFR) (q h : ℕ) (e : ℝ) (Rc : DB C V) (j : C) : ℝ :=
  e * z1 N q h / zFR N q h * (mark S N {c | Rc c ≠ none} j + q * N.r2) /
    (h * N.lam' + N.n * q * N.r2)

theorem bits_le {N : NumsFR} (hN : N.Ok) (k : LKind) : N.bits k ≤ N.r2 := by
  cases k <;> simp only [NumsFR.bits] <;> linarith [hN.2.2.1]

theorem bits_nonneg {N : NumsFR} (hN : N.Ok) (k : LKind) : 0 ≤ N.bits k := by
  cases k <;> simp only [NumsFR.bits] <;> linarith [hN.2.1, hN.2.2.1]

theorem r2_nonneg {N : NumsFR} (hN : N.Ok) : 0 ≤ N.r2 := le_trans hN.2.1 hN.2.2.1

theorem lam'_nonneg {N : NumsFR} (hN : N.Ok) : 0 ≤ N.lam' := by
  unfold NumsFR.lam'; have := r2_nonneg hN; have := hN.2.1; positivity

omit [Fintype C] in
theorem r2_pos [Nonempty V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N) (hN : N.Ok) (j : C) :
    0 < N.r2 := by
  obtain ⟨u0⟩ := ‹Nonempty V›
  have h1 := hM.keys j (S.key j u0)
  have h2 : 0 < chance {u | S.key j u = S.key j u0} := by
    unfold chance
    have : 0 < ({u | S.key j u = S.key j u0} : Set V).ncard :=
      Set.ncard_pos (Set.toFinite _) |>.mpr ⟨u0, rfl⟩
    have hV : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    positivity
  linarith [bits_le hN (S.lkind (S.label j))]

omit [Fintype C] [Fintype V] in
theorem reach_rec {wt : DB C V → C → ℝ} {i : ℕ} {l : DB C V × (C → ℝ)} (hl : Reach wt i l) :
    ∀ c, l.1 c ≠ none → ∃ Dc : DB C V, Dc.Within l.1 ∧ Dc c = none ∧ l.2 c = wt Dc c := by
  induction hl with
  | start => intro c hc; simp at hc
  | @step i l j v _ hj ih =>
    intro c hc
    by_cases h : c = j
    · subst h
      refine ⟨l.1, fun c' u hu => ?_, hj, by simp⟩
      by_cases e : c' = c
      · subst e; rw [hj] at hu; cases hu
      · simpa [DB.put, Function.update_of_ne e] using hu
    · have hc' : l.1 c ≠ none := by simpa [DB.put, Function.update_of_ne h] using hc
      obtain ⟨Dc, hW, hn, he⟩ := ih c hc'
      refine ⟨Dc, fun c' u hu => ?_, hn, by simp [Function.update_of_ne h, he]⟩
      have := hW c' u hu
      by_cases e : c' = j
      · subst e; rw [hj] at this; cases this
      · simpa [DB.put, Function.update_of_ne e] using this

omit [Fintype V] in
theorem card_rec_le {wt : DB C V → C → ℝ} {i : ℕ} {l : DB C V × (C → ℝ)} (hl : Reach wt i l) :
    (univ.filter fun c => l.1 c ≠ none).card ≤ i := by
  have h := reach_size hl
  unfold DB.AtMost at h
  rw [Set.encard_eq_coe_toFinset_card] at h
  have e : ({c | l.1 c ≠ none} : Set C).toFinset = univ.filter fun c => l.1 c ≠ none := by
    ext c; simp
  rw [e] at h
  exact_mod_cast h

theorem ob_bil [Nonempty V] {S : SysFR C V} {N : NumsFR} (hC : CountsFR S N) (s : ℕ)
    (pick : DB C V → S.Ch) (x : ℚ) (hx : 1 < x) (Ed : DB C V → C → V → Prop)
    (hEd : ∀ E j u, Ed E j u →
      E j = none ∧ (E.put j u).AtMost s ∧ S.sys.Edge E j u (pick (E.put j u)))
    (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ (D : DB C V) (F : Finset C), D.AtMost s → ¬ S.sys.ST D → S.bad D (pick D) →
      (∀ j ∈ F, j ∈ S.rd D (pick D) ∧ ∃ u, D j = some u ∧ Ed (D.drop j) j u) →
      ((∑ j ∈ F, Chains.weight S N x (D.drop j) (pick D) j : ℚ) : ℝ) ≤ ρ) :
    Bil Ed √ρ := by
  have back : ∀ (D : DB C V) j u, D j = some u → (D.drop j).put j u = D := fun D j u hD => by
    simp [DB.put, DB.drop, ← hD]
  have key := Bil.schur Ed (fun D j => (Chains.weight S N x (D.drop j) (pick D) j : ℝ)) 1 ρ
    zero_le_one hρ0 ?_ ?_ ?_
  · simpa using key
  · intro E j u h
    obtain ⟨hE, _, hedge⟩ := hEd E j u h
    refine ⟨hE, ?_⟩
    simp only [drop_put E j u hE]
    exact_mod_cast (hC.column x pick E j hx hE).1 u hedge
  · intro E j
    by_cases hE : E j = none
    · obtain ⟨hpos, hsum⟩ := hC.column x pick E j hx hE
      have hsum' : ((∑ u : V, (if S.sys.Edge E j u (pick (E.put j u)) then
          1 / (Fintype.card V * Chains.weight S N x E (pick (E.put j u)) j) else 0) : ℚ) : ℝ) ≤ 1 := by
        exact_mod_cast hsum
      refine le_trans ?_ hsum'
      rw [Rat.cast_sum]
      refine sum_le_sum fun u _ => ?_
      simp only [drop_put E j u hE]
      by_cases h : Ed E j u
      · rw [if_pos h, if_pos (hEd E j u h).2.2]
        push_cast
        exact le_rfl
      · rw [if_neg h]
        split_ifs with h'
        · have := hpos u h'
          exact_mod_cast (by positivity :
            (0 : ℚ) ≤ 1 / (Fintype.card V * Chains.weight S N x E (pick (E.put j u)) j))
        · simp
    · rw [sum_eq_zero fun u _ => if_neg fun h => hE (hEd E j u h).1]
      exact zero_le_one
  · intro D
    rw [← sum_filter]
    set F := univ.filter fun j => ∃ u, D j = some u ∧ Ed (D.drop j) j u with hF
    have mem : ∀ j ∈ F, D.AtMost s ∧ ¬ S.sys.ST D ∧ S.bad D (pick D) ∧ j ∈ S.rd D (pick D) := by
      intro j hj
      obtain ⟨u, hD, h⟩ := (mem_filter.mp hj).2
      obtain ⟨_, hs, hedge⟩ := hEd _ j u h
      unfold System.Edge at hedge
      rw [back D j u hD] at hs hedge
      exact ⟨hs, hedge⟩
    rcases F.eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
    · rw [h0, sum_empty]; exact hρ0
    · obtain ⟨a1, a2, a3, _⟩ := mem j0 hj0
      have := hρ D F a1 a2 a3 fun j hj => ⟨(mem j hj).2.2.2, (mem_filter.mp hj).2⟩
      rwa [Rat.cast_sum] at this

theorem ob_cre [Nonempty V] {S : SysFR C V} {N : NumsFR} (hC : CountsFR S N) (hN : N.Ok)
    (s m : ℕ) (hs : s ≤ m) (pick : DB C V → S.Ch) (κ : ℝ) (hκ : 0 ≤ κ)
    (Ed : DB C V → C → V → Prop)
    (hEd : ∀ E j u, Ed E j u →
      E j = none ∧ (E.put j u).AtMost s ∧ S.sys.Edge E j u (pick (E.put j u)))
    (hlast : ∀ E j u, Ed E j u → S.last (pick (E.put j u)) = j → (N.κ : ℝ) ≤ κ) :
    Bil Ed √((√κ + √((m : ℝ) * N.cc)) ^ 2 + N.lam' * s) := by
  have hcc : (0 : ℝ) ≤ N.cc := by exact_mod_cast hN.2.1
  have hl : (0 : ℝ) ≤ N.lam' := by exact_mod_cast lam'_nonneg hN
  refine Bil.of_forall fun ε hε => ?_
  obtain ⟨x, hx, hb⟩ := best_x κ (s * N.cc) ε hκ (by positivity) hε
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (0 : ℝ) < x - 1 := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  refine (ob_bil hC s pick x hx Ed hEd (κ * x / (x - 1) + x * (s * N.cc) + N.lam' * s)
    (by positivity) ?_).mono (fun _ _ _ h => h) (Real.sqrt_le_sqrt ?_)
  · intro D F a1 a2 a3 hF
    have hrow := hC.row x s D (pick D) F hx a1 a2 a3 fun j hj => (hF j hj).1
    have hrow' := (Rat.cast_le (K := ℝ)).mpr hrow
    refine hrow'.trans ?_
    have : (((if S.last (pick D) ∈ F then N.κ * x / (x - 1) else 0 : ℚ)) : ℝ) ≤
        κ * x / (x - 1) := by
      split_ifs with h
      · obtain ⟨u, hD, hu⟩ := (hF _ h).2
        have e : (D.drop (S.last (pick D))).put (S.last (pick D)) u = D := by
          simp [DB.put, DB.drop, ← hD]
        have := hlast _ _ u hu (by rw [e])
        push_cast
        gcongr
      · simp only [Rat.cast_zero]; positivity
    rw [Rat.cast_add, Rat.cast_add]
    push_cast at this ⊢
    linarith
  · have h1 : √((s : ℝ) * N.cc) ≤ √((m : ℝ) * N.cc) := by
      refine Real.sqrt_le_sqrt ?_
      have : (s : ℝ) ≤ m := by exact_mod_cast hs
      gcongr
    have h2 : (√κ + √((s : ℝ) * N.cc)) ^ 2 ≤ (√κ + √((m : ℝ) * N.cc)) ^ 2 := by gcongr
    linarith

omit [Fintype C] [Fintype V] in
theorem mark_nonneg {S : SysFR C V} {N : NumsFR} (hN : N.Ok) (A : Set C) (j : C) :
    (0 : ℝ) ≤ mark S N A j := by
  have := bits_nonneg hN (S.lkind (S.label j))
  exact_mod_cast (by unfold mark; positivity : (0 : ℚ) ≤ mark S N A j)

theorem zFR_nonneg (N : NumsFR) (q h : ℕ) : 0 ≤ zFR N q h := by unfold zFR; positivity

omit [Fintype C] [Fintype V] in
theorem obWt_nonneg {S : SysFR C V} {N : NumsFR} (hN : N.Ok) (q h : ℕ) {e : ℝ} (he : 0 < e)
    (D : DB C V) (j : C) : 0 ≤ obWt S N q h e D j := by
  have := mark_nonneg (S := S) hN {c | D c ≠ none} j
  have := zFR_nonneg N q h
  have : (0 : ℝ) ≤ N.r2 := by exact_mod_cast r2_nonneg hN
  have : (0 : ℝ) ≤ N.lam' := by exact_mod_cast lam'_nonneg hN
  unfold obWt z1
  positivity

theorem ob_weights {S : SysFR C V} {N : NumsFR} (hC : CountsFR S N) (hN : N.Ok) (q h : ℕ) {e : ℝ}
    (he : 0 < e) {i : ℕ} {l : DB C V × (C → ℝ)} (hl : Reach (obWt S N q h e) i l) (hi : i ≤ h)
    {D : DB C V} {ch : S.Ch} (hD : ¬ S.sys.ST D) (hb : S.bad D ch) :
    inWt S.sys l.2 D ch ≤ e * z1 N q h / zFR N q h := by
  have hr : (0 : ℝ) ≤ N.r2 := by exact_mod_cast r2_nonneg hN
  have hlam : (0 : ℝ) ≤ N.lam' := by exact_mod_cast lam'_nonneg hN
  have hz := zFR_nonneg N q h
  have he0 : 0 ≤ e * z1 N q h / zFR N q h := by unfold z1; positivity
  choose! Dc hW _ hv using reach_rec hl
  let F : Finset C := univ.filter fun c => c ∈ S.rd D ch ∧ c ≠ S.last ch ∧ l.1 c ≠ none
  let before : C → Set C := fun c => {c' | Dc c c' ≠ none ∧ l.1 c ≠ none}
  obtain ⟨m1, m2⟩ := hC.marks D ch F (univ.filter fun c => l.1 c ≠ none) before h hD hb
    (fun j hj => (mem_filter.mp hj).2.1) ((card_rec_le hl).trans hi) (fun j c hc => by
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hc.1
      simp [hW j hc.2 c u hu])
  have m1' : ∑ j ∈ F, (mark S N (before j) j : ℝ) ≤ h * N.lam' := by exact_mod_cast m1
  have m2' : (F.card : ℝ) ≤ N.n := by exact_mod_cast m2
  have e1 : inWt S.sys l.2 D ch = ∑ j ∈ F, e * z1 N q h / zFR N q h *
      (mark S N (before j) j + q * N.r2) / (h * N.lam' + N.n * q * N.r2) := by
    unfold inWt
    rw [sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases h1 : c ∈ S.rd D ch ∧ c ≠ S.last ch
    · by_cases h2 : l.1 c = none
      · rw [if_pos (show c ∈ S.sys.rd D ch ∧ c ≠ S.sys.last ch from h1),
          if_neg fun h3 => h3.2.2 h2]
        exact (reach_wt hl (obWt_nonneg hN q h he) c).2 h2
      · rw [if_pos (show c ∈ S.sys.rd D ch ∧ c ≠ S.sys.last ch from h1),
          if_pos ⟨h1.1, h1.2, h2⟩, hv c h2]
        have : before c = {c' | Dc c c' ≠ none} := by ext c'; simp [before, h2]
        rw [this]; rfl
    · rw [if_neg (show ¬ (c ∈ S.sys.rd D ch ∧ c ≠ S.sys.last ch) from h1),
        if_neg fun h3 => h1 ⟨h3.1, h3.2.1⟩]
  rw [e1, ← sum_div, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_div_assoc]
  refine mul_le_of_le_one_right he0 (div_le_one_of_le₀ ?_ (by positivity))
  have : (F.card : ℝ) * (q * N.r2) ≤ N.n * (q * N.r2) := by gcongr
  linarith

theorem ob_inner {S : SysFR C V} {N : NumsFR} (hC : CountsFR S N) (hN : N.Ok) (q : ℕ)
    (Rc E : DB C V) (j : C) (hj : E j = none) (hL : Loose Rc E q) :
    (chance {u | ∃ ch, S.sys.Edge E j u ch ∧ S.last ch ≠ j} : ℝ) ≤
      mark S N {c | Rc c ≠ none} j + q * N.r2 := by
  have h1 : S.count E (S.label j) ≤
      Set.ncard {c | c ∈ {c | Rc c ≠ none} ∧ S.field c (S.label j) ≠ none} + q := by
    have hq : Set.ncard {c | E c ≠ none ∧ Rc c = none} ≤ q := by
      unfold Loose at hL
      rw [← (Set.toFinite _).cast_ncard_eq] at hL
      exact_mod_cast hL
    refine le_trans (Set.ncard_le_ncard (t := {c | c ∈ {c | Rc c ≠ none} ∧
      S.field c (S.label j) ≠ none} ∪ {c | E c ≠ none ∧ Rc c = none}) fun c hc => ?_)
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hq _))
    by_cases h : Rc c = none
    · exact Or.inr ⟨hc.1, h⟩
    · exact Or.inl ⟨h, hc.2⟩
  have h2 : (S.count E (S.label j) : ℚ) ≤
      Set.ncard {c | c ∈ {c | Rc c ≠ none} ∧ S.field c (S.label j) ≠ none} + q := by
    exact_mod_cast h1
  have b0 := bits_nonneg hN (S.lkind (S.label j))
  have b1 := bits_le hN (S.lkind (S.label j))
  have h3 : chance {u | ∃ ch, S.sys.Edge E j u ch ∧ S.last ch ≠ j} ≤
      mark S N {c | Rc c ≠ none} j + q * N.r2 := by
    refine (hC.measure E j hj).trans ((mul_le_mul_of_nonneg_right h2 b0).trans ?_)
    rw [add_mul]
    unfold mark
    gcongr
  exact_mod_cast h3

theorem le_div_mul {x y : ℝ} (h : x = 0 ∨ y ≠ 0) : x ≤ x / y * y := by
  rcases h with rfl | h
  · simp
  · rw [div_mul_cancel₀ _ h]

theorem ob_core_counts [Nonempty V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N)
    (hC : CountsFR S N) (hN : N.Ok) (luck : DB C V → C → ℚ)
    (hl : ∀ (D D' : DB C V) j, D.Within D' → D' j = none → S.sys.lastChance D' j ≤ luck D j)
    (q h : ℕ) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    Counts S.sys q h (obWt S N q h e) (fun D j => luck D j) (obParams N q h a e) := by
  have hr : (0 : ℝ) ≤ N.r2 := by exact_mod_cast r2_nonneg hN
  have hcc : (0 : ℝ) ≤ N.cc := by exact_mod_cast hN.2.1
  have hκ : (0 : ℝ) ≤ N.κ := by exact_mod_cast hN.1
  have hlam : (0 : ℝ) ≤ N.lam' := by exact_mod_cast lam'_nonneg hN
  have hz := zFR_nonneg N q h
  have hz1 : 0 ≤ z1 N q h := Real.sqrt_nonneg _
  have zpos : 0 < h → (0 : ℝ) < N.r2 → 0 < zFR N q h := fun h0 r0 => by
    unfold zFR; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [obParams]
    refine ⟨hr, by positivity, by positivity, by positivity, hlam, ha, by positivity,
      by positivity, by positivity, ?_, by positivity, fun _ => by positivity,
      fun _ => by positivity, obWt_nonneg hN q h he⟩
    have e1 : zFR N q h = z1 N q h + √N.r2 * √(h * q) + √N.r2 * h / √2 := rfl
    rw [← add_div, ← add_div, ← mul_add, ← mul_add, ← e1, mul_div_assoc]
    exact mul_le_of_le_one_right he.le (div_self_le_one _)
  · intro j k
    exact (Rat.cast_le (K := ℝ)).mpr ((hM.keys j k).trans (bits_le hN _))
  · exact fun D ch hb => ⟨(hM.inside D ch hb).1, (hM.inside D ch hb).2.2⟩
  · exact hM.lemmaL
  · intro s hs pick
    have := ob_cre hC hN s (q + h) hs pick N.κ hκ _ (fun _ _ _ h => h) fun _ _ _ _ _ => le_rfl
    simpa only [obParams, Nat.cast_add] using this
  · intro s hs pick
    have := ob_cre hC hN s (q + h) hs pick 0 le_rfl
      (fun E j u => E j = none ∧ (E.put j u).AtMost s ∧ S.sys.Edge E j u (pick (E.put j u)) ∧
        S.sys.last (pick (E.put j u)) ≠ j)
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) fun _ _ _ h h' => absurd h' h.2.2.2
    simpa only [obParams, Nat.cast_add] using this
  · intro E ch j h1 h2 h3
    have h4 : chance {u | ¬ S.sys.ST (E.put j u) ∧ j ∈ S.rd (E.put j u) ch} ≤ N.r2 := by
      refine (hM.removal E ch j h1 h2 h3).trans ?_
      split_ifs
      · exact le_rfl
      · exact r2_nonneg hN
    simp only [obParams, Real.sq_sqrt hr]
    exact_mod_cast h4
  · exact fun i l D ch h1 h2 h3 h4 => ob_weights hC hN q h he h1 h2 h3 h4
  · intro i l E j _ hi _ hj hL
    refine (ob_inner hC hN q l.1 E j hj hL).trans (le_of_eq ?_)
    have h0 : 0 < h := lt_of_le_of_lt (Nat.zero_le _) hi
    have r0 : (0 : ℝ) < N.r2 := by exact_mod_cast r2_pos hM hN j
    have hβ : (2 : ℝ) ≤ N.β := by exact_mod_cast hN.2.2.2
    have l0 : (0 : ℝ) < N.lam' := by
      unfold NumsFR.lam'; push_cast; positivity
    have d0 : (0 : ℝ) < h * N.lam' + N.n * q * N.r2 := by positivity
    have z0 : 0 < z1 N q h := by unfold z1; positivity
    have := zpos h0 r0
    simp only [obParams, obWt]
    field_simp
  · intro D D' j h1 h2
    exact_mod_cast hl D D' j h1 h2
  · intro h0
    simp only [obParams]
    refine le_div_mul ?_
    rcases hr.eq_or_lt with r0 | r0
    · exact Or.inl (by rw [← r0, mul_zero])
    · rcases Nat.eq_zero_or_pos q with rfl | q0
      · exact Or.inl (by simp)
      · have := zpos h0 r0
        exact Or.inr (by positivity)
  · intro i hi
    simp only [obParams]
    refine le_div_mul ?_
    rcases hr.eq_or_lt with r0 | r0
    · exact Or.inl (by rw [← r0, mul_zero])
    · have h0 : 0 < h := lt_of_le_of_lt (Nat.zero_le _) hi
      have := zpos h0 r0
      exact Or.inr (by positivity)

theorem ob_sums {N : NumsFR} (hN : N.Ok) (q h : ℕ) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    let p := obParams N q h a e
    ∑ i ∈ range h, (p.w ^ 2 * (p.μ i + p.μ3 + p.μ4 i) + p.w * p.r ^ 2) ≤
      (1 + a + e) ^ 2 * zFR N q h ^ 2 / e :=
  root_sums hN q h a e ha he

theorem core_measured [AddCommGroup V] {S : System C V} {q d n : ℕ} {wt luck : DB C V → C → ℝ}
    {p : Params} (h : Counts S q n wt luck p) (P : Prog C V W K) (ψ : Reg C V W K → ℂ)
    (hP : P.Caps q d n) (hψ : mass ψ = 1) :
    measured P ψ (fun _ D => S.PP D) ≤ coreBound p q d n (P.mean ψ (fun _ => 0) luck) ^ 2 := by
  rw [measured_eq_meas]
  exact core h _ (fun _ _ _ => le_rfl) P ψ hP hψ

theorem obLift (hc : ObCountsStmt) : ObLift := by
  intro C V W _ _ _ _ K S N luck P ψ q d n a e hM hN hl hP hψ ha he
  have : Nonempty V := ⟨0⟩
  refine (core_measured (ob_core_counts hM (hc C V S N hM hN) hN luck hl q n a e ha he) P ψ hP hψ).trans ?_
  change coreBound _ q d n (P.lucky ψ luck) ^ 2 ≤ _
  generalize P.lucky ψ luck = xSq
  have hs := ob_sums hN q n a e ha he
  have e1 : (obParams N q n a e).lam = N.lam := by
    simp only [Params.lam, obParams, NumsFR.lam]; push_cast; ring
  have := Real.pi_pos
  unfold coreBound yFR
  rw [e1]
  refine pow_le_pow_left₀ ?_ ?_ 2
  · simp only [obParams, Params.w, ampG]
    positivity
  · refine add_le_add (le_of_eq rfl) (Real.sqrt_le_sqrt (add_le_add (le_of_eq ?_) hs))
    simp only [obParams, Params.w]
    ring

theorem ob_lift : ObLift := obLift ob_counts

end Aggregate.Iop.Oracle.Flow
