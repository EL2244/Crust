import Aggregate.Outer.Proof.Oracle.Rows
open Compressed

open Classical

namespace Aggregate.Iop.Oracle

variable {C V W : Type} {K : ℕ}

theorem _root_.Compressed.DB.put_self (D : DB C V) (c : C) (u : V) : D.put c u c = some u :=
  Function.update_self ..

theorem _root_.Compressed.DB.put_of_ne (D : DB C V) {c c' : C} (u : V) (h : c' ≠ c) : D.put c u c' = D c' :=
  Function.update_of_ne h ..

theorem _root_.Compressed.DB.put_of_eq {D : DB C V} {c : C} {u : V} (h : D c = some u) : D.put c u = D := by
  unfold DB.put; rw [← h, Function.update_eq_self]

theorem _root_.Compressed.DB.drop_put {D : DB C V} {c : C} (u : V) (h : D c = none) : (D.put c u).drop c = D := by
  unfold DB.drop DB.put; rw [Function.update_idem, ← h, Function.update_eq_self]

noncomputable def _root_.Compressed.DB.size (D : DB C V) : ℕ := Set.ncard {c | D c ≠ none}

theorem _root_.Compressed.DB.atMost_size [Finite C] (D : DB C V) : D.AtMost D.size := by
  unfold DB.AtMost DB.size
  rw [(Set.toFinite _).cast_ncard_eq]

theorem _root_.Compressed.DB.size_put_le [Finite C] (D : DB C V) (c : C) (u : V) :
    (D.put c u).size ≤ D.size + 1 := by
  refine le_trans (Set.ncard_le_ncard (t := insert c {c | D c ≠ none}) ?_ (Set.toFinite _))
    (Set.ncard_insert_le _ _)
  intro c' hc'
  by_cases h : c' = c
  · exact Or.inl h
  · exact Or.inr (by rwa [Set.mem_ofPred_eq, D.put_of_ne u h] at hc')

theorem chance_enter_le [Fintype V] {S : System C V} {N : Nums} (hM : Meets S N) (hN : N.Ok)
    {D : DB C V} {j : C} {s : ℕ} (hj : D j = none) (hs : D.AtMost s) (hD : ¬ S.PP D) :
    chance {u | S.PP (D.put j u)} ≤ S.lastChance D j + (N.β + 1) * s * N.r2 := by
  have hst : ¬ S.ST D := fun h => hD (Or.inl h)
  have hsub : {u | S.PP (D.put j u)} ⊆
      ({u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j} ∪ {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j}) ∪
      {u | ∃ c v, D c = some v ∧ S.label c = S.label j ∧ S.key c v = S.key j u} := by
    rintro u (⟨c, c', v, v', hne, hc, hc', hl, hk⟩ | ⟨hn, ch, hb⟩)
    · right
      by_cases h1 : c = j
      · subst h1
        rw [D.put_self] at hc
        cases hc
        exact ⟨c', v', by rwa [D.put_of_ne _ hne.symm] at hc', hl.symm, hk.symm⟩
      · rw [D.put_of_ne _ h1] at hc
        by_cases h2 : c' = j
        · subst h2
          rw [D.put_self] at hc'
          cases hc'
          exact ⟨c, v, hc, hl, hk⟩
        · rw [D.put_of_ne _ h2] at hc'
          exact absurd ⟨c, c', v, v', hne, hc, hc', hl, hk⟩ hst
    · left
      have hrd : j ∈ S.rd (D.put j u) ch := by
        by_contra h
        have := ((hM.lemmaL _ ch j hn h).1).mpr hb
        rw [DB.drop_put u hj] at this
        exact hD (Or.inr ⟨hst, ch, this⟩)
      by_cases hl : S.last ch = j
      · exact Or.inl ⟨ch, ⟨hn, hb, hrd⟩, hl⟩
      · exact Or.inr ⟨ch, ⟨hn, hb, hrd⟩, hl⟩
  have hr := hN.r2_nonneg
  have hsr : 0 ≤ s * N.r2 := by positivity
  have hβ : (4 : ℚ) ≤ N.β := by exact_mod_cast hN.2.2.2.1
  have hedge : {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j} ⊆ {u | ∃ ch, S.Edge D j u ch} :=
    fun u ⟨ch, h, _⟩ => ⟨ch, h⟩
  have hin : chance {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j} ≤ N.β * s * N.r2 := by
    cases hk : S.kind j with
    | round =>
      have h1 := hM.inner D j s hj hs hk
      have h2 : (s : ℚ) * N.cc ≤ s * N.r2 :=
        mul_le_mul_of_nonneg_left (by linarith [hN.2.1, hN.2.2.1]) (by positivity)
      nlinarith
    | tree => exact (chance_mono hedge).trans (hM.tree D j s hj hs hk)
    | msgList =>
      have h1 := (chance_mono hedge).trans (hM.msgList D j s hj hs hk)
      nlinarith
  have h1 := chance_mono hsub
  have h2 := chance_union_le
    ({u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j} ∪ {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j})
    {u | ∃ c v, D c = some v ∧ S.label c = S.label j ∧ S.key c v = S.key j u}
  have h3 := chance_union_le {u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j}
    {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j}
  have h4 := rows_clashes hM hN D j s hs
  unfold System.lastChance
  linarith

theorem not_PP_empty [Fintype V] {S : System C V} {N : Nums} (hM : Meets S N) :
    ¬ S.PP fun _ => none := by
  rintro (⟨c, c', u, u', -, h, -⟩ | ⟨-, ch, hb⟩)
  · cases h
  · obtain ⟨h1, -, h2⟩ := hM.inside _ ch hb
    exact h2 _ h1 rfl

variable [Fintype C] [Fintype V]

noncomputable def agree (D : DB C V) : Finset (C → V) :=
  Finset.univ.filter fun h => ∀ c v, D c = some v → h c = v

theorem mem_agree {D : DB C V} {h : C → V} : h ∈ agree D ↔ ∀ c v, D c = some v → h c = v := by
  simp [agree]

theorem agree_empty : agree (fun _ => none : DB C V) = Finset.univ := by
  ext h; simp [mem_agree]

theorem mem_agree_put {D : DB C V} {c : C} (hc : D c = none) {u : V} {h : C → V} :
    h ∈ agree (D.put c u) ↔ h ∈ agree D ∧ h c = u := by
  simp only [mem_agree]
  constructor
  · intro H
    refine ⟨fun c' v hv => H c' v ?_, H c u (D.put_self c u)⟩
    rwa [D.put_of_ne u fun e => by rw [e, hc] at hv; cases hv]
  · rintro ⟨H, rfl⟩ c' v hv
    by_cases e : c' = c
    · subst e; rw [D.put_self] at hv; cases hv; rfl
    · rw [D.put_of_ne _ e] at hv; exact H c' v hv

theorem sum_agree_new {M : Type} [AddCommMonoid M] {D : DB C V} {c : C} (hc : D c = none)
    (f : V → (C → V) → M) :
    ∑ h ∈ agree D, f (h c) h = ∑ u : V, ∑ h ∈ agree (D.put c u), f u h := by
  rw [← Finset.sum_fiberwise (agree D) (fun h => h c)]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ fun h hh => ?_
  · ext h; rw [Finset.mem_filter, mem_agree_put hc]
  · rw [((mem_agree_put hc).mp hh).2]

theorem card_agree_new {D : DB C V} {c : C} (hc : D c = none) (u : V) :
    (agree D).card = Fintype.card V * (agree (D.put c u)).card := by
  have hupd : ∀ v w : V, ∀ h ∈ agree (D.put c v), Function.update h c w ∈ agree (D.put c w) := by
    intro v w h hh
    rw [mem_agree_put hc] at hh ⊢
    refine ⟨mem_agree.mpr fun c' x hx => ?_, Function.update_self ..⟩
    rw [Function.update_of_ne fun e => by rw [e, hc] at hx; cases hx]
    exact mem_agree.mp hh.1 c' x hx
  have hback : ∀ v w : V, ∀ h ∈ agree (D.put c v),
      Function.update (Function.update h c w) c v = h := by
    intro v w h hh
    rw [Function.update_idem, ← ((mem_agree_put hc).mp hh).2, Function.update_eq_self]
  have heq : ∀ v, (agree (D.put c v)).card = (agree (D.put c u)).card := fun v =>
    Finset.card_nbij' (fun h => Function.update h c u) (fun h => Function.update h c v)
      (fun h hh => hupd v u h hh) (fun h hh => hupd u v h hh)
      (fun h hh => hback v u h hh) (fun h hh => hback u v h hh)
  have h1 := sum_agree_new (M := ℕ) hc fun _ _ => 1
  simp only [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
  exact h1

variable [Fintype W]

theorem mass_nonneg (ψ : Reg C V W K → ℂ) : 0 ≤ mass ψ :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem mass_eq_re (ψ : Reg C V W K → ℂ) : mass ψ = (star ψ ⬝ᵥ ψ).re := by
  unfold mass dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

theorem sum_mass_act {m : ℕ} (op : Fin m → Matrix (Reg C V W K) (Reg C V W K) ℂ)
    (hop : ∑ o, (op o).conjTranspose * op o = 1) (ψ : Reg C V W K → ℂ) :
    ∑ o, mass ((op o).mulVec ψ) = mass ψ := by
  have h : ∀ o, mass ((op o).mulVec ψ) =
      (star ψ ⬝ᵥ ((op o).conjTranspose * op o).mulVec ψ).re := fun o => by
    rw [mass_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp only [h]
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hop, Matrix.one_mulVec, mass_eq_re]

variable [AddCommGroup V]

theorem Prog.score_mono (h : C → V) {e e' : DB C V → ℝ} {a a' : DB C V → C → ℝ}
    (he : ∀ D, e D ≤ e' D) (ha : ∀ D c, D c = none → a D c ≤ a' D c) (P : Prog C V W K) :
    ∀ ψ D, P.score h e a ψ D ≤ P.score h e' a' ψ D := by
  induction P with
  | stop => exact fun ψ D => mul_le_mul_of_nonneg_right (he D) (mass_nonneg ψ)
  | call c next ih =>
    intro ψ D
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (mass_nonneg ψ)) (ih _ _ _)
    split_ifs with hc
    · exact ha D c hc
    · exact le_rfl
  | layer slots next ih => exact fun ψ D => ih _ _
  | act m op next ih => exact fun ψ D => Finset.sum_le_sum fun o _ => ih o _ _

theorem Prog.score_zero (h : C → V) (P : Prog C V W K) :
    ∀ ψ D, P.score h (fun _ => 0) (fun _ _ => 0) ψ D = 0 := by
  induction P with
  | stop => intro ψ D; simp [Prog.score]
  | call c next ih => intro ψ D; simp [Prog.score, ih]
  | layer slots next ih => exact fun ψ D => ih _ _
  | act m op next ih => intro ψ D; simp [Prog.score, ih]

theorem Prog.prob_mono (P : Prog C V W K) (ψ : Reg C V W K → ℂ) {E E' : DB C V → Prop}
    (h : ∀ D, E D → E' D) : P.prob ψ E ≤ P.prob ψ E' := by
  unfold Prog.prob Prog.mean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ => ?_) (by positivity)
  refine Prog.score_mono f (fun D => ?_) (fun _ _ _ => le_rfl) P ψ _
  by_cases hD : E D
  · rw [if_pos hD, if_pos (h D hD)]
  · rw [if_neg hD]; split_ifs <;> norm_num

theorem Prog.score_le_potential (e : DB C V → ℝ) (a : DB C V → C → ℝ) (Φ : ℕ → DB C V → ℝ)
    (hEnd : ∀ n D, e D ≤ Φ n D) (hOld : ∀ n D, Φ n D ≤ Φ (n + 1) D)
    (hNew : ∀ n (D : DB C V) c, D c = none →
      ∑ u : V, Φ n (D.put c u) ≤ Fintype.card V * (a D c + Φ (n + 1) D))
    (P : Prog C V W K) : ∀ d n ψ D, P.Caps 0 d n →
    ∑ h ∈ agree D, P.score h e (fun _ _ => 0) ψ D ≤
      ∑ h ∈ agree D, P.score h (fun _ => 0) a ψ D + (agree D).card * (mass ψ * Φ n D) := by
  induction P with
  | stop =>
    intro d n ψ D _
    simp only [Prog.score, zero_mul, Finset.sum_const, smul_zero, zero_add, nsmul_eq_mul]
    rw [mul_comm (e D)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hEnd n D) (mass_nonneg ψ))
      (by positivity)
  | call c next ih =>
    rintro d n ψ D ⟨hn, hnext⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hnext
    simp only [Prog.score, ite_self, zero_mul, zero_add]
    cases hc : D c with
    | some v =>
      have hv : ∀ (e : DB C V → ℝ) (a : DB C V → C → ℝ),
          ∑ h ∈ agree D, (next (h c)).score h e a ψ (D.put c (h c)) =
            ∑ h ∈ agree D, (next v).score h e a ψ D := fun e a =>
        Finset.sum_congr rfl fun h hh => by rw [mem_agree.mp hh c v hc, DB.put_of_eq hc]
      simp only [reduceCtorEq, if_false, zero_mul, zero_add]
      rw [hv, hv]
      refine (ih v d n ψ D (hnext v)).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hOld n D) (mass_nonneg ψ))
        (by positivity)
    | none =>
      simp only [if_true, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [sum_agree_new hc fun u h => (next u).score h e (fun _ _ => 0) ψ (D.put c u),
        sum_agree_new hc fun u h => (next u).score h (fun _ => 0) a ψ (D.put c u)]
      refine (Finset.sum_le_sum fun u _ => ih u d n ψ (D.put c u) (hnext u)).trans ?_
      rw [Finset.sum_add_distrib]
      set k : ℝ := ((agree (D.put c 0)).card : ℝ) with hk
      have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      have hD : ((agree D).card : ℝ) = Fintype.card V * k := by
        rw [hk]; exact_mod_cast card_agree_new hc 0
      have hu : ∀ u, ((agree (D.put c u)).card : ℝ) = k := fun u => by
        have : ((agree D).card : ℝ) = Fintype.card V * (agree (D.put c u)).card := by
          exact_mod_cast card_agree_new hc u
        exact mul_left_cancel₀ hV.ne' (this.symm.trans hD)
      simp only [hu, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (hNew n D c hc)
        (mul_nonneg (show 0 ≤ k by positivity) (mass_nonneg ψ))
      rw [hD]
      nlinarith
  | layer slots next ih =>
    rintro d n ψ D ⟨hq, -, hnext⟩
    obtain rfl : slots = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hq)
    simp only [Prog.score, Finset.notMem_empty, if_false]
    exact ih _ n ψ D (by simpa using hnext)
  | act m op next ih =>
    rintro d n ψ D ⟨hop, hnext⟩
    simp only [Prog.score]
    rw [Finset.sum_comm, Finset.sum_comm (s := agree D)]
    refine (Finset.sum_le_sum fun o _ => ih o d n _ D (hnext o)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_mass_act op hop]

theorem Prog.mean_le_potential (e : DB C V → ℝ) (a : DB C V → C → ℝ) (Φ : ℕ → DB C V → ℝ)
    (hEnd : ∀ n D, e D ≤ Φ n D) (hOld : ∀ n D, Φ n D ≤ Φ (n + 1) D)
    (hNew : ∀ n (D : DB C V) c, D c = none →
      ∑ u : V, Φ n (D.put c u) ≤ Fintype.card V * (a D c + Φ (n + 1) D))
    (P : Prog C V W K) {d n : ℕ} (ψ : Reg C V W K → ℂ) (hP : P.Caps 0 d n) :
    P.mean ψ e (fun _ _ => 0) ≤ P.mean ψ (fun _ => 0) a + mass ψ * Φ n fun _ => none := by
  have h := Prog.score_le_potential e a Φ hEnd hOld hNew P d n ψ (fun _ => none) hP
  rw [agree_empty, Finset.card_univ] at h
  have hV : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  unfold Prog.mean
  rw [div_add' _ _ _ hV.ne', div_le_div_iff_of_pos_right hV]
  linarith

theorem define_zero : ZeroStmt := by
  intro C V W _ _ _ _ K S N luck P ψ d n hM hN hluck hP hψ
  have hr : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hN.r2_nonneg
  set b : ℝ := (N.β + 1) * N.r2 with hb
  have hb0 : 0 ≤ b := by positivity
  have h := Prog.mean_le_potential (fun D => if S.PP D then 1 else 0) (fun D c => luck D c)
    (fun n D => (if S.PP D then 1 else 0) + b * (D.size * n + n ^ 2 / 2))
    (fun n D => le_add_of_nonneg_right (by positivity))
    (fun n D => add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
      push_cast
      have h1 : (0 : ℝ) ≤ D.size := by positivity
      have h2 : (0 : ℝ) ≤ n := by positivity
      nlinarith) hb0)) ?_ P ψ hP
  · have h0 : DB.size (fun _ => none : DB C V) = 0 := by simp [DB.size]
    simp only [hψ, one_mul, if_neg (not_PP_empty hM), h0] at h
    unfold Prog.prob Prog.lucky
    refine h.trans (le_of_eq ?_)
    rw [hb]; push_cast; ring
  intro n D c hc
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hl : (0 : ℝ) ≤ luck D c := by exact_mod_cast (chance_nonneg _).trans (hluck D c hc)
  have hs : (0 : ℝ) ≤ D.size := by positivity
  have hn : (0 : ℝ) ≤ n := by positivity
  have hind : ∑ u : V, (if S.PP (D.put c u) then (1 : ℝ) else 0) ≤
      Fintype.card V * (luck D c + (if S.PP D then 1 else 0) + b * D.size) := by
    by_cases hD : S.PP D
    · rw [if_pos hD]
      have h1 : ∑ u : V, (if S.PP (D.put c u) then (1 : ℝ) else 0) ≤ ∑ _u : V, (1 : ℝ) :=
        Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hb0 hs]) hV.le)
    · rw [if_neg hD]
      have h1 := (chance_enter_le hM hN hc D.atMost_size hD).trans
        (add_le_add (hluck D c hc) le_rfl)
      unfold chance at h1
      rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h1
      have h2 : ((Set.ncard {u | S.PP (D.put c u)} : ℕ) : ℝ) ≤
          (luck D c + (N.β + 1) * D.size * N.r2) * Fintype.card V := by exact_mod_cast h1
      have h3 := sum_ite_mem_eq_ncard {u | S.PP (D.put c u)} (1 : ℝ)
      simp only [Set.mem_ofPred_eq, mul_one] at h3
      rw [h3]
      refine h2.trans (le_of_eq ?_)
      rw [hb]; ring
  have hrest : ∑ u : V, b * (((D.put c u).size : ℝ) * n + n ^ 2 / 2) ≤
      ∑ _u : V, b * ((D.size + 1) * n + n ^ 2 / 2) :=
    Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast D.size_put_le c u) hn) le_rfl) hb0
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hrest
  rw [Finset.sum_add_distrib]
  refine (add_le_add hind hrest).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hV.le
  push_cast
  nlinarith

omit [Fintype C] [Fintype W] [AddCommGroup V] in
theorem encard_rd_le {S : System C V} {N : Nums} (hM : Meets S N) (hN : N.Ok) {D : DB C V}
    {ch : S.Ch} (hst : ¬ S.ST D) (hb : S.bad D ch) :
    (S.rd D ch).encard ≤ (N.n0 + N.R + 1 : ℕ) := by
  have hsub : S.rd D ch ⊆ ({c | c ∈ S.rd D ch ∧ S.kind c = .round} ∪
      {c | c ∈ S.rd D ch ∧ S.kind c = .tree}) ∪ {c | c ∈ S.rd D ch ∧ S.kind c = .msgList} := by
    intro c hc
    cases hk : S.kind c
    · exact Or.inl (Or.inl ⟨hc, hk⟩)
    · exact Or.inl (Or.inr ⟨hc, hk⟩)
    · exact Or.inr ⟨hc, hk⟩
  have hsum : (S.rd D ch).encard ≤
      S.count D ch .round + S.count D ch .tree + S.count D ch .msgList :=
    (Set.encard_mono hsub).trans ((Set.encard_union_le _ _).trans
      (add_le_add (Set.encard_union_le _ _) le_rfl))
  obtain ⟨hR, ⟨ht, hl⟩ | ⟨ht, hl⟩⟩ := hM.parents D ch hst hb
  · refine hsum.trans ((add_le_add (add_le_add hR ht) hl).trans (le_of_eq ?_))
    push_cast
    ring
  · refine hsum.trans ((add_le_add (add_le_add hR ht.le) hl).trans ?_)
    have h : N.R + 0 + 4 ≤ N.n0 + N.R + 1 := by have := hN.2.2.2.2; omega
    exact_mod_cast h

omit [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] in
theorem charges_le_factor (β n : ℕ) : (2 * n * β + 4) + 2 * n ≤ (β + 1) * (2 * n + 4) := by
  nlinarith [Nat.zero_le β]

omit [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] in
theorem removal_part_le {N : Nums} (hN : N.Ok) (q n' : ℕ) (hn : 1 ≤ n') {a e : ℝ} (ha : 0 < a)
    (he : 0 < e) :
    (1 + a + e) * n' * r0 N ^ 2 ≤
      2 * (N.n0 + N.R + 1) * (1 + a + e) ^ 2 * (n' * (q + n' / 2) * N.r2) / e := by
  have hr : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hN.r2_nonneg
  have h0 : r0 N ^ 2 = N.r2 * N.n0 := by
    unfold r0
    rw [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt (by positivity)]
  have h1 : (1 : ℝ) ≤ 2 * (q + n' / 2) := by
    have : (1 : ℝ) ≤ n' := by exact_mod_cast hn
    have : (0 : ℝ) ≤ q := by positivity
    linarith
  have h2 : (N.n0 : ℝ) * e ≤ (N.n0 + N.R + 1) * (1 + a + e) :=
    mul_le_mul (by have : (0 : ℝ) ≤ N.R := by positivity
                   linarith) (by linarith) he.le (by positivity)
  have h3 : (N.n0 : ℝ) * e ≤ (N.n0 + N.R + 1) * (1 + a + e) * (2 * (q + n' / 2)) :=
    h2.trans (le_mul_of_one_le_right (by positivity) h1)
  have h4 := mul_le_mul_of_nonneg_left h3
    (show (0 : ℝ) ≤ (1 + a + e) * n' * N.r2 by positivity)
  rw [h0, le_div_iff₀ he]
  calc (1 + a + e) * n' * (N.r2 * N.n0) * e = (1 + a + e) * n' * N.r2 * (N.n0 * e) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

end Aggregate.Iop.Oracle
