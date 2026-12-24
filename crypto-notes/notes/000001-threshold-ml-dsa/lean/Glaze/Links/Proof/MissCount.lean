import Glaze.Links.Proof.MissStep

/-! # The count over the columns that miss

Fix the set `I` of columns at which a miss shows, and the digits on `I`. All vectors with these digits that reach an abort follow
one run. They lie in its sets at an abort on columns, or in one of `F + 1` claims on few vectors. -/

noncomputable section

namespace Glaze.Links

open Finset
open Glaze.Lasting (chance)
open Glaze.Samples (Digit)
open scoped Classical

variable {n : ℕ} (F B : ℕ) (plan : List (Reply n) → Note n)

/-- The columns at which a miss has shown. -/
def Stage.missed (s : Stage n) : Finset (Fin n) := univ.filter fun c => ∃ δ, Reply.miss c δ ∈ s.view

/-- The first abort comes from this state, at a message that is late or not. -/
def Stage.Ends (late : Prop) (Δ : Fin n → Digit) (s : Stage n) : Prop :=
  ¬ s.Over F ∧ ((plan s.view).late ↔ late) ∧ (Stage.step F B plan Δ s).abort

/-- An abort at a late message within `N` messages, with all misses in `I`. -/
def Stage.Late (I : Finset (Fin n)) (N : ℕ) (s : Stage n) (Δ : Fin n → Digit) : Prop :=
  ∃ t < N, Stage.Ends F B plan True Δ ((Stage.step F B plan Δ)^[t] s) ∧ ((Stage.step F B plan Δ)^[t] s).missed ⊆ I

/-- An abort at an early message within `N` messages. -/
def Stage.Early (N : ℕ) (s : Stage n) (Δ : Fin n → Digit) : Prop :=
  ∃ t < N, Stage.Ends F B plan False Δ ((Stage.step F B plan Δ)^[t] s)

variable {F B plan}

theorem Stage.missed_step (Δ : Fin n → Digit) (s : Stage n) : s.missed ⊆ (Stage.step F B plan Δ s).missed := by
  have more : ∀ (r : Reply n) (s' : Stage n), s'.view = r :: s.view → s.missed ⊆ s'.missed := fun r s' e c hc => by
    obtain ⟨δ, h⟩ := (mem_filter.1 hc).2
    exact mem_filter.2 ⟨mem_univ _, δ, by rw [e]; exact List.mem_cons_of_mem _ h⟩
  rcases Stage.cases F B plan Δ s with ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨_, -, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩⟩⟩⟩⟩ <;>
    rw [e]
  exacts [more _ _ rfl, more _ _ rfl, Subset.refl _, Subset.refl _, more _ _ rfl, more _ _ rfl]

theorem Stage.missed_iterate (Δ : Fin n → Digit) (s : Stage n) (t : ℕ) : s.missed ⊆ ((Stage.step F B plan Δ)^[t] s).missed := by
  induction t with
  | zero => exact Subset.refl _
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.trans (Stage.missed_step Δ _)

theorem Stage.Late.next {I : Finset (Fin n)} {N : ℕ} {s s' : Stage n} {Δ : Fin n → Digit} (h : Stage.Late F B plan I (N + 1) s Δ)
    (e : Stage.step F B plan Δ s = s') (now : (plan s.view).late → ¬ s'.abort) : Stage.Late F B plan I N s' Δ := by
  obtain ⟨t, ht, h1, h2⟩ := h
  cases t with
  | zero => exact absurd (e ▸ h1.2.2) (now (h1.2.1.2 trivial))
  | succ t => exact ⟨t, by omega, e ▸ h1, e ▸ h2⟩

theorem Stage.Late.not_over {I : Finset (Fin n)} {N : ℕ} {s : Stage n} {Δ : Fin n → Digit} (h : Stage.Late F B plan I N s Δ) :
    ¬ s.Over F := fun o => by
  obtain ⟨t, -, h1, -⟩ := h
  rw [Stage.iterate_over o] at h1
  exact h1.1 o

theorem Stage.Late.missed {I : Finset (Fin n)} {N : ℕ} {s : Stage n} {Δ : Fin n → Digit} (h : Stage.Late F B plan I N s Δ) :
    s.missed ⊆ I := by
  obtain ⟨t, -, -, h2⟩ := h
  exact (Stage.missed_iterate Δ s t).trans h2

/-- Vectors that agree on `I` and lie in sets of 64 digits at most are few. -/
theorem Stage.card_thin {I : Finset (Fin n)} {D : Finset (Fin n → Digit)} {G : Fin n → Finset Digit}
    (agree : ∀ x ∈ D, ∀ y ∈ D, ∀ c ∈ I, x c = y c) (fit : ∀ x ∈ D, ∀ c, x c ∈ G c) (thin : ∀ c, (G c).card ≤ 64) :
    D.card ≤ 64 ^ (n - I.card) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · exact Nat.zero_le _
  have sub : D ⊆ Fintype.piFinset fun c => if c ∈ I then {x₀ c} else G c := fun x hx => Fintype.mem_piFinset.2 fun c => by
    split_ifs with hc
    exacts [mem_singleton.2 (agree x hx x₀ h₀ c hc), fit x hx c]
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset, ← prod_mul_prod_compl I, prod_eq_one fun c hc => by rw [if_pos hc, card_singleton], one_mul,
    show n - I.card = Iᶜ.card by rw [card_compl, Fintype.card_fin]]
  exact prod_le_pow_card _ _ _ fun c hc => by rw [if_neg (mem_compl.1 hc)]; exact thin c

theorem Stage.late_count (I : Finset (Fin n)) (N : ℕ) : ∀ (s : Stage n) (D : Finset (Fin n → Digit)),
    (∀ x ∈ D, ∀ y ∈ D, ∀ c ∈ I, x c = y c) → (∀ x ∈ D, ∀ c, x c ∈ s.G c) → (∀ x ∈ D, Stage.Late F B plan I N s x) →
    D.card ≤ 64 ^ (n - I.card) + (F + 1 - s.fails) * B := by
  induction N with
  | zero =>
    intro s D _ _ h
    rw [eq_empty_of_forall_notMem fun x hx => (h x hx).elim fun t ht => absurd ht.1 (Nat.not_lt_zero t)]
    exact Nat.zero_le _
  | succ N ih =>
    intro s D agree fit h
    rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
    · exact Nat.zero_le _
    have live := (h x₀ h₀).not_over
    have na : ¬ s.abort := fun e => live (.inl e)
    have hF : s.fails ≤ F := not_lt.1 fun e => live (.inr (.inr e))
    by_cases ref : s.stored ∧ ¬ (plan s.view).late
    · exact ih { s with view := .refused :: s.view } D agree fit fun x hx =>
        (h x hx).next (Stage.step_refused live ref) fun _ => na
    have worse : ∀ r, F + 1 - (s.failed F (plan s.view) r).fails ≤ F - s.fails := fun r => by
      simp only [Stage.failed]; split_ifs <;> omega
    have inI : ∀ x ∈ D, ∀ c : Fin n, firstMiss (plan s.view).column x = c → c ∈ I := fun x hx c e =>
      ((h x hx).next (Stage.step_miss live ref e) fun _ => na).missed (mem_filter.2 ⟨mem_univ _, x c, List.mem_cons_self⟩)
    by_cases some : ∃ x ∈ D, ∃ c : Fin n, firstMiss (plan s.view).column x = c
    · obtain ⟨y, hy, c, e⟩ := some
      have same : ∀ x ∈ D, firstMiss (plan s.view).column x = c := fun x hx => by
        have out : x c ∉ (plan s.view).column c := by rw [agree x hx y hy c (inI y hy c e)]; exact (Stage.first_coe.1 e).1
        rcases Stage.first_cases (plan s.view).column x with e' | ⟨c', e'⟩
        · exact absurd (Stage.first_top.1 e' c) out
        · rw [e', le_antisymm ((Stage.first_coe.1 e').2 c out) ((Stage.first_coe.1 e).2 c' (by
            rw [agree y hy x hx c' (inI x hx c' e')]; exact (Stage.first_coe.1 e').1))]
      refine (ih (s.failed F (plan s.view) (.miss c (y c))) D agree fit fun x hx => (h x hx).next ?_ fun _ => na).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((worse _).trans (by omega))) _)
      rw [Stage.step_miss live ref (same x hx), agree x hx y hy c (inI y hy c e)]
    have all : ∀ x ∈ D, ∀ c, x c ∈ (plan s.view).column c := fun x hx =>
      Stage.first_top.1 ((Stage.first_cases _ x).resolve_right fun e => some ⟨x, hx, e⟩)
    have cut : ∀ x ∈ D, ∀ c, x c ∈ s.cut (plan s.view) c := fun x hx c => mem_inter.2 ⟨fit x hx c, all x hx c⟩
    by_cases thin : s.Thin (plan s.view)
    · exact (Stage.card_thin agree cut thin.2).trans (Nat.le_add_right _ _)
    by_cases bent : s.Bent B (plan s.view)
    · exact absurd (.inr (.inl trivial)) ((h x₀ h₀).next (s' := { s with stop := True })
        (by rw [Stage.step_fit live ref (all x₀ h₀), if_neg thin, if_pos bent]) fun _ => na).not_over
    have pass : ∀ x ∈ D, (∀ C ∈ (plan s.view).claims, x ∈ C) → Stage.step F B plan x s = s.passed B (plan s.view) :=
      fun x hx p => by rw [Stage.step_fit live ref (all x hx), if_neg thin, if_neg bent, if_pos p]
    have fail : ∀ x ∈ D, ¬ (∀ C ∈ (plan s.view).claims, x ∈ C) → Stage.Late F B plan I N (s.failed F (plan s.view) .claim) x :=
      fun x hx p => (h x hx).next (by rw [Stage.step_fit live ref (all x hx), if_neg thin, if_neg bent, if_neg p]) fun _ => na
    by_cases few : (plan s.view).late ∧ ∃ C ∈ (plan s.view).claims, (Fintype.piFinset (s.cut (plan s.view)) ∩ C).card ≤ B
    · obtain ⟨-, C, hC, few⟩ := few
      rw [← card_filter_add_card_filter_not fun x => ∀ C ∈ (plan s.view).claims, x ∈ C]
      have h1 : (D.filter fun x => ∀ C ∈ (plan s.view).claims, x ∈ C).card ≤ B := by
        refine (card_le_card fun x hx => ?_).trans few
        rw [mem_filter] at hx
        exact mem_inter.2 ⟨Fintype.mem_piFinset.2 (cut x hx.1), hx.2 C hC⟩
      have h2 := ih (s.failed F (plan s.view) .claim) (D.filter fun x => ¬ ∀ C ∈ (plan s.view).claims, x ∈ C)
        (fun x hx y hy => agree x (mem_filter.1 hx).1 y (mem_filter.1 hy).1) (fun x hx => fit x (mem_filter.1 hx).1)
        fun x hx => fail x (mem_filter.1 hx).1 (mem_filter.1 hx).2
      have h3 := Nat.mul_le_mul_right B (worse .claim)
      rw [show F + 1 - s.fails = F - s.fails + 1 by omega, add_mul, one_mul]
      omega
    have passes : ∀ x ∈ D, ∀ C ∈ (plan s.view).claims, x ∈ C := fun x hx => by
      by_cases l : (plan s.view).late
      · intro C hC
        have big : B < (Fintype.piFinset (s.cut (plan s.view)) ∩ C).card := not_le.1 fun e => few ⟨l, C, hC, e⟩
        exact (by_contra fun e => bent ⟨l, C, hC, big, e⟩ : Fintype.piFinset (s.cut (plan s.view)) ⊆ C)
          (Fintype.mem_piFinset.2 (cut x hx))
      · exact by_contra fun p => (fail x hx p).not_over (.inr (.inr (by simp [Stage.failed, l])))
    exact ih (s.passed B (plan s.view)) D agree cut fun x hx =>
      (h x hx).next (pass x hx (passes x hx)) fun l e => few ⟨l, (if_pos l).mp e⟩

theorem Stage.Early.next {N : ℕ} {s s' : Stage n} {Δ : Fin n → Digit} (h : Stage.Early F B plan (N + 1) s Δ)
    (e : Stage.step F B plan Δ s = s') (now : ¬ (plan s.view).late → ¬ s'.abort) : Stage.Early F B plan N s' Δ := by
  obtain ⟨t, ht, h1⟩ := h
  cases t with
  | zero => exact absurd (e ▸ h1.2.2) (now h1.2.1.1)
  | succ t => exact ⟨t, by omega, e ▸ h1⟩

theorem Stage.Early.not_over {N : ℕ} {s : Stage n} {Δ : Fin n → Digit} (h : Stage.Early F B plan N s Δ) : ¬ s.Over F := fun o => by
  obtain ⟨t, -, h1⟩ := h
  rw [Stage.iterate_over o] at h1
  exact h1.1 o

/-- An early abort comes after early passes alone. -/
theorem Stage.Early.passes {N : ℕ} {s : Stage n} {Δ : Fin n → Digit} (h : Stage.Early F B plan N s Δ) :
    ¬ s.stored ∧ ¬ (plan s.view).late ∧ (∀ c, Δ c ∈ (plan s.view).column c) ∧ (∀ C ∈ (plan s.view).claims, Δ ∈ C) ∧
      Stage.step F B plan Δ s = s.passed B (plan s.view) := by
  induction N generalizing s with
  | zero => exact h.elim fun t ht => absurd ht.1 (Nat.not_lt_zero t)
  | succ N ih =>
    have na : ¬ s.abort := fun e => h.not_over (.inl e)
    have failed : ∀ r, Stage.step F B plan Δ s ≠ s.failed F (plan s.view) r := fun r e => by
      have h' := h.next e fun _ => na
      by_cases l : (plan s.view).late
      · exact (ih h').1 l
      · exact h'.not_over (.inr (.inr (by simp [Stage.failed, l])))
    rcases Stage.cases F B plan Δ s with ⟨o, -⟩ | ⟨-, ⟨r, e⟩ | ⟨r, ⟨_, -, e⟩ | ⟨fit, ⟨thin, e⟩ | ⟨-, ⟨bent, e⟩ |
      ⟨-, ⟨p, e⟩ | ⟨-, e⟩⟩⟩⟩⟩⟩
    · exact absurd o h.not_over
    · exact absurd r.1 (ih (h.next e fun _ => na)).1
    · exact absurd e (failed _)
    · exact absurd (.inl trivial) (h.next e fun l => absurd thin.1 l).not_over
    · exact absurd (.inr (.inl trivial)) (h.next e fun _ => na).not_over
    · have l : ¬ (plan s.view).late := fun l => (ih (h.next e fun l' => absurd l l')).1 l
      exact ⟨fun st => r ⟨st, l⟩, l, fit, p, e⟩
    · exact absurd e (failed _)

theorem Stage.early_count (N : ℕ) : ∀ (s : Stage n) (D : Finset (Fin n → Digit)),
    (∀ x ∈ D, ∀ c, x c ∈ s.G c) → (∀ x ∈ D, Stage.Early F B plan N s x) → D.card ≤ 2 ^ (6 * n) := by
  induction N with
  | zero =>
    intro s D _ h
    rw [eq_empty_of_forall_notMem fun x hx => (h x hx).elim fun t ht => absurd ht.1 (Nat.not_lt_zero t)]
    exact Nat.zero_le _
  | succ N ih =>
    intro s D fit h
    rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
    · exact Nat.zero_le _
    have l := (h x₀ h₀).passes.2.1
    have cut : ∀ x ∈ D, ∀ c, x c ∈ s.cut (plan s.view) c := fun x hx c => mem_inter.2 ⟨fit x hx c, (h x hx).passes.2.2.1 c⟩
    by_cases ab : (s.passed B (plan s.view)).abort
    · rcases (if_neg l).mp ab with small | ⟨C, hC, small⟩
      · rw [← Fintype.card_piFinset] at small
        exact (card_le_card fun x hx => Fintype.mem_piFinset.2 (cut x hx)).trans small
      · exact (card_le_card fun x hx => mem_inter.2 ⟨Fintype.mem_piFinset.2 (cut x hx), (h x hx).passes.2.2.2.1 C hC⟩).trans small
    · exact ih (s.passed B (plan s.view)) D cut fun x hx => (h x hx).next (h x hx).passes.2.2.2.2 fun _ => ab

theorem Stage.card_missed (Δ : Fin n → Digit) (t : ℕ) :
    ((Stage.step F B plan Δ)^[t] Stage.start).missed.card ≤ ((Stage.step F B plan Δ)^[t] Stage.start).fails := by
  induction t with
  | zero => simp [Stage.missed, Stage.start]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize (Stage.step F B plan Δ)^[t] Stage.start = s at ih
    have failed : ¬ s.Over F → ∀ r c, (∀ c' δ, r = .miss c' δ → c' = c) →
        (s.failed F (plan s.view) r).missed.card ≤ (s.failed F (plan s.view) r).fails := fun o r c hr => by
      have hF : s.fails ≤ F := not_lt.1 fun e => o (.inr (.inr e))
      have sub : (s.failed F (plan s.view) r).missed ⊆ insert c s.missed := fun c' hc' => by
        obtain ⟨δ, h⟩ := (mem_filter.1 hc').2
        rcases List.mem_cons.1 h with e | h
        · exact mem_insert.2 (.inl (hr c' δ e.symm))
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, δ, h⟩)
      refine ((card_le_card sub).trans (card_insert_le _ _)).trans ?_
      simp only [Stage.failed]
      split_ifs <;> omega
    have same : ∀ (r : Reply n) (s' : Stage n), (∀ c δ, r ≠ .miss c δ) → s'.view = r :: s.view → s.fails ≤ s'.fails →
        s'.missed.card ≤ s'.fails := fun r s' hr e le => by
      refine (card_le_card fun c hc => ?_).trans (ih.trans le)
      obtain ⟨δ, h⟩ := (mem_filter.1 hc).2
      rw [e] at h
      exact mem_filter.2 ⟨mem_univ _, δ, (List.mem_cons.1 h).resolve_left (hr c δ).symm⟩
    rcases Stage.cases F B plan Δ s with ⟨-, e⟩ | ⟨o, ⟨-, e⟩ | ⟨-, ⟨c, -, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩⟩⟩⟩⟩ <;>
      rw [e]
    · exact ih
    · exact same .refused _ (fun _ _ => nofun) rfl le_rfl
    · exact failed o _ c fun c' δ e => (Reply.miss.inj e).1.symm
    · exact ih
    · exact ih
    · exact same .pass _ (fun _ _ => nofun) rfl le_rfl
    · have hF : s.fails ≤ F := not_lt.1 fun e => o (.inr (.inr e))
      exact same .claim _ (fun _ _ => nofun) rfl (by simp only [Stage.failed]; split_ifs <;> omega)

/-- An abort is early, or late with all misses in a set of at most `F` columns. -/
theorem Stage.split (Δ : Fin n → Digit) (N : ℕ) (h : ∃ t ≤ N, ((Stage.step F B plan Δ)^[t] Stage.start).abort) :
    Stage.Early F B plan N Stage.start Δ ∨
      ∃ i ∈ range (F + 1), ∃ I ∈ powersetCard i (univ : Finset (Fin n)), Stage.Late F B plan I N Stage.start Δ := by
  obtain ⟨t, ht, h⟩ := h
  induction t with
  | zero => exact h.elim
  | succ t ih =>
    by_cases ab : ((Stage.step F B plan Δ)^[t] Stage.start).abort
    · exact ih (by omega) ab
    rw [Function.iterate_succ_apply'] at h
    have live : ¬ ((Stage.step F B plan Δ)^[t] Stage.start).Over F := fun o => ab (by rwa [Stage.step_over o] at h)
    by_cases l : (plan ((Stage.step F B plan Δ)^[t] Stage.start).view).late
    · refine .inr ⟨_, mem_range.2 (Nat.lt_succ_of_le ((Stage.card_missed Δ t).trans (not_lt.1 fun e => live (.inr (.inr e))))),
        _, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, t, by omega, ⟨live, iff_true_intro l, h⟩, Subset.refl _⟩
    · exact .inl ⟨t, by omega, live, iff_false_intro l, h⟩

theorem Stage.late_all (I : Finset (Fin n)) (N : ℕ) :
    (univ.filter (Stage.Late F B plan I N Stage.start)).card ≤ (64 ^ (n - I.card) + (F + 1) * B) * 2048 ^ I.card := by
  have := card_le_mul_card_image_of_maps_to (f := fun (x : Fin n → Digit) (c : I) => x c)
    (s := univ.filter (Stage.Late F B plan I N Stage.start)) (t := univ) (fun _ _ => mem_univ _)
    (64 ^ (n - I.card) + (F + 1) * B) fun y _ => Stage.late_count I N Stage.start _
      (fun x hx x' hx' c hc => congrFun ((mem_filter.1 hx).2.trans (mem_filter.1 hx').2.symm) ⟨c, hc⟩)
      (fun _ _ _ => mem_univ _) fun x hx => (mem_filter.1 (mem_filter.1 hx).1).2
  rwa [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at this

theorem missClaim : MissClaim := by
  intro n F B plan
  have : ∀ Δ : Fin n → Digit, ∃ N, (∃ t, ((Stage.step F B plan Δ)^[t] Stage.start).abort) →
      ((Stage.step F B plan Δ)^[N] Stage.start).abort := fun Δ => by
    by_cases e : ∃ t, ((Stage.step F B plan Δ)^[t] Stage.start).abort
    · exact ⟨e.choose, fun _ => e.choose_spec⟩
    · exact ⟨0, fun e' => absurd e' e⟩
  choose T hT using this
  obtain ⟨N, hN⟩ := Finite.exists_le T
  have count : (univ.filter fun Δ : Fin n → Digit => ∃ t, ((Stage.step F B plan Δ)^[t] Stage.start).abort).card ≤
      2 ^ (6 * n) + ∑ i ∈ range (F + 1), n.choose i * ((64 ^ (n - i) + (F + 1) * B) * 2048 ^ i) := by
    refine (card_le_card (t := univ.filter (Stage.Early F B plan N Stage.start) ∪ (range (F + 1)).biUnion fun i =>
      (powersetCard i univ).biUnion fun I => univ.filter (Stage.Late F B plan I N Stage.start)) fun Δ hΔ => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add
        (Stage.early_count N Stage.start _ (fun _ _ _ => mem_univ _) fun x hx => (mem_filter.1 hx).2)
        (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le.trans ?_))))
    · simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and] at hΔ ⊢
      exact Stage.split Δ N ⟨T Δ, hN Δ, hT Δ hΔ⟩
    · refine (sum_le_card_nsmul _ _ _ fun I hI => (Stage.late_all I N).trans_eq (by rw [(mem_powersetCard.1 hI).2])).trans_eq ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have e : (Fintype.card (Fin n → Digit) : ℝ) = 2 ^ (11 * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; norm_num
  rw [chance, e, div_le_iff₀ (by positivity), missBound, add_mul, sum_mul]
  refine (Nat.cast_le.2 count).trans (le_of_eq ?_)
  push_cast
  congr 1
  · rw [show 11 * n = 5 * n + 6 * n by ring, pow_add]; field_simp
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_sub_cancel_left, show (2048 : ℝ) = 2 ^ 11 by norm_num, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul,
        show 11 * (i + k) = 11 * i + 5 * k + 6 * k by ring, show 11 * k = 5 * k + 6 * k by ring, pow_add, pow_add, pow_add]
      field_simp
    · rw [Nat.choose_eq_zero_of_lt (not_le.1 hi)]; simp

end Glaze.Links

end
