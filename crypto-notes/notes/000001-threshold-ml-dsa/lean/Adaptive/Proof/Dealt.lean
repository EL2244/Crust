import Adaptive.Statement.Dealt
import Adaptive.Proof.Openings

set_option linter.unusedSectionVars false

namespace Adaptive.Dealt

open Finset Classical Openings

theorem joint_eq {Act Out Tape Sec : Type} [Fintype Tape] (sys sys' : System Act Out Tape) (sec sec' : Tape → Sec)
    (Good : List Act → Prop)
    (h : ∀ as, Good as → ∃ φ : Tape ≃ Tape, ∀ t, replay sys t as = replay sys' (φ t) as ∧ sec t = sec' (φ t))
    (env : Env Act Out) (n : ℕ) (W : List (Act × Out) → Sec → Prop) (hW : ∀ v σ, W v σ → Good (v.map Prod.fst)) :
    joint sys sec env n W = joint sys' sec' env n W := by
  unfold joint
  congr 2
  apply Nat.card_congr
  choose φ hφ using h
  have key : ∀ v (hv : Good (v.map Prod.fst)) t, view sys env t n = v ↔ view sys' env (φ _ hv t) n = v := by
    intro v hv t
    rw [view_eq_iff, view_eq_iff, (hφ _ hv t).1]
  refine
    { toFun := fun t => ⟨φ _ (hW _ _ t.2) t.1, by
        rw [(key _ (hW _ _ t.2) t.1).mp rfl, ← (hφ _ (hW _ _ t.2) t.1).2]; exact t.2⟩
      invFun := fun u => ⟨(φ _ (hW _ _ u.2)).symm u.1, by
        rw [(key _ (hW _ _ u.2) _).mpr (by rw [Equiv.apply_symm_apply]), (hφ _ (hW _ _ u.2) _).2,
          Equiv.apply_symm_apply]; exact u.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨t, ht⟩
    have e := (key _ (hW _ _ ht) t).mp rfl
    apply Subtype.ext
    simp only
    have : ∀ v (hv : Good (v.map Prod.fst)), v = view sys env t n →
        (φ _ hv).symm (φ _ (hW _ _ ht) t) = t := by
      rintro v hv rfl; simp
    exact this _ _ e
  · rintro ⟨u, hu⟩
    have e := (key _ (hW _ _ hu) ((φ _ (hW _ _ hu)).symm u)).mpr (by rw [Equiv.apply_symm_apply])
    apply Subtype.ext
    simp only
    have : ∀ v (hv : Good (v.map Prod.fst)), v = view sys' env u n →
        φ _ hv ((φ _ (hW _ _ hu)).symm u) = u := by
      rintro v hv rfl; simp
    exact this _ _ e

variable {N : ℕ} {V U L R A B Y Γ : Type} [Fintype V] [Fintype U] [DecidableEq L] [CommRing R] [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup Y] [Module R Y] [AddCommGroup Γ]
  (P : Program N V U L R A B Y Γ)

theorem extract_share (s : V → A) (c : V → B) (i : Fin N) :
    P.extract (P.share s c i) = P.share (P.extract s) (P.extract c) i := by
  funext u
  show form (P.matrix u) (fun v => P.plain i (s v) + P.noise i (c v)) = _
  rw [form_add, form_map, form_map]; rfl

theorem extract_add {M : Type} [AddCommGroup M] [Module R M] (y e : V → M) :
    P.extract (fun v => y v + e v) = fun u => P.extract y u + P.extract e u := funext fun _ => form_add _ _ _

theorem extract_sub {M : Type} [AddCommGroup M] [Module R M] (y e : V → M) :
    P.extract (fun v => y v - e v) = fun u => P.extract y u - P.extract e u := funext fun _ => form_sub _ _ _

theorem extract_map {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M')
    (y : V → M) : P.extract (fun v => φ (y v)) = fun u => φ (P.extract y u) := funext fun _ => form_map _ _ _

theorem extract_reach {C : Finset (Fin N)} (hC : P.Small C) (e : U → A) :
    P.extract (fun v => form (P.reach C v) e) = e := by
  funext u
  simp only [Program.extract, form, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, P.matrix_reach C hC]
  simp

theorem reach_zero {C : Finset (Fin N)} {v : V} (h : P.dealer v ∈ C) (e : U → A) : form (P.reach C v) e = 0 := by
  simp [form, P.reach_outside C v h]

variable (σ start : U → A)

theorem dummy_corrupt (as : List (Act N U L R)) :
    (dummy P start (leaks P.toProgram σ as)).corrupt = corrupted as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | list a d => by_cases h : Fresh (opened as) a d <;> simp [leaks, leak, h, dummy, corrupted, ih]
    | send i ℓ => simp [leaks, leak, dummy, corrupted, ih]
    | corrupt i => simp [leaks, leak, dummy, corrupted, ih]

theorem dummy_form (as : List (Act N U L R)) (hC : P.Small (corrupted as)) :
    ∀ b ∈ opened as, form b (start + P.extract (dummy P start (leaks P.toProgram σ as)).secret) = form b σ := by
  induction as with
  | nil => simp [opened]
  | cons a as ih =>
    have hC' : P.Small (corrupted as) := P.small_of_subset _ _ corrupted_tail hC
    have ih := ih hC'
    cases a with
    | list a d =>
      by_cases h : Fresh (opened as) a d
      · intro b hb
        have e : form b (start + P.extract (dummy P start (leaks P.toProgram σ (.list a d :: as))).secret) =
            form b (start + P.extract (dummy P start (leaks P.toProgram σ as)).secret) +
              form b d • (form a σ - form a (start + P.extract (dummy P start (leaks P.toProgram σ as)).secret)) := by
          rw [← form_smul, ← form_add]
          simp only [leaks, leak, h, if_true, dummy, dummy_corrupt]
          congr 1
          rw [extract_add, extract_reach P hC']
          funext w; simp only [Pi.add_apply]; abel
        simp only [opened, h, if_true, List.mem_cons] at hb
        rcases hb with rfl | hb
        · rw [e, smul_sub, form_reach h.1, form_reach h.1]; abel
        · rw [e, h.2 b hb, ih b hb]; simp
      · simpa [leaks, leak, h, dummy, opened] using ih
    | send i ℓ => simpa [leaks, leak, dummy, opened] using ih
    | corrupt i => simpa [leaks, leak, dummy, opened] using ih

theorem patched_list (s : V → A) (c : V → B) (as : List (Act N U L R)) (a d : U → R) (h : Fresh (opened as) a d) :
    ∃ gap : A, patched P s c (leaks P.toProgram σ (.list a d :: as)) =
      (fun v => (patched P s c (leaks P.toProgram σ as)).1 v + form (P.reach (corrupted as) v) fun u => d u • gap,
        fun v => (patched P s c (leaks P.toProgram σ as)).2 v +
          P.cancel (corrupted as) (form (P.reach (corrupted as) v) fun u => d u • gap)) := by
  refine ⟨form a σ - form a (P.extract s + P.extract (dummy P (P.extract s) (leaks P.toProgram σ as)).secret), ?_⟩
  simp only [patched, leaks, leak, h, if_true, dummy, dummy_corrupt, Prod.mk.injEq]
  constructor <;> (funext v; simp only [Pi.add_apply]; abel)

/-- The dummy dealing meets the real one at corrupt parties and on opened forms. -/
structure Meets (s s' : V → A) (c c' : V → B) (as : List (Act N U L R)) : Prop where
  at_corrupt : ∀ i ∈ corrupted as, shown P s' c' (leaks P.toProgram (P.extract s) as) i = P.share s c i
  own_corrupt : ∀ i ∈ corrupted as, own P (patched P s' c' (leaks P.toProgram (P.extract s) as)).1
    (patched P s' c' (leaks P.toProgram (P.extract s) as)).2 i = own P s c i
  on_opened : ∀ b ∈ opened as, ∀ i, form b (P.extract (shown P s' c' (leaks P.toProgram (P.extract s) as) i)) =
    form b (P.extract (P.share s c i))

variable {s s' : V → A} {c c' : V → B}

theorem Meets.tail {a : Act N U L R} {as : List (Act N U L R)}
    (hC : P.Small (corrupted as)) (h : Meets P s s' c c' (a :: as)) : Meets P s s' c c' as := by
  cases a with
  | list a d =>
    by_cases hf : Fresh (opened as) a d
    · obtain ⟨gap, e⟩ := patched_list P (P.extract s) s' c' as a d hf
      have e' : ∀ i, shown P s' c' (leaks P.toProgram (P.extract s) (.list a d :: as)) i = fun v =>
          shown P s' c' (leaks P.toProgram (P.extract s) as) i v +
            P.bump (corrupted as) i (form (P.reach (corrupted as) v) fun u => d u • gap) := by
        intro i
        simp only [shown, e]
        exact Sharing.share_move _ _ _ _ _ _
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun b hb i => ?_⟩
      · rw [← h.at_corrupt i (by simpa [corrupted] using hi), e']; simp [P.bump_at hC hi]
      · rw [← h.own_corrupt i (by simpa [corrupted] using hi), e]
        funext v
        simp only [own]
        split
        · rename_i hv
          simp [reach_zero P (C := corrupted as) (v := v) (hv ▸ hi)]
        · rfl
      · rw [← h.on_opened b (by simp [opened, hf, hb]) i, e', extract_add, extract_map, extract_reach P hC, form_add,
          form_map, form_smul, hf.2 b hb]
        simp
    · have e : patched P s' c' (leaks P.toProgram (P.extract s) (.list a d :: as)) =
          patched P s' c' (leaks P.toProgram (P.extract s) as) := by
        simp [patched, leaks, leak, hf, dummy]
      exact ⟨fun i hi => by rw [← h.at_corrupt i (by simpa [corrupted] using hi)]; simp only [shown, e],
        fun i hi => by rw [← h.own_corrupt i (by simpa [corrupted] using hi), e],
        fun b hb i => by rw [← h.on_opened b (by simpa [opened, hf] using hb)]; simp only [shown, e]⟩
  | send j ℓ => exact ⟨fun i hi => h.at_corrupt i hi, fun i hi => h.own_corrupt i hi, fun b hb i => h.on_opened b hb i⟩
  | corrupt j => exact ⟨fun i hi => h.at_corrupt i (mem_insert_of_mem hi),
      fun i hi => h.own_corrupt i (mem_insert_of_mem hi), fun b hb i => h.on_opened b hb i⟩

/-- The change of dealt secrets between the real and the patched dummy dealing at the end of a list of acts. -/
noncomputable def gapOf (as : List (Act N U L R)) (start σ : U → A) : V → A := fun v =>
  form (P.reach (corrupted as) v) (start - σ + P.extract (dummy P start (leaks P.toProgram σ as)).secret)

theorem extract_gapOf (as : List (Act N U L R)) (hC : P.Small (corrupted as)) :
    P.extract (gapOf P as start σ) = start - σ + P.extract (dummy P start (leaks P.toProgram σ as)).secret :=
  extract_reach P hC _

theorem extract_there (as : List (Act N U L R)) (hC : P.Small (corrupted as)) (s : V → A) (j : U → A) :
    P.extract (fun v => s v - (dummy P j (leaks P.toProgram (P.extract s) as)).secret v + gapOf P as j (P.extract s) v) =
      j := by
  rw [extract_add, extract_sub, extract_gapOf P _ _ as hC]
  funext u; simp only [Pi.add_apply, Pi.sub_apply]; abel

/-- The bijection on secrets for a fixed list of acts. -/
noncomputable def swap (as : List (Act N U L R)) (hC : P.Small (corrupted as)) :
    (V → A) × (U → A) ≃ (V → A) × (U → A) where
  toFun t := (fun v => t.1 v - (dummy P t.2 (leaks P.toProgram (P.extract t.1) as)).secret v +
    gapOf P as t.2 (P.extract t.1) v, P.extract t.1)
  invFun t := (fun v => t.1 v + (dummy P (P.extract t.1) (leaks P.toProgram t.2 as)).secret v -
    gapOf P as (P.extract t.1) t.2 v, P.extract t.1)
  left_inv := by
    rintro ⟨s, j⟩
    simp only [extract_there P as hC, Prod.mk.injEq, and_true]
    funext v; abel
  right_inv := by
    rintro ⟨s, j⟩
    have e : P.extract (fun v => s v + (dummy P (P.extract s) (leaks P.toProgram j as)).secret v -
        gapOf P as (P.extract s) j v) = j := by
      rw [extract_sub, extract_add, extract_gapOf P _ _ as hC]
      funext u; simp only [Pi.add_apply, Pi.sub_apply]; abel
    simp only [e, Prod.mk.injEq, and_true]
    funext v; abel

theorem meets_end (as : List (Act N U L R)) (hC : P.Small (corrupted as)) (t : (V → A) × (U → A)) :
    ∃ k : V → B, ∀ c, Meets P t.1 (swap P as hC t).1 c (c + k) as := by
  obtain ⟨s, j⟩ := t
  have ej : P.extract (swap P as hC (s, j)).1 = j := extract_there P as hC s j
  set D := dummy P j (leaks P.toProgram (P.extract s) as) with hD
  set g := gapOf P as j (P.extract s) with hg
  refine ⟨fun v => P.cancel (corrupted as) (g v) - D.patch v, fun c => ?_⟩
  have e : patched P (swap P as hC (s, j)).1 (c + fun v => P.cancel (corrupted as) (g v) - D.patch v)
      (leaks P.toProgram (P.extract s) as) = (fun v => s v + g v, fun v => c v + P.cancel (corrupted as) (g v)) := by
    simp only [patched, ej, ← hD, Prod.mk.injEq]
    constructor
    · show (fun v => s v - D.secret v + g v) + D.secret = _
      funext v; simp only [Pi.add_apply]; abel
    · funext v; simp only [Pi.add_apply]; abel
  have e' : ∀ i, shown P (swap P as hC (s, j)).1 (c + fun v => P.cancel (corrupted as) (g v) - D.patch v)
      (leaks P.toProgram (P.extract s) as) i = fun v => P.share s c i v + P.bump (corrupted as) i (g v) := by
    intro i
    simp only [shown, e]
    exact Sharing.share_move _ _ _ _ _ _
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun b hb i => ?_⟩
  · rw [e']; simp [P.bump_at hC hi]
  · rw [e]
    funext v
    simp only [own]
    split
    · rename_i hv
      have : g v = 0 := reach_zero P (hv ▸ hi) _
      simp [this]
    · rfl
  · rw [e', extract_add, extract_map, form_add, form_map, hg, extract_gapOf P _ _ as hC]
    have := dummy_form P (P.extract s) j as hC b hb
    have z : form b (j - P.extract s + P.extract (dummy P j (leaks P.toProgram (P.extract s) as)).secret) = 0 := by
      have r : j - P.extract s + P.extract (dummy P j (leaks P.toProgram (P.extract s) as)).secret = fun u =>
          (j + P.extract (dummy P j (leaks P.toProgram (P.extract s) as)).secret) u - P.extract s u := by
        funext u; simp only [Pi.add_apply, Pi.sub_apply]; abel
      rw [r, form_sub, this, sub_self]
    rw [z]; simp

/-- The value that party `i` sends under `ℓ` in the real system. -/
abbrev val (s : V → A) (c : V → B) : L → Fin N → Γ := fun ℓ i => P.term ℓ i (P.extract (P.share s c i))

theorem book_total (as : List (Act N U L R)) (h : Meets P s s' c c' as) (ℓ : L)
    (hc : (ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)).Closed P.S ℓ) :
    (ZeroSum.book P.S (padActs (val P s c) as)).total P.S ℓ =
      honestPart P s' c' (leaks P.toProgram (P.extract s) as) ℓ (P.total ℓ (P.extract s)) := by
  simp only [ZeroSum.Book.total, honestPart, book_corrupt P.toProgram, dummy_corrupt]
  have e : ∑ j ∈ P.S ℓ ∩ corrupted as, P.term ℓ j (P.extract (shown P s' c' (leaks P.toProgram (P.extract s) as) j)) =
      ∑ j ∈ P.S ℓ ∩ corrupted as, val P s c ℓ j :=
    sum_congr rfl fun j hj => by rw [h.at_corrupt j (mem_inter.mp hj).2]
  have a : ∑ j ∈ P.S ℓ, val P s c ℓ j = P.total ℓ (P.extract s) := by
    rw [← P.adds ℓ (P.extract s) (P.extract c)]
    exact sum_congr rfl fun j _ => by rw [← extract_share]
  rw [e, ← a, ← sum_sdiff (inter_subset_left (s₁ := P.S ℓ) (s₂ := corrupted as)), sdiff_inter_self_left,
    add_sub_cancel_right]
  refine sum_congr rfl fun j hj => ?_
  rw [book_sent P.toProgram, if_pos (hc j (by rw [book_corrupt P.toProgram]; exact hj))]; rfl

theorem padLeak_send (as : List (Act N U L R)) (i : Fin N) (ℓ : L) (h : Meets P s s' c c' (.send i ℓ :: as)) :
    padLeak P s' c' (leaks P.toProgram (P.extract s) as) (leak P.toProgram (P.extract s) as (.send i ℓ)) =
      ZeroSum.leak P.S 0 (padActs (val P s c) as) (.send i ℓ (val P s c ℓ i)) := by
  have hc := book_closed P.toProgram (val P s c) (.send i ℓ :: as) ℓ
  have ht := book_total P (.send i ℓ :: as) h ℓ
  simp only [padActs, ZeroSum.book, Pi.zero_apply] at hc ht
  simp only [leak, padLeak, ZeroSum.leak, book_maySend P.toProgram (val P s c), hc]
  split
  · split
    · rename_i h2
      rw [ht h2]; simp only [Option.map_some, Pi.zero_apply, add_zero]; rfl
    · rfl
  · rfl

theorem padLeak_corrupt (as : List (Act N U L R)) (i : Fin N) (h : Meets P s s' c c' (.corrupt i :: as)) :
    padLeak P s' c' (leaks P.toProgram (P.extract s) as) (leak P.toProgram (P.extract s) as (.corrupt i)) =
      ZeroSum.leak P.S 0 (padActs (val P s c) as) (.corrupt i) := by
  have hs : shown P s' c' (leaks P.toProgram (P.extract s) as) i = P.share s c i :=
    h.at_corrupt i (mem_insert_self _ _)
  simp only [leak, padLeak, ZeroSum.leak, book_corrupt P.toProgram]
  by_cases hi : i ∈ corrupted as
  · simp [hi]
  · simp only [hi, not_false_eq_true, if_true, if_false]
    congr 1
    · funext ℓ
      have hc := book_closed P.toProgram (val P s c) (.corrupt i :: as) ℓ
      have ht := book_total P (.corrupt i :: as) h ℓ
      simp only [padActs, ZeroSum.book] at hc ht
      simp only [book_maySend P.toProgram (val P s c), hc]
      split
      · rename_i h2
        rw [ht h2.2]; simp only [Option.map_some, Pi.zero_apply, add_zero]; rfl
      · rfl
    · funext ℓ
      rw [book_sent P.toProgram (val P s c), hs]

theorem padLeaks_eq (as : List (Act N U L R)) (hC : P.Small (corrupted as)) (h : Meets P s s' c c' as) :
    padLeaks P s' c' (leaks P.toProgram (P.extract s) as) = ZeroSum.leaks P.S 0 (padActs (val P s c) as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hC' : P.Small (corrupted as) := P.small_of_subset _ _ corrupted_tail hC
    have ih := ih hC' (h.tail P hC')
    cases a with
    | list a d => by_cases hf : Fresh (opened as) a d <;> simpa [leaks, leak, hf, padLeaks, padActs] using ih
    | send i ℓ =>
      have := padLeak_send P as i ℓ h
      simp only [padActs, ZeroSum.leaks, ← this, ← ih]; rfl
    | corrupt i =>
      have := padLeak_corrupt P as i h
      simp only [padActs, ZeroSum.leaks, ← this, ← ih]; rfl

theorem replay_eq (j : U → A) (t t' : ZeroSum.Tape N L Γ) (as : List (Act N U L R))
    (hC : P.Small (corrupted as)) (h : Meets P s s' c c' as)
    (hp : replay (ZeroSum.real P.S 0) t (padActs (val P s c) as) =
      replay (ZeroSum.ideal P.S 0) t' (padActs (val P s c) as)) :
    replay (real P) ((s, j), c, t) as = replay (ideal P) ((s', P.extract s), c', t') as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hC' : P.Small (corrupted as) := P.small_of_subset _ _ corrupted_tail hC
    have h' := h.tail P hC'
    have hl := padLeaks_eq P as hC' h'
    cases a with
    | list a d =>
      simp only [replay, ih hC' h' hp]
      congr 2
      by_cases hf : Fresh (opened as) a d
      · have e := fun i => h.on_opened a (by simp [opened, hf]) i
        simp only [leaks, leak, hf, if_true] at e
        simp only [real, ideal, leak, hf, if_true, simulator, e]
      · simp [real, ideal, leak, hf, simulator]
    | send i ℓ =>
      simp only [padActs, replay, List.cons.injEq, Prod.mk.injEq, true_and] at hp
      simp only [replay, ih hC' h' hp.2]
      congr 2
      have := padLeak_send P as i ℓ h
      show Out.padded _ = Out.padded (ZeroSum.simulator P.S _
        (padLeak P s' c' _ (leak P.toProgram (P.extract s) as (.send i ℓ))) t')
      rw [this, hl]; exact congrArg _ hp.1
    | corrupt i =>
      simp only [padActs, replay, List.cons.injEq, Prod.mk.injEq, true_and] at hp
      simp only [replay, ih hC' h' hp.2]
      congr 2
      have := padLeak_corrupt P as i h
      have hs : shown P s' c' (leaks P.toProgram (P.extract s) as) i = P.share s c i :=
        h.at_corrupt i (mem_insert_self _ _)
      have ho : own P (patched P s' c' (leaks P.toProgram (P.extract s) as)).1
          (patched P s' c' (leaks P.toProgram (P.extract s) as)).2 i = own P s c i :=
        h.own_corrupt i (mem_insert_self _ _)
      show Out.history _ _ _ = Out.history (shown P s' c' (leaks P.toProgram (P.extract s) as) i)
        (own P (patched P s' c' (leaks P.toProgram (P.extract s) as)).1
          (patched P s' c' (leaks P.toProgram (P.extract s) as)).2 i)
        (ZeroSum.simulator P.S _ (padLeak P s' c' _ (leak P.toProgram (P.extract s) as (.corrupt i))) t')
      rw [this, hl, hs, ho]; exact congrArg _ hp.1

theorem claim : Claim := by
  intro N V U L R A B Y Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P env n W hW
  refine joint_eq _ _ _ _ (fun as => P.Small (corrupted as) ∧ ∀ ℓ, ∃ j ∈ P.S ℓ, j ∉ corrupted as)
    (fun as hA => ?_) env n W hW
  choose k hk using meets_end P as hA.1
  have hφ : ∀ (s : V → A) (c : V → B), ∃ φ : ZeroSum.Tape N L Γ ≃ ZeroSum.Tape N L Γ, ∀ t,
      replay (ZeroSum.real P.S 0) t (padActs (val P s c) as) =
        replay (ZeroSum.ideal P.S 0) (φ t) (padActs (val P s c) as) := fun s c =>
    ZeroSum.shift P.S 0 0 _ (fun ℓ => by rw [book_corrupt P.toProgram]; exact hA.2 ℓ) (by simp) (by simp)
  choose φ hφ using hφ
  exact ⟨Equiv.prodShear (swap P as hA.1) fun t => Equiv.prodShear (Equiv.addRight (k t)) (φ t.1), fun t =>
    ⟨replay_eq P t.1.2 t.2.2 (φ t.1.1 t.2.1 t.2.2) as hA.1 (hk t.1 t.2.1) (hφ t.1.1 t.2.1 t.2.2), rfl⟩⟩

end Adaptive.Dealt
