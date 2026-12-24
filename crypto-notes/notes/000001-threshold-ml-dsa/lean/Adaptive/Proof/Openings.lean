import Adaptive.Statement.Openings
import Adaptive.Proof.ZeroSum

set_option linter.unusedSectionVars false

namespace Adaptive.Openings

open Finset Classical

variable {N : ℕ} {V L R A B Y Γ : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Γ]

/-- What a change of a secret, with its cancelling coins, adds to the share of party `i`. -/
def Sharing.bump (D : Sharing N R A B Y) (C : Finset (Fin N)) (i : Fin N) : A →ₗ[R] Y :=
  D.plain i + (D.noise i).comp (D.cancel C)

theorem Sharing.bump_at (D : Sharing N R A B Y) {C : Finset (Fin N)} (hC : D.Small C) {i : Fin N} (hi : i ∈ C) (e : A) :
    D.bump C i e = 0 := D.cancels C hC i hi e

theorem Sharing.share_move (D : Sharing N R A B Y) (C : Finset (Fin N)) (σ e : V → A) (c : V → B) (i : Fin N) :
    D.share (fun v => σ v + e v) (fun v => c v + D.cancel C (e v)) i = fun v => D.share σ c i v + D.bump C i (e v) := by
  funext v
  simp only [Sharing.share, Sharing.bump, map_add, LinearMap.add_apply, LinearMap.comp_apply]
  abel

variable [Fintype V] [DecidableEq L]

theorem form_add {M : Type} [AddCommGroup M] [Module R M] (a : V → R) (u e : V → M) :
    form a (fun v => u v + e v) = form a u + form a e := by
  simp only [form, smul_add, sum_add_distrib]

theorem form_sub {M : Type} [AddCommGroup M] [Module R M] (a : V → R) (u e : V → M) :
    form a (fun v => u v - e v) = form a u - form a e := by
  simp only [form, smul_sub, sum_sub_distrib]

theorem form_smul {M : Type} [AddCommGroup M] [Module R M] (a d : V → R) (g : M) :
    form a (fun v => d v • g) = form a d • g := by
  simp only [form, smul_smul, sum_smul, smul_eq_mul]

theorem form_map {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M')
    (a : V → R) (u : V → M) : form a (fun v => φ (u v)) = φ (form a u) := by
  simp only [form, map_sum, map_smul]

theorem form_reach {M : Type} [AddCommGroup M] [Module R M] {a d : V → R} (h : ∀ v, form a d * a v = a v) (u : V → M) :
    form a d • form a u = form a u := by
  conv_lhs => rw [show form a u = ∑ v, a v • u v from rfl, smul_sum]
  simp only [smul_smul, h]; rfl

variable (P : Program N V L R A B Y Γ) (σ : V → A)

theorem corrupted_tail {a : Act N V L R} {as : List (Act N V L R)} : corrupted as ⊆ corrupted (a :: as) := by
  cases a <;> simp [corrupted]

theorem dummy_corrupt (as : List (Act N V L R)) : (dummy P.toSharing (leaks P σ as)).corrupt = corrupted as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | list a d => by_cases h : Fresh (opened as) a d <;> simp [leaks, leak, h, dummy, corrupted, ih]
    | send i ℓ => simp [leaks, leak, dummy, corrupted, ih]
    | corrupt i => simp [leaks, leak, dummy, corrupted, ih]

theorem dummy_form (as : List (Act N V L R)) :
    ∀ b ∈ opened as, form b (dummy P.toSharing (leaks P σ as)).secret = form b σ := by
  induction as with
  | nil => simp [opened]
  | cons a as ih =>
    cases a with
    | list a d =>
      by_cases h : Fresh (opened as) a d
      · intro b hb
        have e : form b (dummy P.toSharing (leaks P σ (.list a d :: as))).secret =
            form b (dummy P.toSharing (leaks P σ as)).secret +
              form b d • (form a σ - form a (dummy P.toSharing (leaks P σ as)).secret) := by
          rw [← form_smul, ← form_add]
          simp only [leaks, leak, h, if_true, dummy]
        simp only [opened, h, if_true, List.mem_cons] at hb
        rcases hb with rfl | hb
        · rw [e, smul_sub, form_reach h.1, form_reach h.1]; abel
        · rw [e, h.2 b hb, ih b hb]; simp
      · simpa [leaks, leak, h, dummy, opened] using ih
    | send i ℓ => simpa [leaks, leak, dummy, opened] using ih
    | corrupt i => simpa [leaks, leak, dummy, opened] using ih

theorem shown_list (c : V → B) (as : List (Act N V L R)) (a d : V → R) (h : Fresh (opened as) a d) (i : Fin N) :
    ∃ gap : A, shown P.toSharing c (leaks P σ (.list a d :: as)) i =
      fun v => shown P.toSharing c (leaks P σ as) i v + P.bump (corrupted as) i (d v • gap) := by
  refine ⟨form a σ - form a (dummy P.toSharing (leaks P σ as)).secret, ?_⟩
  simp only [shown]
  rw [← Sharing.share_move]
  simp only [leaks, leak, h, if_true, dummy, dummy_corrupt]
  congr 1
  funext v
  simp only [Pi.add_apply]; abel

/-- The dummy sharing on `c'` meets the real sharing on `c` at corrupt parties and on opened forms. -/
structure Meets (c c' : V → B) (as : List (Act N V L R)) : Prop where
  at_corrupt : ∀ i ∈ corrupted as, shown P.toSharing c' (leaks P σ as) i = P.share σ c i
  on_opened : ∀ b ∈ opened as, ∀ i, form b (shown P.toSharing c' (leaks P σ as) i) = form b (P.share σ c i)

theorem Meets.tail {c c' : V → B} {a : Act N V L R} {as : List (Act N V L R)}
    (hC : P.Small (corrupted as)) (h : Meets P σ c c' (a :: as)) : Meets P σ c c' as := by
  cases a with
  | list a d =>
    by_cases hf : Fresh (opened as) a d
    · refine ⟨fun i hi => ?_, fun b hb i => ?_⟩
      · obtain ⟨gap, e⟩ := shown_list P σ c' as a d hf i
        rw [← h.at_corrupt i (by simpa [corrupted] using hi), e]
        simp [P.bump_at hC hi]
      · obtain ⟨gap, e⟩ := shown_list P σ c' as a d hf i
        rw [← h.on_opened b (by simp [opened, hf, hb]) i, e, form_add, form_map, form_smul, hf.2 b hb]
        simp
    · have e : ∀ i, shown P.toSharing c' (leaks P σ (.list a d :: as)) i = shown P.toSharing c' (leaks P σ as) i := by
        intro i; simp [shown, leaks, leak, hf, dummy]
      exact ⟨fun i hi => by rw [← e, h.at_corrupt i (by simpa [corrupted] using hi)],
        fun b hb i => by rw [← e, h.on_opened b (by simpa [opened, hf] using hb)]⟩
  | send j ℓ => exact ⟨fun i hi => h.at_corrupt i hi, fun b hb i => h.on_opened b hb i⟩
  | corrupt j => exact ⟨fun i hi => h.at_corrupt i (mem_insert_of_mem hi), fun b hb i => h.on_opened b hb i⟩

/-- One translation of the coins makes the two sharings meet at the end of a fixed list of acts. -/
theorem meets_end (as : List (Act N V L R)) (hC : P.Small (corrupted as)) :
    ∃ k : V → B, ∀ c, Meets P σ c (c + k) as := by
  set s := dummy P.toSharing (leaks P σ as) with hs
  refine ⟨fun v => P.cancel (corrupted as) (s.secret v - σ v) - s.patch v, fun c => ?_⟩
  have e : ∀ i, shown P.toSharing (c + fun v => P.cancel (corrupted as) (s.secret v - σ v) - s.patch v)
      (leaks P σ as) i = fun v => P.share σ c i v + P.bump (corrupted as) i (s.secret v - σ v) := by
    intro i
    rw [← Sharing.share_move]
    simp only [shown, ← hs]
    congr 1
    · funext v; abel
    · funext v; simp only [Pi.add_apply]; abel
  refine ⟨fun i hi => ?_, fun b hb i => ?_⟩
  · rw [e]; simp [P.bump_at hC hi]
  · rw [e, form_add, form_map, form_sub, hs, dummy_form P σ as b hb]; simp

theorem book_corrupt (val : L → Fin N → Γ) (as : List (Act N V L R)) :
    (ZeroSum.book P.S (padActs val as)).corrupt = corrupted as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | list a d => exact ih
    | send i ℓ => simp only [padActs, ZeroSum.book, ZeroSum.Book.step, corrupted]; split <;> exact ih
    | corrupt i => simp only [padActs, ZeroSum.book, ZeroSum.Book.step, corrupted, ih]

theorem book_sent (val : L → Fin N → Γ) (as : List (Act N V L R)) (ℓ : L) (i : Fin N) :
    (ZeroSum.book P.S (padActs val as)).sent ℓ i =
      if ((ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)).sent ℓ i).isSome then some (val ℓ i) else none := by
  induction as generalizing ℓ i with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | list a d => exact ih ℓ i
    | send j ℓ' =>
      have hm : (ZeroSum.book P.S (padActs val as)).MaySend P.S j ℓ' ↔
          (ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)).MaySend P.S j ℓ' := by
        simp only [ZeroSum.Book.MaySend, book_corrupt, ih ℓ' j]
        split <;> simp_all
      simp only [padActs, ZeroSum.book, ZeroSum.Book.step]
      by_cases h : (ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)).MaySend P.S j ℓ'
      · rw [if_pos h, if_pos (hm.mpr h)]
        by_cases e : ℓ = ℓ' ∧ i = j
        · obtain ⟨rfl, rfl⟩ := e; simp
        · simp only [e, if_false]; exact ih ℓ i
      · rw [if_neg h, if_neg (fun e => h (hm.mp e))]; exact ih ℓ i
    | corrupt j => exact ih ℓ i

theorem book_isSome (val : L → Fin N → Γ) (as : List (Act N V L R)) (ℓ : L) (i : Fin N) :
    ((ZeroSum.book P.S (padActs val as)).sent ℓ i).isSome =
      ((ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)).sent ℓ i).isSome := by
  rw [book_sent]; split <;> simp_all

theorem book_maySend (val : L → Fin N → Γ) (as : List (Act N V L R)) (i : Fin N) (ℓ : L) :
    (ZeroSum.book P.S (padActs val as)).MaySend P.S i ℓ ↔
      (ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)).MaySend P.S i ℓ := by
  simp only [ZeroSum.Book.MaySend, book_corrupt, book_isSome P val]

theorem book_closed (val : L → Fin N → Γ) (as : List (Act N V L R)) (ℓ : L) :
    (ZeroSum.book P.S (padActs val as)).Closed P.S ℓ ↔
      (ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)).Closed P.S ℓ := by
  simp only [ZeroSum.Book.Closed, book_corrupt, book_isSome P val]

/-- The sum of a closed label is the total less the terms of the corrupt parties. -/
theorem book_total {c c' : V → B} (as : List (Act N V L R)) (h : Meets P σ c c' as) (ℓ : L)
    (hc : (ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)).Closed P.S ℓ) :
    (ZeroSum.book P.S (padActs (fun ℓ i => P.term ℓ i (P.share σ c i)) as)).total P.S ℓ =
      honestPart P c' (leaks P σ as) ℓ (P.total ℓ σ) := by
  simp only [ZeroSum.Book.total, honestPart, book_corrupt, dummy_corrupt]
  have e : ∑ j ∈ P.S ℓ ∩ corrupted as, P.term ℓ j (shown P.toSharing c' (leaks P σ as) j) =
      ∑ j ∈ P.S ℓ ∩ corrupted as, P.term ℓ j (P.share σ c j) :=
    sum_congr rfl fun j hj => by rw [h.at_corrupt j (mem_inter.mp hj).2]
  rw [e, ← P.adds ℓ σ c, ← sum_sdiff (inter_subset_left (s₁ := P.S ℓ) (s₂ := corrupted as)), sdiff_inter_self_left,
    add_sub_cancel_right]
  refine sum_congr rfl fun j hj => ?_
  rw [book_sent, if_pos (hc j (by rw [book_corrupt]; exact hj))]; rfl

theorem padLeak_send {c c' : V → B} (as : List (Act N V L R)) (i : Fin N) (ℓ : L)
    (h : Meets P σ c c' (.send i ℓ :: as)) :
    padLeak P c' (leaks P σ as) (leak P σ as (.send i ℓ)) =
      ZeroSum.leak P.S 0 (padActs (fun ℓ i => P.term ℓ i (P.share σ c i)) as)
        (.send i ℓ (P.term ℓ i (P.share σ c i))) := by
  have hc := book_closed P (fun ℓ i => P.term ℓ i (P.share σ c i)) (.send i ℓ :: as) ℓ
  have ht := book_total P σ (.send i ℓ :: as) h ℓ
  simp only [padActs, ZeroSum.book, Pi.zero_apply] at hc ht
  simp only [leak, padLeak, ZeroSum.leak, book_maySend P (fun ℓ i => P.term ℓ i (P.share σ c i)), hc]
  split
  · split
    · rename_i h2
      rw [ht h2]; simp only [Option.map_some, Pi.zero_apply, add_zero]; rfl
    · rfl
  · rfl

theorem padLeak_corrupt {c c' : V → B} (as : List (Act N V L R)) (i : Fin N)
    (h : Meets P σ c c' (.corrupt i :: as)) :
    padLeak P c' (leaks P σ as) (leak P σ as (.corrupt i)) =
      ZeroSum.leak P.S 0 (padActs (fun ℓ i => P.term ℓ i (P.share σ c i)) as) (.corrupt i) := by
  have hs : shown P.toSharing c' (leaks P σ as) i = P.share σ c i := h.at_corrupt i (mem_insert_self _ _)
  simp only [leak, padLeak, ZeroSum.leak, book_corrupt]
  by_cases hi : i ∈ corrupted as
  · simp [hi]
  · simp only [hi, not_false_eq_true, if_true, if_false]
    congr 1
    · funext ℓ
      have hc := book_closed P (fun ℓ i => P.term ℓ i (P.share σ c i)) (.corrupt i :: as) ℓ
      have ht := book_total P σ (.corrupt i :: as) h ℓ
      simp only [padActs, ZeroSum.book] at hc ht
      simp only [book_maySend P (fun ℓ i => P.term ℓ i (P.share σ c i)), hc]
      split
      · rename_i h2
        rw [ht h2.2]; simp only [Option.map_some, Pi.zero_apply, add_zero]; rfl
      · rfl
    · funext ℓ
      rw [book_sent P (fun ℓ i => P.term ℓ i (P.share σ c i)), hs]

theorem padLeaks_eq {c c' : V → B} (as : List (Act N V L R)) (hC : P.Small (corrupted as))
    (h : Meets P σ c c' as) :
    padLeaks P c' (leaks P σ as) =
      ZeroSum.leaks P.S 0 (padActs (fun ℓ i => P.term ℓ i (P.share σ c i)) as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hC' : P.Small (corrupted as) := P.small_of_subset _ _ corrupted_tail hC
    have ih := ih hC' (h.tail P σ hC')
    cases a with
    | list a d => by_cases hf : Fresh (opened as) a d <;> simpa [leaks, leak, hf, padLeaks, padActs] using ih
    | send i ℓ =>
      have := padLeak_send P σ as i ℓ h
      simp only [padActs, ZeroSum.leaks, ← this, ← ih]; rfl
    | corrupt i =>
      have := padLeak_corrupt P σ as i h
      simp only [padActs, ZeroSum.leaks, ← this, ← ih]; rfl

theorem replay_eq {c c' : V → B} (t t' : ZeroSum.Tape N L Γ) (as : List (Act N V L R))
    (hC : P.Small (corrupted as)) (h : Meets P σ c c' as)
    (hp : replay (ZeroSum.real P.S 0) t (padActs (fun ℓ i => P.term ℓ i (P.share σ c i)) as) =
      replay (ZeroSum.ideal P.S 0) t' (padActs (fun ℓ i => P.term ℓ i (P.share σ c i)) as)) :
    replay (real P σ) (c, t) as = replay (ideal P σ) (c', t') as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hC' : P.Small (corrupted as) := P.small_of_subset _ _ corrupted_tail hC
    have h' := h.tail P σ hC'
    have hl := padLeaks_eq P σ as hC' h'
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
      have := padLeak_send P σ as i ℓ h
      show Out.padded _ = Out.padded (ZeroSum.simulator P.S _ (padLeak P c' _ (leak P σ as (.send i ℓ))) t')
      rw [this, hl]; exact congrArg _ hp.1
    | corrupt i =>
      simp only [padActs, replay, List.cons.injEq, Prod.mk.injEq, true_and] at hp
      simp only [replay, ih hC' h' hp.2]
      congr 2
      have := padLeak_corrupt P σ as i h
      have hs : shown P.toSharing c' (leaks P σ as) i = P.share σ c i := h.at_corrupt i (mem_insert_self _ _)
      show Out.state _ _ = Out.state (shown P.toSharing c' (leaks P σ as) i)
        (ZeroSum.simulator P.S _ (padLeak P c' _ (leak P σ as (.corrupt i))) t')
      rw [this, hl, hs]; exact congrArg _ hp.1

theorem claim : Claim := by
  intro N V L R A B Y Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P σ env n W hW
  refine chance_eq _ _ (fun as => P.Small (corrupted as) ∧ ∀ ℓ, ∃ j ∈ P.S ℓ, j ∉ corrupted as) rfl
    (fun as hA => ?_) env n W hW
  obtain ⟨k, hk⟩ := meets_end P σ as hA.1
  have hφ : ∀ c : V → B, ∃ φ : ZeroSum.Tape N L Γ ≃ ZeroSum.Tape N L Γ, ∀ t,
      replay (ZeroSum.real P.S 0) t (padActs (fun ℓ i => P.term ℓ i (P.share σ c i)) as) =
        replay (ZeroSum.ideal P.S 0) (φ t) (padActs (fun ℓ i => P.term ℓ i (P.share σ c i)) as) := fun c =>
    ZeroSum.shift P.S 0 0 _ (fun ℓ => by rw [book_corrupt]; exact hA.2 ℓ) (by simp) (by simp)
  choose φ hφ using hφ
  exact ⟨Equiv.prodShear (Equiv.addRight k) φ, fun t => replay_eq P σ t.2 (φ t.1 t.2) as hA.1 (hk t.1) (hφ t.1 t.2)⟩

end Adaptive.Openings
