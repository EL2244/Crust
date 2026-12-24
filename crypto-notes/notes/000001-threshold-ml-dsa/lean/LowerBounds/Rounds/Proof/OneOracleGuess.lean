import LowerBounds.Rounds.Proof.OneOracleGuessB
/-! The omitted query on the one oracle. The chance that a session of the family signs at a point that only the
coordinator queries in useful steps is at most the summed chances of the forgers with a guess, as `Signer.guess`
defines them, and a term for what a run on one table may read of a second, fresh message. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

/-- Five averages in another order. -/
theorem avg_reorder5 {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (g : A → B → C → D → E → ℝ) :
    (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g a b c d e) =
      avg fun d => avg fun a => avg fun c => avg fun e => avg fun b => g a b c d e := by
  let eq : D × A × C × E × B ≃ A × B × C × D × E :=
    { toFun := fun x => (x.2.1, x.2.2.2.2, x.2.2.1, x.1, x.2.2.2.1)
      invFun := fun x => (x.2.2.2.1, x.1, x.2.2.1, x.2.2.2.2, x.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have L : (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g a b c d e) =
      avg fun x : A × B × C × D × E => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by simp only [avg_prod]
  have R : (avg fun d => avg fun a => avg fun c => avg fun e => avg fun b => g a b c d e) =
      avg fun y : D × A × C × E × B => g y.2.1 y.2.2.2.2 y.2.2.1 y.1 y.2.2.2.1 := by simp only [avg_prod]
  rw [L, R, ← avg_equiv eq]
  rfl

namespace Signer
variable {n ℓ nb : ℕ} {Ω St Msg : Type} [Inhabited St] (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound)
  (c₀ : Chal) (D : ℕ) (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb)
include hℓ hnb

/-- For one guess and one point, the family's event is at most as likely as the forger's win there. -/
theorem chain_tw [Fintype Ω] (t : ℕ) (w : W1) :
    (avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun μ' : Str 64 =>
      avg fun H : Str 64 → W1 → Str 48 => avg fun Fm : Str 64 → Str 64 => ind (S.Gtw X₀ b c₀ D t w ω Bk μ μ' H Fm)) ≤
      avg fun M : Str 64 => avg fun M' : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb =>
        ind (S.guessAt X₀ b c₀ D t w M M' ω O) := by
  calc _ ≤ avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun μ' : Str 64 =>
        avg fun H : Str 64 → W1 → Str 48 => avg fun M : Str 64 => avg fun M' : Str 64 =>
          ind (S.G2 X₀ b c₀ D t w ω Bk μ μ' H M M') :=
        avg_mono fun ω => avg_mono fun Bk => avg_mono fun μ => avg_mono fun μ' => avg_mono fun H =>
          S.step_named X₀ b c₀ D t w ω Bk μ μ' H
    _ = avg fun M : Str 64 => avg fun M' : Str 64 => avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb =>
        avg fun μ : Str 64 => avg fun μ' : Str 64 => avg fun H : Str 64 → W1 → Str 48 =>
          ind (S.G2 X₀ b c₀ D t w ω Bk μ μ' H M M') :=
        avg_front2 fun ω Bk μ μ' H M M' => ind (S.G2 X₀ b c₀ D t w ω Bk μ μ' H M M')
    _ ≤ avg fun M : Str 64 => avg fun M' : Str 64 => avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb =>
        avg fun μ : Str 64 => avg fun μ' : Str 64 => avg fun H : Str 64 → W1 → Str 48 =>
          ind (S.G3 X₀ b c₀ D t w ω Bk H μ μ' M M') :=
        avg_mono fun M => avg_mono fun M' => avg_mono fun ω => avg_mono fun Bk => avg_mono fun μ => avg_mono fun μ' =>
          S.step_xch X₀ b c₀ D hℓ hnb t w ω Bk μ μ' M M'
    _ = avg fun M : Str 64 => avg fun M' : Str 64 => avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb =>
        avg fun H : Str 64 → W1 → Str 48 => avg fun μ : Str 64 => avg fun μ' : Str 64 =>
          ind (S.G3 X₀ b c₀ D t w ω Bk H μ μ' M M') := by
        refine congrArg avg (funext fun M => congrArg avg (funext fun M' => congrArg avg (funext fun ω =>
          congrArg avg (funext fun Bk => ?_))))
        exact (avg_sink2 fun H μ μ' => ind (S.G3 X₀ b c₀ D t w ω Bk H μ μ' M M')).symm
    _ ≤ _ := avg_mono fun M => avg_mono fun M' => avg_mono fun ω => S.step_plant X₀ b c₀ D hℓ hnb t w ω M M'

omit hℓ hnb in
theorem guess_eq [Fintype Ω] (t : ℕ) : S.guess X₀ b D t =
    avg fun M : Str 64 => avg fun M' : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb =>
      ind (∃ σ, redirect (· ≠ S.coord) (points O (digest (shake X₀ O) ((S.setup ω).run O).1.1 M))
          (points O (digest (shake X₀ O) ((S.setup ω).run O).1.1 M')) t
          (onRow (digest (shake X₀ O) ((S.setup ω).run O).1.1 M) (points O)
            (expose O (S.session M (S.net.Useful D) ((S.setup ω).run O).1.2 D))) = some σ ∧
        M' ≠ M ∧ M' ∉ ((S.setup ω).run O).2 ∧ Accepts (shake X₀ O) b ((S.setup ω).run O).1.1 M' σ) := by
  simp only [guess, pr_eq, avg_prod]

omit hℓ hnb in
/-- The forger's signature lands at one point at most. -/
theorem sum_guessAt (t : ℕ) (M M' : Str 64) (ω : Ω) (O : Input ℓ → Answer nb) :
    ∑ w, ind (S.guessAt X₀ b c₀ D t w M M' ω O) ≤
      ind (∃ σ, redirect (· ≠ S.coord) (points O (digest (shake X₀ O) ((S.setup ω).run O).1.1 M))
          (points O (digest (shake X₀ O) ((S.setup ω).run O).1.1 M')) t
          (onRow (digest (shake X₀ O) ((S.setup ω).run O).1.1 M) (points O)
            (expose O (S.session M (S.net.Useful D) ((S.setup ω).run O).1.2 D))) = some σ ∧
        M' ≠ M ∧ M' ∉ ((S.setup ω).run O).2 ∧ Accepts (shake X₀ O) b ((S.setup ω).run O).1.1 M' σ) := by
  refine sum_ind_le univ _ (fun w _ h => ?_) fun w _ w' _ h h' => ?_
  · obtain ⟨σ, h1, h2, h3, h4, -⟩ := h
    exact ⟨σ, h1, h2, h3, h4⟩
  · obtain ⟨σ, h1, -, -, -, h5⟩ := h
    obtain ⟨σ', h1', -, -, -, h5'⟩ := h'
    obtain rfl : σ = σ' := Option.some.inj (h1.symm.trans h1')
    exact h5.unique h5'

/-! ## What the runs read of the fresh values -/

/-- The rows of the points in a trace. -/
def rowsOf {L : Type} (l : List (Input ℓ × L)) : List (Str 64) := l.filterMap fun e => (asPoint e.1).map Prod.fst
/-- The messages whose digest inputs a trace may name. -/
def msgsOf {L : Type} (l : List (Input ℓ × L)) : List (Str 64) :=
  l.filterMap fun e => if h : (e.1.1.drop 66).length = 64 then some ⟨e.1.1.drop 66, h⟩ else none

omit hℓ hnb in
theorem mem_rowsOf {L : Type} {l : List (Input ℓ × L)} {e : Input ℓ × L} (he : e ∈ l) {p : Str 64 × W1}
    (hp : asPoint e.1 = some p) : p.1 ∈ rowsOf l :=
  List.mem_filterMap.2 ⟨e, he, by simp [hp]⟩

omit hℓ hnb in
theorem mem_msgsOf {L : Type} {l : List (Input ℓ × L)} {e : Input ℓ × L} (he : e ∈ l) {tr M : Str 64}
    (hm : e.1.1 = dInB tr M) : M ∈ msgsOf l := by
  have hl : (tr.1 ++ [0, 0]).length = 66 := by simp [tr.2]
  have hd : e.1.1.drop 66 = M.1 := by rw [hm, dInB, ← hl, List.drop_left]
  refine List.mem_filterMap.2 ⟨e, he, ?_⟩
  rw [dif_pos (by rw [hd]; exact M.2)]
  exact congrArg some (Subtype.ext hd)

omit hℓ hnb in
theorem rowsOf_length {L : Type} (l : List (Input ℓ × L)) : (rowsOf l).length ≤ l.length := List.length_filterMap_le _ _
omit hℓ hnb in
theorem msgsOf_length {L : Type} (l : List (Input ℓ × L)) : (msgsOf l).length ≤ l.length := List.length_filterMap_le _ _

/-- All that the pointwise lemma asks of the fresh values. -/
def Good (ω : Ω) (Bk : Input ℓ → Answer nb) (μ μ' : Str 64) (H : Str 64 → W1 → Str 48) (Fm : Str 64 → Str 64) :
    Prop :=
  let s := (S.setup ω).run (merge Bk H)
  μ ≠ μ' ∧ Fm μ ≠ Fm μ' ∧
  (∀ e ∈ (S.setup ω).tr (merge Bk H), (∀ p, asPoint e.1 = some p → p.1 ≠ μ ∧ p.1 ≠ μ') ∧
    e.1.1 ≠ dInB (trOf Bk s.1.1) (Fm μ) ∧ e.1.1 ≠ dInB (trOf Bk s.1.1) (Fm μ')) ∧
  (∀ e ∈ (S.session (Fm μ) (S.net.Useful D) s.1.2 D).tr
      (merge (plant Bk s.1.1 (fun _ : Unit => Fm μ) (fun _ => μ)) H),
    (∀ p, asPoint e.1 = some p → p.1 ≠ μ') ∧ e.1.1 ≠ dInB (trOf Bk s.1.1) (Fm μ')) ∧
  Fm μ' ∉ s.2

/-- The session's trace on the table with the digest of `M` planted as `μ`. -/
def sessTr (ω : Ω) (Bk : Input ℓ → Answer nb) (μ : Str 64) (H : Str 64 → W1 → Str 48) (M : Str 64) :
    List (Input ℓ × Fin n) :=
  (S.session M (S.net.Useful D) ((S.setup ω).run (merge Bk H)).1.2 D).tr
    (merge (plant Bk ((S.setup ω).run (merge Bk H)).1.1 (fun _ : Unit => M) (fun _ => μ)) H)

omit hℓ hnb in
/-- A failure of `Good` puts a fresh value in a list made without it. -/
theorem not_good_le (ω : Ω) (Bk : Input ℓ → Answer nb) (μ μ' : Str 64) (H : Str 64 → W1 → Str 48)
    (Fm : Str 64 → Str 64) :
    ind (¬S.Good D ω Bk μ μ' H Fm) ≤
      ind (μ' ∈ μ :: (rowsOf ((S.setup ω).tr (merge Bk H)) ++ rowsOf (S.sessTr D ω Bk μ H (Fm μ)))) +
      ind (μ ∈ rowsOf ((S.setup ω).tr (merge Bk H))) +
      ind (Fm μ ∈ msgsOf ((S.setup ω).tr (merge Bk H))) +
      ind (Fm μ' ∈ if μ = μ' then [] else Fm μ :: (msgsOf ((S.setup ω).tr (merge Bk H)) ++
        msgsOf (S.sessTr D ω Bk μ H (Fm μ)) ++ ((S.setup ω).run (merge Bk H)).2)) := by
  set Ls := (S.setup ω).tr (merge Bk H)
  set Lt := S.sessTr D ω Bk μ H (Fm μ)
  set s := (S.setup ω).run (merge Bk H)
  by_cases hμ : μ = μ'
  · have h0 : ind (μ' ∈ μ :: (rowsOf Ls ++ rowsOf Lt)) = 1 := ind_pos (by simp [hμ])
    rw [h0]
    have := ind_nonneg (p := μ ∈ rowsOf Ls)
    have := ind_nonneg (p := Fm μ ∈ msgsOf Ls)
    have := ind_nonneg (p := Fm μ' ∈ if μ = μ' then [] else Fm μ :: (msgsOf Ls ++ msgsOf Lt ++ s.2))
    linarith [ind_le_one (p := ¬S.Good D ω Bk μ μ' H Fm)]
  by_cases h1 : μ' ∈ μ :: (rowsOf Ls ++ rowsOf Lt)
  · rw [ind_pos h1]
    linarith [ind_le_one (p := ¬S.Good D ω Bk μ μ' H Fm), ind_nonneg (p := μ ∈ rowsOf Ls),
      ind_nonneg (p := Fm μ ∈ msgsOf Ls),
      ind_nonneg (p := Fm μ' ∈ if μ = μ' then [] else Fm μ :: (msgsOf Ls ++ msgsOf Lt ++ s.2))]
  by_cases h2 : μ ∈ rowsOf Ls
  · rw [ind_pos h2]
    linarith [ind_le_one (p := ¬S.Good D ω Bk μ μ' H Fm), ind_nonneg (p := μ' ∈ μ :: (rowsOf Ls ++ rowsOf Lt)),
      ind_nonneg (p := Fm μ ∈ msgsOf Ls),
      ind_nonneg (p := Fm μ' ∈ if μ = μ' then [] else Fm μ :: (msgsOf Ls ++ msgsOf Lt ++ s.2))]
  by_cases h3 : Fm μ ∈ msgsOf Ls
  · rw [ind_pos h3]
    linarith [ind_le_one (p := ¬S.Good D ω Bk μ μ' H Fm), ind_nonneg (p := μ' ∈ μ :: (rowsOf Ls ++ rowsOf Lt)),
      ind_nonneg (p := μ ∈ rowsOf Ls),
      ind_nonneg (p := Fm μ' ∈ if μ = μ' then [] else Fm μ :: (msgsOf Ls ++ msgsOf Lt ++ s.2))]
  by_cases h4 : Fm μ' ∈ if μ = μ' then [] else Fm μ :: (msgsOf Ls ++ msgsOf Lt ++ s.2)
  · rw [ind_pos h4]
    linarith [ind_le_one (p := ¬S.Good D ω Bk μ μ' H Fm), ind_nonneg (p := μ' ∈ μ :: (rowsOf Ls ++ rowsOf Lt)),
      ind_nonneg (p := μ ∈ rowsOf Ls), ind_nonneg (p := Fm μ ∈ msgsOf Ls)]
  -- Otherwise everything is good.
  rw [if_neg hμ] at h4
  have hg : S.Good D ω Bk μ μ' H Fm := by
    refine ⟨hμ, fun h => h4 (by simp [h]), fun e he => ⟨fun p hp => ⟨fun h => h2 (h ▸ mem_rowsOf he hp),
      fun h => h1 (List.mem_cons_of_mem _ (List.mem_append_left _ (h ▸ mem_rowsOf he hp)))⟩,
      fun h => h3 (mem_msgsOf he h), fun h => h4 (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (mem_msgsOf he h))))⟩, fun e he => ⟨fun p hp h => h1 (List.mem_cons_of_mem _
          (List.mem_append_right _ (h ▸ mem_rowsOf he hp))), fun h => h4 (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_right _ (mem_msgsOf he h))))⟩,
      fun h => h4 (List.mem_cons_of_mem _ (List.mem_append_right _ h))⟩
  rw [ind_neg (not_not.2 hg)]
  exact add_nonneg (add_nonneg (add_nonneg ind_nonneg ind_nonneg) ind_nonneg) ind_nonneg

omit hℓ hnb in
set_option exponentiation.threshold 600 in
theorem card_s64 : (Fintype.card (Str 64) : ℝ) = 2 ^ 512 := by
  have h : Fintype.card (Str 64) = 256 ^ 64 := by simp [Str, card_vector]
  rw [h]; norm_num

omit hℓ hnb in
/-- **The fresh values are read seldom.** -/
theorem bad_le [Fintype Ω] [Nonempty Ω] {Cl : Type} {T : Move (Pk × (Fin n → St)) Cl} {f Q q K : ℕ}
    (hB : S.Bounded X₀ T D f Q q K) :
    (avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun μ' : Str 64 =>
      avg fun H : Str 64 → W1 → Str 48 => avg fun Fm : Str 64 → Str 64 => ind (¬S.Good D ω Bk μ μ' H Fm)) ≤
      (2 + 5 * Q + 2 * q) / 2 ^ 512 := by
  have hLs : ∀ ω Bk H, ((S.setup ω).tr (merge Bk H)).length ≤ Q := fun ω Bk H => (hB.1 ω _).1
  have hLt : ∀ ω Bk μ H M, (S.sessTr D ω Bk μ H M).length ≤ q := fun ω Bk μ H M => (hB.2 _ M _).2.1
  have hs2 : ∀ ω Bk H, ((S.setup ω).run (merge Bk H)).2.length ≤ Q := fun ω Bk H => (hB.1 ω _).2
  calc _ ≤ avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun μ' : Str 64 =>
        avg fun H : Str 64 → W1 → Str 48 => avg fun Fm : Str 64 → Str 64 =>
          (ind (μ' ∈ μ :: (rowsOf ((S.setup ω).tr (merge Bk H)) ++ rowsOf (S.sessTr D ω Bk μ H (Fm μ)))) +
            ind (μ ∈ rowsOf ((S.setup ω).tr (merge Bk H))) +
            ind (Fm μ ∈ msgsOf ((S.setup ω).tr (merge Bk H))) +
            ind (Fm μ' ∈ if μ = μ' then [] else Fm μ :: (msgsOf ((S.setup ω).tr (merge Bk H)) ++
              msgsOf (S.sessTr D ω Bk μ H (Fm μ)) ++ ((S.setup ω).run (merge Bk H)).2))) :=
        avg_mono fun ω => avg_mono fun Bk => avg_mono fun μ => avg_mono fun μ' => avg_mono fun H => avg_mono fun Fm =>
          S.not_good_le D ω Bk μ μ' H Fm
    _ ≤ (1 + Q + q) / 2 ^ 512 + Q / 2 ^ 512 + Q / 2 ^ 512 + (1 + 2 * Q + q) / 2 ^ 512 := by
        simp only [avg_add]
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · -- the digest μ' is fresh
          refine avg_le fun ω => avg_le fun Bk => avg_le fun μ => ?_
          rw [avg_sink2]
          refine avg_le fun H => avg_le fun Fm => ?_
          rw [← card_s64]
          refine avg_mem_le _ ?_
          simp only [List.length_cons, List.length_append]
          have h1 : ((rowsOf ((S.setup ω).tr (merge Bk H))).length : ℝ) ≤ Q := by
            exact_mod_cast (rowsOf_length ((S.setup ω).tr (merge Bk H))).trans (hLs ω Bk H)
          have h2 : ((rowsOf (S.sessTr D ω Bk μ H (Fm μ))).length : ℝ) ≤ q := by
            exact_mod_cast (rowsOf_length (S.sessTr D ω Bk μ H (Fm μ))).trans (hLt ω Bk μ H (Fm μ))
          push_cast; linarith
        · -- the digest μ is fresh
          refine avg_le fun ω => avg_le fun Bk => ?_
          simp only [avg_const]
          rw [avg_comm]
          refine avg_le fun H => ?_
          rw [← card_s64]
          refine avg_mem_le _ ?_
          exact_mod_cast (rowsOf_length _).trans (hLs ω Bk H)
        · -- the message of μ is fresh
          refine avg_le fun ω => avg_le fun Bk => avg_le fun μ => avg_le fun μ' => avg_le fun H => ?_
          rw [← card_s64]
          refine drawn_mem_le μ (fun _ => msgsOf ((S.setup ω).tr (merge Bk H))) (fun _ => ?_) fun _ _ => rfl
          exact_mod_cast (msgsOf_length _).trans (hLs ω Bk H)
        · -- the message of μ' is fresh
          refine avg_le fun ω => avg_le fun Bk => avg_le fun μ => avg_le fun μ' => avg_le fun H => ?_
          rw [← card_s64]
          refine drawn_mem_le μ' (fun Fm => if μ = μ' then [] else Fm μ :: (msgsOf ((S.setup ω).tr (merge Bk H)) ++
            msgsOf (S.sessTr D ω Bk μ H (Fm μ)) ++ ((S.setup ω).run (merge Bk H)).2)) (fun Fm => ?_) fun Fm a => ?_
          · split_ifs
            · simp; positivity
            · simp only [List.length_cons, List.length_append]
              have h1 : ((msgsOf ((S.setup ω).tr (merge Bk H))).length : ℝ) ≤ Q := by
                exact_mod_cast (msgsOf_length ((S.setup ω).tr (merge Bk H))).trans (hLs ω Bk H)
              have h2 : ((msgsOf (S.sessTr D ω Bk μ H (Fm μ))).length : ℝ) ≤ q := by
                exact_mod_cast (msgsOf_length (S.sessTr D ω Bk μ H (Fm μ))).trans (hLt ω Bk μ H (Fm μ))
              have h3 : (((S.setup ω).run (merge Bk H)).2.length : ℝ) ≤ Q := by exact_mod_cast hs2 ω Bk H
              push_cast; linarith
          · split_ifs with h
            · rfl
            · rw [update_of_ne h]
    _ = (2 + 5 * Q + 2 * q) / 2 ^ 512 := by ring

omit hℓ hnb in
theorem ind_exists_le_sum {ι : Type} [Fintype ι] (E : ι → Prop) : ind (∃ i, E i) ≤ ∑ i, ind (E i) := by
  have := ind_exists_le (Finset.univ : Finset ι) E
  simpa using this

/-- Pointwise: a lone signature is a failure of `Good` or a win of some forger with a guess at some point. -/
theorem lone_le {Cl : Type} {T : Move (Pk × (Fin n → St)) Cl} {f Q q K : ℕ} (hB : S.Bounded X₀ T D f Q q K)
    (ω : Ω) (Bk : Input ℓ → Answer nb) (μ μ' : Str 64) (H : Str 64 → W1 → Str 48) (Fm : Str 64 → Str 64) :
    ind (S.famLoneE X₀ b c₀ D (Bk, Fm) μ ω H) ≤
      ind (¬S.Good D ω Bk μ μ' H Fm) + ∑ t ∈ range (q + 1), ∑ w, ind (S.Gtw X₀ b c₀ D t w ω Bk μ μ' H Fm) := by
  refine (ind_le_add (r := ¬S.Good D ω Bk μ μ' H Fm)
    (s := ∃ t ∈ range (q + 1), ∃ w, S.Gtw X₀ b c₀ D t w ω Bk μ μ' H Fm) fun hl hn hg => ?_).trans
    (add_le_add le_rfl ((ind_exists_le _ _).trans (sum_le_sum fun t _ => ind_exists_le_sum _)))
  apply hn
  obtain ⟨hμ, hM, hset, hsess, hheld⟩ := hg
  obtain ⟨σ, w, hrun, hland, hsib, hhon⟩ := hl
  obtain ⟨t, ht, hwin⟩ := S.real_of_lone hℓ hnb hB Bk (Fm μ) (Fm μ') μ μ' ω H w σ _ rfl hμ hM hset hsess hheld
    ((S.guess_useful_out D (Fm μ) _ _).trans hrun) hland hsib hhon
  have hsg : S.SetupGood ω Bk H (Fm μ) (Fm μ') μ μ' w := fun e he => by
    obtain ⟨h1, h2, h3⟩ := hset e he
    exact ⟨fun h => (h1 _ h).1 rfl, fun h => (h1 _ h).2 rfl, h2, h3⟩
  have hG : S.Gtw X₀ b c₀ D t w ω Bk μ μ' H Fm := ⟨hμ, hM, hsg, hwin⟩
  exact ⟨t, mem_range.2 (by omega), w, hG⟩

/-- **The omitted query on the one oracle.** The chance that a session of the family signs at a point that only the
coordinator queries in useful steps, with a stream that suffices, is at most the summed chances of the forgers with a
guess `0, .., q`, and `2^{-118}`. -/
theorem fam_lone_le [Fintype Ω] [Nonempty Ω] {Cl : Type} {T : Move (Pk × (Fin n → St)) Cl} {f Q q K : ℕ}
    (hB : S.Bounded X₀ T D f Q q K) (hQq : Q + q ≤ 2 ^ 90) :
    avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famLoneE X₀ b c₀ D r x.1 x.2.1 x.2.2) ≤ ∑ t ∈ range (q + 1), S.guess X₀ b D t + 1 / 2 ^ 118 := by
  have e0 : avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famLoneE X₀ b c₀ D r x.1 x.2.1 x.2.2) =
      avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun _ : Str 64 =>
        avg fun H : Str 64 → W1 → Str 48 => avg fun Fm : Str 64 → Str 64 =>
          ind (S.famLoneE X₀ b c₀ D (Bk, Fm) μ ω H) := by
    simp only [pr_eq, avg_prod]
    rw [avg_reorder5 fun Bk Fm μ ω H => ind (S.famLoneE X₀ b c₀ D (Bk, Fm) μ ω H)]
    simp only [avg_const]
  rw [e0]
  have hbad := S.bad_le X₀ D hB
  have hnum : ((2 : ℝ) + 5 * Q + 2 * q) / 2 ^ 512 ≤ 1 / 2 ^ 118 := by
    have : (Q : ℝ) + q ≤ 2 ^ 90 := by exact_mod_cast hQq
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have h1 : (2 : ℝ) + 5 * Q + 2 * q ≤ 2 ^ 93 := by
      have : (2 : ℝ) + 5 * 2 ^ 90 ≤ 2 ^ 93 := by norm_num
      linarith
    calc ((2 : ℝ) + 5 * Q + 2 * q) / 2 ^ 512 ≤ 2 ^ 93 / 2 ^ 512 := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / 2 ^ 118 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc _ ≤ avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun μ' : Str 64 =>
        avg fun H : Str 64 → W1 → Str 48 => avg fun Fm : Str 64 → Str 64 =>
          (ind (¬S.Good D ω Bk μ μ' H Fm) + ∑ t ∈ range (q + 1), ∑ w, ind (S.Gtw X₀ b c₀ D t w ω Bk μ μ' H Fm)) :=
        avg_mono fun ω => avg_mono fun Bk => avg_mono fun μ => avg_mono fun μ' => avg_mono fun H => avg_mono fun Fm =>
          S.lone_le X₀ b c₀ D hℓ hnb hB ω Bk μ μ' H Fm
    _ = (avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun μ' : Str 64 =>
          avg fun H : Str 64 → W1 → Str 48 => avg fun Fm : Str 64 → Str 64 => ind (¬S.Good D ω Bk μ μ' H Fm)) +
        ∑ t ∈ range (q + 1), ∑ w, (avg fun ω : Ω => avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 =>
          avg fun μ' : Str 64 => avg fun H : Str 64 → W1 → Str 48 => avg fun Fm : Str 64 → Str 64 =>
            ind (S.Gtw X₀ b c₀ D t w ω Bk μ μ' H Fm)) := by
        simp only [avg_add, avg_sum]
    _ ≤ 1 / 2 ^ 118 + ∑ t ∈ range (q + 1), ∑ w, (avg fun M : Str 64 => avg fun M' : Str 64 => avg fun ω : Ω =>
          avg fun O : Input ℓ → Answer nb => ind (S.guessAt X₀ b c₀ D t w M M' ω O)) :=
        add_le_add (hbad.trans hnum) (sum_le_sum fun t _ => sum_le_sum fun w _ => S.chain_tw X₀ b c₀ D hℓ hnb t w)
    _ ≤ 1 / 2 ^ 118 + ∑ t ∈ range (q + 1), S.guess X₀ b D t := by
        refine add_le_add le_rfl (sum_le_sum fun t _ => ?_)
        rw [S.guess_eq X₀ b D t]
        simp only [← avg_sum]
        exact avg_mono fun M => avg_mono fun M' => avg_mono fun ω => avg_mono fun O =>
          S.sum_guessAt X₀ b c₀ D t M M' ω O
    _ = _ := add_comm _ _

end Signer
end LowerBounds.Rounds
