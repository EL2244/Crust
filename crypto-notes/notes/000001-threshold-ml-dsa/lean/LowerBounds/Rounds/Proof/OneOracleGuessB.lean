import LowerBounds.Rounds.Proof.OneOracleGuessA
/-! The omitted query on the one oracle, averaged: for one guess and one point, the chance of the pointwise event of
`OneOracleGuessA` is at most the chance that the forger with that guess signs at that point. The messages named by the
family become drawn messages, the exchange of two hash values is undone, and the planted digests leave the table
uniform. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

/-! ## Averages in another order -/

theorem avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) : avg (fun a => f (e a)) = avg f := by
  unfold avg; rw [Equiv.sum_comp e f, Fintype.card_congr e]

theorem avg_pair {α : Type} [Fintype α] (f : (Fin 2 → α) → ℝ) : avg f = avg fun a => avg fun a' => f ![a, a'] := by
  rw [← avg_equiv (finTwoArrowEquiv α).symm f, avg_prod]
  rfl

theorem avg_inst {α : Type} (i j : Fintype α) (f : α → ℝ) : @avg α i f = @avg α j f := by
  rw [Subsingleton.elim i j]

/-- Seven averages, with the sixth and seventh moved to the front. -/
theorem avg_front2 {A B C D E F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    [Fintype G] (g : A → B → C → D → E → F → G → ℝ) :
    (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun f => avg fun h => g a b c d e f h) =
      avg fun f => avg fun h => avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g a b c d e f h := by
  let eq : F × G × A × B × C × D × E ≃ A × B × C × D × E × F × G :=
    { toFun := fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2, x.1, x.2.1)
      invFun := fun x => (x.2.2.2.2.2.1, x.2.2.2.2.2.2, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have L : (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun f => avg fun h => g a b c d e f h) =
      avg fun x : A × B × C × D × E × F × G => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
    simp only [avg_prod]
  have R : (avg fun f => avg fun h => avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g a b c d e f h) =
      avg fun y : F × G × A × B × C × D × E =>
        g y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2 y.1 y.2.1 := by
    simp only [avg_prod]
  rw [L, R, ← avg_equiv eq]
  rfl

/-- Three averages, with the first moved to the end. -/
theorem avg_sink2 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (g : A → B → C → ℝ) :
    (avg fun a => avg fun b => avg fun c => g a b c) = avg fun b => avg fun c => avg fun a => g a b c := by
  rw [avg_comm]
  exact congrArg avg (funext fun b => avg_comm _)

namespace Signer
variable {n ℓ nb : ℕ} {Ω St Msg : Type} [Inhabited St] (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound)
  (c₀ : Chal) (D : ℕ)

/-- The set-up on `merge Bk H` reads neither of the two points of `w` nor the digest inputs of `M` and `M'`. -/
def SetupGood (ω : Ω) (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (M M' μ μ' : Str 64) (w : W1) : Prop :=
  ∀ e ∈ (S.setup ω).tr (merge Bk H), asPoint e.1 ≠ some (μ, w) ∧ asPoint e.1 ≠ some (μ', w) ∧
    e.1.1 ≠ dInB (trOf Bk ((S.setup ω).run (merge Bk H)).1.1) M ∧
    e.1.1 ≠ dInB (trOf Bk ((S.setup ω).run (merge Bk H)).1.1) M'

/-- The event of the family that the pointwise lemma turns into a win of the forger with guess `t` at `w`. -/
def Gtw (t : ℕ) (w : W1) (ω : Ω) (Bk : Input ℓ → Answer nb) (μ μ' : Str 64) (H : Str 64 → W1 → Str 48)
    (Fm : Str 64 → Str 64) : Prop :=
  μ ≠ μ' ∧ Fm μ ≠ Fm μ' ∧ S.SetupGood ω Bk H (Fm μ) (Fm μ') μ μ' w ∧
    S.guessAt X₀ b c₀ D t w (Fm μ) (Fm μ') ω
      (merge (plant Bk ((S.setup ω).run (merge Bk H)).1.1 ![Fm μ, Fm μ'] ![μ, μ']) (xch w μ μ' H))

/-- The same with the two messages drawn. -/
def G2 (t : ℕ) (w : W1) (ω : Ω) (Bk : Input ℓ → Answer nb) (μ μ' : Str 64) (H : Str 64 → W1 → Str 48)
    (M M' : Str 64) : Prop :=
  M ≠ M' ∧ S.SetupGood ω Bk H M M' μ μ' w ∧
    S.guessAt X₀ b c₀ D t w M M' ω (merge (plant Bk ((S.setup ω).run (merge Bk H)).1.1 ![M, M'] ![μ, μ']) (xch w μ μ' H))

/-- The set-up on `O` reads no digest input of the two messages. -/
def PlantGood (ω : Ω) (M M' : Str 64) (O : Input ℓ → Answer nb) : Prop :=
  ∀ x ∈ ((S.setup ω).tr O).map Prod.fst, ∀ i, x.1 ≠ dInB (trOf O ((S.setup ω).run O).1.1) (![M, M'] i)

/-- The same event with the exchange undone. -/
def G3 (t : ℕ) (w : W1) (ω : Ω) (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (μ μ' M M' : Str 64) : Prop :=
  M ≠ M' ∧ S.PlantGood ω M M' (merge Bk H) ∧
    S.guessAt X₀ b c₀ D t w M M' ω (plant (merge Bk H) ((S.setup ω).run (merge Bk H)).1.1 ![M, M'] ![μ, μ'])

theorem trOf_merge (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (pk : Pk) : trOf (merge Bk H) pk = trOf Bk pk := by
  unfold trOf call
  split_ifs with h
  · simp only [Tree.run, merge]
    rw [asPoint_none (by simp [pk.2, w1Len65])]
  · rfl

/-- Step one: the messages that the family names at two digests are two drawn messages. -/
theorem step_named (t : ℕ) (w : W1) (ω : Ω) (Bk : Input ℓ → Answer nb) (μ μ' : Str 64) (H : Str 64 → W1 → Str 48) :
    avg (fun Fm => ind (S.Gtw X₀ b c₀ D t w ω Bk μ μ' H Fm)) ≤
      avg fun M => avg fun M' => ind (S.G2 X₀ b c₀ D t w ω Bk μ μ' H M M') := by
  by_cases hμ : μ = μ'
  · have : ∀ Fm, ind (S.Gtw X₀ b c₀ D t w ω Bk μ μ' H Fm) = 0 := fun Fm => ind_neg fun h => h.1 hμ
    simp only [this]
    rw [avg_const]
    exact avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg
  · have e := avg_named ![μ, μ'] (pair_inj hμ) fun m => ind (S.G2 X₀ b c₀ D t w ω Bk μ μ' H (m 0) (m 1))
    rw [avg_pair] at e
    refine le_trans (avg_mono fun Fm => ind_mono fun h => ?_) (le_of_eq e)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

variable (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb)
include hℓ hnb

/-- Step two: undo the exchange at `w`. -/
theorem step_xch (t : ℕ) (w : W1) (ω : Ω) (Bk : Input ℓ → Answer nb) (μ μ' M M' : Str 64) :
    avg (fun H => ind (S.G2 X₀ b c₀ D t w ω Bk μ μ' H M M')) ≤
      avg fun H => ind (S.G3 X₀ b c₀ D t w ω Bk H μ μ' M M') := by
  rw [← avg_bij (xch_invol w μ μ').bijective fun H => ind (S.G2 X₀ b c₀ D t w ω Bk μ μ' H M M')]
  refine avg_mono fun H => ind_mono fun h => ?_
  obtain ⟨hM, hg, hw⟩ := h
  -- The set-up runs alike on the two tables.
  have hagree : ∀ e ∈ (S.setup ω).tr (merge Bk (xch w μ μ' H)), merge Bk (xch w μ μ' H) e.1 = merge Bk H e.1 := by
    intro e he
    obtain ⟨h1, h2, -⟩ := hg e he
    cases hx : asPoint e.1 with
    | none => simp [merge, hx]
    | some p =>
      simp only [merge, hx]
      rw [xch_off w μ μ' H p.1 p.2 ⟨fun h => h1 (hx.trans (congrArg some (Prod.ext h.1 h.2))),
        fun h => h2 (hx.trans (congrArg some (Prod.ext h.1 h.2)))⟩]
  obtain ⟨hrun, htr⟩ := Tree.run_congr _ _ (S.setup ω) hagree
  refine ⟨hM, ?_, ?_⟩
  · intro x hx i
    rw [← htr] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, -, h3, h4⟩ := hg e he
    rw [trOf_merge, ← hrun]
    fin_cases i
    · exact h3
    · exact h4
  · rw [hrun, xch_invol w μ μ' H] at hw
    rw [plant_merge]
    exact hw

/-- Step three: the planted digests leave the table uniform. -/
theorem step_plant (t : ℕ) (w : W1) (ω : Ω) (M M' : Str 64) :
    (avg fun Bk => avg fun H => avg fun μ => avg fun μ' => ind (S.G3 X₀ b c₀ D t w ω Bk H μ μ' M M')) ≤
      avg fun O => ind (S.guessAt X₀ b c₀ D t w M M' ω O) := by
  by_cases hM : M = M'
  · have : ∀ Bk H μ μ', ind (S.G3 X₀ b c₀ D t w ω Bk H μ μ' M M') = 0 := fun _ _ _ _ => ind_neg fun h => h.1 hM
    simp only [this, avg_const]
    exact avg_nonneg fun _ => ind_nonneg
  · have inj := pair_inj hM
    have e1 : ∀ Bk H, (avg fun μ => avg fun μ' => ind (S.G3 X₀ b c₀ D t w ω Bk H μ μ' M M')) =
        avg fun ν : Fin 2 → Str 64 => ind (S.PlantGood ω M M' (merge Bk H) ∧
          S.guessAt X₀ b c₀ D t w M M' ω (plant (merge Bk H) ((S.setup ω).run (merge Bk H)).1.1 ![M, M'] ν)) := by
      intro Bk H
      rw [avg_pair]
      refine congrArg avg (funext fun μ => congrArg avg (funext fun μ' => ind_congr ?_))
      exact ⟨fun h => h.2, fun h => ⟨hM, h⟩⟩
    simp only [e1]
    rw [← avg_merge (by omega) (by omega) (fun O => avg fun ν : Fin 2 → Str 64 => ind (S.PlantGood ω M M' O ∧
      S.guessAt X₀ b c₀ D t w M M' ω (plant O ((S.setup ω).run O).1.1 ![M, M'] ν)))]
    have hread : ∀ O O' : Input ℓ → Answer nb, (∀ x ∈ ((S.setup ω).tr O).map Prod.fst, O x = O' x) →
        ((S.setup ω).run O).1.1 = ((S.setup ω).run O').1.1 ∧
          ((S.setup ω).tr O).map Prod.fst = ((S.setup ω).tr O').map Prod.fst := by
      intro O O' h
      obtain ⟨h1, h2⟩ := Tree.run_congr O O' (S.setup ω) fun e he => h e.1 (List.mem_map.2 ⟨e, he, rfl⟩)
      exact ⟨by rw [h1], by rw [h2]⟩
    have e3 := avg_plant hℓ hnb (fun O => ((S.setup ω).run O).1.1) (fun O => ((S.setup ω).tr O).map Prod.fst) hread
      ![M, M'] inj (fun O => S.guessAt X₀ b c₀ D t w M M' ω O)
    simp only at e3
    have e4 : (avg fun O => avg fun ν : Fin 2 → Str 64 => ind (S.PlantGood ω M M' O ∧
        S.guessAt X₀ b c₀ D t w M M' ω (plant O ((S.setup ω).run O).1.1 ![M, M'] ν))) =
        avg fun O => ind (S.PlantGood ω M M' O ∧ S.guessAt X₀ b c₀ D t w M M' ω O) := by
      convert e3.symm using 3
      all_goals first | exact avg_inst _ _ _ | rfl
    rw [e4]
    exact avg_mono fun O => ind_mono fun h => h.2

end Signer
end LowerBounds.Rounds
