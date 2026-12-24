import GyreHelped.Engine.Proof.Luck.MassArmed
import GyreHelped.Engine.Proof.Check.Bind
/-! # Where key generation reads its coins

After the dealing and the take of the forms, a coin of key generation is a coin of batch 1, the coin of the test of form right after
batch 1's pass and one list, or a coin of batch 2, which begins after the sealed lists of `ρ` and `t` (`key_coin`). A batch reads no
sealed list, so `sealedAt` finds these two lists. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial

section Bind
variable {κ : ℕ} {S α β : Type} {c : Plan κ S α} {k : α → Plan κ S β}
theorem run_bind_of_ne_stop {V : List (Input κ)} (h : c.run V ≠ .stop) : (c.bind k).run V = (c.run V).bind k := by
  refine Plan.run_bind k c V ?_
  rintro V₀ e a ⟨U, rfl⟩ hp
  exact h (by rw [Shape.run_append, run_snoc, hp]; cases e <;> exact Shape.run_stop _)
theorem bind_cases (V : List (Input κ)) : ((∀ a, c.run V ≠ .pass a) ∧ (c.bind k).run V = (c.run V).bind k) ∨
    ∃ V₁ V₂ a, V = V₁ ++ V₂ ∧ c.run V₁ = .pass a ∧ (c.bind k).run V = (k a).run V₂ := by
  by_cases h : ∃ V₁ V₂ a, V = V₁ ++ V₂ ∧ c.run V₁ = .pass a
  · obtain ⟨V₁, V₂, a, rfl, h⟩ := h
    exact .inr ⟨V₁, V₂, a, rfl, h, Plan.run_bind_pass k c V₁ V₂ a h⟩
  · exact .inl ⟨fun a e => h ⟨V, [], a, by simp, e⟩,
      Plan.run_bind k c V fun V₀ e a ⟨U, hU⟩ hp => h ⟨V₀, [e] ++ U, a, by simp [← hU], hp⟩⟩
theorem bind_eq_coin (hc : ∀ a, c ≠ .pass a) {t : Tag} {K : Ext Fq → Plan κ S β} (h : c.bind k = .coin t K) :
    ∃ K₀, c = .coin t K₀ := by
  cases c with
  | coin t' K₀ => cases h; exact ⟨_, rfl⟩
  | pass a => exact (hc a rfl).elim
  | _ => cases h
end Bind

/-- A batch that has not stopped has read no sealed list. -/
theorem batch_no_sealed {S α : Type} [AddCommGroup S] [Module Fq S] {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ}
    {τ τ' : ℕ → S} {c : Circ g.κ S α} {V : List (Input g.κ)} (h : (batch g pub n nC τ τ' c).run V ≠ .stop) (ps : List Fq[X]) :
    Input.sealed ps ∉ V := by
  intro hm
  obtain ⟨U, U', rfl⟩ := List.append_of_mem hm
  refine h ?_
  rw [Shape.run_append, Shape.run_cons]
  have := fun v k => Shape.batch_not_sealed g pub n nC τ τ' c (V := U) (v := v) (k := k)
  generalize (batch g pub n nC τ τ' c).run U = d at this
  cases d <;> first | exact Shape.run_stop _ | exact (this _ _ rfl).elim

/-! ## The sealed lists of a view -/

/-- The prefixes of a view that end with a sealed list, with its polynomials. -/
def seals (V : List (Input 1)) : List (List (Input 1) × List Fq[X]) :=
  V.inits.filterMap fun W => match W.getLast? with | some (.sealed ps) => some (W, ps) | _ => none
theorem sealedAt_eq (V : List (Input 1)) (i : ℕ) : sealedAt V i = (seals V)[i]? := rfl
theorem seals_append (V Z : List (Input 1)) : ∃ R, seals (V ++ Z) = seals V ++ R := by
  unfold seals
  rw [List.inits_append, List.filterMap_append]
  exact ⟨_, rfl⟩
theorem seals_snoc (V : List (Input 1)) (e : Input 1) :
    seals (V ++ [e]) = seals V ++ match e with | .sealed ps => [(V ++ [e], ps)] | _ => [] := by
  unfold seals
  rw [List.inits_append, List.filterMap_append]
  cases e <;> simp
theorem seals_of_none {V : List (Input 1)} (h : ∀ ps, Input.sealed ps ∉ V) : seals V = [] := by
  induction V using List.reverseRecOn with
  | nil => rfl
  | append_singleton V e ih =>
    rw [seals_snoc, ih fun ps hm => h ps (List.mem_append_left _ hm)]
    cases e <;> first | rfl | exact (h _ (List.mem_append_right _ (List.mem_singleton_self _))).elim
theorem sealedAt_two {X Z : List (Input 1)} (h : ∀ ps, Input.sealed ps ∉ X) (pr pt : List Fq[X]) :
    sealedAt (X ++ [.sealed pr] ++ [.sealed pt] ++ Z) 0 = some (X ++ [.sealed pr], pr) ∧
      sealedAt (X ++ [.sealed pr] ++ [.sealed pt] ++ Z) 1 = some (X ++ [.sealed pr] ++ [.sealed pt], pt) := by
  obtain ⟨R, e⟩ := seals_append (X ++ [.sealed pr] ++ [.sealed pt]) Z
  rw [sealedAt_eq, sealedAt_eq, e, seals_snoc, seals_snoc, seals_of_none h]
  exact ⟨rfl, rfl⟩

/-! ## The coins of key generation -/

section Key
variable {S : Type} [AddCommGroup S] [Module Fq S] {L : Layer.LockField} (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ)
  (E : Rho → Mat) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Key.Forms S N M L.ℓ sl.d) (τ₁ τ₁' τ₂ τ₂' : ℕ → S)
/-- Batch 1. -/
abbrev batchOne : Plan 1 S (Option (Key.Out1 S)) := batch (Key.geo M h) pub Key.tapeLen Key.showLen τ₁ τ₁' (Key.circuit pub τ₁)
/-- Batch 2, on batch 1's result and the opened seed. -/
abbrev batchTwo (o : Key.Out1 S) (pr : List Fq[X]) : Plan 1 S (Fin N → Fin 256 → Fin sl.d → S) :=
  batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ₂ τ₂'
    (Key.products pub sl N F.key (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) o.s1) τ₂)
/-- Key generation with its first dealing. -/
def keyAll : Plan 1 S (Key.Held S N L.ℓ sl.d) := .deal 0 0 (Key.plan sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂')

theorem keyAll_start (V : List (Input 1)) : (keyAll sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂').run ([.dealt, .taken] ++ V) =
    ((batchOne M h pub τ₁ τ₁').bind (Key.rest sl N M h levels E pub F τ₂ τ₂')).run V := rfl

/-- The view of key generation up to batch 2. -/
def preTwo (V₁ : List (Input 1)) (ps : List Fq[X]) (δ : Ext Fq) (ps' pr pt : List Fq[X]) : List (Input 1) :=
  [.dealt, .taken] ++ V₁ ++ [.listed ps, .coin δ, .echoed, .listed ps'] ++ [.sealed pr] ++ [.sealed pt]

variable {sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂'}
/-- **Where key generation reads a coin.** -/
theorem key_coin {V : List (Input 1)} {t : Tag} {K} (hV : (keyAll sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂').run V = .coin t K) :
    (∃ V' k, V = [.dealt, .taken] ++ V' ∧ (batchOne M h pub τ₁ τ₁').run V' = .coin t k) ∨
    (∃ V₁ o ps, t = .form ∧ V = [.dealt, .taken] ++ V₁ ++ [.listed ps] ∧ (batchOne M h pub τ₁ τ₁').run V₁ = .pass (some o)) ∨
    ∃ V₁ o ps δ ps' pr pt V' k fin, V = preTwo V₁ ps δ ps' pr pt ++ V' ∧ (batchOne M h pub τ₁ τ₁').run V₁ = .pass (some o) ∧
      (keyAll sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂').run (preTwo V₁ ps δ ps' pr pt) =
        (batchTwo sl N M h E pub F τ₂ τ₂' o pr).bind fin ∧ (batchTwo sl N M h E pub F τ₂ τ₂' o pr).run V' = .coin t k := by
  have stop : ∀ {α : Type} (W : List (Input 1)) {t K}, (Plan.stop : Plan 1 S α).run W ≠ .coin t K := fun W _ _ => by
    rw [Shape.run_stop]; simp
  rcases V with _ | ⟨e₁, V⟩
  · cases hV
  cases e₁ <;> try exact absurd hV (stop V)
  rcases V with _ | ⟨e₂, V⟩
  · cases hV
  cases e₂ <;> try exact absurd hV (stop V)
  replace hV := (keyAll_start sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂' V).symm.trans hV
  rcases bind_cases (c := batchOne M h pub τ₁ τ₁') (k := Key.rest sl N M h levels E pub F τ₂ τ₂') V with ⟨h1, h2⟩ | ⟨V₁, V₂, a, rfl, h1, h2⟩
  · obtain ⟨k, hk⟩ := bind_eq_coin h1 (h2.symm.trans hV)
    exact .inl ⟨V, k, rfl, hk⟩
  rw [h2] at hV
  rcases a with _ | o
  · exact absurd hV (stop _)
  right
  simp only [Key.rest, Key.formPlan] at hV
  rcases V₂ with _ | ⟨e, V₂⟩
  · cases hV
  cases e <;> try exact absurd hV (stop V₂)
  rename_i ps
  simp only [Shape.run_cons, Plan.after] at hV
  split_ifs at hV with l1
  swap; · exact absurd hV (stop _)
  rcases V₂ with _ | ⟨e, V₂⟩
  · exact .inl ⟨V₁, o, ps, (Plan.coin.inj hV).1.symm, by simp, h1⟩
  right
  cases e <;> try exact absurd hV (stop V₂)
  rename_i δ
  rcases V₂ with _ | ⟨e, V₂⟩
  · cases hV
  cases e <;> try exact absurd hV (stop V₂)
  rcases V₂ with _ | ⟨e, V₂⟩
  · cases hV
  cases e <;> try exact absurd hV (stop V₂)
  rename_i ps'
  simp only [Shape.run_cons, Plan.after] at hV
  split_ifs at hV with l2 l3 <;> try exact absurd hV (stop _)
  rcases V₂ with _ | ⟨e, V₂⟩
  · cases hV
  cases e <;> try exact absurd hV (stop V₂)
  rename_i pr
  simp only [Shape.run_cons, Plan.after] at hV
  split_ifs at hV with l4 l5 <;> try exact absurd hV (stop _)
  rcases V₂ with _ | ⟨e, V₂⟩
  · cases hV
  cases e <;> try exact absurd hV (stop V₂)
  rename_i pt
  simp only [Shape.run_cons, Plan.after] at hV
  split_ifs at hV with l6 <;> try exact absurd hV (stop _)
  have hpre : (keyAll sl N M h levels E pub F τ₁ τ₁' τ₂ τ₂').run (preTwo V₁ ps δ ps' pr pt) =
      (batchTwo sl N M h E pub F τ₂ τ₂' o pr).bind fun x => .echo (.pass ⟨o.s1, Key.sigmaOf sl N x, F.keyAt,
        Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt⟩) := by
    have : preTwo V₁ ps δ ps' pr pt =
        [.dealt, .taken] ++ (V₁ ++ [.listed ps, .coin δ, .echoed, .listed ps', .sealed pr, .sealed pt]) := by
      simp [preTwo]
    rw [this, keyAll_start, Plan.run_bind_pass _ _ _ _ _ h1]
    simp only [Key.rest, Key.formPlan, Shape.run_cons, Plan.after, if_pos l1, if_pos l2, if_pos l3, if_pos l4, if_pos l5, if_pos l6]
    rfl
  rcases bind_cases (c := batchTwo sl N M h E pub F τ₂ τ₂' o pr) (k := fun x => .echo (.pass (⟨o.s1, Key.sigmaOf sl N x, F.keyAt,
    Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt⟩ : Key.Held S N L.ℓ sl.d))) V₂ with ⟨h3, h4⟩ | ⟨U₁, U₂, x, -, -, h4⟩
  · obtain ⟨k, hk⟩ := bind_eq_coin h3 (h4.symm.trans hV)
    exact ⟨V₁, o, ps, δ, ps', pr, pt, V₂, k, _, by simp [preTwo], h1, hpre, hk⟩
  · exact (coinsOk_echo (Q := fun _ _ => False) (W := []) (coinsOk_pass _) U₂ t K (h4.symm.trans hV)).elim
end Key
end GyreHelped.Engine.Luck
