import Aggregate.Witness.QuantumBuilt
import Aggregate.Proof.QuantumSteps
import Quantum.Proof.BuiltSame
/-! # The steps and the short register on one query

The program is `single` of `Witness.QuantumBuilt`: one query on two inputs in superposition. -/
noncomputable section
namespace Aggregate.Quantum.Witness
open Classical Common Function Matrix _root_.Quantum Steps
open _root_.Quantum.Extract (DB db own mk empty Within onDB onOwn part measuring)

/-- The program step by step, which returns the measured database. -/
abbrev walked := stepped (fun _ _ D => D) single (fun _ => none) ∅
/-- On a register with no entry the test fails and the distribution changes. The named program acts on the database twice,
and not once. Step by step it needs three passes, a cell and some comparison. -/
def Tight : Prop := let φ := empty both
  (¬ Passes (shorten 0 (shown single)) (φ ∘ widen 0) ∧
    ¬ Same ((shown single).shadow φ) ((shorten 0 (shown single)).shadow (φ ∘ widen 0))) ∧
  (Acts (shown single) 2 ∧ ¬ Acts (shown single) 1) ∧
  Costs walked φ (3, 3, 18) ∧ ∀ a b N, Costs walked φ (a, b, N) → 3 ≤ a ∧ 1 ≤ b ∧ 1 ≤ N

section Prices
variable {C V W ι : Type} [LinearOrder C] [Fintype C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ}
  {φ : (dbRegs C V W K).Basis → ℂ} {op : ι → Op C V W K} {x : ℕ × ℕ × ℕ}
theorem price_pass (h : Price φ op x) : 1 ≤ x.1 ∨ ∀ o, ∃ M, op o = onOwn M := by
  cases h with
  | own M => exact .inr fun _ => ⟨_, rfl⟩
  | _ => exact .inl le_rfl
theorem price_count (h : Price φ op x) : (1 ≤ x.2.1 ∧ 1 ≤ x.2.2) ∨ ∀ o z z', db z ≠ db z' → op o z z' = 0 := by
  cases h with
  | own M => exact .inr fun _ _ _ n => if_neg n
  | add l => exact .inr fun _ z z' n => if_neg fun e => n (by rw [e]; rfl)
  | look L c v => exact .inl (by simp only; omega)
  | reflect L l =>
    rcases l.eq_empty_or_nonempty with rfl | h
    · refine .inr fun _ z z' n => ?_
      simp only [reflect, onDB, atCells, inputs, Finset.toList_empty, List.map_nil, List.toFinset_nil, Finset.compl_empty]
      split_ifs with a b
      exacts [(n (funext fun c => by simpa [keep] using congrFun b c)).elim, rfl, rfl]
    · exact .inl (by have := h.card_pos; simp only; omega)
end Prices

abbrev B₂ := (regs (Fin 2) (ZMod 2) Unit 1).Basis
/-- The slot holds the input 0 and the output y. -/
def at0 (y : ZMod 2) : B₂ := (fun _ => 0, fun _ => y, ())
/-- The database with the value y at the input 0. -/
def one0 (y : ZMod 2) : DB (Fin 2) (ZMod 2) := update (fun _ => none) 0 (some y)
/-- The query as one operation. -/
def asks : Op (Fin 2) (ZMod 2) Unit 1 :=
  Extract.query (T := Unit) (R := fun _ : Empty => Unit) ∅ Finset.univ fun c => .ask (.hash c) .ret
theorem shown_eq : shown single = .act 0 (fun _ => asks) fun _ => measuring (fun D => onDB (part (· = D))) .ret := by
  rw [shown, single, named, if_pos rfl, named, asks]
theorem walked_eq : walked = .act 0 (fun _ => reflect ∅ .univ) fun _ => .act 0 (fun _ => add .univ) fun _ =>
    .act 0 (fun _ => reflect ∅ .univ) fun _ => measuring (fun D => onDB (part (· = D))) .ret := by
  rw [walked, single, stepped_plain, stepped]
theorem not_within : ¬ Within 0 (asks *ᵥ empty both) := fun w =>
  builds.1.2.2.2.2 (shown_eq ▸ ⟨within_empty both, fun _ => ⟨w, fun _ => w.part _⟩⟩)
theorem root_ne : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
theorem reflect_moves : reflect (V := ZMod 2) (W := Unit) (∅ : Finset (Fin 2)) (.univ : Finset (Fin 1))
    (mk (at0 0) (one0 0)) (mk (at0 0) fun _ => none) ≠ 0 := by
  have e : (Finset.univ : Finset (Fin 1)).image (mk (at0 0) (one0 0)).1 = {0} := by ext c; simp [at0, mk, eq_comm]
  rw [reflect, inputs_eq, e]
  have k : keep ({0}ᶜ : Finset (Fin 2)) (one0 0) = keep {0}ᶜ fun _ => none := funext fun c => by
    by_cases h : c = 0 <;> simp [keep, one0, h]
  simp only [onDB, Extract.own_mk, Extract.db_mk, if_true, atCells, k]
  simp [unpack, one0, Extract.swap]
theorem add_moves (y : ZMod 2) : add (C := Fin 2) (W := Unit) (.univ : Finset (Fin 1)) (mk (at0 1) (one0 y))
    (mk (at0 0) (one0 y)) = if y = 1 then 1 else 0 := by
  simp [Steps.add, one0, at0, mk, db, funext_iff, eq_comm]

theorem born_off {S : Regs} {m : ℕ} (op : Fin (m + 1 + 1) → Matrix S.Basis S.Basis ℂ) (ψ : S.Basis → ℂ) (o : Fin (m + 1))
    (h : op o.succ *ᵥ ψ = 0) : born op ψ o.succ = 0 := by
  unfold born
  dsimp only
  split_ifs
  · simp [PMF.ofFintype_apply, h, mass]
  · simp [PMF.pure_apply, Fin.succ_ne_zero]
/-- The databases, numbered as outcomes of the last measurement. -/
abbrev outcome := (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := DB (Fin 2) (ZMod 2)))).symm).symm
theorem last_zero (E : DB (Fin 2) (ZMod 2)) (h0 : E ≠ outcome 0) (h1 : E 0 ≠ none) (φ) :
    wp ((shorten (S := regs (Fin 2) (ZMod 2) Unit 1) (Q := Empty) (A := fun _ => Unit) 0
      (measuring (fun D => onDB (part (· = D))) .ret)).shadow φ) (fun D => ind (D = E)) = 0 := by
  rw [measuring, shorten_act, Tree.shadow]
  refine ENNReal.tsum_eq_zero.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact mul_eq_zero.2 (.inr (ind_false h0.symm))
  · by_cases h : outcome i = E
    · refine mul_eq_zero.2 (.inl (born_off _ _ _ ?_))
      simp only [cut, Fin.cons_succ, ← mulVec_mulVec]
      funext z
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun y _ => mul_eq_zero.2 (.inl ?_)
      have hz : db (widen 0 z) ≠ E := fun e => by
        have := z.2.2.2.2
        rw [show z.2.2.2.1 = E from e] at this
        exact (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 this)) (Finset.mem_univ 0)) h1
      simp only [submatrix_apply, onDB, part, diagonal_apply, h]
      split_ifs <;> first | rfl | contradiction
    · exact mul_eq_zero.2 (.inr (ind_false h))

theorem tight : Tight := by
  have r := runs (fun _ _ D => D) single both ⊥ 1 1 0 0 0 (spends_of_counts builds.1.2.1)
  refine ⟨⟨fun h => ?_, fun u => ?_⟩, ⟨r.1, fun h => ?_⟩, by simpa [price] using r.2.2.2.2.1, fun a b N h => ?_⟩
  · rw [shown_eq, shorten_act] at h
    refine not_within (within_op (op := fun _ : Fin 1 => asks) (within_empty both) (fun z hz => by_contra fun n => hz ?_) 0)
    simpa [cut, mulVec_diagonal, n] using congrFun h.1 z
  · obtain ⟨v, hv⟩ : ∃ v : ZMod 2, one0 v ≠ outcome 0 := by
      by_contra! h
      simpa [one0] using congrFun ((h 0).trans (h 1).symm) 0
    have e : chance ((· = one0 v) <$> (shown single).shadow (empty both)) =
        chance ((· = one0 v) <$> (shorten 0 (shown single)).shadow (empty both ∘ widen 0)) := by
      unfold chance Env.Pr Env.law
      rw [show lawWith Env.closed.answer _ = lawWith Env.closed.answer _ from funext fun s => (u.map (· = one0 v)) _ _ s]
    rw [one0, builds.1.2.2.1 0 v, shown_eq, shorten_act, chance_eq, map_eq, wp_bind, Tree.shadow, wp_draw,
      ENNReal.tsum_eq_zero.2 fun i => mul_eq_zero.2 (.inr ?_)] at e
    · norm_num at e
    · refine Fin.cases ?_ (fun i => ?_) i <;> exact last_zero _ hv (by simp [one0]) _
  · rw [shown_eq] at h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · obtain ⟨M, e⟩ := h 0
      exact not_within ((show asks = onOwn M from e) ▸ ((Extract.sparse _ Unit Empty _ (fun _ => Unit) _ _ 0 ∅).2 (within_empty both)).2.2.2.1 M)
    · rcases h 0 with ⟨h, -⟩ | ⟨h, -⟩
      · obtain ⟨M, e⟩ := h 0
        obtain ⟨D, hD⟩ := exists_ne (outcome 0)
        have e₁ := congrFun (congrFun e (mk (at0 0) (outcome 0))) (mk (at0 0) (outcome 0))
        have e₂ := congrFun (congrFun e (mk (at0 0) D)) (mk (at0 0) D)
        simp [onDB, onOwn, part, hD] at e₁ e₂
        exact one_ne_zero (e₁.trans e₂.symm)
      · exact absurd h (by simp)
  · rw [walked_eq] at h
    have moved : db (mk (at0 0) (one0 0)) ≠ db (mk (at0 0) fun _ : Fin 2 => (none : Option (ZMod 2))) := fun e => by
      simpa [one0] using congrFun e 0
    have cell {φ x} (p : Price φ (fun _ : Fin 1 => reflect (V := ZMod 2) (W := Unit) (∅ : Finset (Fin 2))
        (.univ : Finset (Fin 1))) x) : 1 ≤ x.1 := (price_pass p).resolve_right fun n => by
      obtain ⟨M, e⟩ := n 0
      exact reflect_moves (e ▸ if_neg moved)
    obtain ⟨x₁, y₁, l₁, p₁, h⟩ := h.resolve_left fun f => by obtain ⟨_, r, -, f⟩ := f 0; cases r <;> cases f
    obtain ⟨x₂, y₂, l₂, p₂, h⟩ := (h 0).resolve_left fun f => by obtain ⟨_, r, -, f⟩ := f 0; cases r <;> cases f
    obtain ⟨x₃, y₃, l₃, p₃, -⟩ := (h 0).resolve_left fun f => by obtain ⟨_, r, -, f⟩ := f 0; cases r <;> cases f
    have := (price_pass p₂).resolve_right fun f => by
      obtain ⟨M, e⟩ := f 0
      have e₀ := add_moves 0; have e₁ := add_moves 1
      rw [e] at e₀ e₁
      simp [onOwn] at e₀ e₁
      exact one_ne_zero (e₁.symm.trans e₀)
    have := (price_count p₁).resolve_right fun n => reflect_moves (n 0 _ _ moved)
    have := cell p₁; have := cell p₃
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at l₁ l₂ l₃
    omega
end Aggregate.Quantum.Witness
