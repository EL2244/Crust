import GyreHelped.Engine.Witness.Relay.Signed
/-! # The value zero of `G`

A move calls `G` at most once, and only a call of `G` or a move of round 3 does. Each new value is uniform, so a program with `n` such
moves leaves the value zero in the table with chance at most `n/q^640` (`zero_chance`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck
open Finset hiding image
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField} {α : Type} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L}

/-- A call of the private oracle `G`. -/
def isG : Empty ⊕ Oracle p L → Bool | .inr (.g _) => true | _ => false
/-- The table holds the value zero of `G`. -/
def ZeroHit (T : Tab p L) : Prop := ∃ z, T (.g z) = some 0

theorem tab_zero (q' : Inner p L α) {n : ℕ} (h : q'.Calls isG n) (T : Tab p L) :
    mean (lawWith tabHost q' T) (fun r => ind (ZeroHit r.2)) ≤ ind (ZeroHit T) + n * (Fintype.card (Fin 640 → Fq) : ℝ≥0∞)⁻¹ := by
  refine mean_lawWith_le_calls (Ψ := fun T => ind (ZeroHit T)) (Inv := fun _ _ => True) (c := fun _ => false)
    (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => ?_) h.law (Prog.Calls.none q' 0).law trivial
  rcases x with e | z
  · exact e.elim
  cases hz : T z with
  | some v => simp only [tabHost, hz, mean_pure]; exact le_self_add
  | none =>
    simp only [tabHost, hz, mean_map]
    by_cases hc : ∃ y, z = .g y
    · obtain ⟨y, rfl⟩ := hc
      refine (mean_ind_mono (E' := fun v => ZeroHit T ∨ v = 0) _ fun v _ hv => ?_).trans ((mean_ind_or_le _ _ _).trans ?_)
      · obtain ⟨z', h1⟩ := hv
        by_cases e : z' = y
        · subst e; rw [update_self] at h1; exact .inr (Option.some.inj h1)
        · rw [update_of_ne (by simpa using e)] at h1; exact .inl ⟨z', h1⟩
      · rw [mean_const, mean_ind_eq]
        exact add_le_add le_rfl (le_of_eq ((PMF.uniformOfFintype_apply _).trans (one_mul _).symm |>.trans (by simp only [isG, Bool.toNat_true, Nat.cast_one])))
    · refine (mean_le _ fun v _ => ind_mono fun hv => ?_).trans le_self_add
      obtain ⟨z', h1⟩ := hv
      exact ⟨z', by rwa [update_of_ne fun e => hc ⟨z', e.symm⟩] at h1⟩

theorem ask_noG {z : Oracle p L} (hz : isG (.inr z) = false) : (ask (Q := Empty) (R := fun _ => Unit) z).Calls isG 0 :=
  Prog.Calls.call_zero hz 0
theorem procStep_noG (ω : Table p L) (mv : Move p L) (n : PId) (s : State p L) :
    (procStep (Q := Empty) (R := fun _ => Unit) E sl (fun _ _ _ _ v => v) ω mv n s).Calls isG 0 := by
  have step {κ : ℕ} {β : Type} (mk : Marks p κ) j cv sent (c : Plan κ Fq β) x said :
      (stepPlan (L := L) (Q := Empty) (R := fun _ => Unit) mk j cv sent c mv x said).Calls isG 0 := by
    unfold stepPlan
    split
    · exact Prog.Calls.pure _ _
    · split <;> first | exact Prog.Calls.pure _ _ | exact (ask_noG rfl).map
  unfold procStep
  split
  · split
    · split
      · exact (step ..).map
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  · split
    · split
      · exact (step ..).map
      · split <;> exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
theorem shareOf_noG (a : Name p) (j : Fin p.N) (named : ℕ → Fin p.M → Layer.Share L p.N) :
    (shareOf (Q := Empty) (R := fun _ => Unit) a j named).Calls isG 0 := by
  unfold shareOf
  refine c0_bind (c0_each fun b => ?_) fun _ => Prog.Calls.pure _ 0
  split_ifs
  exacts [Prog.Calls.pure _ _, ask_noG rfl, Prog.Calls.pure _ _]

theorem answer_g (ω : Table p L) (mv : Move p L) (s : State p L) :
    (answer (Q := Empty) (R := fun _ => Unit) H E sl ω mv s).Calls isG (readsG mv).toNat := by
  have dg : ∀ (k : PK) (m : Bytes), (digest (fun x => (pure (H x) : Act p L Empty (fun _ => Unit) Out)) k m).Calls isG 0 :=
    fun k m => (Prog.Calls.digest (k := 0) (fun _ => Prog.Calls.pure _ 0) k m).mono (by simp)
  cases mv with
  | coin x => exact (ask_noG rfl).map
  | oracle x => exact (Prog.Calls.call_one _).map
  | deal n nm => exact procStep_noG ω _ n s
  | take n nm got => exact procStep_noG ω _ n s
  | send n => exact procStep_noG ω _ n s
  | shown n o => exact procStep_noG ω _ n s
  | echo n => exact procStep_noG ω _ n s
  | pass n => exact procStep_noG ω _ n s
  | lists n Ls => exact procStep_noG ω _ n s
  | sealed n Ls => exact procStep_noG ω _ n s
  | toss n => exact procStep_noG ω _ n s
  | start j r t => exact Prog.Calls.pure _ _
  | keygen x r => exact Prog.Calls.pure _ _
  | join n ns => exact Prog.Calls.pure _ _
  | nonce i => exact Prog.Calls.pure _ _
  | accept i lab named => simp only [answer, answerWith]; split <;> exact Prog.Calls.pure _ _
  | receive i r rc => exact Prog.Calls.pure _ _
  | handoff n rq named =>
    simp only [answer, answerWith]
    split
    · split
      · split
        · split_ifs
          · refine c0_bind (calls_mapM _ (fun g => c0_bind (c0_each fun b => ?_) fun _ => Prog.Calls.pure _ 0) _)
              fun _ => Prog.Calls.pure _ 0
            split_ifs
            exacts [Prog.Calls.pure _ _, ask_noG rfl, Prog.Calls.pure _ _]
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | round1 a j msg =>
    simp only [answer, answerWith]
    split
    · split_ifs
      · exact c0_bind (shareOf_noG _ _ _) fun _ => c0_bind (ask_noG rfl) fun _ => Prog.Calls.pure _ 0
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | round2 a j e =>
    simp only [answer, answerWith]
    split
    · split_ifs
      · exact c0_bind (dg _ _) fun _ => c0_bind (shareOf_noG _ _ _) fun _ => c0_bind (ask_noG rfl) fun _ => Prog.Calls.pure _ 0
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | round3 a j psi psi' =>
    simp only [answer, answerWith]
    split
    · split_ifs
      · refine (dg _ _).bind_le (b := 1) (fun _ => ?_) le_rfl
        split_ifs
        · exact Prog.Calls.sample_bind fun _ => (Prog.Calls.call_one _).bind_le (b := 0) (fun _ =>
            c0_bind (ask_noG rfl) fun _ => c0_bind (shareOf_noG _ _ _) fun _ => Prog.Calls.pure _ 0) le_rfl
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _

/-- **The value zero of `G`** comes with chance at most `n/q^640` in a program with `n` calls of `G` and moves of round 3. -/
theorem zero_chance (ω : Table p L) {𝒜 : Prg p L α} {n : ℕ} (h : 𝒜.Calls readsG n) (s : State p L) :
    mean (lawWith (host H E sl ω) 𝒜 (s, fun _ => none)) (fun r => ind (ZeroHit r.2.2)) ≤
      n * (Fintype.card (Fin 640 → Fq) : ℝ≥0∞)⁻¹ := by
  refine (mean_lawWith_le_calls (Ψ := fun st : State p L × Tab p L => ind (ZeroHit st.2)) (Inv := fun _ _ => True)
    (δ := (Fintype.card (Fin 640 → Fq) : ℝ≥0∞)⁻¹) (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun mv st _ _ _ => ?_) h.law
    (Prog.Calls.none 𝒜 0).law trivial).trans ?_
  · simp only [host, mean_map]
    exact tab_zero _ (answer_g ω mv st.1) st.2
  · rw [ind_neg (by rintro ⟨_, h⟩; cases h), zero_add]

/-- A table that the run leaves, with no coin on a node and no value zero of `G`, is part of answers with neither. -/
theorem exists_fix' (ω : Table p L) {𝒜 : Prg p L α} {s : State p L} {r : α × State p L × Tab p L}
    (hr : r ∈ (lawWith (host H E sl ω) 𝒜 (s, fun _ => none)).support) (hn : ¬ NodeHit r.2.2) (hz : ¬ ZeroHit r.2.2) :
    ∃ O : Fix p L, O.Ok ∧ Agrees O r.2.2 ∧ (∀ z, Off (O (.coin z))) ∧ ∀ z, O (.g z) ≠ 0 := by
  obtain ⟨O, h1, h2, h3⟩ := exists_fix ω hr hn
  refine ⟨fun z => match z with | .g y => (r.2.2 (.g y)).getD 1 | z => O z, fun z => ?_, fun z v h => ?_, h3, fun z => ?_⟩
  · cases z with
    | g y => exact PMF.mem_support_uniformOfFintype _
    | _ => exact h1 _
  · cases z with
    | g y => simp [h]
    | _ => exact h2 _ _ h
  · cases h : r.2.2 (.g z) with
    | none => simp only [h]; exact one_ne_zero
    | some v => simp only [h]; rintro rfl; exact hz ⟨z, h⟩
end GyreHelped.Engine.Witness
