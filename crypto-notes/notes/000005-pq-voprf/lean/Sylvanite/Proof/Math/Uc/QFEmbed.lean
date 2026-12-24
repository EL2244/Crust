import Sylvanite.Proof.Math.Uc.QFLeftDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainReal
import Sylvanite.Proof.Math.Nizk.RomSound
import Sylvanite.Proof.Math.Sample.Small
/-! A game on a larger register that acts on an embedded copy of the smaller one. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {K : Type} {R : K → Type} {β : Type}

def Query.nil (M : Reg K) : Query R M where
  at' _ := none
  σ _ := Equiv.refl _
  dom _ _ h := by cases h
  reads _ _ _ _ := rfl
  keeps _ _ := rfl

/-- On the image of `j`, the query `q'` does what `q` does and lands in the image of `j'`. -/
structure Query.Match {M M' : Reg K} (j j' : M.W → M'.W) (q : Query R M) (q' : Query R M') : Prop where
  at' : ∀ w, q'.at' (j w) = q.at' w
  σ : ∀ G w, q'.σ G (j w) = j' (q.σ G w)

/-- One call and its emulation. -/
inductive Emu {M M' : Reg K} (ι : M.W → M'.W) : {γ : Type} → GameX R M β γ → GameX R M' β γ → Prop
  | pure {γ} (a : γ) : Emu ι (.pure a) (.pure a)
  | act (I : Instr M.W) (J : Instr M'.W) (h : J.n = I.n) :
      (∀ i w' v, J.K i w' (ι v) = extend ι (fun w => I.K (i.cast h) w v) 0 w') →
      Emu ι (askX (.inl (.inl (.act I)))) (Fin.cast h <$> askX (.inl (.inl (.act J))))
  | query (q q₀ q₁ q₂ j₁ j₂) : Injective j₁ → Injective j₂ → Query.Match ι j₁ (.nil M) q₀ →
      Query.Match j₁ j₂ q q₁ → Query.Match j₂ ι (.nil M) q₂ →
      Emu ι (askX (.inl (.inl (.query q)))) (askX (.inl (.inl (.query q₀))) >>= fun _ =>
        askX (.inl (.inl (.query q₁))) >>= fun _ => askX (.inl (.inl (.query q₂))))
  | ap (x : AP R) : Emu ι (askX (.inl (.inr x))) (askX (.inl (.inr x)))
  | meas (e : Part R → β) : Emu ι (askX (.inr e)) (askX (.inr e))

variable [DecidableEq K] [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)]

section
variable {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] {D : Finset K}
  {i : Ket W} {i' : Ket W'}
abbrev mkReg (W : Type) [Fintype W] [DecidableEq W] (D : Finset K) (i : Ket W) : Reg K :=
  { W := W, D := D, init := i }

/-- Extension by zero. -/
noncomputable def ext0 (i' : Ket W') (j : W → W') (ψ : Vec (Bas R (mkReg W D i))) :
    Vec (Bas R (mkReg W' D i')) := fun b => extend j (fun w => ψ (w, b.2)) 0 b.1

variable {j j' : W → W'} {ψ : Vec (Bas R (mkReg W D i))}

theorem ext0_in (hj : Injective j) (w db) : ext0 i' j ψ (j w, db) = ψ (w, db) :=
  hj.extend_apply _ _ _
theorem ext0_out {w'} (h : ¬ ∃ w, j w = w') (db) : ext0 i' j ψ (w', db) = 0 :=
  extend_apply' _ _ _ h

theorem ext0_ext (hj : Injective j) {φ : Vec (Bas R (mkReg W' D i'))}
    (h₁ : ∀ w db, φ (j w, db) = ψ (w, db)) (h₂ : ∀ w' db, (¬ ∃ w, j w = w') → φ (w', db) = 0) :
    φ = ext0 i' j ψ := by
  funext ⟨w', db⟩
  by_cases h : ∃ w, j w = w'
  · obtain ⟨w, rfl⟩ := h; rw [h₁, ext0_in hj]
  · rw [h₂ _ _ h, ext0_out h]

theorem swap_ext0 (hj : Injective j) (x : D) :
    swap (M := mkReg W' D i') x (ext0 i' j ψ) = ext0 i' j (swap (M := mkReg W D i) x ψ) :=
  ext0_ext hj (fun w db => by simp only [swap_apply, put, ext0_in hj])
    fun w' db h => by simp only [swap_apply, put, ext0_out h]; simp

theorem take_ext0 (hj : Injective j) (x : D) (r) :
    take (M := mkReg W' D i') x r (ext0 i' j ψ) = ext0 i' j (take (M := mkReg W D i) x r ψ) :=
  ext0_ext hj (fun w db => by simp only [take_apply, put, ext0_in hj])
    fun w' db h => by simp only [take_apply, put, ext0_out h]; simp

theorem proj_ext0 (hj : Injective j) (p : Db R (mkReg W D i) → Prop) :
    proj (fun b : Bas R (mkReg W' D i') => p b.2) (ext0 i' j ψ) =
      ext0 i' j (proj (fun b => p b.2) ψ) :=
  ext0_ext hj (fun w db => by by_cases e : p db <;> simp [proj, e, ext0_in hj])
    fun w' db h => by by_cases e : p db <;> simp [proj, e, ext0_out h]

theorem nsq_ext0 (hj : Injective j) : nsq (ext0 i' j ψ) = nsq ψ := by
  simp only [nsq, Fintype.sum_prod_type]
  refine (Fintype.sum_of_injective j hj _ _ (fun w' h => ?_) fun w => ?_).symm
  · simp [ext0_out h]
  · simp only [ext0_in hj]

variable {q : Query R (mkReg W D i)} {q' : Query R (mkReg W' D i')} {L : Log K R}

theorem swapAt_ext0 (hj : Injective j) (h : ∀ w, q'.at' (j w) = q.at' w) :
    swapAt L q' (ext0 i' j ψ) = ext0 i' j (swapAt L q ψ) := by
  refine ext0_ext hj (fun w db => ?_) fun w' db hw => ?_
  · have ht : target L q' (j w) = target L q w :=
      Option.ext fun x => by rw [target_eq_some, target_eq_some, h]
    cases e : target L q w with
    | none => rw [swapAt_of_none (ht.trans e), swapAt_of_none e, ext0_in hj]
    | some x => rw [swapAt_of_some (ht.trans e), swapAt_of_some e, swap_ext0 hj, ext0_in hj]
  · cases e : target L q' w' with
    | none => rw [swapAt_of_none e, ext0_out hw]
    | some x => rw [swapAt_of_some e, swap_ext0 hj, ext0_out hw]

theorem cquery_ext0 (hj : Injective j) (hj' : Injective j') (h : Query.Match j j' q q') :
    cquery L q' (ext0 i' j ψ) = ext0 i' j' (cquery L q ψ) := by
  have a' : ∀ w, q'.at' (j' w) = q.at' w := fun w => by
    have G : ∀ c, R c := fun _ => Classical.arbitrary _
    obtain ⟨v, rfl⟩ := (q.σ G).surjective w
    rw [← h.σ, q'.keeps, h.at', q.keeps]
  rw [cquery_eq, cquery_eq, swapAt_ext0 hj h.at', ← swapAt_ext0 hj' a']
  congr 1
  generalize swapAt L q ψ = φ
  refine ext0_ext hj' (fun w db => ?_) fun w' db hw => ?_
  · rw [ctrl_apply, ctrl_apply]
    refine Eq.trans ?_ (ext0_in (i' := i') hj _ _)
    congr 2
    rw [src, Equiv.symm_apply_eq]
    exact ((h.σ _ _).trans (congrArg j' (Equiv.apply_symm_apply _ _))).symm
  · rw [ctrl_apply]
    refine ext0_out ?_ _
    rintro ⟨w, e⟩
    rw [src, eq_comm, Equiv.symm_apply_eq] at e
    exact hw ⟨_, (h.σ _ _).symm.trans e.symm⟩

theorem cquery_nil {M : Reg K} (L) (ψ : Vec (Bas R M)) : cquery L (.nil M) ψ = ψ :=
  funext fun b => (cquery_of_none (by simp [target, Query.nil]) ψ).trans rfl

theorem Emu.wp (hj : Injective j) {γ} {a : GameX R (mkReg W D i) β γ} {b : GameX R (mkReg W' D i') β γ}
    (h : Emu (M := mkReg W D i) (M' := mkReg W' D i') j a b) (L F ψ) :
    wp (a.sim coX L) (fun o φ => F o (ext0 i' j φ)) ψ = wp (b.sim coX L) F (ext0 i' j ψ) := by
  cases h with
  | pure a => rfl
  | act I J hn hK =>
    simp only [askX, sim_map, sim_ask, coX, co, wp_map, wp_query]
    refine (Fintype.sum_equiv (finCongr hn) _ _ fun n => ?_).symm
    show F _ _ = F _ _
    congr 1
    refine ext0_ext hj (fun w db => ?_) fun w' db hw => ?_
    all_goals
      show ∑ v', J.K n _ v' * ext0 i' j ψ (v', db) = _
      rw [← Fintype.sum_of_injective j hj (fun v => J.K n _ (j v) * ψ (v, db)) _
        (fun w' h => by simp [ext0_out h]) fun w => by rw [ext0_in hj]]
    · simp only [hK, hj.extend_apply]; rfl
    · simp [hK, extend_apply' _ _ _ hw]
  | query q q₀ q₁ q₂ j₁ j₂ h₁ h₂ m₀ m₁ m₂ =>
    simp only [askX, sim_bind, sim_ask, coX, wp_bind]
    erw [wp_co_query, wp_co_query, wp_co_query, wp_co_query]
    rw [cquery_ext0 hj h₁ m₀, cquery_ext0 h₁ h₂ m₁, cquery_ext0 h₂ hj m₂, cquery_nil, cquery_nil]
  | ap x =>
    simp only [askX, sim_ask, coX]
    cases x with
    | prog q r => rfl
    | ask q =>
      show Quantum.wp (cread q L) _ _ = Quantum.wp (cread q L) _ _
      cases e : L.get q with
      | some r => rw [cread_of_some e, cread_of_some e]; rfl
      | none =>
        by_cases hq : q ∈ D
        · rw [wp_cread_in (M := mkReg W D i) ⟨q, hq⟩ e, wp_cread_in (M := mkReg W' D i') ⟨q, hq⟩ e]
          simp only [swap_ext0 hj, take_ext0 hj]
        · rw [wp_cread_out (M := mkReg W D i) hq e, wp_cread_out (M := mkReg W' D i') hq e]
  | meas e =>
    simp only [askX, sim_ask, coX, wp_map, wp_cmeas]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (F _) (proj_ext0 hj fun db => e (view L db) = k).symm
end

theorem emu_val {M M' : Reg K} (hD : M'.D = M.D) {ι : M.W → M'.W} (hι : Injective ι)
    (h0 : M'.init.1 = extend ι M.init.1 0) {X α : Type} {RX : X → Type}
    {a : ∀ x, GameX R M β (RX x)} {b : ∀ x, GameX R M' β (RX x)} (h : ∀ x, Emu ι (a x) (b x))
    (c : Comp X RX α) (g : α → ℝ≥0∞) :
    wp ((c.subst a).sim coX []) (out fun o => g o.1) (start R M) =
      wp ((c.subst b).sim coX []) (out fun o => g o.1) (start R M') := by
  rcases M with @⟨W, f, d, D, i⟩
  rcases M' with @⟨W', f', d', D', i'⟩
  obtain rfl : D' = D := hD
  have e : start R (mkReg W' D' i') = ext0 i' ι (start R (mkReg W D' i)) :=
    ext0_ext hι (fun w db => by
      simp only [start]; rw [show i'.1 = _ from h0, hι.extend_apply]) fun w' db hw => by
      simp only [start]; rw [show i'.1 = _ from h0, extend_apply' _ _ _ hw]; simp
  rw [sim_subst, sim_subst]
  refine Eq.trans ?_ ((wp_sim_embed (ext0 i' ι) (fun x s F ψ => (h x).wp hι s F ψ) c [] _ _).trans
    (congrArg _ e.symm))
  congr 1
  funext o φ
  simp only [out, nsq_ext0 hι]

end Sylvanite.Quantum
