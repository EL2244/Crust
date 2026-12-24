import RobustTables.Proof.After.TablesFix

/-! # The table of the middle game, from the tables of the translator

A tag goes to one cell by an injective map, and the masks of a dispute move by an involution. So the law stays. -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
open MoulinCores (Blur Sim coupled_maps coupled_seq coupled_unif)
open MoulinCores.Wire.Relay (both mean_aside)
open MoulinCores.Wire.Pads (ro_eq)
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (γ : Wires X)
attribute [-instance] instDecidableEqSum instDecidableEqProd

/-- The law of a cell. -/
abbrev cellLaw : (s : Spot p) → PMF ((fun _ : Spot p => Tag) s) := fun _ => unif Tag
/-- The key is the true key of a party outside `C⁺`. -/
def True' (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed) : Prop := j ∉ C' ∧ k.Right C' (({} : Desk X.R).setting []) (secs γ v) v i j
theorem True'.unique {C' : Finset p.Party} {γ : Wires X} {v i j} {k k' : X.Keyed} (h : True' C' γ v i j k) (h' : True' C' γ v i j k') (e : k.kind = k'.kind) :
    k = k' := by
  rcases k with k | ⟨b, k⟩ <;> rcases k' with k' | ⟨b', k'⟩
  · exact congrArg _ (h.2.trans h'.2.symm)
  · cases e
  · cases e
  · obtain rfl : b = b' := Option.some.inj e
    exact congrArg _ (h.2.trans h'.2.symm)
/-- The move of the masks of a dispute. -/
def shift (d : X.Dispute) (ω : X.Weights) (r : Sym2 p.Party → X.Both) : Sym2 p.Party → X.Both := fun e =>
  if Meets C e then r e else sketch d ω (gathered e.out.1 d.view fun l _ => γ (.pads l) e) (r e)
theorem shift_shift (d : X.Dispute) (ω : X.Weights) : Involutive (shift C γ d ω) := fun r => funext fun e => by
  unfold shift
  split_ifs
  · rfl
  · simp only [sketch, sub_sub_cancel]

abbrev Wide (X : Firm p) := Prog (X.After ⊕ Spot p) (Two After.Val fun _ => Tag)
def old (z : X.After) : Wide X z.Val := call (R := Two After.Val fun _ : Spot p => Tag) (.inl z)
def cell (s : Spot p) : Wide X Tag := call (R := Two After.Val fun _ : Spot p => Tag) (.inr s)
/-- The weights of a dispute are read before its masks. -/
def soon : (z : X.After) → Prog X.After After.Val z.Val
  | .inr d => call (R := After.Val) (.inl (.weights d)) >>= fun _ => call (R := After.Val) (.inr d)
  | .inl z => call (R := After.Val) (.inl z)
/-- An entry of the table of the middle game, as code. -/
def turn : (z : X.After) → Wide X z.Val
  | .inl (.tag v i j k) => if True' C' γ v i j k then cell (v, i, j, k.kind) else old (.inl (.tag v i j k))
  | .inl (.lanes v i s) => old (.inl (.lanes v i s))
  | .inl (.weights d) => old (.inl (.weights d))
  | .inl (.known l) => old (.inl (.known l))
  | .inr d => old (.inl (.weights d)) >>= fun ω : X.Weights => shift C γ d ω <$> old (.inr d)

/-- The table of the middle game beside the cells and the table of the translator. -/
structure Views (T : Tab (After.Val (X := X))) (u : Tab (fun _ : Spot p => Tag) × Tab (After.Val (X := X))) : Prop where
  tag : ∀ v i j k, T (.inl (.tag v i j k)) = if True' C' γ v i j k then u.1 (v, i, j, k.kind) else u.2 (.inl (.tag v i j k))
  rest : ∀ z : X.Late, (∀ v i j k, z ≠ .tag v i j k) → T (.inl z) = u.2 (.inl z)
  masks : ∀ d, T (.inr d) = none ∧ u.2 (.inr d) = none ∨
    ∃ ω r, u.2 (.inl (.weights d)) = some ω ∧ u.2 (.inr d) = some r ∧ T (.inr d) = some (shift C γ d ω r)
variable {C C' γ} {T : Tab (After.Val (X := X))} {u : Tab (fun _ : Spot p => Tag) × Tab (After.Val (X := X))}

/-- One entry is read on both sides. -/
theorem Views.same (h : Views C C' γ T u) (z : X.Late) (hz : ∀ v i j k, z = .tag v i j k → ¬ True' C' γ v i j k) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Views C C' γ r.2 r'.2 ∧ r'.2.2 (.inl z) = some r'.1) 1 0
      (ro After.law (.inl z) T) (lawWith (both cellLaw (ro After.law)) (old (.inl z)) u) := by
  have e : T (.inl z) = u.2 (.inl z) := by
    by_cases a : ∃ v i j k, z = .tag v i j k
    · obtain ⟨v, i, j, k, rfl⟩ := a
      rw [h.tag, if_neg (hz _ _ _ _ rfl)]
    · exact h.rest z fun v i j k b => a ⟨v, i, j, k, b⟩
  rw [old, lawWith_call, both, ro_eq, ro_eq, e, PMF.map_comp]
  refine coupled_maps _ fun w hw => ⟨rfl, ⟨fun v i j k => ?_, fun y hy => ?_, fun d => ?_⟩, ?_⟩ <;> dsimp only [comp_apply]
  · by_cases a : Late.tag v i j k = z
    · subst a
      rw [update_self, update_self, if_neg (hz _ _ _ _ rfl)]
    · rw [update_of_ne (by simpa using a), update_of_ne (by simpa using a), h.tag]
  · by_cases a : y = z
    · subst a
      rw [update_self, update_self]
    · rw [update_of_ne (by simpa using a), update_of_ne (by simpa using a), h.rest y hy]
  · rw [update_of_ne (by simp), update_of_ne (by simp)]
    refine (h.masks d).imp id fun ⟨ω, r, a, b⟩ => ⟨ω, r, ?_, b⟩
    by_cases c : Late.weights d = z
    · subst c
      rw [a] at hw
      rw [update_self]
      exact congrArg some ((PMF.mem_support_pure_iff _ _).1 hw)
    · rw [update_of_ne (by simpa using c), a]
  · exact update_self ..

theorem views_sim : Sim (Views C C' γ) (fun z T => lawWith (ro After.law) (soon z) T)
    fun z u => lawWith (both cellLaw (ro After.law)) (turn C C' γ z) u := fun z T u h => by
  have plain (z : X.Late) (hz : ∀ v i j k, z = .tag v i j k → ¬ True' C' γ v i j k) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Views C C' γ r.2 r'.2) 1 0
        (lawWith (ro After.law) (soon (.inl z)) T) (lawWith (both cellLaw (ro After.law)) (old (.inl z)) u) := by
    rw [soon, lawWith_call]
    exact (h.same z hz).mono (fun _ _ e => ⟨e.1, e.2.1⟩) le_rfl le_rfl
  rcases z with (⟨v, i, j, k⟩ | ⟨v, i, s⟩ | d | l) | d
  · dsimp only [turn]
    split_ifs with t
    · rw [soon, lawWith_call, cell, lawWith_call, both, ro_eq, ro_eq, h.tag, if_pos t, PMF.map_comp]
      refine coupled_maps _ fun w _ => ⟨rfl, fun v' i' j' k' => ?_, fun y hy => ?_, fun d => ?_⟩ <;> dsimp only [comp_apply]
      · by_cases a : Late.tag v' i' j' k' = .tag v i j k
        · cases a
          rw [update_self, update_self, if_pos t]
        · rw [update_of_ne (by simpa using a), h.tag]
          split_ifs with t'
          · refine (update_of_ne (fun b => a ?_) _ _).symm
            obtain ⟨rfl, rfl, rfl, f⟩ : v' = v ∧ i' = i ∧ j' = j ∧ k'.kind = k.kind := by simpa using b
            rw [t'.unique t f]
          · rfl
      · rw [update_of_ne (by simpa using hy v i j k), h.rest y hy]
      · rw [update_of_ne (by simp)]
        exact h.masks d
    · exact plain _ fun _ _ _ _ e => by cases e; exact t
  · exact plain _ nofun
  · exact plain _ nofun
  · exact plain _ nofun
  · dsimp only [soon, turn]
    rw [lawWith_call_seq, lawWith_seq]
    refine coupled_seq (h.same (.weights d) nofun) ?_
    rintro ⟨_, T⟩ ⟨ω, u⟩ ⟨-, h, hω⟩
    dsimp only at h hω ⊢
    rw [lawWith_call, lawWith_map, old, lawWith_call, both, ro_eq, ro_eq, PMF.map_comp, PMF.map_comp]
    have rel (r : Sym2 p.Party → X.Both) : Views C C' γ (update T (.inr d) (some (shift C γ d ω r))) (u.1, update u.2 (.inr d) (some r)) := by
      refine ⟨fun v i j k => ?_, fun y hy => ?_, fun d' => ?_⟩ <;> dsimp only
      · rw [update_of_ne (by simp), update_of_ne (by simp), h.tag]
      · rw [update_of_ne (by simp), update_of_ne (by simp), h.rest y hy]
      · by_cases a : d' = d
        · subst a
          exact .inr ⟨ω, r, (update_of_ne (by simp) _ _).trans hω, update_self .., update_self ..⟩
        · rw [update_of_ne (by simpa using a), update_of_ne (by simpa using a), update_of_ne (by simp)]
          exact h.masks d'
    rcases h.masks d with ⟨a, b⟩ | ⟨ω', r, a, b, c⟩
    · rw [a, b]
      refine Coupled.map ((coupled_unif (shift_shift C γ d ω).toPerm.symm).mono ?_ le_rfl le_rfl)
      intro r r' e
      obtain rfl : r = shift C γ d ω r' := (Equiv.symm_apply_eq _).1 e
      exact ⟨rfl, rel r'⟩
    · obtain rfl : ω' = ω := Option.some.inj (a.symm.trans hω)
      rw [b, c, Option.elim_some, Option.elim_some, PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, rel r⟩

variable (C C' γ)
/-- **The law stays.** -/
theorem turn_law {β : Type} (D : Prog X.After After.Val β) (φ : β → ℝ≥0∞) (h1 : ∀ b, φ b ≤ 1) :
    mean (lazy After.law D fun _ => none) φ ≤ mean (lazy After.law (aside cellLaw (D.via (turn C C' γ))) fun _ => none) φ := by
  have e : Blur After.law D (D.via soon) := by
    have := blur_via (ν := After.law (X := X)) (k := call) (k' := soon) (fun z => by
      rcases z with z | d
      exacts [.refl _, (Blur.drop _ _).symm]) D
    rwa [via_self] at this
  have e' := e _ pure fun _ => none
  rw [bind_pure, bind_pure] at e'
  rw [e', Blur.lazy_ro, Blur.lazy_ro, mean_map, mean_map, mean_aside, lawWith_via, lawWith_via]
  have := (views_sim (C := C) (C' := C') (γ := γ)).run D (s := fun _ => none) (t := (fun _ => none, fun _ => none))
    ⟨fun _ _ _ _ => by simp, fun _ _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩ (fun r => φ r.1) (fun r => φ r.1) (fun _ => h1 _) fun _ _ e => by rw [e.1]
  rwa [one_mul, add_zero] at this
/-- A fixed function as a host. -/
def byFun {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (z : Z) (u : Unit) : PMF (V z × Unit) := .pure (g z, u)
theorem mean_fixed {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (D : Prog Z V β) (φ : β → ℝ≥0∞) :
    mean (fixed g D) φ = mean (lawWith (byFun g) D ()) fun r => φ r.1 := by
  rw [fixed_eq_lawWith, mean_map]; rfl
/-- Under fixed tables the code gives the entries of `turned`. -/
theorem turn_fixed {β : Type} (α : Lates X) (c : Cells p) (D : Prog X.After After.Val β) :
    lawWith (beside (V := fun _ : Spot p => Tag) (byFun α) c) (D.via (turn C C' γ)) () =
      lawWith (byFun (turned C C' γ α c)) D () := by
  rw [lawWith_via]
  refine congrArg (lawWith · D ()) (funext fun z => funext fun _ => ?_)
  have o (z : X.After) : lawWith (beside (V := fun _ : Spot p => Tag) (byFun α) c) (old z) () = .pure (α z, ()) := lawWith_call ..
  rcases z with (⟨v, i, j, k⟩ | ⟨v, i, s⟩ | d | l) | d
  · dsimp only [turn, byFun, turned]
    by_cases t : True' C' γ v i j k
    · rw [if_pos t, if_pos (show j ∉ C' ∧ _ from t)]; exact lawWith_call ..
    · rw [if_neg t, if_neg (show ¬ (j ∉ C' ∧ _) from t)]; exact o _
  · exact o _
  · exact o _
  · exact o _
  · dsimp only [turn]
    rw [lawWith_seq, o, PMF.pure_bind, lawWith_map, o, PMF.pure_map]
    rfl

instance (z : X.After) : Countable z.Val := by
  rcases z with (_ | _ | _ | l) | _
  · infer_instance
  · infer_instance
  · infer_instance
  · cases l <;> infer_instance
  · infer_instance
/-- **From the three fixed tables to random ones.** -/
theorem turn_le {Q Q' σ σ' β β' : Type} {A : Q → Type} {A' : Q' → Type} (G : (x : Q) → σ → PMF (A x × σ)) (G' : (x : Q') → σ' → PMF (A' x × σ'))
    (P : Prog (Q ⊕ X.After) (Two A After.Val) β) (P' : Prog ((Q' ⊕ X.After) ⊕ Spot p) (Two (Two A' After.Val) fun _ => Tag) β') (s : σ) (s' : σ')
    (φ : β × σ → ℝ≥0∞) (φ' : β' × σ' → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1)
    (h : ∀ α c, mean (lawWith (beside G (turned C C' γ α c)) P s) φ ≤
      mean (lawWith (beside (V := fun _ : Spot p => Tag) (beside G' α) c) P' s') φ') :
    mean (lawWith G (aside After.law P) s) φ ≤ mean (lawWith G' (aside After.law (aside cellLaw P')) s') φ' := by
  rw [mean_fold, mean_fold]
  refine (turn_law C C' γ _ φ h1).trans (lazy_le _ _ _ _ _ fun α => ?_)
  rw [fixed_fold, mean_fixed]
  refine aside_le _ _ _ _ _ _ _ _ _ fun c => ?_
  rw [turn_fixed, ← mean_fixed, fixed_fold]
  exact h α c

end RobustTables.After
