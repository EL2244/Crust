import Sylvanite.Proof.Math.Uc.QMixGate
import Sylvanite.Proof.Math.Uc.QMixHop
import Sylvanite.Proof.Math.Quantum.Keyed
/-! From world 2 to the ideal world with `Mix.final`. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Foreign Model Sylvanite.Comp Function Privacy
variable {Q O T N Z Ω C Leak α β : Type} {R : Q → Type} {RZ : Z → Type} {RΩ : Ω → Type} {RC : C → Type}
  [DecidableEq Q] [DecidableEq T] [DecidableEq N] [DecidableEq Z] [DecidableEq Ω] [Fintype O] [Nonempty O]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)]
  [∀ c, Fintype (RΩ c)] [∀ c, Nonempty (RΩ c)] [∀ c, Nonempty (RC c)] {M : Reg Q} {S : Scheme Q R Leak}
  {bytes : O → Bytes} {blank : O}

@[reducible] def xrFin (x : Q ⊕ Point) : Fintype (XR R O x) := by cases x <;> infer_instance
attribute [local instance] xrNe xrFin sumFin sumNe

variable {M' : Reg (Ω ⊕ (Q ⊕ Point))}
  (Ψ : Phys RΩ (R2 O RZ : Q2 T N Z → Type) M'.left C RC (Q2 T N Z) (R2 O RZ))
  (out : N → Ψ.σ → Comp (Q2 T N Z) (R2 O RZ) (Option O)) (name : N → Point)

variable (R bytes blank) in
/-- The calls of the wide world in world 2, on the function `G`. -/
noncomputable def twoAt (G : ∀ x, SumR (R2 O RZ : Q2 T N Z → Type) (XR R O) x)
    (x : (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.E ⊕ (Q ⊕ Point)) (t : Ψ.σ × Ket Ψ.wide.W × Unit) :
    PMF (SumR (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.RE (SumR R fun _ => O) x ×
      (Ψ.σ × Ket Ψ.wide.W × Unit)) :=
  (toProg (ask x)).run (compose (twoP Ψ out) (hAt (M := Ψ.wide) G)) t

theorem evalAt_two (G) (c : (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.Prog α) :
    evalAt (Prod.fst <$> (toProg c).sim (twoP Ψ out) Ψ.init) G =
      (c.run (twoAt R bytes blank Ψ out G) (Ψ.init, Ψ.reg.init, ())).map Prod.fst := by
  rw [evalAt, run_map, run_sim, PMF.map_comp, PMF.map_comp, toProg, run_subst]
  refine congrArg (fun h => (c.run h _).map Prod.fst) (funext₂ fun x t => ?_)
  simp only [twoAt, toProg, subst_ask]

/-- The ideal oracle that has the values of `H` at the names. -/
noncomputable def named' (H : ∀ c : Q2 T N Z, R2 O RZ c) (H' : ∀ x, XR R O x) : ∀ x, XR R O x
  | .inl q => H' (.inl q)
  | .inr p => (partialInv name p).elim (H' (.inr p)) fun n => H (.inl (.inr n))

theorem twoAt_agree (hi : Injective name) (hD : ∀ n, .inr (.inr (name n)) ∉ M'.D) (H H') (x)
    (hx : ∀ n, x ≠ .inr (.inr (name n))) (t) :
    twoAt R bytes blank Ψ out (joinH H H') x t = twoAt R bytes blank Ψ out (joinH H (named' name H H')) x t := by
  have off : ∀ y, (∀ n, y ≠ .inr (name n)) → H' y = named' name H H' y := by
    rintro (q | p) h
    · rfl
    · cases e : partialInv name p with
      | none => simp [named', e]
      | some n => exact absurd (congrArg _ ((hi.isPartialInv _ _).1 e).symm) (h n)
  rcases x with ((I | q) | c | n) | y <;>
    simp only [twoAt, toProg, subst_ask, run_ask, compose, twoP, Phys.step, Phys.beside]
  · rfl
  · erw [run_map, run_map, run_bind, run_bind, Quantum.run_lift, Quantum.run_lift]
    congr 3; funext o
    erw [run_map, run_map, run_ask, run_ask]
    have : (Ψ.rest q).σ (joinH H H') = (Ψ.rest q).σ (joinH H (named' name H H')) :=
      (Ψ.rest q).σ_congr fun y hy => by
        rcases y with y | y
        · rfl
        · exact off y fun n e => hD n (by simpa [e] using hy)
    simp only [stepAt, opAt, this]
  · erw [Quantum.run_lift, Quantum.run_lift]
  · erw [run_map, run_map, run_liftR_hAt, run_liftR_hAt, eval_liftL', eval_liftL']
  · erw [run_map, run_map, run_ask, run_ask]
    simp only [stepAt, joinH, off y fun n e => hx n (congrArg _ e)]

variable (R T RZ) in
/-- Where the ideal oracle and the table lie in the oracle of world 2. -/
noncomputable def place : (y : (Q ⊕ Point) ⊕ (T ⊕ Z)) →
    Σ x, SumR (R2 O RZ : Q2 T N Z → Type) (XR R O) x ≃ SumR (XR R O) (RT O T RZ) y
  | .inl (.inl q) => ⟨.inr (.inl q), .refl _⟩
  | .inl (.inr p) => (partialInv name p).elim ⟨.inr (.inr p), .refl _⟩ fun n => ⟨.inl (.inl (.inr n)), .refl _⟩
  | .inr (.inl t) => ⟨.inl (.inl (.inl t)), .refl _⟩
  | .inr (.inr z) => ⟨.inl (.inr z), .refl _⟩

theorem place_inj (hi : Injective name) : Injective fun y => (place (O := O) T R RZ name y).1 := by
  let back : Q2 T N Z ⊕ (Q ⊕ Point) → (Q ⊕ Point) ⊕ (T ⊕ Z) := fun
    | .inl (.inl (.inl t)) => .inr (.inl t)
    | .inl (.inl (.inr n)) => .inl (.inr (name n))
    | .inl (.inr z) => .inr (.inr z)
    | .inr x => .inl x
  refine LeftInverse.injective (g := back) ?_
  rintro ((q | p) | t | z) <;> try rfl
  cases e : partialInv name p with
  | none => simp [place, e, back]
  | some n => simp [place, e, back, (hi.isPartialInv _ _).1 e]

theorem mean_own (hi : Injective name) {M₂ : Reg (Q2 T N Z ⊕ (Q ⊕ Point))}
    (c : Prog (SumR (R2 O RZ) (XR R O)) M₂ (Q2 T N Z ⊕ (Q ⊕ Point)) (SumR (R2 O RZ) (XR R O)) α)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun G : ∀ x, SumR (R2 O RZ : Q2 T N Z → Type) (XR R O) x => Ex (evalAt c (joinH (fun x => G (.inl x))
        (named' name (fun x => G (.inl x)) fun x => G (.inr x)))) g)
      (Ex ((qrom (XR R O) ((own O T R RZ name).reg M₂)).run ((own O T R RZ name).prog c)) g) := by
  have := congrArg (PMF.map Prod.fst) (run_ro_split (unif (SumR (XR R O) (RT O T RZ)))
    ((den ask c).subst (own O T R RZ name).link) [])
  have e₁ : (fun q => unif (SumR (XR R O) (RT O T RZ)) (.inl q)) = unif (XR R O) := by
    funext q; unfold unif; congr
  have e₂ : (fun q => unif (SumR (XR R O) (RT O T RZ)) (.inr q)) = unif (RT O T RZ) := by
    funext q; unfold unif; congr; exact Subsingleton.elim ..
  rw [PMF.map_comp, e₁, e₂] at this
  rw [qrom_run, Local.out_prog]
  erw [← this]
  change Mean _ (Ex (Sylvanite.out _ _ []) g)
  rw [out_reindex (place_inj name hi) fun y => (place T R RZ name y).2]
  refine (mean_out _ hg []).congr fun G => congrArg (Ex · g) ?_
  rw [Log.overlay_nil, eval_subst_of (H := fun y => (place (O := O) T R RZ name y).2 (G _)) G _ fun q => by
    simp [PMF.pure_map], eval_subst_of _ _ _ _, eval_den]
  have key : ∀ p, (place (O := O) T R RZ name (.inl (.inr p))).2 (G _) =
      named' name (fun x => G (.inl x)) (fun x => G (.inr x)) (.inr p) := fun p => by
    have : ∀ (o : Option N) (a : Σ x, SumR (R2 O RZ : Q2 T N Z → Type) (XR R O) x ≃ O),
        a = o.elim ⟨.inr (.inr p), .refl _⟩ (fun n => ⟨.inl (.inl (.inr n)), .refl _⟩) →
        a.2 (G a.1) = o.elim (G (.inr (.inr p))) fun n => G (.inl (.inl (.inr n))) := by
      rintro (_ | _) _ rfl <;> rfl
    exact this _ _ rfl
  rintro (((t | n) | z) | (q | p)) <;> try rfl
  · exact congrArg PMF.pure ((key _).trans (by simp [named', partialInv_left hi, joinH]))
  · exact congrArg PMF.pure (key p)

theorem run_world (M₂ : Reg (Q ⊕ Point)) (c : Quantum.Prog (XR R O) M₂ (Q ⊕ Point) (XR R O) α) :
    (World.qrom R M₂ bytes blank).M.run c = (qrom (XR R O) M₂).run c := by
  have : ∀ i i' : ∀ q, Fintype (XR R O q), (@qrom _ (XR R O) _ i _ M₂).run c = (@qrom _ (XR R O) _ i' _ M₂).run c :=
    fun i i' => by cases Subsingleton.elim i i'; rfl
  exact this _ _

theorem joinH_eta {A B} {RA : A → Type} {RB : B → Type} (G : ∀ x, SumR RA RB x) :
    joinH (fun x => G (.inl x)) (fun x => G (.inr x)) = G := by funext x; cases x <;> rfl

variable {nameOf : Mix.Site → Option N}

theorem out_lift (hi : Injective name)
    (hs : ∀ p n, nameOf p = some n → name n = (.other p.1 p.2.1, p.2.2))
    (ho : ∀ n s H, ∀ a ∈ ((out n s).eval H).support, a = none ∨ a = some (H (.inl (.inr n))))
    (H H') (p t) : Lift (fun a b => a.1 = none ∨ (a.1 = some b.1 ∧ a.2 = b.2)) 0
      ((outWide RC bytes blank nameOf p).run (twoAt R bytes blank Ψ out (joinH H H')) t)
      ((read (W := wideWorld R RΩ (ROut RC N O) M' bytes blank) (.other p.1 p.2.1, p.2.2)).run
        (twoAt R bytes blank Ψ out (joinH H (named' name H H'))) t) := by
  refine Lift.of_forall (fun a ha b hb => ?_) _
  cases e : nameOf p with
  | none => simp only [outWide, e, Option.elim, run_pure, PMF.mem_support_pure_iff] at ha; exact .inl (ha ▸ rfl)
  | some n =>
    have hb' : b = (H (.inl (.inr n)), t) := by
      rw [← hs p n e] at hb
      have : (read (W := wideWorld R RΩ (ROut RC N O) M' bytes blank) (name n)).run
          (twoAt R bytes blank Ψ out (joinH H (named' name H H'))) t =
          PMF.pure (named' name H H' (.inr (name n)), t) := by
        simp only [read, hon, subst_ask, run_ask, twoAt, toProg, compose, twoP, Phys.step, Phys.beside]
        erw [run_map, run_ask]
        simp only [stepAt, PMF.pure_map]
        rfl
      rw [this] at hb
      simpa [named', partialInv_left hi] using hb
    simp only [outWide, e, Option.elim, run_ask, twoAt, toProg, subst_ask, compose, twoP] at ha
    erw [run_map, run_liftR_hAt, eval_liftL', PMF.map_comp, PMF.map_comp] at ha
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact (ho n _ H y hy).imp id fun e => by subst hb'; exact ⟨e, rfl⟩

omit Ψ out in
/-- **World 2 against the ideal world**, given the bookkeeping step for this engine. -/
theorem right_of (D : Dummy S) (u) (V : Open R O RΩ RC M Leak)
    (Ψ : Phys RΩ (R2 O RZ : Q2 T N Z → Type) V.reg.left C RC (Q2 T N Z) (R2 O RZ)) (out) (v lim)
    (E : Env (qrom R M) (fun _ => False) Leak α) (P : α → Prop) (hi : Injective name)
    (hn : ∀ n i, (name n).1 ≠ .own i) (hD : ∀ n, .inr (.inr (name n)) ∉ V.reg.D)
    (hs : ∀ p n, nameOf p = some n → name n = (.other p.1 p.2.1, p.2.2))
    (ho : ∀ n s H, ∀ a ∈ ((out n s).eval H).support, a = none ∨ a = some (H (.inl (.inr n))))
    (book : ∀ (τ : Type) (h h' : ∀ x : (wideWorld R RΩ (ROut RC N O) V.reg bytes blank).M.E ⊕ (Q ⊕ Point),
        τ → PMF (SumR _ (SumR R fun _ => O) x × τ)) t,
      (∀ x, (∀ n, x ≠ .inr (.inr (name n))) → ∀ t, h x t = h' x t) →
      (∀ p t, Lift (fun a b => a.1 = none ∨ (a.1 = some b.1 ∧ a.2 = b.2)) 0
        ((outWide RC bytes blank nameOf p).run h t) ((read (.other p.1 p.2.1, p.2.2)).run h' t)) →
      Pr ((Mix.mid D (V.engine bytes blank N) v (fun _ => outWide RC bytes blank nameOf) u lim E).run h t)
        (fun o => P o.1.1 ∧ ¬ o.1.2.flags.Any) ≤
      Pr ((idealProg S (Mix.simulator D (V.engine bytes blank N) u) v lim E).run h' t) fun o => P o.1) :
    Pr (wTwoP Ψ out (V.game bytes blank D nameOf v u lim E)) (fun o => P o.1 ∧ ¬ o.2.flags.Any) ≤
      Pr (ideal S ((Mix.final D u V Ψ name).simulator bytes blank) v lim E) P := by
  classical
  rw [ideal_eq_prog, ideal_final name hn D u V Ψ out, pr_eq_ex, pr_eq_ex]
  refine le_of_le_of_eq ?_ (congrArg (Ex · _) (run_world (regN R Ψ name) _)).symm
  refine ((mean_qrom _ fun _ => by split_ifs <;> simp).le_add (ε := 0)
    (mean_own name hi _ fun _ => by split_ifs <;> simp) fun G => ?_).trans_eq (add_zero _)
  rw [add_zero, ← pr_eq_ex, ← pr_eq_ex]
  conv_lhs => rw [← joinH_eta G]
  erw [evalAt_two, evalAt_two, Pr_map, Pr_map]
  exact book _ _ _ _ (twoAt_agree Ψ out name hi hD _ _) (out_lift Ψ out name hi hs ho _ _)

end Sylvanite.Final.Uc
