import Gyre.Async.Quantum.Proof.Hashed.Map
open Gyre.Async.Base.Luck Gyre.Async.Coupling Gyre.Async.Digests Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Map
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
open Gyre.Async.Base.Luck (IsChain)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {T : Finset (In (V L))} {E : Coupling.Env L} {C b} {wit : Wit L}
  {a : Coin.Prog (Call (V L)) Call.Reply Forgery} {d : Forgery} {w w' : Wide I T}

theorem same_phi {E₁ E₂ : Coupling.Env L} {a₁ a₂ : Foe L} {m₁ m₂ : ℕ} {ω₁ ω₂ : Ω I} (h1 : E₁ = E₂) (h2 : a₁ = a₂)
    (h3 : m₁ = m₂) (hE : E₁.Fit) (hp : Base.Plain a₁) (hS : Enough E₁ I a₁) (f1 : Fine E₁ ω₁ a₁ m₁)
    (f2 : Fine E₂ ω₂ a₂ m₂) (e : Φ E₁ a₁ m₁ ω₁ = Φ E₂ a₂ m₂ ω₂) :
    ω₁ = ω₂ ∧ E₁.move ω₁ (E₁.chg a₁ m₁ ω₁) = E₂.move ω₂ (E₂.chg a₂ m₂ ω₂) := by
  subst h1 h2 h3
  obtain rfl := phi_inj hE hp hS f1 f2 e
  exact ⟨rfl, rfl⟩
theorem env_eq {p p' : Game.Setup L} {u h h'} (e : p = p') : (⟨p, u, h⟩ : Coupling.Env L) = ⟨p', u, h'⟩ := by subst e; rfl
theorem leaf_eq {q q' : Game.Setup L} {t t' : Digests.Tabs L} (e : q = q')
    (h : ∀ s b i l, t.τ (.offset s b i l) = t'.τ (.offset s b i l)) : (Digests.mv q t).leaf = (Digests.mv q' t').leaf := by
  subst e
  funext lf
  unfold Mv.leaf
  refine if_congr (and_congr_left' ((at_iff first_cor).trans (at_iff first_cor).symm)) ?_ rfl
  simp only [Digests.mv, mover, h]
theorem shifted_inj {ω ω' : Ω I} (h : ∀ x : I.S, ¬ Luck.IsChain x.1 → (shifted E ω).1.1 x = (shifted E ω').1.1 x)
    (x : I.S) (hx : ¬ Luck.IsChain x.1) : ω.1.1 x = ω'.1.1 x := by
  have k := h x hx
  obtain ⟨x, m⟩ := x
  cases x with
  | key s b i l =>
    have o : ω.τ (.offset s b i l) = ω'.τ (.offset s b i l) := by
      refine inField_congr sidOf ?_
      simp only [Ω.raw, table]
      split_ifs with m'
      exacts [h ⟨_, m'⟩ id, rfl]
    funext c
    have k := congrFun k c
    simp only [shifted, retable, o, Ω.raw, table, dif_pos m] at k
    exact sub_left_injective k
  | _ => exact k
section Parts
variable {ω₁ ω₂ : Ω I} {M₁ M₂ : In (V L) → In (V L)} {S₁ S₂ : Scene L}
theorem omega_ext (h1 : ∀ x, ω₁.1.1 x = ω₂.1.1 x) (h2 : ω₁.1.2.1 = ω₂.1.2.1) (h3 : ω₁.1.2.2.1 = ω₂.1.2.2.1)
    (h4 : ω₁.1.2.2.2.1 = ω₂.1.2.2.2.1) (h5 : ω₁.1.2.2.2.2 = ω₂.1.2.2.2.2) (h6 : ω₁.2 = ω₂.2) : ω₁ = ω₂ :=
  Prod.ext (Prod.ext (funext h1) (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))) h6
theorem written_inj (o : written E S₁ ω₁ = written E S₂ ω₂) (h1 : ∀ x : I.S, Luck.IsChain x.1 → ω₁.1.1 x = ω₂.1.1 x)
    (h2 : ω₁.1.2.2.2.1 = ω₂.1.2.2.2.1) : ω₁ = ω₂ := by
  refine omega_ext (fun x => ?_) (congrArg (·.1.2.1) o) (congrArg (·.1.2.2.1) o) h2 (congrArg (·.1.2.2.2.2) o) (congrArg (·.2) o)
  by_cases hx : Luck.IsChain x.1
  · exact h1 x hx
  · refine shifted_inj (E := E) (fun y hy => ?_) x hx
    simpa only [written, hy, if_false] using congrFun (congrArg (·.1.1) o) y
theorem phi_chain {E' b m} (x : I.S) (hx : Luck.IsChain x.1) : (Φ E' b m (written E S₁ ω₁)).1.1 x = S₁.τN x.1 :=
  (phi_raw x fun _ _ _ _ _ _ k => by rw [k] at hx; exact hx).trans (if_pos hx)
theorem phi_mul {E' b m} : (Φ E' b m (written E S₁ ω₁)).1.2.2.2.1 = fun x => S₁.υN x.1 := rfl
variable (e : build E w ω₁ M₁ = build E w' ω₂ M₂) (hid : Coupling.Hid E (shifted E w.1) = Coupling.Hid E (shifted E w'.1))
include e
theorem build_read : ω₁.τ' = ω₂.τ' ∧ ω₁.ς = ω₂.ς ∧ ω₁.π = ω₂.π ∧ ω₁.2 = ω₂.2 :=
  ⟨congrArg (·.1.τ') e, congrArg (·.1.ς) e, congrArg (·.1.π) e, congrArg (·.1.2) e⟩
theorem build_chain (x : I.S) (hx : Luck.IsChain x.1) : w.1.1.1 x = w'.1.1.1 x := by
  simpa only [build, hx, if_true] using congrFun (congrArg (·.1.1.1) e) x
include hid
theorem build_image (h1 : ∀ x : I.S, Luck.IsChain x.1 → ω₁.1.1 x = ω₂.1.1 x) (h2 : ω₁.1.2.2.2.1 = ω₂.1.2.2.2.1) : ω₁ = ω₂ := by
  refine omega_ext (fun x => ?_) (congrArg (·.1.1.2.1) e) (congrArg (·.1.1.2.2.1) e) h2 (congrArg (·.1.1.2.2.2.2) e)
    (congrArg (·.1.2) e)
  by_cases hx : Luck.IsChain x.1
  · exact h1 x hx
  · have k1 := congrFun (congrArg (·.1.1.1) e) x
    have k4 := congrFun (congrArg (·.2.2.2) e) x
    simp only [build, HidS, hid, hx, if_false] at k1 k4
    split_ifs at k1 k4
    exacts [k4, k1]
theorem build_rest (e1 : w.1 = w'.1) (em : M₁ = M₂) (hM : Function.Injective M₂) : w = w' := by
  have hid' : Hid E w = Hid E w' := funext fun x => congrFun hid _
  have c1 (x) := congrFun (congrArg (·.1.1.1) e) x
  have c2 (x) := congrFun (congrArg (·.2.1) e) x
  have c3 := congrArg (·.2.2.1) e
  have c4 (x) := congrFun (congrArg (·.2.2.2) e) x
  simp only [build, HidS, hid, hid', em] at c1 c2 c3 c4
  have c3 (x) := congrFun (push_inj hM c3) x
  refine Prod.ext e1 (Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)))
  · have k2 := c2 x
    have k3 := c3 x
    split_ifs at k2 k3
    exacts [k3, k2]
  · have k2 := c2 x
    have k3 := c3 x
    split_ifs at k2 k3
    exacts [k2, k3]
  · by_cases hx : Coupling.Hid E (shifted E w'.1) (.old (.hash x.1))
    · have n : ¬ Luck.IsChain x.1 := fun k => by
        obtain ⟨x, m⟩ := x
        cases x <;> first | exact k | exact hx
      simpa only [n, hx, if_true, if_false] using c1 x
    · simpa only [hx, if_false] using c4 x
end Parts
theorem moved_eq {Z Z' : Pairing I} (h1 : (Digests.mv Z.S.q Z.S.t).leaf = (Digests.mv Z'.S.q Z'.S.t).leaf)
    (h2 : Z.E.move Z.ω Z.Δ = Z'.E.move Z'.ω Z'.Δ) : Z.moved = Z'.moved := funext fun x => by
  cases x <;> simp only [Pairing.moved, h1, h2]
attribute [local irreducible] Φ Env.move Scene.τN Scene.υN Scene.acts in
theorem psi_inj (G : Given E I T C b wit a) (hw : ¬ Bad w wit (evalQ (maskK E w) d a (.init, [])).2.2)
    (hw' : ¬ Bad w' wit (evalQ (maskK E w') d a (.init, [])).2.2) (e : psi E w a d = psi E w' a d) : w = w' := by
  have r := runs G hw
  rw [e] at r
  have el : (pair E w a d).S.l = (pair E w' a d).S.l := r.2.symm.trans (runs G hw').2
  have ef := (Prod.mk.inj (r.1.symm.trans (runs G hw').1)).1
  obtain ⟨k1, k2, k3, k4⟩ := build_read e
  obtain ⟨h1, h2, h3, h4⟩ := G.fixed I _ _ (pair_ok G hw) (pair_ok G hw') (Eq.refl E.p) (Eq.refl E.u) el (congrArg Wide.h e)
    (congrArg Wide.h' e) (congrArg (·.1.τ) e) k1 k2 k3 k4
  have hid : Coupling.Hid E (shifted E w.1) = Coupling.Hid E (shifted E w'.1) := (psi_hid a d).symm.trans (e ▸ psi_hid a d)
  have im := build_image e hid (fun x hx => (phi_chain x hx).trans ((h4 _ hx).trans (phi_chain x hx).symm))
    (phi_mul.trans ((funext fun x : I.M => congrFun h3 x.1).trans phi_mul.symm))
  obtain ⟨o, mv⟩ := same_phi (E₁ := (pair E w a d).E) (E₂ := (pair E w' a d).E) (a₁ := (pair E w a d).a) (a₂ := (pair E w' a d).a)
    (m₁ := (pair E w a d).m) (m₂ := (pair E w' a d).m) (ω₁ := (pair E w a d).ω) (ω₂ := (pair E w' a d).ω) (env_eq h1)
    (congrArg₂ script ef h2) (congrArg List.length h2) (fit' G)
    (plain_script _ _) (room G).2.1 (real_end G hw).2 (real_end G hw').2 im
  have e1 : w.1 = w'.1 := written_inj o (build_chain e) (congrArg (·.1.1.2.2.2.1) e)
  exact build_rest e hid e1 (moved_eq (leaf_eq h1 fun _ _ _ _ => (t_other id).trans (e1 ▸ (t_other id).symm)) mv) (moved_inj _)
end Gyre.Async.Hashed.Map
namespace Gyre.Async.Hashed
theorem mapped_of {L : Type} [Field L] [Algebra Fq L] [Fintype L] (h1 : Lifts L) (h2 : Lifting L)
    (h4 : Follows L) (h5 : Fixed L) : Mapped L := fun E _ _ _ _ _ a d hE hp hc hr hb hw =>
  have G : Map.Given .. := ⟨h1, h2, h4, h5, hE, hp, hc, hr, hb, hw⟩
  ⟨fun w => Map.psi E w a d, fun _ k _ k' e => Map.psi_inj G k k' e, fun _ k =>
    ⟨congrArg Prod.fst (Map.runs G k).1, funext fun _ => congrFun (Map.psi_hid a d) _,
      fun _ ht h => (Map.runs G k).1 ▸ Map.pays G k ht h⟩⟩
end Gyre.Async.Hashed
