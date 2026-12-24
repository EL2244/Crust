import Frm.SigReuse
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt Sg : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- The signer with a seed γ that is public before the message is chosen, together with R = φ k. -/
def Sigma.seedFirst : Pre.Two X (Pub Pt Y) (Y × X) In X HX HY where
  gen := S.gen
  pub x := .key (S.φ x)
  pre _ := (unif S.uX).bind fun γ => (unif S.uX).map fun k => ((S.φ k, γ), k)
  fin x r k m := .ask (S.enc (S.φ x) (r.1 + S.φ r.2) m) fun h => .ret (k + r.2 + smul (S.chal h) x)
/-- Pass each call on, and show R + φ γ as the commitment. -/
def shifted (_ : Unit) (q : Pre.GQ In HX) : Prog (Pre.GQ In HX) (Pre.GA (Y × X) X HY) (Pre.GA Y X HY × Unit) :=
  .ask q fun a => .ret (a.map id (Sum.map (Option.map fun r => r.1 + S.φ r.2) id), ())

/-- **A seed that opens before the input does not help**: each adversary against the signer with public commitments and no seed,
wrapped by `shifted`, does at least as well against it. -/
theorem seed_first {p : Rat} (F : S.Fit p) (vf : Pub Pt Y → In → Sg → Prog HX HY Bool) (uY : List HY)
    (B : Pub Pt Y → Prog (Pre.GQ In HX) (Pre.GA Y X HY) (In × Sg)) :
    Pre.preEuf S.shown vf uY B ≤ Pre.preEuf S.seedFirst vf uY fun y => ((B y).via (shifted S) ()).map Prod.fst := by
  refine E_mono _ fun x => ?_
  unfold Pr
  rw [E_out, E_out]
  refine Rat.le_trans (le_of_eq' (E_pure _ _)) (Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm))
  rw [E_run_bind, E_run_bind]
  let a := wrap (Pre.oracles (S.shown (Pt := Pt)) x) (lazy uY)
  let b := wrap (Pre.oracles (S.seedFirst (Pt := Pt)) x) (lazy uY)
  let G : In × Sg → List In → Table HX HY → Rat := fun o l τ =>
    ((if o.1 ∈ l then .ret false else vf (.key (S.φ x)) o.1 o.2 : Prog HX HY Bool).run (lazy uY) τ).E fun r => ind (id r.1)
  refine Rat.le_trans (le_of_eq' (E_run_via (Pre.oracles (S.shown (Pt := Pt)) x) _ _ _ _ fun r => G r.1 r.2.1.2.2 r.2.2)) (Rat.le_trans ?_
    (le_of_eq' (E_run_via (Pre.oracles (S.seedFirst (Pt := Pt)) x) _ _ _ _ fun r => G r.1 r.2.1.2.2 r.2.2).symm))
  rw [E_run_map]
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (shifted S) b _ () _ fun r => G r.1 r.2.2.1.2.2 r.2.2.2).symm)
  refine run_sim (st := a) (fun s t => s.2 = t.2.2 ∧ s.1.2 = t.2.1.2 ∧ ∀ j, s.1.1 j = (t.2.1.1 j).map fun z => (z.1.1 + S.φ z.1.2, z.2 + z.1.2))
    ?_ _ _ _ ⟨rfl, rfl, fun _ => rfl⟩ _ _ (fun o s t h => by dsimp only; rw [h.1, h.2.1]; exact Rat.le_refl)
    fun _ => E_nonneg _ fun _ => ind_nonneg _
  rintro ⟨⟨c, u⟩, τ⟩ ⟨_, ⟨c', u'⟩, τ'⟩ q ⟨h1, h2, h⟩ f f' hf _
  dsimp only at h1 h2 h; subst h1 h2
  simp only [a, b, wrap, shifted, E_map, Prog.run, E_bind, E_pure]
  rcases q with z | j | ⟨j, m⟩
  · simp only [Pre.oracles, E_run_map, E_call]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, h⟩
  · have := h j
    cases e : c' j with
    | none =>
      simp only [e, Option.map] at this
      simp only [Pre.oracles, e, this, if_true, Prog.run, Sigma.shown, Sigma.seedFirst, E_bind, E_map, E_pure]
      refine Rat.le_trans (le_of_eq' ?_) (E_mono _ (f := fun γ => (unif S.uX).E fun k => f (.inr (.inl (some (S.φ (k + γ)))),
        (put c j (some (S.φ (k + γ), k + γ)), u), τ)) fun γ => E_mono _ fun k => ?_)
      · rw [E_congr _ fun γ => F.shift γ fun k => f (.inr (.inl (some (S.φ k))), (put c j (some (S.φ k, k)), u), τ), E_const,
          mass_unif F.ne, Rat.one_mul]
      · rw [phi_add]
        exact hf _ _ _ ⟨rfl, rfl, fun i => by dsimp only [put]; split; rfl; exact h i⟩
    | some z =>
      simp only [e, Option.map] at this
      simp only [Pre.oracles, e, this, reduceCtorEq, if_false, Prog.run, E_pure]
      exact hf _ _ _ ⟨rfl, rfl, h⟩
  · have := h j
    cases e : c' j with
    | none =>
      simp only [e, Option.map] at this
      simp only [Pre.oracles, e, this, Prog.run, E_pure]
      exact hf _ _ _ ⟨rfl, rfl, h⟩
    | some z =>
      simp only [e, Option.map] at this
      simp only [Pre.oracles, e, this]
      split
      · simp only [E_run_map, Sigma.shown, Sigma.seedFirst, Prog.run, E_bind, E_pure]
        exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, h⟩
      · simp only [Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, h⟩
end Frm.Sig
