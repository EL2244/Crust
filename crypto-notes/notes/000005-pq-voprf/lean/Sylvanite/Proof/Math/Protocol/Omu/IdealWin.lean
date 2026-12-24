import Sylvanite.Proof.Math.Protocol.Omu.IdealSim
/-! A forgery in the real game means that a bet came true in the ideal game. -/
open ENNReal
namespace Sylvanite.Suite
open Params Hidden
variable {S : Suite} {ε₁ εT : ℝ≥0∞} {ω : S.Ω} {k : S.Pub} {σ : S.ExtState}

theorem tri_checks (V : ValidBets S ε₁ εT) (ext : S.Ext) (tag : S.H.Tag)
    (l : List (S.H.Input × S.H.Out)) (t : S.IState) (s : BS S.JM) (h : SInv ω k σ t s.ρ) :
    Tri ω ((allC (l.map fun io => Comp.ask (Q := S.OQ) (R := S.OR) (.check tag io.1 io.2))).sim
      (idealO ε₁ εT ext k) t) s fun b ρ => SInv ω k σ b.2 ρ ∧ Ext' s.ρ ρ ∧
        ∀ io ∈ l, checkR ω k.kid tag io.1 io.2 = true → Known ω ρ k.kid tag io.1 := by
  induction l generalizing t s with
  | nil => exact Tri.pure ⟨h, .refl _, by simp⟩
  | cons io l ih =>
    simp only [List.map_cons, allC, Comp.sim_bind, Comp.sim_ask, idealO, Comp.map_def,
      Comp.bind_assoc', Comp.pure_bind']
    refine (tri_checkI V h.ri k.kid tag io.1 io.2).bind ?_
    rintro _ s₁ ⟨rfl, r, x, kn⟩
    refine (ih _ s₁ (h.step _ _ r x)).bind ?_
    rintro b s₂ ⟨h₂, x₂, all⟩
    refine Tri.pure ⟨h₂, x.trans x₂, fun io' m c => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact (kn c).ext x₂
    · exact all io' m c

theorem SInv.not_oneMore {t : S.IState} {ρ : Part S.JM} (h : SInv ω k σ t ρ) {fg : S.Forgery}
    (o : S.OneMore σ.cnt fg) (kn : ∀ io ∈ fg.2, Known ω ρ k.kid fg.1 io.1) : False := by
  have kn' : ∀ i ∈ (fg.2.map Prod.fst).toFinset, Known ω ρ k.kid fg.1 i := fun i hi => by
    obtain ⟨io, m, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    exact kn io m
  have := Finset.card_le_card_of_injOn (s := (fg.2.map Prod.fst).toFinset) (t := t.rev fg.1)
    (fun i => S.H.toX (ω (.h1 k.kid fg.1 i))) (fun i hi => by
      obtain ⟨a, -, x, b, c⟩ := kn' i hi
      obtain ⟨t', u, v, w⟩ := h.own _ _ c
      obtain rfl := h.ri.collT _ _ _ x u a v b
      exact w)
    fun i hi j hj e => h.ri.collX _ _ i j (kn' i hi).2.1 (kn' j hj).2.1 e
  rw [List.toFinset_card_of_nodup o.2, List.length_map, o.1, h.cnt] at this
  exact absurd (this.trans (h.card _)) (by omega)

theorem realWin_le (V : ValidBets S ε₁ εT) (ω : S.Ω) (A : S.OmuAdv) (ext : S.Ext) (k : S.Pub)
    (L : S.Logs) : realWin ω A ext k L ≤
      Pr ((idealPlay ε₁ εT A ext k L).run (hb ω) ⟨fun _ => none, False, 0⟩) fun o => o.2.bad := by
  classical
  have h₀ : SInv ω k (.init L) (.init L) (⟨fun _ => none, False, 0⟩ : BS S.JM).ρ :=
    ⟨rfl, rfl, rfl, ⟨by simp, fun _ _ => rfl⟩, by simp,
      ⟨by simp [Cons], by simp, by simp, by simp, by simp, by simp⟩, by simp, by simp⟩
  have := (Lift.run (lift_step V ext) (A k.pk k.π) _ _ _ h₀).bind
    (k := fun o => PMF.pure (S.OneMore o.2.cnt o.1 ∧
      ∀ io ∈ o.1.2, checkR ω k.kid o.1.1 io.1 io.2 = true))
    (k' := fun o => if S.OneMore o.2.s.cnt o.1 then
      (allC (o.1.2.map fun io => Comp.ask (Q := S.OQ) (R := S.OR) (.check o.1.1 io.1 io.2))).sim
        (idealO ε₁ εT ext k) o.2 else pure (false, o.2))
    (Q' := fun a _ _ => ¬ a) (by
      rintro ⟨fg, σ⟩ ⟨_, t⟩ s ⟨rfl, h⟩
      split_ifs with o
      · exact Lift.of_tri ((tri_checks V ext fg.1 fg.2 t s h).mono fun b ρ u w =>
          u.1.not_oneMore w.1 fun io m => u.2.2 io m (w.2 io m))
      · exact Lift.pure fun w => o (h.cnt ▸ w.1))
    (fun a => if a then 1 else 0) (fun o => if o.2.bad then 1 else 0)
    (fun a => by split_ifs <;> simp) (fun o b => by simp [b]) (fun a o _ n => by simp [n])
  rw [realWin, pr_eq_ex, pr_eq_ex]
  rw [ex_bind] at this
  simp only [ex_pure] at this
  convert this using 1
  all_goals rfl

end Sylvanite.Suite
