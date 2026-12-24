import Moulin.Proof.Engine.RedrawObey
import MoulinUnaided.Carries.Proof.Engine.RedrawDefs
import MoulinUnaided.Carries.Proof.Engine.RedrawObeyCalc
import MoulinUnaided.Carries.Proof.Engine.RunShape
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}

variable {t : Task G} {j : Party G} {β ι κ' : Type} [Fintype ι] [Fintype κ'] {hs hs' : Hist G} {D : Scene G}
attribute [local irreducible] Quiet

theorem ob_memberC (ht : D.L.Fits D.t) (x : FirstDraws G) :
    Ob (Tells D.t j) (fun hs κ => j ∈ D.t.old → Holds D j x.loose none hs (some κ)) [] (D.partyC j x) := by
  unfold Scene.partyC Scene.frontC toss
  simp only [bind_assoc, pure_bind]
  refine Ob.fly (tells_first rfl) fun r1 h1 => Ob.lift (.family fun _ => quiet_elts _ (.draw _)) fun ga =>
    Ob.lift (.unif _) fun c => Ob.fly (tells_second rfl (first_of h1)) fun r2 _ => Ob.guard fun _ =>
    Ob.lift (.unif _) fun u => Ob.lift (quiet_elts _ (.draw _)) fun pm => ?_
  have hL := fun z => late_of (z := z) (first_of h1)
  refine ob_productsC (by rfl) (by rfl) (by exact hL _) fun m r3 hm => ?_
  refine ob_middle (by rfl) (by exact ht) (by rfl) (by exact hL _) hm fun hs κ D' hp e1 e2 e0 e3 e4 => ?_
  refine Ob.lift (.secrets _ _) fun w => Ob.mono (ob_back _ (by exact ((hL _).snoc _).mono hp)) fun hs' a hp' e hj => ?_
  subst e
  refine Holds.mono (holds_of hj hp e2 ?_ e0 (fun _ h => nomatch h) e3 e4) hp'
  exact seals_congr (by rfl) (by rfl) (fun x => by rw [e1]; exact (elim_inl _ _ x).symm) _
theorem obeys_memberC (ht : (ρ.lay t).Fits t) (hj : j ∈ t.old) (x : FirstDraws G) :
    Obeys (Sends t j) (Holds (scene ρ s t) j x.loose none) [] ((scene ρ s t).partyC j x).run :=
  ((ob_memberC (D := scene ρ s t) ht x).mono fun _ _ _ h => h hj _ rfl).sends fun _ _ => Tells.sends

theorem ob_secondC (ht : D.L.Fits D.t) {a m res R pad σ lo y} (h1 : First j [y]) :
    Ob (Tells D.t j) (fun hs κ => ∃ y₂ y₃ g, [y, y₂] ++ [y₃] <+: hs ∧ κ.given = y₂.2.given ∧ y₂.1.dealing = D.dealing j κ.σ lo ∧ κ.lo = lo ∧
      (∀ v, κ.σ (.inl v) = σ (.inl v)) ∧ Fourth D.t j hs κ ∧ Ran D.L κ g) [y] (secondC D j a m res R pad σ lo) := by
  unfold secondC toss
  refine Ob.lift (.unif _) fun c3 => Ob.quiet (quiet_hint _ _ _ _ _) fun lf => Ob.lift (.unif _) fun c =>
    Ob.fly (tells_second rfl h1) fun r2 _ => Ob.guard fun _ => Ob.quiet (quiet_hintℤ _ _ _ _) fun _ =>
    Ob.quiet (quiet_hintℤ _ _ _ _) fun _ => Ob.quiet (quiet_hintℤ _ _ _ _) fun _ => Ob.quiet (quiet_hint _ _ _ _ _) fun _ =>
    Ob.lift (.unif _) fun held => ?_
  have hL := fun z => late_of (z := z) h1
  refine ob_productsC (by rfl) (by rfl) (by exact hL _) fun m r3 hm => ?_
  refine ob_middle (by rfl) (by exact ht) (by rfl) (by exact hL _) hm fun hs κ D' hp e1 e2 e0 e3 e4 => ?_
  refine Ob.mono (ob_closing (by exact ((hL _).snoc _).mono hp)) fun hs' a hp' e => ?_
  subst e
  have e5 (v) : a.σ (.inl v) = σ (.inl v) := by rw [e1]; exact elim_inl _ _ v
  exact ⟨_, _, _, hp.trans hp', e2, seals_congr rfl rfl (fun x => (e5 x).symm) _, e0, e5, e3.mono hp', e4⟩
theorem ob_veilC (ht : D.L.Fits D.t) (x : FirstDraws G) :
    Ob (Tells D.t j) (fun hs κ => j ∈ D.t.old → Holds D j u.2 (some u.1) hs (some κ)) [] (veilC u D j x) := by
  unfold veilC rearC
  refine Ob.lift .flat fun f => Ob.quiet quiet_lists fun a => Ob.fly (tells_first rfl) fun r1 h1 => ?_
  dsimp only
  split
  · rename_i keys hk
    refine Ob.guard fun _ => (ob_secondC (D := D.took 1 r1) ht (first_of h1)).mono ?_
    rintro hs κ - ⟨y₂, y₃, g, hp, e1, e2, e0, e3, e4, e5⟩ hj
    refine holds_of hj hp e1 (e2.trans (seals_congr rfl rfl (fun _ => rfl) _)) e0 ?_ e4 e5
    rintro _ ⟨⟩ v
    rw [e3, Sum.elim_inl, rest_took, hk, Option.getD_some]
  · exact Ob.failure
theorem obeys_veilC (ht : (ρ.lay t).Fits t) (hj : j ∈ t.old) (x : FirstDraws G) :
    Obeys (Sends t j) (Holds (scene ρ s t) j u.2 (some u.1)) [] (veilC u (scene ρ s t) j x).run :=
  ((ob_veilC (D := scene ρ s t) ht x).mono fun _ _ _ h => h hj _ rfl).sends fun _ _ => Tells.sends

theorem code_modeC (b : Bool) (c : ℕ) : (modeC (F := F) ρ s π i u b).code c = veilC u ∨
    (modeC (F := F) ρ s π i u b).code c = fun D => D.partyC := by
  by_cases h : c = i <;> simp [modeC, hybridC, Option.filter, h]
theorem flies_secondC {a m res R pad σ lo} : FliesOne (secondC D j a m res R pad σ lo) := by
  unfold secondC toss Hidden.hint
  refine FliesOne.lift_bind (.unif _) fun _ => FliesOne.lift_bind
    ((Quiet.family fun _ => quiet_grid _).bind fun _ => (Quiet.family fun _ => .draw _).map _) fun _ =>
    FliesOne.lift_bind (.unif _) fun _ => FliesOne.fly _ _ _ ?_ _
  rfl
theorem opens_veilC (x : FirstDraws G) : Opens j True (veilC u D j x) := by
  unfold veilC rearC
  refine Opens.quiet (quiet_lift .flat) fun f => Opens.quiet quiet_lists fun a => opens_fly D j rfl fun r D' y h => ?_
  dsimp only at h
  split at h
  · rcases next_guard_bind h with ⟨-, rfl⟩ | ⟨-, h⟩
    · exact .inl rfl
    · exact flies_secondC _ h
  · cases h; exact .inl rfl
theorem opening_modeC (b : Bool) : (modeC (F := F) ρ s π i u b).Opening ρ s := fun c t j x => by
  rcases code_modeC (F := F) b c with h | h <;> rw [h]
  exacts [opens_veilC x, opens_memberC _ j x]
theorem once_modeC (b : Bool) : (modeC (F := F) ρ s π i u b).Once ρ s := fun c t j x ht => by
  have e : (if t.to.isSome then 1 else 0) = if t.to.isSome ∧ ([] : Hist G).length ≤ before t then 1 else 0 := by simp
  rw [e]
  rcases code_modeC (F := F) b c with h | h <;> rw [h]
  exacts [Obeys.fours (ob_veilC (D := scene ρ s t) ht x), Obeys.fours (ob_memberC (D := scene ρ s t) ht x)]
end Moulin.Engine.Redraw
