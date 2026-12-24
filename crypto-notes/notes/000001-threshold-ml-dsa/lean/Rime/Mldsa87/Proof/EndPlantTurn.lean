import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndPlantTurnBase
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
theorem within_picks (ω : Whole) (s : Slots ρ T) (x : Fin ρ.K → Bytes) :
    Within (fun z => ¬ priv z) (each ρ.K fun k => Stamped.pick (dRead (Cn := Cn) ω s) ρ.filt (x k)) := by
  have h := within_dRead (Cn := Cn) ω s
  generalize dRead (Cn := Cn) ω s = H at h ⊢
  exact within_each fun k => within_pick' h ρ.filt (x k)
theorem turns_peek (ω : Whole) (st : State ρ T) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) :
    Turns (Deep.law O) priv (fun r S => free r.2 ⊆ S) (free st) (engine O (midSrc O false ω) (.peek tk mu i) st)
      (engine O (midSrc O true ω) (.peek tk mu i) st) := by
  have rd (c : Bool) : (midSrc O c ω).read = dRead (T := T) ω := rfl
  simp only [engine, rd]
  cases st.slots tk with
  | none => exact Turns.ret subset_rfl
  | some d =>
    dsimp only
    by_cases a : ¬ st.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ st.used tk i = none
    swap; · rw [if_neg a, if_neg a]; exact Turns.ret subset_rfl
    rw [if_pos a, if_pos a]
    have live : st.lost = false := by simpa using a.1
    refine turns_common (p := pure (ω.1 (Box.head mu))) (within_pure _) fun y => ?_
    by_cases b : Box.Named tk mu y
    swap; · rw [if_neg b, if_neg b]; exact Turns.ret subset_rfl
    rw [if_pos b, if_pos b]
    have mono {st' : State ρ T} {r} (e : st'.used = st.mark tk i r) : free st' ⊆ free st :=
      free_mono (fun _ => live) fun tk' j h => e ▸ mark_old a.2.2.2 r tk' j h
    have lead {st' : State ρ T} {r} (e : st'.used = st.mark tk i r) {z} (hz : z ∈ free st') (l : i = d.a.lead) :
        z ≠ .fail (ω, d, tk, mu) := by
      rintro rfl
      exact hz.2 (show st'.used tk d.a.lead ≠ none by rw [e, ← l, mark_new]; nofun)
    refine turns_bind (turns_halt O ω d tk mu (i = d.a.lead) (free st) fun l => ⟨live, fun e => e (l ▸ a.2.2.2)⟩)
      fun h S hS => ?_
    cases h
    swap
    · rw [if_pos rfl, if_pos rfl]; exact Turns.ret fun z hz => hS z (mono rfl hz) (lead rfl hz)
    rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    refine turns_common (p := (midSrc O false ω).offs d tk mu) (within_map _ (within_deep nofun)) fun y =>
      turns_common (p := (midSrc O false ω).u d tk mu) (within_map _ (within_deep nofun)) fun u =>
      turns_common (within_picks ω st.slots (pointsOf d mu y u)) fun p =>
      turns_common (p := (midSrc O false ω).coins d tk mu) (within_deep nofun) fun c => ?_
    by_cases e : True ∧ ∃ k, st.Due d tk mu i c p k ∧ ¬ Lone (pointsOf d mu y u) k
    · erw [if_pos e, if_pos e]; exact Turns.ret fun z hz => nomatch hz.1
    erw [if_neg e, if_neg e]
    refine turns_map _ (turns_mono (turns_sums O ω d tk mu _ S fun k v ch => hS _ ⟨live, fun all => ?_⟩ nofun)
      fun z S' h x hx => h x (hS x (mono rfl hx) (lead rfl hx)) fun k v ch hk ex => ?_)
    · exact nomatch a.2.2.2.symm.trans (all i a.2.2.1)
    · subst ex
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hk
      exact hx.2 (of_decide_eq_true (Option.filter_eq_some_iff.1 hq).2).2.2
theorem turns_engine (ω : Whole) (st : State ρ T) (x : Call ρ T) :
    Turns (Deep.law O) priv (fun r S => free r.2 ⊆ S) (free st) (engine O (midSrc O false ω) x st)
      (engine O (midSrc O true ω) x st) := by
  have ora {α : Type} {p : Y ρ T Cn α} (h : Within (fun z => ¬ priv z) p) :
      Turns (Deep.law O) priv (fun (r : α × State ρ T) S => free r.2 ⊆ S) (free st) ((·, st) <$> p) ((·, st) <$> p) :=
    turns_common h fun _ => Turns.ret subset_rfl
  cases x with
  | peek tk mu i => exact turns_peek O ω st tk mu i
  | f y => exact ora (within_dRead ω st.slots y)
  | gm h => exact ora (within_pure _)
  | digits tk mu k =>
    refine ora (p := (st.slots tk).elim (pure 0) fun d => (· k) <$> (midSrc O false ω).u d tk mu) ?_
    cases st.slots tk
    exacts [within_pure _, within_map _ (within_map _ (within_deep nofun))]
  | offset tk mu k =>
    refine ora (p := (st.slots tk).elim (pure (Classical.arbitrary _)) fun d => (· k) <$> (midSrc O false ω).offs d tk mu) ?_
    cases st.slots tk
    exacts [within_pure _, within_map _ (within_map _ (within_deep nofun))]
  | deal rest =>
    refine Turns.ret ?_
    unfold State.deal; split_ifs <;> exact subset_rfl
  | plant tk a =>
    have keep : free (st.plant O tk a).2 ⊆ free st := by
      unfold State.plant
      cases st.dealt with
      | none => exact subset_rfl
      | some t => dsimp only; split_ifs <;> exact subset_rfl
    simp only [engine]
    generalize st.plant O tk a = r at keep ⊢
    obtain ⟨_ | _, s'⟩ := r <;> cases st.dealt <;> exact Turns.ret keep
theorem mid_draws (G : Given) (real guard : Bool) (w : Win) (B : Caller ρ T) :
    (mid T O false real guard w).chance B = (mid T O true real guard w).chance B :=
  G.kit.draws _ _ _ _ _ _ _ (Deep.law O) _ _ _ _ _ _ priv (fun s => free s.2) (fun _ => True) B
    ⟨_, fun _ => rfl, Turns.draw fun _ => Turns.draw fun _ => Turns.draw fun _ => Turns.ret ⟨trivial, Set.subset_univ _⟩⟩
    (fun x s _ => ⟨_, fun _ => rfl, turns_map _ (turns_mono (turns_engine O s.1 s.2 x) fun _ _ h => ⟨trivial, h⟩)⟩)
    fun o s _ => ⟨_, fun _ => rfl, turns_refl (within_close O false s.1 w o s.2) (Hop.leaves_true _)⟩
end Rime.Mldsa87.Ideal
