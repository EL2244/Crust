import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.SpreadsTouch
import Graupel.Adaptive.Keygen.Proof.Plays.Moves
/-! # The game with one party reads no state of a party that is not honest -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime.Spreading
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names honest)
open Graupel.Keygen.Whole.Mirror (map_same bind_same)
open Graupel.Keygen.Whole.Bridge (put_other)
open _root_.Graupel.Adaptive.Keygen.One (fallen_corrupt signing_corrupt signing_oracle)
open Plays (mem_honest signing_step signing_fallen fallen_put entries_congr)
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {c : Count} {C : Finset Party}

/-- The states of signing agree at honest parties, and the parties of C have fallen. -/
structure Agree (C : Finset Party) (g g' : Config (scheme F T N)) : Prop where
  log : g'.log = g.log
  within : C ⊆ fallen T N F g
  state : ∀ j ∈ honest N (fallen T N F g), g'.state j = g.state j
def Alike (C : Finset Party) (u u' : Lone T N F) : Prop := ∃ g', u' = ((u.1.1, u.1.2.1, u.1.2.2.1, g', u.1.2.2.2.2), u.2) ∧ Agree C u.1.2.2.2.1 g'
/-- Steps and falls go to parties of the committee. -/
def Safe : Solo.Call T N F ⊕ Names → Prop
  | .inl (.move (.step i ..)) | .inl (.move (.corrupt i)) => i.val < N
  | _ => True
theorem Agree.fallen {g g' : Config (scheme F T N)} (e : Agree C g g') : fallen T N F g' = fallen T N F g := by
  unfold Keygen.fallen; rw [e.log]
theorem law_single (x : Solo.Call T N F) (n K z g l t) : single T N h F c (.inl x) ((n, K, z, g, l), t) =
    (lawWith (ro dist) (Solo.answer T N h F K x (z, g, l)) t).map fun r => (r.1.1, (n, K, r.1.2), r.2) := by
  exact (congrArg _ ((lawWith_map ..).trans (congrArg _ (lawWith_map ..)))).trans ((congrArg _ (PMF.map_comp ..)).trans (PMF.map_comp ..))
theorem change_alike {d d' : Rest} (a : d'.handle = d.handle) (b : d'.keys = d.keys) (s : ∀ j ∈ honest N C, d'.shares j = d.shares j)
    {u u' : Lone T N F} (e : Alike C u u') : Coupled (fun r r' => r.1 = r'.1 ∧ Alike C r.2 r'.2) 1 0
      (single T N h F c (.inl (.change d)) u) (single T N h F c (.inl (.change d')) u') := by
  obtain ⟨⟨n, K, z, g, l⟩, t⟩ := u
  obtain ⟨g', rfl, e⟩ := e
  rw [law_single, law_single]
  simp only [Solo.answer, lawWith_pure, PMF.pure_map]
  refine Coupled.pure ⟨trivial, ?_⟩
  split_ifs
  · refine ⟨_, rfl, congrArg (fun x : Log _ => { x with pub := z.view.table }) e.log, e.within, fun j m => ?_⟩
    have m' : j ∈ honest N C := mem_honest.2 ⟨(mem_honest.1 m).1, fun q => (mem_honest.1 m).2 (e.within q)⟩
    simp only [Solo.seated, a, b, s j m', e.fallen]; rfl
  · exact ⟨_, rfl, e⟩
theorem single_alike (x) (safe : Safe x) {u u' : Lone T N F} (e : Alike C u u') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Alike C r.2 r'.2) 1 0 (single T N h F c x u) (single T N h F c x u') := by
  rcases x with x | σ
  swap
  · obtain ⟨⟨n, K, z, g, l⟩, t⟩ := u
    obtain ⟨g', rfl, e⟩ := e
    cases n
    · show Coupled _ 1 0 (PMF.map _ (PMF.bind _ _)) (PMF.map _ (PMF.bind _ _))
      rw [PMF.map_bind, PMF.map_bind]
      exact bind_same _ fun d _ => (Coupled.pure ⟨rfl, _, rfl, e⟩).map
    · exact (Coupled.pure ⟨rfl, _, rfl, e⟩).map
  cases x with
  | change d => exact change_alike rfl rfl (fun _ _ => rfl) e
  | move x =>
    obtain ⟨⟨n, K, z, g, l⟩, t⟩ := u
    obtain ⟨g', rfl, e⟩ := e
    rw [law_single, law_single]
    simp only [Solo.answer]
    split_ifs with op
    swap
    · simp only [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, e⟩
    rcases x with q | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · simp only [signing_oracle, lawWith_map, PMF.map_comp]
      exact map_same _ fun _ _ => ⟨rfl, _, rfl, e⟩
    · by_cases f : i ∈ fallen T N F g
      · rw [signing_fallen f, signing_fallen (e.fallen ▸ f)]
        simp only [map_pure, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, e⟩
      have same : g'.state i = g.state i := e.state i (mem_honest.2 ⟨safe, f⟩)
      rw [signing_step, signing_step, same, e.log]
      simp only [lawWith_map, PMF.map_comp]
      refine map_same _ fun u _ => ⟨rfl, Keygen.Whole.Bridge.put i r x g' u.1, ?_, ?_, (fallen_put i r x g u.1).symm ▸ e.within, fun j m => ?_⟩
      · simp only [comp_apply, entries_congr _ _ same]
      · dsimp only [comp_apply]
        rcases u.1 with _ | u
        exacts [e.log, congrArg (Log.add · _) e.log]
      · by_cases q : j = i
        · subst q
          dsimp only [comp_apply]
          rcases u.1 with _ | w
          exacts [same, (Keygen.Whole.Bridge.put_self ..).trans (Keygen.Whole.Bridge.put_self ..).symm]
        · exact (put_other _ _ _ _ _ q).trans ((e.state j (fallen_put i r x g u.1 ▸ m)).trans (put_other _ _ _ _ _ q).symm)
    · rw [signing_corrupt, signing_corrupt, e.fallen]
      simp only [map_pure, lawWith_pure, PMF.pure_map]
      split_ifs with may
      swap
      · exact Coupled.pure ⟨rfl, _, rfl, e⟩
      have fell := fallen_corrupt g i
      refine Coupled.pure ⟨congrArg some (e.state i (mem_honest.2 ⟨safe, may.2⟩)).symm, _, rfl, congrArg (Log.add · _) e.log,
        fell ▸ e.within.trans (subset_insert ..), fun j m => e.state j ?_⟩
      rw [fell, mem_honest, mem_insert, not_or] at m
      exact mem_honest.2 ⟨m.1, m.2.2⟩
    · exact x.elim
  | _ =>
    obtain ⟨⟨n, K, z, g, l⟩, t⟩ := u
    obtain ⟨g', rfl, e⟩ := e
    rw [law_single, law_single]
    simp only [Solo.answer, e.fallen, lawWith_map, lawWith_pure, PMF.map_comp, PMF.pure_map]
    first | exact Coupled.pure ⟨rfl, _, rfl, e⟩ | exact map_same _ fun _ _ => ⟨rfl, _, rfl, e⟩
/-- A served fall adds the party. -/
theorem single_fall (j : Party) (u : Lone T N F) : ∀ r ∈ (single T N h F c (.inl (.move (.corrupt j))) u).support,
    r.1.isSome → j ∈ fallen T N F r.2.1.2.2.2.1 := by
  obtain ⟨⟨n, K, z, g, l⟩, t⟩ := u
  intro r m
  rw [law_single] at m
  simp only [Solo.answer, signing_corrupt] at m
  split_ifs at m <;> simp only [map_pure, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at m <;> subst m
  exacts [fun _ => (fallen_corrupt g j).symm ▸ mem_insert_self .., nofun, nofun]
theorem verdict_alike {u u' : Lone T N F} (e : Alike C u u') (f D) : verdict T N h F c f D u ≤ verdict T N h F c f D u' := by
  obtain ⟨⟨n, K, z, g, l⟩, t⟩ := u
  obtain ⟨g', rfl, e⟩ := e
  refine le_of_eq (congrArg (fun p : Keygen.Code Prop => Common.Channels.win (ro dist) p t) ?_)
  show (z.changed ∧ ·) <$> onQuery ((model F T N).forged 4 _ _ g) = (z.changed ∧ ·) <$> onQuery ((model F T N).forged 4 _ _ g')
  simp only [Model.forged, e.log]
end Graupel.Adaptive.Keygen.RoundsBack.Prime.Spreading
