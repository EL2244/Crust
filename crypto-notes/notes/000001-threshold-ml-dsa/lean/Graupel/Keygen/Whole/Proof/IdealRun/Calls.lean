import Graupel.Keygen.Whole.Proof.IdealRun.Link
/-! # Key generation: each call keeps the relation -/
noncomputable section
namespace Graupel.Keygen.Whole.Bridge
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry)
open _root_.Graupel.Keygen.Whole.Order

variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (P : Public) (κ : Made) (I : Ideal) (R : Others) (h : Digest) (x : Party → RQ) (K : Party × Party → Key)
/-- The results of one call agree, unless a party has stored on a view that is not fine. -/
def Agree {ρ : Type} (r : (ρ × Stage T N F) × Answers) (r' : (ρ × (Kit × Bool × Run) × Under T N F) × Answers) : Prop :=
  Good T N C loads F (total P κ I R) K (r.1.2, r.2) →
    Spoilt N C P κ I R r.1.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Tie T N C F P κ I R h x K (r.1.2, r.2) (r'.1.2, r'.2)
/-- One call under the two hosts. -/
abbrev Joint (c : Call T N F ⊕ Names) (n : Option Names) (s : Run) (g : Config (scheme F T N)) (l : List Entry) (u : Under T N F)
    (t : Answers) : Prop :=
  Coupled (Agree T N C loads F P κ I R h x K) 1 0
    (lawWith (ro dist) (fixed T N C loads F (total P κ I R) (lifted C κ) c (n, s, g, l)) (sow P t))
    (lawWith (ro dist) (both T N C loads F c ((chosenKit P κ I R, n.isSome, mirror N C P κ I R n s), u)) t)
variable {T N C loads F P κ I R h x K} {n : Option Names} {s : Run} {g : Config (scheme F T N)} {l : List Entry} {u : Under T N F}
  {t : Answers} (hg : Good T N C loads F (total P κ I R) K ((n, s, g, l), sow P t)) (hu : Games T N C F P κ I R h x K s g l u)
include hg hu

theorem joint_name (σ : Names) : Joint T N C loads F P κ I R h x K (.inr σ) n s g l u t := by
  rw [Joint, fixed_name, both_name]
  refine Coupled.pure fun _ => .inr ⟨rfl, ?_⟩
  cases n with
  | some _ => exact ⟨rfl, rfl, hu⟩
  | none =>
    refine ⟨rfl, rfl, ?_⟩
    rcases hu with hu | hu
    · exact .inl hu
    · obtain ⟨j, -, hj⟩ := hg.order.someone hu.1
      cases (hg.early rfl j).symm.trans hj
omit hg in
theorem joint_stream (z : Stream) : Joint T N C loads F P κ I R h x K (.inl (.inr (.inl z))) n s g l u t := by
  rw [Joint, fixed_call, both_stream, ← via_call (plant _)]
  exact coupled_code P _ _ _ t fun _ _ _ _ => .inr ⟨rfl, rfl, rfl, hu⟩
theorem joint_move (m : Move (scheme F T N)) : Joint T N C loads F P κ I R h x K (.inl (.inl m)) n s g l u t := by
  by_cases o : Open T N F s m
  swap
  · rw [Joint, fixed_closed s n g l o, both_closed _ _ _ _ (by cases m <;> exact o)]
    exact Coupled.pure fun _ => .inr ⟨rfl, rfl, rfl, hu⟩
  rw [Joint, fixed_open s n g l o, both_open _ _ _ _ (by cases m <;> exact o)]
  rcases m with z | ⟨i, run, m⟩ | _ | _
  · rw [below_oracle, Functor.map_map]
    exact coupled_code P (call (Sum.inl z)) (fun a => (a, n, s, g, l)) _ t fun _ _ _ _ => .inr ⟨rfl, rfl, rfl, hu⟩
  · have hi := hg.last i o
    rcases hu with hu | ⟨hb, hf, hp, g', rfl, hl, hs⟩
    · cases hu.1.symm ▸ (hg.order.stored i hi o).1
    have e : g'.state i = g.state i := (hs i hi).trans (if_pos o)
    rw [below_move, answer_step, answer_step, hl, e, onOracle_map, onOracle_map]
    simp only [Functor.map_map, entries_eq g _ e]
    conv => enter [5, 2, 2]; rw [← plant_onOracle P]
    refine coupled_code P _ _ _ t fun a _ _ _ => .inr ⟨rfl, rfl, rfl, .inr ⟨hb, hf, ?_, put i run m g' a, rfl, ?_, fun j hj => ?_⟩⟩
    · cases a <;> exact hp
    · cases a
      exacts [hl, congrArg (Log.add · _) hl]
    · by_cases c : j = i
      · subst c
        cases a
        exacts [hs j hj, (put_self ..).trans ((if_pos o).trans (put_self ..)).symm]
      · rw [put_other _ _ _ _ _ c, put_other _ _ _ _ _ c]; exact hs j hj
  · exact o.elim
  · exact o.elim
theorem joint_step (ho : Orders) (hf : Fit T N C) (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value) (i : Party)
    (r : Reply) : Joint T N C loads F P κ I R h x K (.inl (.inr (.inr (i, r)))) n s g l u t := by
  by_cases hi : i ∈ honest N C
  swap
  · rw [Joint, fixed_step, if_pos hi, both_other _ _ _ _ hi]
    exact Coupled.pure fun _ => .inr ⟨rfl, rfl, rfl, hu⟩
  rw [Joint, fixed_honest s n g l hi, both_step _ _ _ _ hi _ fun e => by
    rcases hu with ⟨-, -, -, rfl⟩ | hu
    exacts [⟨rfl, rfl⟩, absurd hu.1 (by rw [show s.stored = none from Option.isNone_iff_eq_none.1 e]; nofun)]]
  rcases n with _ | σ
  · have e (v : View) : v.take (s.round i) r = none := by rw [hg.early rfl i]; cases r <;> rfl
    rw [step_none (s := s.holding ..) (e _), step_none (s := mirror ..) (e _)]
    refine Coupled.pure fun _ => .inr ⟨rfl, rfl, rfl, ?_⟩
    have a : afterStep (C := C) (chosenKit P κ I R) (mirror N C P κ I R none s) u i (mirror N C P κ I R none s) = u :=
      if_neg (by cases (mirror N C P κ I R none s).stored <;> simp)
    show Games T N C F P κ I R h x K s g l (afterStep _ _ u i (mirror N C P κ I R none s))
    rwa [a]
  rw [show mirror N C P κ I R (some σ) s = rekey (s.holding N C (some σ) (total P κ I R)) R.keys from rfl, step_rekey, via_map,
    Functor.map_map]
  refine coupled_code P _ _ _ t fun y t' hy good => ?_
  have st : Stepped T N C loads (s.holding N C (some σ) (total P κ I R)) i r (sow P t') y := (stepped hy).1
  have m : rekey y.2 R.keys = mirror N C P κ I R (some σ) { y.2 with held := 0 } := by
    rw [rekey, st.fixed.2.2.2]; rfl
  rcases hu with ⟨hb, rfl, rfl, rfl⟩ | ⟨hb, fine, hp, g', rfl, hl, hs⟩
  · rcases early (s := s.holding ..) hb st with ⟨e, e'⟩ | ⟨e, a, e', e''⟩
    · refine .inr ⟨rfl, rfl, by rw [← m], .inl ⟨e, by rw [e']; rfl, rfl, if_neg fun c => ?_⟩⟩
      exact absurd c.2 (by rw [show (rekey y.2 R.keys).stored = none from e]; nofun)
    have hb' : y.2.stored.isSome := by rw [e'']; rfl
    have v : (s.holding N C (some σ) (total P κ I R)).view i = y.2.at N C 31 := by
      have := (good.settled ho hf hb').common 31 (by omega) le_rfl i hi
      rw [Run.view, e, show (s.holding N C (some σ) (total P κ I R)).sent = y.2.sent by rw [e'']]
      exact (congrArg (Option.getD · _) this).trans rfl
    by_cases fine : Fine P κ I.tuple R (y.2.at N C 31)
    swap
    · exact .inl ⟨hb', fine⟩
    have z : afterStep (C := C) (chosenKit P κ I R) (rekey (s.holding N C (some σ) (total P κ I R)) R.keys)
        (true, (false, chosenKeys P κ I, dealt T N C F P κ I h x K), []) i (rekey y.2 R.keys) = _ :=
      if_pos ⟨Option.isNone_iff_eq_none.2 hb, hb'⟩
    refine .inr ⟨rfl, rfl, by rw [← m], ?_⟩
    dsimp only
    rw [z, e', show (rekey (s.holding N C (some σ) (total P κ I R)) R.keys).view i = _ from v, v]
    refine games_first (s := { y.2 with held := 0 }) hc hI fine good.keys rfl rfl hb' (by rw [e'']; exact update_self ..)
      fun j hj c k => ?_
    have : s.stored.isSome := (hg.order.stored j hj ((round_other st c).symm.trans k)).1
    rw [hb] at this; cases this
  · have a : afterStep (C := C) (chosenKit P κ I R) (rekey (s.holding N C (some σ) (total P κ I R)) R.keys)
        (true, (true, keysAt P κ I.tuple R (s.at N C 31), g'), l) i (rekey y.2 R.keys) = _ :=
      if_neg fun c => absurd hb (by rw [show s.stored = none from Option.isNone_iff_eq_none.1 c.1]; nofun)
    refine .inr ⟨rfl, rfl, by rw [← m], .inr ?_⟩
    dsimp only
    rw [a]
    rcases late hg.order (hg.settled ho hf hb) hb hi st with rfl | ⟨c, rfl | rfl⟩
    · exact ⟨hb, fine, hp, g', rfl, hl, hs⟩
    · refine ⟨hb, fine, hp, g', rfl, hl, fun j hj => (hs j hj).trans ?_⟩
      by_cases e : j = i
      · subst e; exact (if_neg c).trans (if_neg (by simp)).symm
      · simp only [update_of_ne e]; rfl
    · refine ⟨hb, fine, rfl, g', rfl, hl.trans (congrArg (Log.mk · _) hp), fun j hj => (hs j hj).trans ?_⟩
      by_cases e : j = i
      · subst e; exact (if_neg c).trans ((if_pos (by simp)).trans (stores_self ..)).symm
      · simp only [update_of_ne e, Option.bind_some, Sum.getRight?_inr, Option.elim_some, stores_other g e]; rfl
end Graupel.Keygen.Whole.Bridge
