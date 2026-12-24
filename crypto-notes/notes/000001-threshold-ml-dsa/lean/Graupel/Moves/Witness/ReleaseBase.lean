import Graupel.Moves.Witness.Claims
import Graupel.Witness.IdealKeygen.Resharing.Release
/-! # The game across resharing with its record of releases, for a program that makes its choice and its change in a row -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Recorded
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure May sure_map sure_bind sure_all sure_skip)
open Graupel.Adaptive.After.Control (passes Keyed)
open Graupel.Luck.Tie (Only)
open Graupel.Reshare.AfterKeygen (dealing)
open Graupel.Reshare.Control (Rings Matched Opened shares sure_rings)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α β : Type} {g : (z : Query kem.CT) → z.Ans}
  {test : Test E} {κ : Keys}
attribute [local irreducible] rings Tamper.Short

/-! ## Runs with the records -/
variable (test g κ) in
def Runs (p : Player F α) (w : Books F) (P : α × Books F → Prop) : Prop := Sure g (p.serve (noting test κ) w) P
theorem Runs.bind {p : Player F α} {f : α → Player F β} {w P P'} (h : Runs g test κ p w P) (h' : ∀ r, P r → Runs g test κ (f r.1) r.2 P') :
    Runs g test κ (p >>= f) w P' := Graupel.Control.sure_serve_bind.2 (Sure.mono h h')
theorem Runs.keeps {p : Player F α} {c : Move (scheme F) → Prop} (only : Only c p) {I : Books F → Prop}
    (step : ∀ y w, c y → I w → Sure g (noting test κ y w) fun r => I r.2) {w} (u : I w) : Runs g test κ p w fun r => I r.2 := by
  induction p generalizing w with
  | ret a => exact u
  | draw q f ih => exact fun b _ => ih b (only b) u
  | ask y f ih => exact (step y w only.1 u).bind fun r v => ih r.1 (only.2 _) v
theorem answer_any (w : Conf F) (i run x) : Sure g ((model F).answer (.step i run x) w) fun r =>
    (r.2.log = w.log ∨ ∃ o n, r.2.log = w.log.add (.step i run x o n)) ∧ (Seated w → Seated r.2) := by
  by_cases ok : Steps F w.log i run x
  swap; · erw [Model.answer.eq_2, if_neg ok]; exact ⟨.inl rfl, id⟩
  refine (answer_step (Q := fun y => y.2.1.seat = (w.state i).1.1.seat) ok (Sure.mono (sure_of_leaves
    (Proof.Text.leaves_serve (step_keeps _ run x) _ _)) fun _ v => v.1)).mono ?_
  rintro _ ⟨o, m, v, rfl⟩
  refine ⟨.inr ⟨_, _, rfl⟩, fun seat s => ?_⟩
  by_cases e : s = i
  · subst e; erw [stepped_same]; exact v.trans (seat s)
  · erw [stepped_ne e]; exact seat s
/-- The records of the static game are those of this game. -/
theorem runs_lifted {p : Reshare.Control.Player (under F g) α} {P} {w : Conf F} {l f} (sound : Seated w)
    (h : AfterKeygen.Control.Runs (F := under F g) test (oraOf g) κ p (down _ w, l, f) P) :
    Runs g test κ (lifted F p) (w, l, f) fun r => P (r.1, down _ r.2.1, r.2.2) := by
  induction p generalizing w l f with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b sound (h b m)
  | ask x k ih =>
    have h := sure_bind.1 h
    rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · exact ih _ sound h
    · have h := sure_map.1 h
      have ask {Q} (u : Sure (oraOf g) ((Reshare.model (under F g)).answer (.step i run x) (down _ w)) Q) :
          Reshare.Control.Plays (oraOf g) (call (Move.step i run x)) (down (under F g) w) Q := sure_bind.2 u
      have one := plays_lifted sound (ask h)
      refine sure_bind.2 (sure_map.2 (Sure.mono (Sure.and (sure_bind.1 one) (answer_any w i run x)) fun r u => ih _ (u.2.2 sound) ?_))
      have e : AfterKeygen.entries (under F g) test κ (fun i => ((down (under F g) w).state i).1) (.step i run x) r.1 =
          entries F test κ (coresOf w) (.step i run x) r.1 := by
        rcases x with _ | (_ | _ | _ | _ | _ | _ | _) | _
        any_goals rfl
        rcases r.1 with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩ <;> rfl
      have e' : AfterKeygen.handles (under F g) (fun i => ((down (under F g) w).state i).1) (.step i run x) r.1 =
          handles F (coresOf w) (.step i run x) r.1 := by
        rcases x with _ | _ | (_ | _ | _ | _ | _)
        any_goals rfl
        rcases r.1 with _ | ⟨_ | (_ | _ | _ | _ | _ | _ | _ | _), _⟩ <;> rfl
      exact e ▸ e' ▸ u.1
    · have h := sure_map.1 h
      rw [Model.answer, if_neg fun c => c.1] at h
      exact ih _ sound h
    · exact x.elim

/-! ## The chance -/
variable (C : Finset (Seat L)) (c : S.Choice) (d : Change) (p : Given L kem → Player F (Bytes × Sig))
  (new : List (Release.Entry L) → Log (scheme F) → Bytes → Prop)
abbrev Draws (L : Line) (kem : Kem) := (Rings L kem × (Fin (L.t 0 - 1) → RQ) × Keys) × Keys
abbrev dealer' : Prog (Query kem.CT) Query.Ans Keys := keyGen.via fun z => call (R := Query.Ans) (.inl (.inl z))
variable (L kem) in
/-- The draws before the change. -/
def draws : Prog (Query kem.CT) Query.Ans (Draws L kem) := closed (rings L kem) >>= fun k =>
  dealer' >>= fun κ => sample (unif _) >>= fun a => (fun z => ((k, a, κ), withParts κ z)) <$> sample (S.draw c κ)
theorem draws_law (Q : Prop) : (((Env.random Query.law).law (draws L kem c)).toOuterMeasure {y | Short (d.moved y.2) ∧ Q}).toReal =
    if Q then passes S c d else 0 := by
  have skip {γ δ : Type} (p : Closed γ) (q : Prog (Query kem.CT) Query.Ans δ) (t) :
      lazy Query.law (closed p >>= fun _ => q) t = lazy Query.law q t := by
    induction p with
    | ret => rfl
    | draw d _ ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_const ..)
    | ask e => exact e.elim
  have e : lazy Query.law (dealer' (kem := kem)) (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist Query.law
    (fun z => .inl (.inl z)) (fun _ v => v) keyGen (fun _ _ e => Sum.inl.inj (Sum.inl.inj e)) fun _ => PMF.map_id _
  have law : ((Env.random Query.law).law (draws L kem c)).map (·.2) = keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ) := by
    rw [Graupel.Out.law_random, ← lazy_map]
    simp only [draws, mb, mm]
    rw [skip, lazy_bind, ← e, lazy_eq_map dealer', PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.bind_const, comp_def]
    exact congrArg _ (PMF.bind_pure _)
  rw [passes, ← law, PMF.toOuterMeasure_map_apply]
  split_ifs with u <;> simp [u, Set.preimage]
variable (F) in
/-- The state at the change. -/
def start (y : Draws L kem) : Conf F :=
  changed F d y.2.table (shares y.1.2.2 y.1.2.1) (fell C.toList (opening F y.1.1 y.1.2.2 (shares y.1.2.2 y.1.2.1)))
/-- What the goal asks beside the test on errors. -/
def Counted (u : (Bytes × Sig) × Books F) (valid : Prop) : Prop :=
  (∀ h ∈ d.handle, h ∉ u.2.2.2) ∧ Fit u.2.1.log ∧ valid ∧ new u.2.2.1 u.2.1.log u.1.1
variable (test) in
/-- The run from the change on, and its verdict. -/
def verdict (y : Draws L kem) : Prog (Query kem.CT) Query.Ans Prop :=
  (p ((d.moved y.2).table, y.1.1.1)).serve (noting test (d.moved y.2)) (start F C d y, [], []) >>= fun u =>
    (fun valid => Short (d.moved y.2) ∧ Counted d new u valid) <$>
      accepts (fun x => call (R := Query.Ans) (.inl (.inl (Oracle.H x)))) 55 y.2.table.pk u.1.1 u.1.2
theorem chance_eq : chance F S test new (around F S C c d p) = (Env.random Query.law).Pr (draws L kem c >>= verdict test C d p new) := by
  have e : (dealing L).via (fun z => call (R := Query.Ans) (.inl (.inl z))) = dealer' >>= fun κ => sample (unif _) >>= fun a =>
      (pure (κ, shares κ a) : Prog (Query kem.CT) Query.Ans _) := via_bind ..
  refine Eq.trans (b := (Env.random Query.law).Pr (game F S test (around F S C c d p) fun pk a s => (fun valid => s.changed ∧ Short s.κ ∧
    (∀ h ∈ s.handle, h ∉ s.formed) ∧ Fit s.g.log ∧ valid ∧ new s.record s.g.log a.1) <$> (scheme F).verify s.g.log.pub pk a.1 a.2)) rfl
    (congrArg (Env.random Query.law).Pr ?_)
  simp only [game, e, draws, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, bm, true_and]
  rfl
theorem sure_draws (opened : Opened kem) : Sure g (draws L kem c) fun y => Matched y.1.1 ∧ Keyed y.2 ∧ Changed C d y.1.1 y.2 y.1.2.1 (start F C d y) := by
  have rings' := Sure.via (g' := g) (r := fun z => call (R := Query.Ans) (.inl z)) (fun _ => rfl) (sure_rings (g := oraOf g) (L := L) opened)
  rw [via_via, show (fun x : Empty => _) = _ from funext (·.elim)] at rings'
  have key : Sure g dealer' Keyed := Sure.via (g := fun z => g (.inl (.inl z))) (fun _ => rfl)
    fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨hs, rfl⟩
  exact Sure.bind rings' fun k m => key.bind fun κ key a _ z _ => ⟨m, key, changed_fell C d k κ z a⟩
variable (opened : Opened kem)
include opened
theorem chance_sure (Q : Prop) (h : ∀ g k κ a w, Matched k → Keyed κ → Short (d.moved κ) → Changed C d k κ a w →
      Runs g test (d.moved κ) (p ((d.moved κ).table, k.1)) (w, [], []) fun u => Verdict g κ.table.pk u.1 (Counted d new u · ↔ Q)) :
    chance F S test new (around F S C c d p) = if Q then passes S c d else 0 := by
  rw [chance_eq, Tamper.Control.pr_first _ _ _ (fun y => Short (d.moved y.2) ∧ Q) fun g => (sure_draws (F := F) C c d opened).mono fun y u => ?_, draws_law]
  by_cases ok : Short (d.moved y.2)
  · exact sure_bind.2 (Sure.mono (h g _ _ _ _ u.1 u.2.1 ok u.2.2) fun _ v => sure_map.2 (Sure.mono v fun _ => and_congr_right'))
  · exact sure_skip fun _ => sure_map.2 (sure_all _ fun _ => iff_of_false (ok ·.1) (ok ·.1))
/-- If the forger loses whenever all values of the hash give good challenges, it wins less often than the keys pass. -/
theorem chance_lt (some : 0 < passes S c d) (h : ∀ g k κ a w, (∀ x, GoodChallenge (sampleInBall (g (.inl (.inl (.H x)))))) → Matched k →
      Keyed κ → Short (d.moved κ) → Changed C d k κ a w →
      Runs g test (d.moved κ) (p ((d.moved κ).table, k.1)) (w, [], []) fun u => Verdict g κ.table.pk u.1 (¬ Counted d new u ·)) :
    chance F S test new (around F S C c d p) < passes S c d := by
  obtain ⟨κ', pass, m⟩ : ∃ κ', Short (d.moved κ') ∧ κ' ∈ (keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ)).support :=
    by_contra fun none => some.ne' (by
      rw [passes, (PMF.toOuterMeasure_apply_eq_zero_iff _ {κ | Short (d.moved κ)}).2 (Set.disjoint_left.2 fun κ m u => none ⟨κ, u, m⟩),
        ENNReal.toReal_zero])
  obtain ⟨κ, key, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨z, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
  obtain ⟨g₀, lucky, may⟩ := IdealKeygen.Control.may_keys key
  let g : (z : Query kem.CT) → z.Ans := fun | .inl (.inl z) => g₀ z | z => (Query.law z).support_nonempty.some
  have full (z : Query kem.CT) : g z ∈ z.law.support := by
    rcases z with (z | z) | z
    exacts [Graupel.Control.law_full g₀ z, (Query.law (.inl (.inr z))).support_nonempty.some_mem, (Query.law (.inr z)).support_nonempty.some_mem]
  obtain ⟨k, -, ring⟩ := (sure_all (g := g) (P := fun _ => True) (closed (rings L kem)) fun _ => trivial).may.exists
  have front : May g (draws L kem c) (· = ((k, 0, κ), withParts κ z)) := ring.next ((Reshare.Control.May.via (fun _ => by exact rfl) may).next
    ⟨0, PMF.mem_support_uniformOfFintype _, z, drawn, rfl⟩)
  obtain ⟨_, rfl, u⟩ := Live.May.meets front (sure_draws (F := F) C c d opened)
  rw [chance_eq]
  refine (AfterKeygen.Control.pr_less _ full _ _ (fun y => Short (d.moved y.2) ∧ True) (fun g y => sure_skip fun _ => sure_map.2
    (sure_all _ fun _ v => ⟨v.1, trivial⟩)) (front.next (Sure.may (sure_map.2 ?_)))).trans_eq ((draws_law c d True).trans (if_pos trivial))
  exact sure_bind.2 (Sure.mono (h g _ _ _ _ lucky u.1 u.2.1 pass u.2.2) fun _ v => sure_map.2 (Sure.mono v fun _ n => ⟨⟨pass, trivial⟩, (n ·.2)⟩))
end Graupel.Reshare.Moves.Control.Recorded
