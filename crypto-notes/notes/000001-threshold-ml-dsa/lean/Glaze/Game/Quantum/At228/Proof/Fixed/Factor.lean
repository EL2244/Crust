import Glaze.Game.Quantum.At228.Proof.Fixed.FactorSteps
import Glaze.Game.Quantum.At228.Proof.Fixed.Logs
import Common.Tools.CoupledDist
import Common.Tools.Given
import Glaze.Game.Proof.Fixed.Factor
/-! # All games with other draws are one program over units -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Draws Only Tied Wp first joins₂ step_eq)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (both maps run seq)
end Glaze.Game.At228.Argument.Host.Tied
namespace Glaze.Game.At228.Fixed
export Glaze.Game.Fixed (Kit)
end Glaze.Game.At228.Fixed
namespace Glaze.Game.At228.Fixed.Factor
export Glaze.Game.Fixed.Factor (Base Holds Keyed Units cap_calls claims ideal_grows joined keyed_first law_serve see step_eq tied_true units)
end Glaze.Game.At228.Fixed.Factor
namespace Glaze.Game.At228.Fixed.Kit
export Glaze.Game.Fixed.Kit (odds)
end Glaze.Game.At228.Fixed.Kit
noncomputable section
namespace Glaze.Game.At228.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
open Argument.Host (joins₂)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {A : Mat}

def joins (w : Log (scheme₃ Γ)) : Finset (B32 × ℕ) := (joins₂ (plainLog w)).toFinset
theorem joins_add (w : Log (scheme₃ Γ)) (i run x) : ∃ J, joins w ⊆ J ∧ (∀ y n, joins (w.add (.step i run x y n)) = J) ∧
    ∀ id S B, x.map _root_.id (·.1) = .inr (.pool1 id S B) → J = insert (id, B) (joins w) := by
  rcases x with x | ⟨x, os⟩
  · exact ⟨_, Subset.rfl, fun _ _ => rfl, nofun⟩
  cases x with
  | pool1 id S B => exact ⟨_, subset_insert .., fun _ _ => List.toFinset_cons, fun _ _ _ e => by cases e; rfl⟩
  | _ => exact ⟨_, Subset.rfl, fun _ _ => rfl, nofun⟩
variable (C Qa A) in
/-- What holds between moves. -/
structure Whole (s : Config (Draws.scheme D) × Table Γ) (s' : Run Γ × Units D) : Prop where
  run : s'.1 = ⟨(Draws.log D) s.1.log, fun i => ((s.1.state i).1, see (s.1.state i).2), s.1.shared, s.2⟩
  corrupt : ∀ l ∈ C, s.1.log.Corrupt l
  base : Base C (joins ((Draws.log D) s.1.log)) Qa s.1.shared s'.2
  own : ∀ i, let c := (s.1.state i).1.1.1
    c.1.1.2 = A ∧ Keyed i c.2.2.key ∧ Holds i c.2.2.key (claims c.2.1) (s.1.state i).2 s'.2.2
variable (D) in
def recasting : (x : Move (Draws.scheme D)) → Prog (Move (scheme₃ Γ)) Move.Reply x.Reply
  | .oracle x => call (R := Move.Reply (S := scheme₃ Γ)) (.oracle x) | .step i run x => call (R := Move.Reply (S := scheme₃ Γ)) (.step i run x)
  | .ideal c x => call (R := Move.Reply (S := scheme₃ Γ)) (.ideal c x) | .corrupt _ => pure none
theorem whole_move (x s s') (h : Whole C Qa A s s') : Tied (fun r r' => r.1 = r'.1 ∧ Whole C Qa A r.2 r'.2)
    (under hashes ((Draws.model D) Qa Qs Qr).answer x s) (lawWith (under (units D A) (hosting Qa Qs Qr)) (recasting D x) s') := by
  obtain ⟨g, T⟩ := s; obtain ⟨w, u⟩ := s'; obtain rfl := h.run
  have bad := Logs.corrupt_eq D g.log
  cases x with
  | oracle x =>
    simp only [under, Model.answer, recasting, hosting, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, rfl, h.corrupt, h.base, h.own⟩
  | corrupt i =>
    rw [under, Model.answer, if_neg fun m => m.1, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
  | ideal c x =>
    simp only [under, Model.answer, recasting, hosting, lawWith_call, ← bad]
    split
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      exact Tied.maps _ fun r hr => ⟨rfl, rfl, h.corrupt, h.base.grows (ideal_grows hr) Subset.rfl, h.own⟩
    · exact Coupled.map (Coupled.pure ⟨rfl, h⟩)
  | step i run x =>
    have allows : ((Draws.model D) Qa Qs Qr).allows g.log = (model₃ Γ Qa Qs Qr).allows ((Draws.log D) g.log) := rfl
    have link : (Draws.scheme D).link g.log.Corrupt i = (scheme₃ Γ).link g.log.Corrupt i := funext fun y => by cases y <;> rfl
    simp only [under, Model.answer, recasting, hosting, lawWith_call, ← bad, ← Logs.started_eq, allows, link]
    split
    swap
    · exact Coupled.map (Coupled.pure ⟨rfl, h⟩)
    rename_i may
    obtain ⟨J, sub, new, ins⟩ := joins_add ((Draws.log D) g.log) i run x
    have corrupt (e) (l) (hl : l ∈ C) : (g.log.add e).Corrupt l := List.mem_cons_of_mem _ (h.corrupt l hl)
    rw [lawWith_sample_seq, show (pure () : PMF Unit) = .pure () from rfl, PMF.pure_bind]
    split
    · refine Coupled.map (Coupled.pure ⟨rfl, ?_, corrupt _, ?_, ?_⟩)
      · simp only [update_eq_self]; rfl
      · exact (new _ _).symm ▸ h.base.grows (.refl _) sub
      · simpa only [update_eq_self] using h.own
    have step := near_step (bad := g.log.Corrupt) (os := x.elim (fun _ _ => none) (·.2)) (run := run) (A := A) (c₀ := u.2) (J := J) (Qa := Qa)
      (x := x.map _root_.id (·.1)) (s := (g.state i).1.1) (a := ((g.state i).2, ((g.state i).1.2, none), g.shared, T))
      (b := ((see (g.state i).2, ((g.state i).1.2, none), g.shared, T), u)) (fun m => may.1 (h.corrupt i m))
      (fun id S B e => by
        have := may.2.1
        simp only [model₃, e] at this
        rw [ins id S B e]; exact ⟨mem_insert_self .., this.1⟩)
      ⟨rfl, (h.own i).1, (h.own i).2.1, h.base.grows (.refl _) sub, (h.own i).2.2, fun _ _ => rfl⟩
    simp only [bind_pure_comp, step_eq, serve_map, lawWith_map, law_serve, PMF.map_comp]
    refine Coupled.map (step.imp ?_)
    rintro ⟨⟨y, s⟩, t, ⟨kept, o⟩, z, T⟩ ⟨_, _, u'⟩ ⟨e₁, e₂, mat, keyed, inv⟩
    cases e₁; cases e₂
    have off {l} (e : l ≠ i) {_ : DecidableEq (types Γ).Id} (s) : update g.state i s l = g.state l := update_of_ne e ..
    refine ⟨rfl, ?_, corrupt _, (new _ _).symm ▸ inv.base, fun l => ?_⟩
    · refine congrArg (Run.mk _ · _ _) (funext fun l => ?_)
      by_cases e : l = i
      · subst e; simp only [Function.comp, update_self]
      · simp only [Function.comp, update_of_ne e, off e]
    · by_cases e : l = i
      · subst e; simpa only [Function.comp, update_self] using And.intro mat ⟨keyed, inv.holds⟩
      · simp only [Function.comp, off e]
        exact ⟨(h.own l).1, (h.own l).2.1, fun _ _ _ _ q => ((h.own l).2.2 _ _ _ _ q).congr rfl rfl (inv.others _ e)⟩

theorem whole_tied {R : ℝ} (sound : Γ.Δ.Sound R) (B : Adversary (Draws.scheme D) (Forgery (types Γ))) :
    Tied Eq ((world₃ Γ).env.law (((Draws.model D) Qa Qs Qr).game C (((Draws.model D) Qa Qs Qr).unapproved 0) B))
      ((Common.unif (Rho × Mat)).bind fun a => (lawWith (joined D a.2) (env C Qa Qs Qr ((Draws.recast D) B) a) fun _ => .fresh).map Prod.fst) := by
  simp only [Env.law, Model.game, Model.play, env, whole, lawWith_map, law_serve, PMF.map_comp, LawfulMonad.bind_assoc,
    _root_.map_bind, map_pure, pure_bind, lawWith_sample_seq, PMF.map_bind]
  rw [PMF.bind_comm (Common.unif (Rho × Mat))]
  refine Tied.both _ fun T _ => ?_
  change Tied Eq ((lawWith hashes _ T).map Prod.fst) _
  simp only [lawWith_sample_seq, PMF.map_bind]
  refine Tied.both _ fun a _ => Tied.both _ fun d hd => Tied.both _ fun K _ => ?_
  have hand : (fun i => (if i ∈ C then some (first a d K i) else none).map (·, ({} : D.Store))) =
      fun i => if i ∈ C then some (first a d K i, {}) else none := funext fun i => by split <;> rfl
  have cast (x) : (Draws.recast D) B x = (B (x.1, fun i => (x.2 i).map (·, {}))).via (recasting D) :=
    congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)
  simp only [lawWith_seq, law_serve, cast, hand, lawWith_via, PMF.map_bind, PMF.bind_map, lawWith_sample]
  have start : Whole (D := D) C Qa a.2 (⟨⟨((a, image a.2 d.secret), d.estimate ∅), C.toList.map .corrupt⟩, fun i => (first a d K i, {}), {}⟩, T)
      (⟨⟨((a, image a.2 d.secret), d.estimate ∅), C.toList.map .corrupt⟩, fun i => (first a d K i, {}), {}, T⟩, Qa * honest C, fun _ => .fresh) := by
    refine ⟨?_, fun l hl => List.mem_map_of_mem (mem_toList.2 hl), ⟨fun _ _ e => (nomatch e), fun _ _ => rfl, le_self_add⟩,
      fun i => ⟨rfl, keyed_first sound hd i, fun _ _ _ _ ⟨_, _, _, e, _⟩ => nomatch e⟩⟩
    simp only [Draws.log, List.map_map]; rfl
  have run := Tied.run (whole_move (Qs := Qs) (Qr := Qr))
    (B (((a, image a.2 d.secret), d.estimate ∅), fun i => if i ∈ C then some (first a d K i, {}) else none)) start
  refine Tied.seq (Rel := fun r r' => r.1 = r'.1 ∧ Whole C Qa a.2 r.2 r'.2) (by convert run using 5 <;> rfl) ?_
  rintro ⟨f, g, T⟩ ⟨_, w, u⟩ ⟨e, h⟩
  cases e; obtain rfl := h.run
  simp only [Function.comp, Logs.goal_eq, PMF.map_comp, verdict]
  exact Coupled.of_eq rfl

end Factor
open Common in
/-- **All games with other draws are one program over units.** -/
theorem factors : Factors := fun Γ C n Qr sound => ⟨Factor.env C n.Qa n.Qs Qr, fun _ _ => (Factor.cap_calls ..).map.law, fun D B => by
  refine congrArg ENNReal.toReal ((Factor.tied_true (Factor.whole_tied sound B)).trans ?_)
  simp only [← mean_ind_true, mean_bind, mean_map, Kit.odds, ← mean_ind]
  rfl⟩

end Glaze.Game.At228.Fixed
