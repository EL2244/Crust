import Graupel.Keygen.Quantum.Joins.Proof.Ties.Table
import Graupel.Keygen.Quantum.Joins.Proof.Plan
import Graupel.Keygen.Quantum.Proof.Game.Apart
/-! # The two games have one chance -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
set_option linter.unusedSectionVars false
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs Top)
open Program (rules)
open Links.Joins (face Player)
open _root_.Graupel.Keygen.Quantum.Game (Hashing net Sim onLeft mapM_still constants_via serve_passed closed_aside closed_apart closed_judged closed_derived closed_real)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}
namespace Table

theorem sim_atop : Sim (Quantum.Game.atop (Γ := J.engine) (RX := RX) (later J loads F ρ Q)) (Quantum.Game.atop (Closed J loads F ρ Q)) (onLeft (keeps ρ.ν)) put := by
  rintro ((x | y) | y) k t
  · refine .of_eq ?_
    show _ <$> Prog.serve _ (Prog.via _ ((later J loads F ρ Q).around x k)) t = Prog.via _ ((Closed J loads F ρ Q).around x (put k t))
    rw [left_serve, ← around_put, via_map]
  all_goals exact .refl _
theorem sim_net (s) : Sim (net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q)) (net J.wider (rules T N C R n) L s (Closed J loads F ρ Q))
    (onLeft (keeps ρ.ν)) fun u t => (u.1, put u.2 t) := by
  rintro (x | y) u t
  swap; · exact .refl _
  refine .trans (.of_eq ?_) ((sim_atop.serve ((Named.padding J.wider x u.1.1).serve (Game.carried (rules T N C R n) L s) u.1.2) u.2 t).map
    fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2))
  rw [Game.net, serve_map, Functor.map_map, Functor.map_map]
def stateAt (u : Links.Joins.Own.State J loads (F.over ρ) Q) (t : Tab ρ.V) : Links.Joins.Own.State J loads (F.over ρ) Q := ((u.1.1, put u.1.2 t), u.2)
theorem pass_put (s c v tags) (u : Links.Joins.Own.State J loads (F.over ρ) Q) (t) :
    Links.Joins.Own.host (RX := RX) J loads (F.over ρ) Q L n s (.inl (.inl (.pass c v tags))) (stateAt u t) =
      (fun r => (r.1, stateAt r.2 t)) <$> Links.Joins.Own.host (RX := RX) J loads (F.over ρ) Q L n s (.inl (.inl (.pass c v tags))) u := by
  obtain ⟨⟨w, k⟩, p⟩ := u
  unfold stateAt
  rw [Links.Joins.Own.host, Links.Joins.Own.host]
  dsimp only
  split
  swap; · rfl
  split
  swap; · rfl
  split
  swap; · rfl
  rw [_root_.map_bind]
  refine congrArg _ (funext fun l => ?_)
  split <;> rfl
attribute [local irreducible] Game.net Links.Joins.Own.host in
theorem sim_host (s : Crs (Program.setup T N C R)) :
    Sim (host (RX := RX) J loads F ρ Q L n s) (Middle.host J loads (F.over ρ) Q L n s) (onLeft (keeps ρ.ν)) stateAt := by
  have net (x u p t) : ((fun r => (r.1.1, stateAt r.1.2 r.2)) <$> ((fun r => (r.1, r.2, p)) <$>
      net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) x u).serve (onLeft (keeps ρ.ν)) t).Same
      ((fun r => (r.1, r.2, p)) <$> net J.wider (rules T N C R n) L s (Closed J loads F ρ Q) x (u.1, put u.2 t)) := by
    refine .trans (.of_eq ?_) ((sim_net L n s x u t).map fun r => (r.1, r.2, p))
    rw [serve_map, Functor.map_map, Functor.map_map]; rfl
  rintro x ⟨u, p⟩ t
  rcases x with (((((_ | _ | ⟨name, _ | _ | _ | ⟨i, _ | _⟩⟩ | _) | _) | _ | _ | _ | _ | _ | _)) | _) | _
  case inl.inl.pass c v tags =>
    rw [host, Middle.host, pass_put]
    refine .of_eq ?_
    rw [serve_passed (g' := call) (by rintro (_ | _) <;> rfl), via_self, Functor.map_map]
  case inl.inl.base.inl.name => exact .refl _
  case inl.inl.base.inl.within.inr.inr.inr.begin =>
    rw [host, stateAt, Middle.host]
    dsimp only
    generalize p (name, i) = o
    rcases o with _ | l
    exacts [.refl _, net _ u p t]
  all_goals exact net _ u p t
attribute [local irreducible] constants Game.Raw.value in
theorem reading_same (A : Player J loads (F.over ρ) Q RX) : (Middle.reading L n A).Same
    (Quantum.Game.closed (onLeft (onLeft (onLeft (keeps ρ.ν)))) (fun _ => none) (reading L n A)) := by
  have e : Quantum.Game.closed (onLeft (onLeft (onLeft (keeps ρ.ν)))) (fun _ => none) (reading L n A) =
      (Quantum.Game.closed (onLeft (keeps ρ.ν)) (fun _ => none) ((code J loads F ρ Q L n RX).run A ())).via Middle.outward := by
    refine Game.closed_via ?_ _ _
    rintro (((_ | _ | _) | z) | (_ | (_ | _ | _) | ⟨h | h, _⟩) | _) t <;> try rfl
    simp only [outward, Prog.serve, onLeft, keeps, Law.map_eq]
    split <;> rfl
  rw [e]
  refine Prog.Same.via (Prog.Same.symm ?_) _
  unfold Quantum.Game.closed _root_.Quantum.Code.run code
  dsimp only
  rw [bind_map_left, serve_seq, ← constants_via (fun y => .ask (.inl y) .ret), left_serve, ← constants_via (fun y => .ask (.inl y) .ret),
    keeps_left, via_map, constants_via, bind_map_left, _root_.map_bind, Middle.opened]
  refine .right _ fun s => ?_
  have a := serve_abs (fun u : Links.Joins.Own.State J loads (F.over ρ) Q => (s, u)) (h := host (RX := RX) J loads F ρ Q L n s)
    (h' := fun x u => (fun r => (r.1, u.1, r.2)) <$> host J loads F ρ Q L n u.1 x u.2) (fun _ _ => rfl) (A ((), s))
    ((Program.Fixed.start L s, ((J.late.neN.default, none, (F.over ρ).init), []), []), fun _ => none)
  erw [← a]
  rw [bind_map_left, serve_seq, _root_.map_bind]
  refine .trans (.of_eq ?_) (((sim_host L n s).serve (A ((), s))
    ((Program.Fixed.start L s, ((J.late.neN.default, none, (F.over ρ).init), []), []), fun _ => none) fun _ => none).left _)
  rw [bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  show _ <$> Prog.serve _ (_ <$> Prog.via _ ((later J loads F ρ Q).last r.1.1 r.1.2.1.2)) r.2 = _ <$> Prog.via _ ((Closed J loads F ρ Q).last r.1.1 (put r.1.2.1.2 r.2))
  rw [serve_map, left_serve, ← last_put, via_map, Functor.map_map, Functor.map_map]
end Table

variable {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (A : Adversary J loads F ρ Q κ σ)
theorem pr_oracles (p : Prog (Oracles J ρ) (Oracles.Ans J ρ) Prop) :
    (Env.random (Oracles.law J ρ)).Pr p = (Env.random (Game.Oracles.law J)).Pr (Quantum.Game.closed (keeps ρ.ν) (fun _ => none) p) :=
  (Counts.pr_aside _ _ (Oracles.law J ρ) (fun _ => rfl) (fun _ => rfl) p).symm
theorem pr_outer (p : Prog (Outer J ρ) (Outer.Ans J ρ) Prop) :
    (Env.random (Outer.law J ρ)).Pr p = (Env.random (Game.Outer.law J)).Pr (Quantum.Game.closed (onLeft (keeps ρ.ν)) (fun _ => none) p) := by
  rw [← Counts.pr_aside (Oracles.law J ρ) (fun _ => unif _) (Outer.law J ρ) (fun _ => rfl) (fun _ => rfl), pr_oracles, closed_aside]
  exact Counts.pr_aside _ _ (Game.Outer.law J) (fun _ => rfl) (fun _ => rfl) _
theorem both_same : (Quantum.Game.closed (onLeft (onLeft (onLeft (keeps Game.Raw.law)))) (fun _ => none)
    (Quantum.Game.closed (onLeft (onLeft (onLeft (keeps ρ.ν)))) (fun _ => none) (reading L n A))).Same (Links.Joins.Own.reading L n A) :=
  ((Middle.reading_same L n A).trans (((Table.reading_same L n A).serve _ _).map _)).symm
theorem apartEq : ApartEq := fun T N C R J loads O α RO F ρ Q L n K₀ κ σ _ _ _ party G _ A => by
  rw [pr_outer, Game.pr_outer, closed_aside, closed_apart, closed_judged, closed_aside, closed_apart, closed_judged]
  refine Prog.Same.pr (.map (.serve (.map (.serve ?_ _ _) _) _ _) _) _
  exact Prog.Same.sample_right _ fun w _ => .map (.serve (.map (.serve (both_same L n A) _ _) _) _ _) _
theorem ties : Ties := fun T N C R J loads O α RO F ρ Q L n K₀ κ σ _ _ _ party G Φ A => by
  rw [forgery, pr_oracles, Game.pr_oracles, closed_derived, real, closed_real, closed_derived, closed_real]
  refine Prog.Same.pr (.map (.serve (.map (.serve (.via ?_ _) _ _) _) _ _) _) _
  exact Prog.Same.sample_right _ fun w _ => .via (.map (.serve (both_same L n A) _ _) _) _
end Graupel.Keygen.Quantum.Joins
