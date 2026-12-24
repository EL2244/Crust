import MoulinUnaided.ReadsOn.Statement
import MoulinUnaided.Requests.Tries.Proof.Top
import MoulinUnaided.ReadsOn.Proof.Exchange
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol')
open Active hiding Ora inner
open Active (Ora)
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)
open Suite
open EngineWire (Limits compileParts naming)
open EngineWire.Join
attribute [local irreducible] layout handed Engine.crs EngineWire.constants taskOf
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- The count of `game_asks` for this win. -/
theorem won_calls {A : Player Q T L n κ σ X (Forgery τ')} {k s m w p d : ℕ} (hA : Bounded A k s m w p d) :
    (game (G := G) Plain.won A).Calls (· matches .inl (.inl _)) (k + 1248 * s + 5) := by
  have steps := upward_calls (G := G) (A := A) (o := (· matches .step ..)) (o' := realMoves (τ := τ') (fun _ => false) true fun _ => false) (e := fun _ => false)
    (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
    fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id
  have oracles := read_counts (τ := τ') (board G Q T L n) C (logged Plain.won) (upward G A) (o := Sum.isLeft) (b := fun _ => false)
    (a := 1248) (u := 0) (l := 5) (k := k) (m := 0) (setup_free _)
    (fun _ _ => Prog.Calls.bind (b := 0) (inner_calls (c := fun _ => true) (fun _ => rfl)
      (Prog.Calls.bind (a := 1) (.call_one _) fun _ => .accepts (k := 1) (fun _ => .call_one _) ..)) fun _ => trivial)
    (heard_calls (a := 1) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (fun _ => rfl) (fetch_free ..)).map
      · trivial
      · trivial
      show Prog.Calls _ (ite _ _ _) _
      split_ifs with h; · trivial
      refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x u => ?_) (EngineWire.quiet_lines (e := outer) _ _ _ _ (fun _ _ => rfl)
        (fun _ _ => rfl) (y := y) (fun x e => h (by rw [e]; rfl)) _) _)
      rcases x with x | x
      swap; · exact ⟨le_rfl, fun _ => trivial⟩
      refine inner_calls (c := fun _ => true) (fun _ => rfl) ?_
      rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
      any_goals trivial
      exacts [⟨le_rfl, fun _ => trivial⟩, .ite (fun _ => trivial) trivial, fun _ => trivial, .ite (fun _ => trivial) trivial])
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.oracles) steps
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
  refine (Prog.Calls.via (k := 1) (fun y => ?_) oracles).mono (by simp)
  rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
end MoulinUnaided.Requests.Tries
namespace MoulinUnaided.ReadsOn
open _root_.ReadsOn Requests.Tries
attribute [local irreducible] game screened Crossed.unvoided Common.Prog.Calls _root_.ReadsOn.Within in
theorem step : Step := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ party _ _ _ _ _ _ _ _ _ b =>
  Crossed.unvoided_within _ _ _ _ _ (won_calls (wide (party := party) b))
theorem lead_of (h : Plain.Figure) : Lead := by
  intro G Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b ε ε' B h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have e := (h G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b ε ε' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).2
  have t := step G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b
  exact ⟨t.mono (add_le_add e.1 le_rfl), t.mono (add_le_add e.2 le_rfl)⟩
end MoulinUnaided.ReadsOn
