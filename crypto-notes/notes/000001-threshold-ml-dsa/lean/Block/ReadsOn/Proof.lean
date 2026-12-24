import Block.ReadsOn.Statement
import Block.Active.Proof.Game.GameCalls
import Block.Active.Free.Proof.Top
import MoulinUnaided.ReadsOn.Proof.Exchange
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
variable [p : Params]
open MoulinUnaided.Active (read_counts read_further read_streams)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {K₀ X β : Type} {κ : Capsule K₀} {σ : Slots}
/-- The count of `game_asks` for the plain win. -/
theorem early_asks {A : Player Q T L n κ σ X (Forgery τ)} {k s h m w q d : ℕ} (hA : Bounded A k s h m w q d) :
    (game (Plain.early _) A).Calls (· matches .inl (.inl _)) (k + 39 * s + 5) := by
  have steps := upward_calls (A := A) (o := (· matches .step ..)) (o' := realMoves (τ := τ) (fun _ => false) true fun _ => false) (e := fun _ => false)
    (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
    fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id
  have oracles := read_counts (τ := τ) (board Q T L n) C (logged (Plain.early _)) (upward A) (o := Sum.isLeft) (b := fun _ => false)
    (a := 39) (u := 0) (l := 5) (k := k) (m := 0) (setup_free _)
    (fun _ _ => Prog.Calls.bind (b := 0) (inner_calls (c := fun _ => true) (fun _ => rfl)
      (Prog.Calls.bind (a := 1) (.call_one _) fun _ => .accepts (k := 1) (fun _ => .call_one _) ..)) fun _ => trivial)
    (heard_calls (a := 1) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y | _
      rotate_right
      · trivial
      · exact (inner_calls (fun _ => rfl) (fetch_free ..)).map
      · trivial
      · trivial
      show Prog.Calls _ (ite _ _ _) _
      split_ifs with h; · trivial
      refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x u => ?_) (EngineWire.quiet_lines (e := outside) _ _ _ _ (fun _ _ => rfl)
        (fun _ _ => rfl) (y := y) (fun x e => h (by rw [e]; rfl)) _) _)
      rcases x with x | x
      swap; · exact ⟨le_rfl, fun _ => trivial⟩
      refine inner_calls (c := fun _ => true) (fun _ => rfl) ?_
      rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
      any_goals trivial
      exacts [⟨le_rfl, fun _ => trivial⟩, .ite (fun _ => trivial) trivial, fun _ => trivial, .ite (.ite (fun _ => trivial) trivial) trivial])
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.oracles) steps
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
  refine (Prog.Calls.via (k := 1) (fun y => ?_) oracles).mono (by simp)
  rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
omit p in
/-- Twins make the same calls. -/
theorem Free.Twin.calls {Q α β : Type} {R : Q → Type} {r : α → β → Prop} {a : Prog Q R α} {b : Prog Q R β} (h : Free.Twin r a b) {o k}
    (c : b.Calls o k) : a.Calls o k := by
  induction h generalizing k with
  | ret => trivial
  | draw _ ih => exact fun x => ih x (c x)
  | ask _ ih => exact ⟨c.1, fun x => ih x (c.2 x)⟩
  | skip _ ih => exact ih (c ())
theorem Free.early_asks {party : Fin σ.U → Fin Z.n} {A : Player Q T L n κ σ X (Forgery τ)} {k s h m w q d : ℕ} (b : Keyed.Few A k s h m w q d) :
    (Free.game party (Plain.early _) A).Calls (· matches .inl (.inl _)) (k + 39 * (s + Q.blocks) + 5) := by
  have c := Active.early_asks ((Keyed.counts Q Z C R T L n _ K₀ X κ σ party _ k _ h m w q d).1 (Free.counts Q Z C R T L n _ K₀ X κ σ A k s h m w q d b))
  rw [Free.game_eq'] at c
  rw [Free.game_eq]
  exact ((Free.readers_twin _ Free.early_cut A).via _).calls c
end MoulinBlock.Active
namespace MoulinBlock.ReadsOn
open _root_.ReadsOn Active
attribute [local irreducible] Free.game MoulinUnaided.Crossed.unvoided Common.Prog.Calls Within
theorem step : Step := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b => MoulinUnaided.Crossed.unvoided_within _ _ _ _ _ (Free.early_asks b)
theorem numbers [Block.Joined.Params] {c e} (f : Free.InNumbers c e) : InNumbers c e :=
  fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d ε ε' r μ b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ Y y =>
    (step Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d b).mono
      (add_le_add (f Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d ε ε' r μ b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ Y y) le_rfl)
theorem lead_of (h : Free.Figure) : Lead := ⟨@numbers .small _ _ h.1, @numbers .large _ _ h.2⟩
end MoulinBlock.ReadsOn
