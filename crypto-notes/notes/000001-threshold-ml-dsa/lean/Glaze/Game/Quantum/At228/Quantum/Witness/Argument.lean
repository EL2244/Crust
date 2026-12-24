import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Fronts
import Glaze.Game.Quantum.Witness.Sessions
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.Witness.Argument
/-! # The argument: the premises are met with a query in superposition, and the classical reduction is not pointwise -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Quantal)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Witness.Argument
export Glaze.Game.Quantum.Witness.Argument (still_tame)
end Glaze.Game.At228.Quantum.Witness.Argument
namespace Glaze.Game.At228.Quantum.Witness.Sessions
export Glaze.Game.Quantum.Witness.Sessions (allMet queries querying regs)
end Glaze.Game.At228.Quantum.Witness.Sessions
namespace Glaze.Game.At228.Witness
export Glaze.Game.Witness (still)
end Glaze.Game.At228.Witness
noncomputable section
namespace Glaze.Game.At228.Quantum.Witness.Argument
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical _root_.Quantum
/-- A node of a pool's tree, at one of two points. -/
def node (Γ : Setting) (b : Fin 2) : Ora₃ Γ := .tree (fun _ => b.castLE (by decide)) 0
/-- An environment that has party `i` commit, and queries two nodes in equal superposition. -/
def user (Γ : Setting) (i : Party Γ.ρ) : User Γ :=
  ⟨Sessions.regs, (Sessions.querying Γ i).start, fun _ => .ask (.inr (.commit 0 i 1 fun _ => (⟨0, 0, 0, 0⟩, 0))) fun _ =>
    .layer {0} (fun b => .ask (.inl (node Γ b)) .ret) (.ret True)⟩
/-- An adversary that has party `i` join a pool, queries the same nodes in the same way, and outputs a fixed signature. -/
def querying (Γ : Setting) (i : Party Γ.ρ) : Quantal (scheme₃ Γ) Nothing :=
  ⟨Sessions.regs, (Sessions.querying Γ i).start, fun x => .ask (.inl (.step i 0 (.inr (.pool1 0 Finset.univ 1, fun _ => none)))) fun _ =>
    .layer {0} (fun b => .ask (.inl (.oracle (.inr (.inr (node Γ b))))) .ret) (.ret ⟨holding x.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
/-- Both nodes have a nonzero amplitude. Each of the two makes one query and one other move. What the game sees of the adversary does not meet the count of one call
that the classical claim asks for. -/
def Queries : Prop := ∀ (Γ : Setting) i, (∀ x, (querying Γ i).start (x, 0, ()) ≠ 0) ∧ (user Γ i).start = (querying Γ i).start ∧
  (user Γ i).Caps Sum.isLeft 1 1 1 0 ∧ Law.Calls (!·.isLeft) ((user Γ i).tree ()).skel 1 ∧ (querying Γ i).Counts 1 1 0 1 ∧
  ∀ (n : Numbers) ν, n.q = 1 → ¬ Counted₃ n ((querying Γ i).plays ν)
/-- All premises of the claims hold together on each row, with `T - 1` corrupt parties, the identity as rotation, and these two. -/
def AllMet : Prop := ∀ ρ ∈ rows, ∃ (Γ : Setting) (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ), Γ.ρ = ρ ∧ Γ.R.Tame ∧ C.card + 1 = Γ.ρ.T ∧ i ∉ C ∧
  (user Γ i).Caps Sum.isLeft 1 1 1 0 ∧ Law.Calls (!·.isLeft) ((user Γ i).tree ()).skel 1 ∧ (querying Γ i).Counts 1 1 0 1
/-- A control. The reduction answers each oracle call by one query of the database, a listed value or one call, and keeps its state. The classical reduction is not
pointwise on the oracles of the argument, whatever calls below are allowed: it draws at a new point and writes its table. -/
def Needed : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) k,
  (∀ (Z : Type) (V : Z → Type) x s, Sum.elim Move.isOracle (fun _ => true) x = true →
    ∃ f, Extract.Slot (Sum.elim Move.isOracle fun _ => true) 1 f ∧ measurer (V := V) C Qa Qs Qr k x s = (·, s) <$> f) ∧
  ∀ a c, ¬ Law.Pointwise (· matches .oracle (.inr (.inr _))) a c (extractor C Qa Qs Qr k)

theorem queries : Queries := by
  intro Γ i
  obtain ⟨amp, c, -⟩ := Sessions.queries Γ i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩ le_rfl
  refine ⟨amp, rfl, ⟨c.1.1, fun _ => ⟨Nat.zero_le _, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩, ⟨le_rfl, fun _ => trivial⟩,
    ⟨⟨c.1.1, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun n ν e h => ?_⟩
  have one := (h ((((0, 0), 0), 0), fun _ => none)).1.2 none
  have two (m : ℕ) (e : m = 2) (f : Fin m → Fin 2) (k T) : ¬ Law.Calls (α := Forgery (types Γ)) Move.isOracle (Prod.fst <$>
      (each m (fun b => Prog.ask (R := Two (Move.Reply (S := scheme₃ Γ)) Nothing) (.inl (.oracle (.inr (.inr (node Γ (f b)))))) Prog.ret) >>= k).serve
        (Common.keeps ν) T) 1 := by
    subst e; exact fun c => absurd (c.2 (0 : Dig)).1 (by simp [Move.isOracle])
  simp only [Tree.shadow, _root_.Quantum.every, bind_map_left, e] at one
  exact two _ (Fintype.card_fin 2) (fun n => (Fintype.equivFin (Fin 2)).symm n) _ _ one
theorem allMet : AllMet := fun ρ h => by
  obtain ⟨Γ, -, U, i, rfl, -, hi, -⟩ := Sessions.allMet ρ h
  have := (Sess.row_hidden h).2.1
  obtain ⟨-, -, c⟩ := queries ⟨Γ.ρ, At228.Witness.still, Γ.Δ, .spec 0 0, exactly _ _⟩ i
  exact ⟨⟨Γ.ρ, At228.Witness.still, Γ.Δ, .spec 0 0, exactly _ _⟩, U.1, i, rfl, still_tame, by rw [U.2]; show _ = Γ.ρ.T; omega, hi, c.1, c.2.1, c.2.2.1⟩
theorem needed : Needed := by
  refine fun Γ C Qa Qs Qr k => ⟨fun Z V x s hx => Quantum.Argument.Reduce.measurer_answers C Qa Qs Qr k x s hx, fun a c h => ?_⟩
  obtain ⟨f, u, e⟩ := h (.oracle (.inr (.inr (.tree 0 0)))) (⟨(k, 0), []⟩, fun _ => ((k, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), {}) rfl
  cases f
  · cases e
  · exact u
  · cases e
end Glaze.Game.At228.Quantum.Witness.Argument
