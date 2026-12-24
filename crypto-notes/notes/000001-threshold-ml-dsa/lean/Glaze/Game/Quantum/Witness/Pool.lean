import Glaze.Game.Quantum.Proof.Pool.Gains
import Glaze.Game.Quantum.Witness.Sessions
/-! # The pool: the premises are met with a query in superposition, and the clerk is needed -/
noncomputable section
namespace Glaze.Game.Quantum.Witness.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical _root_.Quantum
/-- An adversary that has party `i` join a pool, queries the commitments to two secrets for the toss in equal superposition, and outputs a fixed
signature. -/
def querying (Γ : Setting) (i : Party Γ.ρ) : Quantal (scheme₂ Γ) Nothing :=
  ⟨Sessions.regs, (Sessions.querying Γ i).start, fun x => .ask (.inl (.step i 0 (.inr (.pool1 0 Finset.univ 1)))) fun _ =>
    .layer {0} (fun b => .ask (.inl (.oracle (.inr (.inr (.tossCommit 0 i fun _ => b.castLE (by decide)))))) .ret)
      (.ret ⟨holding x.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
/-- Both secrets have a nonzero amplitude. The adversary makes one query and one move. What the game sees of it does not meet the count of one
call that the classical claim asks for. -/
def Queries : Prop := ∀ (Γ : Setting) i, (∀ x, (querying Γ i).start (x, 0, ()) ≠ 0) ∧ (querying Γ i).Counts 1 1 0 1 ∧
  ∀ (n : Numbers) ν, n.q = 1 → ¬ Counted₂ n ((querying Γ i).plays ν)
/-- All premises of the claim hold together on each row, with `T - 1` corrupt parties and this adversary. -/
def AllMet : Prop := ∀ ρ ∈ rows, ∃ (Γ : Setting) (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ),
  Γ.ρ = ρ ∧ C.card + 1 = Γ.ρ.T ∧ i ∉ C ∧ (querying Γ i).Counts 1 1 0 1
/-- A control. The clerk answers each oracle call by one query of the database, a listed value or one call that is not to an oracle of the pool in the game, and
the simulator passes such a call on. The simulator alone is not pointwise on the oracles of the pool, whatever calls below are allowed: it draws at a new
point and writes its table. -/
def Needed : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)),
  let other (x : Move (scheme₂ Γ)) : Bool := x matches .oracle (.inl _) | .oracle (.inr (.inl _))
  (∀ (Z : Type) (V : Z → Type) x s, Sum.elim Move.isOracle (fun _ => true) x = true →
    ∃ f, Extract.Slot (Sum.elim other fun _ => true) 1 f ∧ clerking (V := V) C x s = (·, s) <$> f) ∧
  ∀ Qa Qs Qr k, Law.Pointwise other Move.isOracle 1 (standing C Qa Qs Qr k) ∧
    ∀ a c, ¬ Law.Pointwise (· matches .oracle (.inr (.inr _))) a c (standing C Qa Qs Qr k)

theorem queries : Queries := by
  intro Γ i
  obtain ⟨amp, c, -⟩ := Sessions.queries Γ i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩ le_rfl
  refine ⟨amp, ⟨⟨c.1.1, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun n ν e h => ?_⟩
  have one := (h ((((0, 0), 0), 0), fun _ => none)).1.2 none
  have two (m : ℕ) (e : m = 2) (f : Fin m → B32) (k T) : ¬ Law.Calls (α := Forgery (types Γ)) Move.isOracle (Prod.fst <$>
      (each m (fun b => Prog.ask (R := Two (Move.Reply (S := scheme₂ Γ)) Nothing) (.inl (.oracle (.inr (.inr (.tossCommit 0 i (f b)))))) Prog.ret) >>= k).serve
        (Common.keeps ν) T) 1 := by
    subst e; exact fun c => absurd (c.2 0).1 (by simp [Move.isOracle])
  simp only [Tree.shadow, _root_.Quantum.every, bind_map_left, e] at one
  exact two _ (Fintype.card_fin 2) (fun n _ => ((Fintype.equivFin (Fin 2)).symm n).castLE (by decide)) _ _ one
theorem allMet : AllMet := fun ρ h => by
  obtain ⟨Γ, -, U, i, e, -, hi, -⟩ := Sessions.allMet ρ h
  have := (Sess.row_hidden (e ▸ h : Γ.ρ ∈ rows)).2.1
  exact ⟨Γ, U.1, i, e, by rw [U.2]; omega, hi, (queries Γ i).2.1⟩
theorem needed : Needed := by
  refine fun Γ C => ⟨fun Z V x s hx => ?_, fun Qa Qs Qr k => ⟨?_, fun a c h => ?_⟩⟩
  · obtain ⟨f, slot, e⟩ := Quantum.Pool.Clerked.answers (α := Unit) C s x s hx
    refine ⟨f, slot.imp_right fun ⟨g, u, e⟩ => ⟨g, ?_, e⟩, e⟩
    cases g with
    | ret => trivial
    | draw => exact u
    | ask y k =>
      refine ⟨?_, u.2.1, fun r => ?_⟩
      · have := u.1
        rcases y with ((_ | _ | _) | _ | _ | _) | _ <;> first | rfl | cases this
      · have := u.2.2 r
        generalize k r = p at this
        cases p
        exacts [trivial, this, absurd this.2.1 (lt_irrefl 0)]
  · rintro ((y | z | _) | _ | _ | _) s hx
    · exact ⟨move (.oracle (.inl y)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨move (.oracle (.inr z)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    all_goals cases hx
  · obtain ⟨f, u, e⟩ := h (.oracle (.inr (.inr (.link 0)))) (⟨(k, 0), []⟩, fun _ => ((k, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), {}) rfl
    cases f
    · cases e
    · exact u
    · cases e
end Glaze.Game.Quantum.Witness.Pool
