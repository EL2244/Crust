import Graupel.Keygen.Quantum.Joins.Proof.Engine.Table
import Graupel.Keygen.Quantum.Proof.Claim.Top
import Graupel.Keygen.Quantum.Early.Main
/-! # From cut sides to the ideal engine, before any later game -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Whole Links _root_.Graupel.Keygen.Joins
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Early
open Links.Joins (face many)

attribute [local irreducible] Links.Cut.chance Links.Cut.guarded Lifted.root Lifted.extra Acts caller Program.Fixed.wired in
/-- The claim Compiles for a protocol whose steps follow those of a game that keeps its state at marked calls. -/
theorem compiles {α : Type} (H : Whole.Host α) (o) {T N C R} (n) {Γ : Suite (Program.setup T N C R)} (Φ : Wider Γ) (L : Limits)
    (A : Links.Cut.Cutter (Program.rest H T N C R).face Γ α) {q d h m : ℕ} (sized : Program.Sized T N C)
    {K' : Moulin.Engine.After (Program.rest H T N C R).face α} {f} (t : Tracks ((Program.rest H T N C R).after Program.layout) K' f)
    (pw : Law.Pointwise (Program.Quantum.onCalls o) (fun _ => true) 1 K'.answer)
    (u : Acts (onBelow (Early.mark o)) q d h A) (few : ∀ x, Law.Calls (onBelow messages) (A x) m) (le : m ≤ R) :
    let ρ := Program.rules T N C R n; let K := (Program.rest H T N C R).after Program.layout
    Near (Links.Cut.chance Φ ρ L K A - 512 * m / Fintype.card Γ.Tag)
      ((MoulinUnaided.Engine.Shared.game (naming L (Program.setup T N C R)) ρ K).chance ((compiler _ _ Γ L).run (Links.Cut.guarded Φ A)))
      (Lifted.root Γ.plan q d h (4 * m)) (Lifted.extra Γ.plan q d h (4 * m)) := by
  intro ρ K
  have ne : ∀ x, Nonempty (Two (Asking (Program.rest H T N C R).face Γ) (fun _ : Links.Cut.Sides (Program.setup T N C R) => Unit) x) :=
    fun | .inl x => nonempty_ask x | .inr _ => inferInstance
  have out : Nonempty α := nonempty_out ne
    (A ((nonempty_out (fun z => ⟨(H.ν z).support_nonempty.some⟩) H.init).some.1, ⟨0, 0, 0, 0, 0, 0, 0⟩))
  obtain ⟨k, hk⟩ := u.finite
  choose A' hA' using fun x => prune (few x) (hk x)
  have asks : Links.Cut.Asks A' m k := ⟨fun x => (hA' x).1.1.of_le ?_, fun x => (hA' x).1.2.of_le ?_, le⟩
  rotate_left
  · rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id
  · rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> first | exact id | nofun
  have hρ : ρ.Ok := fun t _ => Program.fits _ t
  have hB := Apart.BySession.asks_guarded Φ asks
  have calls := Program.Fixed.calls_wired L hB.bounded
  have acts := (acts_caller ρ K' pw (fun _ _ _ hy => Program.Quantum.answer_base _ _ _ (Program.Quantum.outer_of hy) _)
    (acts_wired L (acts_guarded Φ (mark_eq o ▸ u.same fun x => (hA' x).2.symm)))).same fun _ => (t.caller_same ρ _).symm
  have steps := steps_caller ρ K (n := 4 * m) fun x => (calls isStep 0 0 1 (fun x => by simp) x).mono (by simp)
  have near := Early.Main.tosses _ _ q d h (4 * m) (Early.Main.flat _ Γ) (by convert acts using 2; rename_i x; cases x <;> rfl)
    (by convert steps using 2; rename_i x; cases x <;> rfl)
  have a := cut_le ρ L K Φ hρ asks
  rw [aside, (((Program.Fixed.open_same ρ L _ _).serve _ _).map _).pr _] at a
  have b := open_le ρ Early.Main.tosses_tie K (n := m) fun x => (calls isTest 1 0 0 (fun x => by simp) x).mono (by simp)
  have c := ideal_le ρ L Early.middle _ (Program.setup_ok sized) hρ (fun _ _ _ _ => rfl) hB
  rw [same_chance ρ L K Φ fun x => (hA' x).2, chance_same _ (run_same _ (same_guarded Φ fun x => (hA' x).2))]
  refine le_trans (Real.sqrt_le_sqrt ?_) (near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left c _)) _))
  have e : (512 * m / Fintype.card Γ.Tag : ℝ) = 256 * m / Fintype.card Γ.Tag + 256 * m / Fintype.card Γ.Tag := by ring
  unfold aside at b
  linarith

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ}
theorem plain_via {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → Prog Z' V' (V z)} (e : ∀ z, ∃ y c, g z = .ask y c ∧ ∀ r, ∃ b, c r = .ret b)
    {p : Prog Z V β} {k} (u : Law.Plain (fun _ => true) p k) : Law.Plain (fun _ => true) (p.via g) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw => exact u
  | ask z c ih =>
    obtain ⟨y, c', e, e'⟩ := e z
    rw [Prog.via, e]
    refine ⟨rfl, u.2.1, fun r => ?_⟩
    obtain ⟨b, e⟩ := e' r
    show Law.Plain _ ((c' r).bind _) _
    rw [e]; exact ih b (u.2.2 b)
theorem pointwise_later (a : Answers F ρ) :
    Law.Pointwise (Program.Quantum.onCalls fun x => shared (F := F.over ρ) (.inl x)) (fun _ => true) 1 (later J loads F ρ Q).answer := by
  rintro ((z | _ | _ | x) | _) ⟨⟨⟨s, o, g, t⟩, l⟩, w⟩ hx <;> try cases hx
  · exact ⟨.ask (.inl (.inl z)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · obtain ⟨f, u, e⟩ := a x g hx
    have v := (congrArg (fun p => _ <$> Prog.via _ p) e : (later J loads F ρ Q).answer (.inl (.later x)) (((s, o, g, t), l), w) = _).trans
      ((congrArg _ (via_map ..)).trans (Functor.map_map ..))
    exact ⟨_, plain_via (by rintro (z | z) <;> exact ⟨_, _, rfl, fun r => ⟨r, rfl⟩⟩) u, v⟩
attribute [local irreducible] Links.Cut.chance Links.Cut.guarded Layer.run Program.layout Acts Law.Calls Lifted.root Lifted.extra in
theorem engineStep : EngineStep := fun T N C R J loads O α RO F ρ Q L n B q d h M a s => by
  intro B' u few cap
  have ok := Program.setup_ok (R := R) s
  have near := compiles (many J.late T N C loads (F.over ρ) Q) (fun x => shared (.inl x)) n J.wider L B' s (tracks blind_closed)
    (pointwise_later a) u few cap
  rw [Join.card_key] at near
  have terms := (tracks (J := J) (loads := loads) (F := F) (ρ := ρ) (Q := Q) blind_drawn).terms (naming L (Program.setup T N C R))
    (Program.rules T N C R n) (compiled L B)
  refine Claim.fold near ((engine_realizes_shared_drawn _ _ _ (Program.draw _ T N C R) _ _ _ ok
    (matrix_names _ L ok) (fun t _ => Program.fits _ t) (Program.draw_right Program.gives s.2.2.1)).trans_eq ?_) (Claim.root_nonneg _)
  rw [terms.1, terms.2, lowered, ← Program.translates]; rfl
end Graupel.Keygen.Quantum.Joins
