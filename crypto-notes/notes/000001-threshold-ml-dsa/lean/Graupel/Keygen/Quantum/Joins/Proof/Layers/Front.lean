import Graupel.Keygen.Quantum.Joins.Statement.Claim
import Graupel.Keygen.Quantum.Proof.Claim.Lowers
/-! # The layers between the adversary and the engine's network pass calls -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins
open Links.Joins (face Player Cutting many kept keeping relabel)
open MoulinUnaided.EngineWire (Limits Small Asking)
open Claim (once few is_behind)

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ} (L : Limits) {X K₀ : Type} {RX : X → Type}
/-- The marked moves are calls of public oracles, moves of the later game and both kinds of call of G. -/
theorem mark_cases {x : (EngineWire.Move (face J loads (F.over ρ) Q) J.engine ⊕ Small J.engine) ⊕ X} (hx : mark x) :
    (∃ z, x = .inl (.inl (.base (.inl (.pub z))))) ∨ (∃ z, x = .inl (.inl (.base (.inl (.later z))))) ∨ (∃ z, x = .inl (.inl (.G z))) ∨
      ∃ z, x = .inl (.inr z) := by
  rcases x with ((((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _ <;> try (cases hx; done)
  exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inr (.inr (.inl ⟨_, rfl⟩)), .inr (.inr (.inr ⟨_, rfl⟩))]

theorem is_passed : Is (behind Links.Joins.Own.passing ⟨.init J, fun _ => none, fun _ => False, fun _ => False⟩ Prod.fst) (Links.Joins.Own.passed : Player J loads (F.over ρ) Q RX → _)
    mark mark 0 1 1 := by
  refine is_behind _ (Claim.pointwise_of fun x s hx => ⟨x, id, hx, ?_⟩) fun x w => ?_
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ := mark_cases hx <;> rfl
  unfold Links.Joins.Own.passing; split
  · split
    · refine .ite (Prog.Calls.map (.ite trivial ?_)) trivial
      generalize Option.bind _ _ = h
      cases h
      exacts [trivial, once]
    · trivial
  · exact .ite once trivial
  all_goals exact once
theorem is_kept : Is (Layers.kept loads F ρ Q RX) (fun A => kept (Links.Joins.Own.passed A)) mark mark 0 5 4 := by
  refine (is_passed.comp (is_behind (m := 2) _ (Claim.pointwise_of fun x s hx => ⟨x, id, hx, ?_⟩) ?_)).congr fun A y =>
    congrArg (fun g => Prod.fst <$> (Links.Joins.Own.passed A y).serve g _) (funext fun | .inl _ | .inr _ => rfl)
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ := mark_cases hx <;> rfl
  rintro (x | x) b
  swap; · exact once.mono one_le_two
  refine (Prog.Calls.via (o := fun _ => true) (k := 1) (fun _ => once) (m := 2) ?_).mono le_rfl
  unfold keeping; split
  iterate 4 exact once.mono one_le_two
  · split
    · exact ⟨one_le_two, fun _ => once⟩
    · trivial
  · trivial
  · split
    · exact once.mono one_le_two
    · trivial
  · exact once.mono one_le_two
theorem is_relabel : Is (behind relabel (fun _ => False) Prod.fst) (fun (B : Cutting J loads (F.over ρ) Q) y => Prod.fst <$> (B y).serve relabel fun _ => False)
    mark mark 0 1 1 := by
  refine is_behind _ (Claim.pointwise_of fun x s hx => ?_) fun x c => ?_
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ := mark_cases hx <;> exact ⟨.inl _, id, hx, rfl⟩
  unfold relabel; split <;> exact once
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (Links.OnKem.format J) κ → Key)
attribute [local irreducible] Is Layer.comp Layers.kept kept Links.Joins.Own.passed Solvers.sided behind renamed KeyChain.sided
open _root_.Graupel.Keygen.Quantum.Keys (one off via_congr judging siding) in
theorem is_left : Is (Layers.left loads F ρ Q party G) (left (κ := κ) party G) mark mark 0 5 14 := by
  let o : EngineWire.Move (face J loads (F.over ρ) Q) J.engine ⊕ Small J.engine → Bool := Early.mark fun x => shared (.inl x)
  refine ((((is_kept.comp (.renamed (o' := onBelow (onBelow o)) (w := 0) (m := 1) ?_ ?_ ?_)).comp (judging (π := J.plan) o party)).comp
    (.renamed (o' := onBelow (onBelow o)) (w := 0) (m := 1) ?_ ?_ ?_)).comp (siding o _)).congr fun A y => congrArg _ (via_congr ?_
      (congrArg (fun p => Prod.fst <$> Prog.serve _ p _) (via_congr ?_ rfl)))
  iterate 3 rintro (x | z) hx <;> first | exact one hx | exact Keys.few (off hx) | exact Keys.few (Bool.toNat_le _)
  iterate 3 rintro (x | z | z) hx <;> first | trivial | exact one hx | exact Keys.few (off hx) | exact Keys.few (Bool.toNat_le _)
  · rintro (_ | _ | _) <;> rfl
  · rintro (_ | _) <;> rfl
attribute [local irreducible] Layers.left left Links.Cut.guarded Early.compiler Layer.run
theorem is_guarded (h : Early.Named) : Is (((Layers.left loads F ρ Q party G).comp (behind relabel (fun _ => False) Prod.fst)).comp
    (Early.guarding J.wider)) (fun A : Adversary J loads F ρ Q κ σ => Links.Cut.guarded J.wider fun y => Prod.fst <$> (left party G A y).serve relabel fun _ => False)
    mark (Early.mark fun x => shared (.inl x)) 0 4100 16 :=
  ((is_left party G).comp is_relabel).comp (h _ (many J.late T N C loads (F.over ρ) Q) (fun x => shared (.inl x)) T N C R J.engine J.wider ⟨0, 0⟩).2
theorem is_compiled (h : Early.Named) : Is (Layers.compiled loads F ρ Q L party G) (fun A : Adversary J loads F ρ Q κ σ => compiled L (left party G A))
    mark (Program.Quantum.mark fun x => shared (.inl x)) 2 29980 136 :=
  (is_guarded party G h).comp (h _ (many J.late T N C loads (F.over ρ) Q) (fun x => shared (.inl x)) T N C R J.engine J.wider L).1.is
attribute [local irreducible] Layer.Profile in
theorem profile_compiled (h : Early.Named) :
    (Layers.compiled loads F ρ Q L party G (κ := κ)).Profile mark (Program.Quantum.mark fun x => shared (.inl x)) (max · 2) := by
  have c : (Early.compiler α (face J loads (F.over ρ) Q) J.engine L).Profile (Early.mark fun x => shared (.inl x))
      (Program.Quantum.mark fun x => shared (.inl x)) (max · 2) := by
    rw [Early.mark_eq, Program.Quantum.mark_eq]; exact profile_compiler L
  exact Hop.profile_mono (Hop.Pass.profile_comp (is_guarded party G h).passes.profile c) fun k => show 0 + max k 2 ≤ max k 2 by omega
end Graupel.Keygen.Quantum.Joins
