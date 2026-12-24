import Graupel.Keygen.Quantum.Statement.Claim
import Graupel.Keygen.Quantum.Proof.Game.KeySolversTools
import Graupel.Keygen.Links.Proof.JoinCalls
/-! # The layers between the adversary and the engine's network pass calls -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Claim
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided
open MoulinUnaided.EngineWire (Limits Small Asking)

section
variable {I Q Q' α σ γ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {m : ℕ}
theorem once {x : Q} {f : R x → α} : (Prog.ask x fun r => .ret (f r) : Prog Q R α).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem few {p : Prog Q R α} (h : p.Calls (fun _ => true) m) : Law.Calls o p m := (h.of_le fun _ _ => rfl).law
/-- A host that makes m calls at most for each call. -/
theorem is_behind {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (s : σ) (marked : Law.Pointwise o o' 1 g) (host : ∀ x s, (g x s).Calls (fun _ => true) m) :
    Is (behind g s Prod.fst) (fun (A : I → Prog Q R α) i => Prod.fst <$> (A i).serve g s) o o' 0 m m :=
  .behind marked (fun x s _ => few (host x s)) fun x s _ => few (host x s)
/-- The host passes each marked call on. -/
theorem pointwise_of {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (h : ∀ x s, o x → ∃ (y : Q') (e : R' y → R x), o' y ∧ g x s = .ask y fun r => .ret (e r, s)) : Law.Pointwise o o' 1 g := fun x s hx =>
  let ⟨y, e, hy, eq⟩ := h x s hx; ⟨.ask y fun r => .ret (e r), ⟨hy, one_pos, fun _ => trivial⟩, eq⟩
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) {X K₀ : Type} {RX : X → Type}
/-- The marked moves are the calls of public oracles and both kinds of call of G. -/
theorem mark_cases {x : (EngineWire.Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X} (hx : mark x) :
    (∃ z, x = .inl (.inl (.base (.inl (.pub z))))) ∨ (∃ z, x = .inl (.inl (.G z))) ∨ ∃ z, x = .inl (.inr z) := by
  rcases x with ((((_ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _ <;> cases hx
  exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inr (.inr ⟨_, rfl⟩)]

theorem is_passed : Is (behind Own.passing ⟨.init J, fun _ => none, fun _ => False, fun _ => False⟩ Prod.fst) (Own.passed : Player J loads F Q RX → _)
    mark mark 0 1 1 := by
  refine is_behind _ (pointwise_of fun x s hx => ⟨x, id, hx, ?_⟩) fun x w => ?_
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ := mark_cases hx <;> rfl
  unfold Own.passing; split
  · split
    · refine .ite (Prog.Calls.map (.ite trivial ?_)) trivial
      generalize Option.bind _ _ = h
      cases h
      exacts [trivial, once]
    · trivial
  · exact .ite once trivial
  all_goals exact once
theorem is_kept : Is (Solvers.kept J loads F Q RX) (fun A => kept (Own.passed A)) mark mark 0 5 4 := by
  refine (is_passed.comp (is_behind (m := 2) _ (pointwise_of fun x s hx => ⟨x, id, hx, ?_⟩) ?_)).congr fun A y =>
    congrArg (fun g => Prod.fst <$> (Own.passed A y).serve g _) (funext fun | .inl _ | .inr _ => rfl)
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ := mark_cases hx <;> rfl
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
theorem is_relabel : Is (behind relabel (fun _ => False) Prod.fst) (fun (B : Cutting J loads F Q) y => Prod.fst <$> (B y).serve relabel fun _ => False)
    mark mark 0 1 1 := by
  refine is_behind _ (pointwise_of fun x s hx => ?_) fun x c => ?_
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ := mark_cases hx <;> exact ⟨.inl _, id, hx, rfl⟩
  unfold relabel; split <;> exact once
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key)
attribute [local irreducible] Is Layer.comp Solvers.kept kept Own.passed Solvers.sided behind renamed KeyChain.sided
open Keys (one off via_congr judging siding) in
theorem is_left : Is (Solvers.left loads F Q party G) (left (κ := κ) party G) mark mark 0 5 14 := by
  let o : EngineWire.Move (J.face loads F Q) J.engine ⊕ Small J.engine → Bool := Early.mark fun x => Late.shared (.inl x)
  refine ((((is_kept.comp (.renamed (o' := onBelow (onBelow o)) (w := 0) (m := 1) ?_ ?_ ?_)).comp (judging (π := J.plan) o party)).comp
    (.renamed (o' := onBelow (onBelow o)) (w := 0) (m := 1) ?_ ?_ ?_)).comp (siding o _)).congr fun A y => congrArg _ (via_congr ?_
      (congrArg (fun p => Prod.fst <$> Prog.serve _ p _) (via_congr ?_ rfl)))
  iterate 3 rintro (x | z) hx <;> first | exact one hx | exact Keys.few (off hx) | exact Keys.few (Bool.toNat_le _)
  iterate 3 rintro (x | z | z) hx <;> first | trivial | exact one hx | exact Keys.few (off hx) | exact Keys.few (Bool.toNat_le _)
  · rintro (_ | _ | _) <;> rfl
  · rintro (_ | _) <;> rfl
attribute [local irreducible] Solvers.left left Cut.guarded Early.compiler Layer.run
theorem is_guarded (h : Early.Named) : Is (((Solvers.left loads F Q party G).comp (behind relabel (fun _ => False) Prod.fst)).comp
    (Early.guarding J.wider)) (fun A : Game.Adversary J loads F Q κ σ => Cut.guarded J.wider fun y => Prod.fst <$> (left party G A y).serve relabel fun _ => False)
    mark (Early.mark fun x => Late.shared (.inl x)) 0 4100 16 :=
  ((is_left party G).comp is_relabel).comp (h _ (many J.late T N C loads F Q) (fun x => Late.shared (.inl x)) T N C R J.engine J.wider ⟨0, 0⟩).2
theorem is_compiled (h : Early.Named) : Is (Solvers.compiled loads F Q L party G) (fun A : Game.Adversary J loads F Q κ σ => compiled L (left party G A))
    mark (Program.Quantum.mark fun x => Late.shared (.inl x)) 2 29980 136 :=
  (is_guarded party G h).comp (h _ (many J.late T N C loads F Q) (fun x => Late.shared (.inl x)) T N C R J.engine J.wider L).1.is
end Graupel.Keygen.Quantum.Claim
