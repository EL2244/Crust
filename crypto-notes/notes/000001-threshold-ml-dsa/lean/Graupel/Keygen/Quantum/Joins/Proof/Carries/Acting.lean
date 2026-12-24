import Graupel.Keygen.Quantum.Joins.Proof.Carries.Keys
import Graupel.Keygen.Quantum.Proof.Claim.Acting
import Graupel.Keygen.Quantum.Proof.Early.Top
/-! # The layers between the adversary and the ideal engine keep the counts -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Common.Channels Whole Links MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire (Limits Small Asking Move)
open Program (rules wireMark)
open Program.Quantum (calls_of_le)
open Links.Join (within)
open Links.Joins.Own (passed passing)
open Claim (some_two some_asking some_asks forward zero calls_step calls_compiler acts_translated)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ} (L : Limits) (n : ℕ) {X X' υ : Type} {RX : X → Type} {RX' : X' → Type} {q d h M : ℕ}
abbrev among (x : Links.Joins.Among J.late (F.over ρ)) : Bool := shared (.inl x)
theorem marked {x : (Move (Links.Joins.face J loads (F.over ρ) Q) J.engine ⊕ Small J.engine) ⊕ X} (hx : mark x) :
    (∃ z, x = .inl (.inl (.base (.inl (.pub z))))) ∨ (∃ z, x = .inl (.inl (.base (.inl (.later z))))) ∨ (∃ z, x = .inl (.inl (.G z))) ∨
      ∃ z, x = .inl (.inr z) := by
  rcases x with ((((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _ <;> first
    | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr (.inl ⟨_, rfl⟩)) | exact .inr (.inr (.inr ⟨_, rfl⟩)) | cases hx
variable [Nonempty α] {A : Links.Joins.Player J loads (F.over ρ) Q RX} (some : ∀ x, Nonempty (RX x)) (u : Acts mark q d h A)
include some u
theorem acts_passed : Acts mark q d h (passed A) := by
  have := some_two (some_asking (F := Links.Joins.face J loads (F.over ρ) Q) (Γ := J.engine)) some
  refine u.serve (g := fun _ => passing) _ (fun _ x w hx => ?_) fun _ x w hx => Prog.Calls.law ?_
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨hx, one_pos, fun _ => trivial⟩, forward rfl⟩
  unfold passing; split
  · split
    · refine .ite (Prog.Calls.map (.ite trivial ?_)) trivial
      generalize Option.bind _ _ = h
      cases h
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · trivial
  · exact .ite ⟨le_rfl, fun _ => trivial⟩ trivial
  all_goals exact ⟨(zero hx).le, fun _ => trivial⟩
theorem acts_kept : Acts mark q d h (Links.Joins.kept A) := by
  have := some_two (some_asking (F := Links.Joins.face J loads (F.over ρ) Q) (Γ := J.engine)) some
  refine u.serve (g := fun _ => _) _ (fun _ x w hx => ?_) fun _ x w hx => Prog.Calls.law ?_
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨hx, one_pos, fun _ => trivial⟩, forward rfl⟩
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Prog.Calls.via (o := Early.mark among) (k := 1) (m := 0) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_
  unfold Links.Joins.keeping; split
  iterate 4 exact ⟨le_rfl, fun _ => trivial⟩
  · split
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · trivial
  · trivial
  · split
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  · exact ⟨(zero hx).le, fun _ => trivial⟩
theorem acts_within {γ : Type} (μ : PMF γ) (H : γ → (y : X) → υ → Prog X' RX' (RX y × υ)) (U : υ) :
    Acts mark q d h fun y => sample μ >>= fun w => Prod.fst <$> (A y).serve (within (H w)) U := by
  have := some_two (some_asking (F := Links.Joins.face J loads (F.over ρ) Q) (Γ := J.engine)) some
  refine Acts.draw (fun _ => μ) (A := fun y => Prod.fst <$> (A y.1).serve (within (H y.2)) U)
    ((u.input Prod.fst).serve (g := fun y => within (H y.2)) (fun _ => U) (fun _ x w hx => ?_) fun _ x w hx => Prog.Calls.law ?_)
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨hx, one_pos, fun _ => trivial⟩, forward rfl⟩
  rcases x with x | x
  exacts [⟨(zero hx).le, fun _ => trivial⟩,
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)]
omit some u
theorem acts_relabelled {B : Links.Joins.Cutting J loads (F.over ρ) Q} (u : Acts mark q d h B) : Acts mark q d h (Links.Joins.Join.relabelled B) := by
  have := some_two (some_asking (F := Links.Joins.face J loads (F.over ρ) Q) (Γ := J.engine)) fun _ : Crossed.Side J.plan => (⟨()⟩ : Nonempty Unit)
  refine u.serve (g := fun _ => Links.Joins.relabel) _ (fun _ x w hx => ?_) fun _ x w hx => Prog.Calls.law ?_
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨hx, one_pos, fun _ => trivial⟩, forward rfl⟩
  unfold Links.Joins.relabel; split
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨(zero hx).le, fun _ => trivial⟩]
theorem acts_left {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N) (G)
    {A : Adversary J loads F ρ Q κ σ} (u : Acts mark q d h A) : Acts mark q d h (Links.Joins.Join.relabelled (left party G A)) := by
  rw [left, Links.Joins.Join.alone_eq]
  exact acts_relabelled (acts_within some_asks (acts_kept some_asks (acts_passed some_asks u)) _ _ _)
theorem acts_guarded {B : Cut.Cutter (Links.Joins.face J loads (F.over ρ) Q) J.engine (α)} (u : Acts mark q d h B) :
    Acts (Early.mark among) q d h (Cut.guarded J.wider B) := by
  have := some_two (some_asking (F := Links.Joins.face J loads (F.over ρ) Q) (Γ := J.engine)) fun _ : Cut.Sides (Program.setup T N C R) => (⟨()⟩ : Nonempty Unit)
  refine ((u.serve (o' := onBelow mark) (g := fun _ => Cut.padded J.wider) _ (fun _ x w hx => ?_) fun _ x w hx => ?_).aside _).serve
    (g := fun _ => Cut.guard) _ (fun _ x w hx => ?_) fun _ x w hx => ?_
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨hx, one_pos, fun _ => trivial⟩, forward rfl⟩
  · exact zero hx ▸ (EngineWire.Apart.BySession.calls_step J.wider (o := Early.mark among) (fun _ _ _ _ _ _ => rfl) x w).law
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨hx, one_pos, fun _ => trivial⟩, forward rfl⟩
  · exact zero hx ▸ (EngineWire.Apart.BySession.calls_guard (Early.mark among) x w).law
attribute [local irreducible] Cut.guarded Early.compiler in
theorem acts_compiled (hN : Early.Named) {B : Links.Joins.Cutting J loads (F.over ρ) Q} (u : Acts mark q d h (Links.Joins.Join.relabelled B)) :
    Acts (Program.Quantum.mark among) q d h (compiled L B) := by
  have := some_asking (F := Links.Joins.face J loads (F.over ρ) Q) (Γ := J.engine)
  refine (acts_guarded u).run (c := fun _ => false) (M := 0) (w₁ := 0) (w := 0) (w₃ := 0) (B := fun _ => True) _
    (hN _ (Links.Joins.many J.late T N C loads (F.over ρ) Q) among T N C R _ J.wider L).1.marked (fun _ => calls_none _) (fun _ => ?_) (fun x s hx _ => Law.calls_iff.1 ?_) fun _ _ _ => ?_
  · unfold Early.compiler; trivial
  · have := (calls_step (α := α) (b := Program.Quantum.onCalls among) (t := false) L x s).law
    rw [show (onBelow (Program.Passes.wire' (Program.Quantum.onCalls among) false) x).toNat = 0 by
      rcases x with ((_ | _) | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact zero hx] at this
    exact calls_of_le (by rintro (((_ | _) | _ | _ | _ | _ | _ | _) | _) <;> exact id) this
  · unfold Early.compiler; trivial
attribute [local irreducible] compiled Acts in
theorem acts_lowered (hN : Early.Named) {B : Links.Joins.Cutting J loads (F.over ρ) Q} (u : Acts mark q d h (Links.Joins.Join.relabelled B)) :
    Acts shared q d h (lowered L n B) := by
  rw [show (shared : Links.Joins.Among J.late (F.over ρ) ⊕ Names → Bool) = Program.Quantum.idealMark (Links.Joins.many J.late T N C loads (F.over ρ) Q) among from
    funext fun | .inl _ | .inr _ => rfl]
  refine acts_translated n ?_ (acts_compiled L hN u)
  rintro (z | _ | _ | x)
  exacts [z.dist.support_nonempty.elim (fun a _ => ⟨a⟩), ⟨()⟩, ⟨none⟩, (Early.nonempty_out
    (fun z : Oracle => z.dist.support_nonempty.elim fun a _ => ⟨a⟩) ((F.over ρ).answer x (F.over ρ).init)).elim fun r => ⟨r.1⟩]
omit [Nonempty α]
attribute [local irreducible] Law.Calls Cut.guarded Layer.run in
theorem moves_lowered {A : Links.Joins.Player J loads (F.over ρ) Q RX} {B : Links.Joins.Cutting J loads (F.over ρ) Q} (l : Links.Joins.Join.Lower (passed A) B) (s : Sends mark A M) :
    Law.Calls moves (lowered L n B ()) M := by
  let c (x : Links.Joins.Among J.late (F.over ρ)) : Bool := moves (.inl x)
  have g := Cut.sameMoves _ _ _ _ J.wider (Links.Joins.Join.relabelled B) (wireMark c true) M (fun _ _ _ _ _ _ => rfl) fun y =>
    (l.all (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) y M).2 ((Links.Joins.Own.fewer_passed (fun _ _ _ _ _ => id) A y M).2 (calls_of_le
      (by rintro (((((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _) <;> first | exact id | nofun) (s y)))
  rw [Program.wireMark_eq] at g
  rw [show (moves : Links.Joins.Among J.late (F.over ρ) ⊕ Names → Bool) = Sum.elim c fun _ => true from funext fun | .inl _ | .inr _ => rfl]
  exact Program.calls_shared (calls_compiler L g) ()
theorem told_left {A : Links.Joins.Player J loads (F.over ρ) Q RX} {B : Links.Joins.Cutting J loads (F.over ρ) Q} (l : Links.Joins.Join.Lower (passed A) B) (s : ∀ y, Law.Calls told (A y) M) (y) :
    Law.Calls told (Links.Joins.Join.relabelled B y) M :=
  (l.all (o := Early.messages) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) y M).2
    ((Links.Joins.Own.fewer_passed (o := Early.messages) (fun _ _ _ _ _ => id) A y M).2 (s y))
end Graupel.Keygen.Quantum.Joins
