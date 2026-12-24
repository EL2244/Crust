import Graupel.Keygen.Quantum.Proof.Claim.Keys
import Graupel.Keygen.Quantum.Proof.Early.Written
import Graupel.Keygen.Quantum.Proof.Acts
import Graupel.Keygen.Program.Proof.QuantumWire
/-! # The layers between the adversary and the ideal engine keep the counts -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Claim
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided
open MoulinUnaided.EngineWire (Limits Small Asking Move Suite Wider naming)
open MoulinUnaided.EngineWire.Tosses
open MoulinUnaided.Joined (serve_calls via_calls)
open Moulin.Engine (Setup Face)
open Program (rules rest wireMark)
open Program.Quantum (calls_of_le)
open Links.Join (asks within dealer)
open Links.Own (passed passing)

/-! ## All replies can occur -/
theorem some_forgery : Nonempty (Forgery types) := ⟨⟨⟨View.start.table.pk, committee 0 0⟩, [], ⟨[], 0, fun _ => false⟩⟩⟩
attribute [local instance] some_forgery
section
variable {G : Setup} {F : Face G} {Γ : Suite G}
theorem some_asking (x : Move F Γ ⊕ Small Γ) : Nonempty (Asking F Γ x) := by
  rcases x with (_ | _ | _ | _ | _ | x | _) | y
  exacts [⟨none⟩, ⟨false⟩, ⟨none⟩, ⟨none⟩, ⟨none⟩, (Lifted.law x).support_nonempty.elim (fun a _ => ⟨a⟩), ⟨()⟩,
    ((Γ.tables.σ y.1).β y.2).support_nonempty.elim fun a _ => ⟨a⟩]
theorem some_two {Q Z : Type} {R : Q → Type} {V : Z → Type} (a : ∀ x, Nonempty (R x)) (b : ∀ z, Nonempty (V z)) (x : Q ⊕ Z) :
    Nonempty (Two R V x) := by cases x; exacts [a _, b _]
theorem some_move (x : Moulin.Engine.Move F) : Nonempty x.Reply := by
  cases x <;> first | exact ⟨none⟩ | exact ⟨[]⟩
theorem some_asks {K₀ K Z : Type} {π : KeyChain.Plan} {κ : Capsule K₀} {σ : Slots} [Nonempty K] (x : Crossed.Asks π κ σ Z) :
    Nonempty (Crossed.Asks.Ans π κ σ Z K x) := by
  obtain ⟨k, -⟩ := κ.keygen.support_nonempty
  obtain ⟨c, -⟩ := (κ.encaps k.1).support_nonempty
  rcases x with (_ | _ | _) | _
  exacts [⟨fun _ => k.1⟩, ⟨c.1⟩, ‹Nonempty K›, ⟨()⟩]

/-! ## The compiler -/
variable {b : F.Q → Bool} {t : Bool} (L : Limits)
theorem calls_compiling (S) (y) (z) : (Early.compiling (F := F) (Γ := Γ) L S y z).Calls (onBelow (Program.Passes.netMark b t))
    (onBelow (Program.Passes.mark b t) y).toNat := by
  have net {γ : Type} {p : EngineWire.Net F γ} {m} (h : p.Calls (Program.Passes.netMark b t) m) :
      (Early.inNet (Γ := Γ) p).Calls (onBelow (Program.Passes.netMark b t)) m := by
    unfold Early.inNet; exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have cells {γ : Type} (p : Prog (Lifted.Cell Γ.plan) Lifted.Cell.Ans γ) (m) :
      (Early.inCells (F := F) p).Calls (onBelow (Program.Passes.netMark b t)) m := by
    unfold Early.inCells
    exact (Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0)).mono (Nat.zero_le _)
  have away (y : EngineWire.Op F ⊕ EngineWire.Prim Γ) := net (Program.Passes.calls_compiling (b := b) (t := t) L S y z)
  rcases y with (y | y) | y
  · exact away (.inl y)
  · cases y with
    | toss y =>
      refine Prog.Calls.map ?_
      rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact cells _ _
      rw [Early.tossing]
      split
      · exact (net (Program.Passes.calls_move _ le_rfl)).bind_le (b := 0) (fun _ => (net (Program.Passes.calls_move .look le_rfl)).bind_le
          (b := 0) (fun _ _ _ => cells _ _) le_rfl) le_rfl
      · exact cells _ _
    | _ => exact away (.inr _)
  · exact (cells _ _).map
theorem calls_step {α : Type} (x u) : ((Early.compiler α F Γ L).host x u).Calls (onBelow (Program.Passes.netMark b t))
    (onBelow (Program.Passes.wire' b t) x).toNat := by
  refine _root_.Graupel.Keygen.Quantum.Early.calls_written (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y z => (calls_compiling L _ y z).mono (one_mul _).ge) ?_ _).mono (one_mul _).le))
  rcases x with x | x
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (Program.Passes.calls_wire L _ x _)).mono (one_mul _).le
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_compiler {α : Type} {B : EngineWire.Asker F Γ α} {k} (h : ∀ x, Law.Calls (onBelow (Program.Passes.wire' b t)) (B x) k) (x) :
    Law.Calls (Program.Passes.netMark b t) ((Early.compiler α F Γ L).run B x) k := by
  refine Law.calls_map.2 (serve_calls (c := onBelow (Program.Passes.netMark b t)) (fun y T => ?_)
    (Hop.calls_le (m := 0) (serve_calls (fun y u => (calls_step L y u).law) (h _) _) (fun _ => by trivial) le_rfl) _)
  rcases y with y | y
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [Common.keeps]; split
    exacts [trivial, fun _ _ => trivial]
end

/-! ## The layers -/
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {X X' υ : Type} {RX : X → Type} {RX' : X' → Type} {q d h M : ℕ}
abbrev shared (x : Among J.late T N F) : Bool := Late.shared (.inl x)
theorem marked {x : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X} (hx : mark x) :
    (∃ z, x = .inl (.inl (.base (.inl (.pub z))))) ∨ (∃ z, x = .inl (.inl (.G z))) ∨ ∃ z, x = .inl (.inr z) := by
  rcases x with ((((_ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _ <;> first
    | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩) | cases hx
theorem forward {Z α σ : Type} {V : Z → Type} {p : Prog Z V (α × σ)} {y : Z} {e : V y → α} {s : σ} (h : p = .ask y fun v => .ret (e v, s)) :
    p = (·, s) <$> (.ask y fun v => .ret (e v) : Prog Z V α) := h
theorem zero {b : Bool} (h : ¬ b) : b.toNat = 0 := by simp [h]
variable {A : Player J loads F Q RX} (some : ∀ x, Nonempty (RX x)) (u : Acts mark q d h A)
include some u
theorem acts_passed : Acts mark q d h (passed A) := by
  have := some_two (some_asking (F := J.face loads F Q) (Γ := J.engine)) some
  refine u.serve (g := fun _ => passing) _ (fun _ x w hx => ?_) fun _ x w hx => Prog.Calls.law ?_
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, forward rfl⟩
  unfold passing; split
  · split
    · refine .ite (Prog.Calls.map (.ite trivial ?_)) trivial
      generalize Option.bind _ _ = h
      cases h
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · trivial
  · exact .ite ⟨le_rfl, fun _ => trivial⟩ trivial
  all_goals exact ⟨(zero hx).le, fun _ => trivial⟩
theorem acts_kept : Acts mark q d h (kept A) := by
  have := some_two (some_asking (F := J.face loads F Q) (Γ := J.engine)) some
  refine u.serve (g := fun _ => _) _ (fun _ x w hx => ?_) fun _ x w hx => Prog.Calls.law ?_
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, forward rfl⟩
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Prog.Calls.via (o := Early.mark shared) (k := 1) (m := 0) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_
  unfold keeping; split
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
  have := some_two (some_asking (F := J.face loads F Q) (Γ := J.engine)) some
  refine Acts.draw (fun _ => μ) (A := fun y => Prod.fst <$> (A y.1).serve (within (H y.2)) U)
    ((u.input Prod.fst).serve (g := fun y => within (H y.2)) (fun _ => U) (fun _ x w hx => ?_) fun _ x w hx => Prog.Calls.law ?_)
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, forward rfl⟩
  rcases x with x | x
  exacts [⟨(zero hx).le, fun _ => trivial⟩,
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)]
omit some u
theorem acts_relabelled {B : Cutting J loads F Q} (u : Acts mark q d h B) : Acts mark q d h (Join.relabelled B) := by
  have := some_two (some_asking (F := J.face loads F Q) (Γ := J.engine)) fun _ : Crossed.Side J.plan => (⟨()⟩ : Nonempty Unit)
  refine u.serve (g := fun _ => relabel) _ (fun _ x w hx => ?_) fun _ x w hx => Prog.Calls.law ?_
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, forward rfl⟩
  unfold relabel; split
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨(zero hx).le, fun _ => trivial⟩]
theorem acts_left {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N) (G)
    {A : Game.Adversary J loads F Q κ σ} (u : Acts mark q d h A) : Acts mark q d h (Join.relabelled (left party G A)) := by
  rw [left, Join.alone_eq]
  exact acts_relabelled (acts_within some_asks (acts_kept some_asks (acts_passed some_asks u)) _ _ _)
theorem acts_guarded {B : Cut.Cutter (J.face loads F Q) J.engine (Forgery types)} (u : Acts mark q d h B) :
    Acts (Early.mark shared) q d h (Cut.guarded J.wider B) := by
  have := some_two (some_asking (F := J.face loads F Q) (Γ := J.engine)) fun _ : Cut.Sides (Program.setup T N C R) => (⟨()⟩ : Nonempty Unit)
  refine ((u.serve (o' := onBelow mark) (g := fun _ => Cut.padded J.wider) _ (fun _ x w hx => ?_) fun _ x w hx => ?_).aside _).serve
    (g := fun _ => Cut.guard) _ (fun _ x w hx => ?_) fun _ x w hx => ?_
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, forward rfl⟩
  · exact zero hx ▸ (EngineWire.Apart.BySession.calls_step J.wider (o := Early.mark shared) (fun _ _ _ _ _ _ => rfl) x w).law
  · rcases marked hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, forward rfl⟩
  · exact zero hx ▸ (EngineWire.Apart.BySession.calls_guard (Early.mark shared) x w).law
attribute [local irreducible] Cut.guarded Early.compiler in
theorem acts_compiled (hN : Early.Named) {B : Cutting J loads F Q} (u : Acts mark q d h (Join.relabelled B)) :
    Acts (Program.Quantum.mark shared) q d h (compiled L B) := by
  have := some_asking (F := J.face loads F Q) (Γ := J.engine)
  refine (acts_guarded u).run (c := fun _ => false) (M := 0) (w₁ := 0) (w := 0) (w₃ := 0) (B := fun _ => True) _
    (hN _ (many J.late T N C loads F Q) shared T N C R _ J.wider L).1.marked (fun _ => calls_none _) (fun _ => ?_) (fun x s hx _ => Law.calls_iff.1 ?_) fun _ _ _ => ?_
  · unfold Early.compiler; trivial
  · have := (calls_step (α := Forgery types) (b := Program.Quantum.onCalls shared) (t := false) L x s).law
    rw [show (onBelow (Program.Passes.wire' (Program.Quantum.onCalls shared) false) x).toNat = 0 by
      rcases x with ((_ | _) | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact zero hx] at this
    exact calls_of_le (by rintro (((_ | _) | _ | _ | _ | _ | _ | _) | _) <;> exact id) this
  · unfold Early.compiler; trivial
attribute [local irreducible] Moulin.Engine.crs Engine.Shared.trapdoors Program.layout in
theorem acts_translated {α : Type} [Nonempty α] {H : Whole.Host α} {o : H.Q → Bool} (some : ∀ x, Nonempty (H.R x)) {ν B}
    (a : Acts (Program.Quantum.mark o) q d h B) : Acts (Program.Quantum.idealMark H o) q d h
      (Program.translate H T N C R ((Engine.Shared.simulator ν (rules T N C R n)).run B)) := by
  have := some_move (F := (rest H T N C R).face)
  have : ∀ x, Nonempty ((rest H T N C R).Reply x) := by
    rintro (z | ⟨_, _ | _⟩)
    exacts [some z, ⟨none⟩, ⟨none⟩]
  have r := Program.QuantumWire.relays_shared (V := Unit) (o := o) (n := n) (T := T) (N := N) (C := C) (R := R) (fun _ _ => ()) ν
  rw [← Program.Quantum.mark_eq] at r
  have b : Acts (Program.Quantum.onCalls o) q d h ((Engine.Shared.simulator ν (rules T N C R n)).run B) :=
    a.run (c := fun _ => false) (k := 0) (M := 0) (w₁ := 0) (w := 0) (w₃ := 0) (B := fun _ => True) _ (fun x s hx => by
        obtain ⟨y | y, e, hy, eq, -⟩ := r.pass x s hx
        exacts [⟨.ask (.inl y) fun v => .ret (e v), ⟨hy, fun _ => ⟨_, rfl⟩⟩, eq⟩, y.elim]) (fun _ => calls_none _)
      (fun _ => Law.calls_iff.1 (Program.Quantum.calls_quiet (Joined.cnt_crs.bind (m := 0) fun _ =>
        (JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0) fun _ => .pure _)))
      (fun x s hx _ => Law.calls_iff.1 (r.quiet x s hx)) fun _ _ _ => by trivial
  have t := Program.Quantum.relays_translator (V := Unit) (H := H) (o := o) (T := T) (N := N) (C := C) (R := R) fun _ _ => ()
  exact b.serve (g := fun _ => Program.translator H T N C R) _ (fun _ => t.pointwise) fun _ => t.quiet
attribute [local irreducible] compiled Acts in
theorem acts_lowered (hN : Early.Named) {B : Cutting J loads F Q} (u : Acts mark q d h (Join.relabelled B)) :
    Acts Late.shared q d h (lowered L n B) := by
  rw [show (Late.shared : Among J.late T N F ⊕ Names → Bool) = Program.Quantum.idealMark (many J.late T N C loads F Q) shared from
    funext fun | .inl _ | .inr _ => rfl]
  refine acts_translated n ?_ (acts_compiled L hN u)
  rintro (z | _ | _)
  exacts [z.dist.support_nonempty.elim (fun a _ => ⟨a⟩), ⟨()⟩, ⟨none⟩]
attribute [local irreducible] Law.Calls Cut.guarded Layer.run in
theorem moves_lowered {A : Player J loads F Q RX} {B : Cutting J loads F Q} (l : Join.Lower (passed A) B) (s : Sends mark A M) :
    Law.Calls Late.moves (lowered L n B ()) M := by
  let c (x : Among J.late T N F) : Bool := Late.moves (.inl x)
  have g := Cut.sameMoves _ _ _ _ J.wider (Join.relabelled B) (wireMark c true) M (fun _ _ _ _ _ _ => rfl) fun y =>
    (l.all (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) y M).2 ((Own.fewer_passed (fun _ _ _ _ _ => id) A y M).2 (calls_of_le
      (by rintro (((((_ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _) <;> first | exact id | nofun) (s y)))
  rw [Program.wireMark_eq] at g
  rw [show (Late.moves : Among J.late T N F ⊕ Names → Bool) = Sum.elim c fun _ => true from funext fun | .inl _ | .inr _ => rfl]
  exact Program.calls_shared (calls_compiler L g) ()
theorem told_left {A : Player J loads F Q RX} {B : Cutting J loads F Q} (l : Join.Lower (passed A) B) (s : ∀ y, Law.Calls told (A y) M) (y) :
    Law.Calls told (Join.relabelled B y) M :=
  (l.all (o := Early.messages) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) y M).2
    ((Own.fewer_passed (o := Early.messages) (fun _ _ _ _ _ => id) A y M).2 (s y))
end Graupel.Keygen.Quantum.Claim
