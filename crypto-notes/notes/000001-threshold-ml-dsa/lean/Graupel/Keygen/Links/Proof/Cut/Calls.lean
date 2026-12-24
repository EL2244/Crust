import Graupel.Keygen.Links.Proof.Cut.Plan
import MoulinUnaided.Proof.Active.EngineCalls
import MoulinUnaided.Proof.Joined.Counts
/-! # The calls of the guarded adversary, and the tests of cut sides

This follows MoulinUnaided.Proof.Active.EngineCalls, with a side named by its session. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.BySession
open Common Common.Channels Moulin.Engine Classical Finset Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)

theorem calls_guard (o : Move F Γ ⊕ Small Γ → Bool) (x : (Move F Γ ⊕ Small Γ) ⊕ Sides G) (w : Guard G) :
    (guard x w).Calls o (Sum.elim o (fun _ => false) x).toNat := by
  have ps (y : Move F Γ) : (pass y).Calls o (o (.inl y)).toNat := ⟨le_rfl, fun _ => trivial⟩
  have fresh {Y : Type} [Fintype Y] [Nonempty Y] (c T) (l : List Y) : (afresh w c T l : Moves F Γ _).Calls o 0 :=
    calls_mem fun _ _ => .ite (fun _ => trivial) trivial
  rcases x with (x | y) | p
  · cases x with
    | reply c r held sum tags =>
      refine .ite (ps _).map (.ite trivial (Prog.Calls.bind_le (ps _) (b := 0) (fun m => ?_) le_rfl))
      cases m with
      | none => trivial
      | some m => exact (fresh ..).bind (b := 0) fun _ => (fresh ..).bind (b := 0) fun _ => trivial
    | pass c v tags => exact .ite trivial (ps _).map
    | _ => exact (ps _).map
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem calls_keeps {Q : Type} {R : Q → Type} (o : Q → Bool) (y : Q ⊕ Read G) (T) :
    (keeps (V := R) (fun _ => unif (Wide.Ans Γ)) y T).Calls o (Sum.elim o (fun _ => false) y).toNat := by
  rcases y with y | y
  · exact Prog.Calls.map ⟨le_rfl, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]
section
variable {o : Move F Γ ⊕ Small Γ → Bool} (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))) {A : Cutter F Γ α} {m : ℕ}
include ho
theorem calls_step (y b) : (padded Φ y b).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (Sum.elim o (fun _ => false) y).toNat := by
  rcases y with y | p
  · exact Prog.Calls.map ((Prog.Calls.via (k := 1) (fun z => by rcases z with z | z <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩)
      (calls_padding Φ ho y b.1)).mono (one_mul _).le)
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem calls_padded (h : ∀ x, (A x).Calls (Sum.elim o fun _ => false) m) (x b) :
    ((A x).serve (padded Φ) b).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) m :=
  (Prog.Calls.serve (k := 1) (fun y b => (calls_step Φ ho y b).mono (one_mul _).ge) (h x) b).mono (one_mul m).le
theorem calls_guarded (h : ∀ x, (A x).Calls (Sum.elim o fun _ => false) m) (x) : (guarded Φ A x).Calls o m :=
  Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y w => (calls_guard o y w).mono (one_mul _).ge) (Prog.Calls.map ((Prog.Calls.serve (k := 1)
    (fun y T => (calls_keeps _ y T).mono (one_mul _).ge) (calls_padded Φ ho h x _).map _).mono (one_mul m).le)) _).mono (one_mul m).le)
theorem law_guarded (h : ∀ x, Law.Calls (Sum.elim o fun _ => false) (A x) m) (x) : Law.Calls o (guarded Φ A x) m :=
  Law.calls_map.2 (Joined.serve_calls (fun y w => (calls_guard o y w).law) (Law.calls_map.2 (Joined.serve_calls
    (fun y T => (calls_keeps _ y T).law) (Law.calls_map.2 (Joined.serve_calls (fun y b => (calls_step Φ ho y b).law) (h x) _)) _)) _)
end
variable (ρ : Rules G) (L : Limits) (K : After F α)
theorem tests_primTwo (y : K.Z ⊕ Prim Γ) (u) : (primTwo K y u).Calls Sum.isRight (1 * (Sum.elim (fun _ => false) isTest y).toNat) := by
  have all (x : Prim Γ) (m) : (readAll K x u).Calls Sum.isRight m := by
    refine Prog.Calls.map ((Prog.Calls.serve (o := fun _ => false) (k := 0) (fun y v => ?_) (.none _ 0) _).mono (Nat.zero_le _))
    unfold readBy
    cases x.reader.filter (v.1.cut · (session (.inl y.2))) with
    | none => exact ⟨le_rfl, fun _ => trivial⟩
    | some j =>
      refine Prog.Calls.map ?_
      unfold Suite.lookup; split
      exacts [trivial, fun _ => trivial]
  rcases y with y | y
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases y with
    | test => exact .ite ⟨le_rfl, fun _ => trivial⟩ (all ..)
    | _ => exact all ..
attribute [local irreducible] constants in
theorem fewTests {A : Cutter F Γ α} {n q} (h : Asks A n q) : (gameTwo Φ ρ L K A).Calls Sum.isRight (256 * n) := by
  have free {β : Type} (p : Prog K.Z K.V β) : (p.via fun y => (.ask (.inl (.inl y)) .ret : Probing K Γ _)).Calls Sum.isRight 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
  refine (constants_free _).bind_le (b := 256 * n) (fun s => (free _).bind_le (b := 256 * n) (fun y =>
    Prog.Calls.bind_le (a := 256 * n) (b := 0) ?_ (fun _ => (free _).map) le_rfl) (by simp)) (by simp)
  refine Prog.Calls.serve (fun x u => ?_) (calls_padded Φ (o := Sum.elim isMessage fun _ => false) (fun _ _ _ _ _ _ => rfl)
    (fun x => (h.messages x).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id) _ _).map _
  rcases x with (x | p) | y
  · exact Prog.Calls.map ((Prog.Calls.serve (tests_primTwo K) (tests_core ρ L s K x u.2.1) _).mono (one_mul _).le)
  · trivial
  · refine Prog.Calls.map ?_
    unfold Suite.lookup; split
    exacts [trivial, fun _ => trivial]
end MoulinUnaided.EngineWire.Apart.BySession
