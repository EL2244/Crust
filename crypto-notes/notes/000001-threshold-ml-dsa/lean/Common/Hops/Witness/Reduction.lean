import Common.Hops.Reduction
/-! # A reduction with an adversary that meets its premises, and three controls -/
noncomputable section
namespace Common.Hop.Witness
open Classical Function Quantum

/-- Reads a private cell with three values at the point, and calls the oracle below at the point and that value. -/
def salted (_ : Unit) (x : Bool) : Prog ((Bool × Fin 3) ⊕ Bool) (Two (fun _ => Bool) fun _ => Fin 3) Bool :=
  .ask (.inr x) fun s => .ask (.inl (x, s)) .ret
def salting : Layer Unit (fun _ : Bool => Bool) Bool Unit (fun _ : Bool × Fin 3 => Bool) Bool :=
  ⟨Unit, Bool, fun _ => Fin 3, fun _ => unif _, fun _ => pure ((), ()), fun x s => (·, s) <$> salted () x, fun a _ => pure a⟩
/-- A code by type into two values, which is one to one on bits and cannot be so on the cells. -/
def bitCode (β : Type) (b : β) : ZMod 2 := if h : β = Bool then if cast h b then 1 else 0 else 0
/-- One slot over both points, which adds the answer. -/
def probe : Quantum.Attacker Unit Bool (fun _ => Bool) Bool where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start := Pi.single (fun _ => false, fun _ => 0, ()) 1
  tree _ := .layer {0} (fun x => .ask x fun r => .ret (bitCode Bool r)) (.ret true)
/-- The layer is a reduction at three calls a slot. The adversary meets the premises of both clauses, though its group is
smaller than a cell, and so one of the named circuits runs the layer with three quantum calls. -/
def SaltingReduces : Prop :=
  Reduction salting (fun _ => true) (fun _ => true) salting.run id (fun _ => True) salted [Fin 3] 2 0 3 ∧
  Sends (fun _ => true) probe.shadow 0 ∧ Codes (fun _ : Bool => true) (fun _ => Bool) bitCode ∧
  probe.Usual (fun _ => true) (fun _ => bitCode Bool) 1 1 0 ∧ ¬ probe.Usual (fun _ => true) (fun _ => bitCode Bool) 0 1 0 ∧
  ¬ Injective (bitCode (Fin 3)) ∧ ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (code : (β : Type) → β → ZMod 2 × G)
    (side : Bool → Fin 3 → ZMod 2 × G),
    ∃ C ∈ circuits salting (fun _ => true) (Widen.padded G probe) true 0 2 (codes (fun _ => code Bool) side),
      Algorithm salting.ν (fun _ => true) code side 3 3 0 (salting.run probe.shadow) C
theorem no_messages {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => !true) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem saltingReduces : SaltingReduces := by
  have r : Reduction salting (fun _ => true) (fun _ => true) salting.run id (fun _ => True) salted [Fin 3] 2 0 3 :=
    reduces _ _ _ _ _ _ _ _ _ salting _ _ id _ salted _ (· + 1) (fun _ => True) 0 3
      ⟨fun _ _ _ => rfl, fun _ _ k _ => ⟨by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩⟩
      ⟨fun _ => trivial, fun _ _ h => (h rfl).elim, fun _ _ _ => trivial⟩ (fun _ _ => trivial)
      ⟨fun _ => ⟨_, ⟨(0 : Fin 3)⟩, rfl⟩, fun _ => List.mem_singleton_self _⟩ (small_const _) (small_const _)
      (.inr (.inl ⟨fun _ _ code => ⟨fun _ => code _, fun _ _ v => v, fun _ _ _ =>
        ⟨rfl, (if_neg (by decide)).mpr ⟨by decide, fun _ => Last.ends_add rfl le_rfl 0 fun _ =>
          congrArg Prog.ret (zero_add _).symm⟩⟩⟩, le_rfl, le_rfl⟩))
  have c : Codes (fun _ : Bool => true) (fun _ => Bool) bitCode := fun _ _ a b => by
    cases a <;> cases b <;> simp [bitCode]
  have u : probe.Usual (fun _ => true) (fun _ => bitCode Bool) 1 1 0 :=
    ⟨by simp [Quantum.mass, probe, Pi.single_apply, apply_ite]; exact Finset.mem_univ _, fun _ =>
      ⟨fun x => ⟨x, rfl, rfl⟩, le_rfl, le_rfl, trivial⟩⟩
  refine ⟨r, fun _ => no_messages _, c, u, fun h => Nat.not_succ_le_zero 0 (h.2 ()).2.1,
    fun h => absurd (Fintype.card_le_of_injective _ h) (by simp), ?_⟩
  obtain ⟨G, _, _, code, side, -, a⟩ := (r.2.2.2.2.2.2 probe 1 1 0 0 fun _ => no_messages _).2 bitCode c u
  exact ⟨G, _, _, code, side, a true⟩

/-- Private cells of unbounded size are uniform on finite types, and no list of types holds them. -/
def GrowingFails : Prop := let ν (n : ℕ) := unif (Fin (n + 1)); Flat ν ∧ ∀ kinds, ¬ Uniform ν kinds
theorem growingFails : GrowingFails := ⟨fun _ => ⟨_, _, rfl⟩, fun _ u => by
  obtain ⟨M, h⟩ := Widen.small_of_uniform u
  simpa using Fintype.card_le_of_embedding (h M rfl).some⟩
/-- A layer that notes the adversary's oracle calls in its state. -/
def noting : Layer Unit (fun _ : Bool => Bool) Bool Unit (fun _ : Bool => Bool) Bool :=
  ⟨Bool, Empty, Nothing, fun e => e.elim, fun _ => pure ((), false), fun x _ => .ask (.inl x) fun r => .ret (r, true), fun _ s => pure s⟩
/-- It is no reduction, for any data, routine and counts. -/
def NotingFails : Prop := ∀ (T : Type) (data : Bool → T) fits ans kinds k w c,
  ¬ Reduction noting (fun _ => true) (fun _ => true) noting.run data fits ans kinds k w c
theorem notingFails : NotingFails := fun _ data _ ans _ _ _ _ h => by
  have e := h.2.1 false true rfl
  have l : Leaves (fun r : Bool × Bool => r.2 = false) (noting.host true false) := e ▸ leaves_map _ fun _ => rfl
  exact nomatch l true

/-- A layer with no oracle below, which answers from a private one. -/
def fromCell (_ : Unit) (x : Bool) : Prog (Empty ⊕ Bool) (Two Nothing fun _ => Bool) Bool := .ask (.inr x) .ret
def secluded : Layer Unit (fun _ : Bool => Bool) Bool Unit Nothing Bool :=
  ⟨Unit, Bool, fun _ => Bool, fun _ => unif _, fun _ => pure ((), ()), fun x s => (·, s) <$> fromCell () x, fun a _ => pure a⟩
/-- A claim that some circuit with no query acts as the run is empty here, since a tree may draw the private tables itself.
The named circuits keep the adversary's query: the layer is a reduction at one call a slot, and at no fewer. -/
def NamedCounts : Prop :=
  (∀ (D : Unit → Prog Empty Nothing Bool) code, IsQuantumWith (V := ZMod 2) secluded.ν (fun _ => false) code 0 0 0 D) ∧
  Reduction secluded (fun _ => true) (fun _ => false) secluded.run id (fun _ => True) fromCell [Bool] 1 0 1 ∧
  ¬ Reduction secluded (fun _ => true) (fun _ => false) secluded.run id (fun _ => True) fromCell [Bool] 1 0 0
def copy (S : Regs) : Prog Empty Nothing Bool → Tree S (Empty ⊕ Bool) (Two Nothing fun _ => Bool) Bool
  | .ret a => .ret a
  | .draw p k => .draw p fun b => copy S (k b)
  | .ask x _ => x.elim
theorem copy_caps (S : Regs) (o ok) : ∀ p, (copy S p).Caps o ok 0 0 0
  | .ret _ => trivial
  | .draw _ k => fun b _ => copy_caps S o ok (k b)
  | .ask x _ => x.elim
theorem copy_serve (S : Regs) (ψ T) : ∀ p, Prod.fst <$> ((copy S p).shadow ψ).serve (keeps secluded.ν) T = p
  | .ret _ => rfl
  | .draw q k => congrArg (Prog.draw q) (funext fun b => copy_serve S ψ T (k b))
  | .ask x _ => x.elim
theorem namedCounts : NamedCounts := by
  have c : Codes (fun _ : Bool => true) (fun _ => Bool) bitCode := fun _ _ a b => by
    cases a <;> cases b <;> simp [bitCode]
  have one : Quantum.mass probe.start = 1 := by
    simp [Quantum.mass, probe, Pi.single_apply, apply_ite]; exact Finset.mem_univ _
  have u : probe.Usual (fun _ => true) (fun _ => bitCode Bool) 1 1 0 :=
    ⟨one, fun _ => ⟨fun x => ⟨x, rfl, rfl⟩, le_rfl, le_rfl, trivial⟩⟩
  refine ⟨fun D code => ⟨⟨probe.S, probe.start, fun i => copy _ (D i)⟩, .refl _, ⟨one, fun i => copy_caps _ _ _ _⟩,
    fun i σ h s _ => congrArg (lawWith h · s) (copy_serve _ _ _ _).symm⟩, ?_, fun r => ?_⟩
  · exact reduces _ _ _ _ _ _ _ _ _ secluded _ _ id _ fromCell _ (fun _ => 1) (fun _ => True) 0 1
      ⟨fun _ _ _ => rfl, fun _ _ k _ => ⟨le_rfl, fun _ => trivial⟩⟩
      ⟨fun _ => trivial, fun _ _ h => (h rfl).elim, fun _ _ _ => trivial⟩ (fun _ _ => trivial)
      ⟨fun _ => ⟨_, ⟨true⟩, rfl⟩, fun _ => List.mem_singleton_self _⟩ (small_const _) ⟨0, fun x => x.elim⟩
      (.inr (.inr ⟨fun x _ _ => .inr ⟨.inr x, rfl, rfl, rfl⟩, le_rfl⟩))
  obtain ⟨G, _, _, code, side, -, a⟩ := (r.2.2.2.2.2.2 probe 1 1 0 0 fun _ => no_messages _).2 bitCode c u
  obtain ⟨C, mem, -, -, e, ⟨-, caps⟩, -⟩ := a true
  have some : ∃ y : Empty ⊕ secluded.Z, Sum.elim (fun _ => false) (fun _ => true) y = true := ⟨.inr true, rfl⟩
  have caps := caps ()
  simp only [circuits, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact Nat.not_succ_le_zero 0 (cast (congrArg (Tree.Caps _ _ · _ _ _) (dif_pos some)) caps).2.1
  · exact Nat.not_succ_le_zero 0 (((cast (congrArg (Tree.Caps _ _ · _ _ _) (dif_pos some)) caps).2 0).2 0).2.1
  · exact Nat.not_succ_le_zero 0 ((cast (congrArg (Tree.Caps _ _ · _ _ _) (dif_pos some)) caps).2 0).2.1
end Common.Hop.Witness
