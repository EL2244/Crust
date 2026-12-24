import Block.Active.Proof.Apart.Plan
import Block.Active.Proof.Apart.Forgets
/-! # The calls of the guarded adversary, and the tests of cut sides -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)

section
variable {o : Move F Γ ⊕ Small Γ → Bool} (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t)))
include ho
theorem calls_padding (x b) : (Named.padding Φ x b).Calls (Sum.elim o fun _ => false) (o x).toNat := by
  have ps (y : Move F Γ) : (Named.pass y).Calls (Sum.elim o fun _ => false) (o (.inl y)).toNat := ⟨le_rfl, fun _ => trivial⟩
  rcases x with x | y
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | reply c r held sum tags =>
    simp only [Named.padding]
    split
    · refine .ite (Prog.Calls.bind_le (a := 0) (Prog.Calls.map (calls_mem fun j _ => Prog.Calls.map ?_))
        (fun z => (ho c r held _ sum tags ▸ ps (.reply c r (cells z) sum tags)).map) (by simp)) (ps _).map
      split_ifs
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · exact (ps _).map
  | _ => exact (ps _).map
theorem calls_padded {A : Cutter F Γ α} {m} (h : ∀ x, (A x).Calls (Sum.elim o fun _ => false) m) (x b) :
    ((A x).serve (padded Φ) b).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) m := by
  refine (Prog.Calls.serve (k := 1) (fun y b => ?_) (h x) b).mono (one_mul m).le
  rcases y with y | p
  · exact Prog.Calls.map (Prog.Calls.via (k := 1) (fun z => by rcases z with z | z <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩)
      (calls_padding Φ ho y b.1))
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
end
theorem calls_guard (o : Move F Γ ⊕ Small Γ → Bool) (x : (Move F Γ ⊕ Small Γ) ⊕ Cut G) (w : Guard G) :
    (guard x w).Calls o (1 * (Sum.elim o (fun _ => false) x).toNat) := by
  have ps (y : Move F Γ) : (pass y).Calls o (1 * (o (.inl y)).toNat) := ⟨(one_mul _).ge, fun _ => trivial⟩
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
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · trivial
theorem sameMoves : SameMoves := fun G α F Γ Φ A o m ho h x => by
  refine Prog.Calls.map ((Prog.Calls.serve (calls_guard o) (m := m) (Prog.Calls.map ?_) _).mono (one_mul m).le)
  refine (Prog.Calls.serve (k := 1) (fun y T => ?_) (calls_padded Φ ho h x _).map _).mono (one_mul m).le
  rcases y with y | y
  · exact Prog.Calls.map ⟨(one_mul _).ge, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]

variable (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
attribute [local irreducible] crs matrix Common.each in
theorem constants_free {Q : Type} {R : Q → Type} (o : Q → Bool) : (constants (G := G) : Prog Q R _).Calls o 0 :=
  Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.via (o := fun _ => false) (k := 0)
    (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)) fun _ _ => trivial
theorem tests_core (x : Move F Γ ⊕ Small Γ) (z : Floor K Γ) :
    (core ρ L s K x z).Calls (Sum.elim (fun _ => false) isTest) (256 * (Sum.elim isMessage (fun _ => false) x).toNat) := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (o := Sum.elim (onPrim isTest) fun _ => false) (fun y b => ?_) ?_ _).mono (one_mul _).le)
  · rcases y with (y | y) | y
    · exact Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
    · cases y with
      | toss y => exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _)
      | _ => exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ => trivial
  · rcases x with x | x
    · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (calls_wire (o := isTest) (a := 1) (b := 0) (c := 0) (fun x => by simp) L _ x z.1)).mono (by simp)
    · exact ⟨le_rfl, fun _ => trivial⟩
theorem tests_primTwo (y : K.Z ⊕ Prim Γ) (u) : (primTwo K y u).Calls Sum.isRight (1 * (Sum.elim (fun _ => false) isTest y).toNat) := by
  have all (x : Prim Γ) (m) : (readAll K x u).Calls Sum.isRight m := by
    refine Prog.Calls.map ((Prog.Calls.serve (o := fun _ => false) (k := 0) (fun y v => ?_) (.none _ 0) _).mono (Nat.zero_le _))
    unfold readBy
    cases x.reader.filter (v.1.cut · (handle y.2)) with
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
theorem fewTests : FewTests := fun G α F Γ Φ ρ L K A n q h => by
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
end MoulinBlock.EngineWire.Apart
