import Graupel.Keygen.Program.Proof.Wire.Middle
import MoulinUnaided.Proof.EngineWire.WholeHost
/-! # Counts of calls, from the new start -/
noncomputable section
namespace Graupel.Keygen.Program.Fixed
open Classical Finset Common MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face)
open MoulinUnaided.Joined (serve_calls)
open MoulinUnaided.EngineWire.Join (serve_weight calls_move calls_compiling)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (L : Limits)

theorem calls_wired {A : MoulinUnaided.EngineWire.Attacker F Γ α} {n q} (hA : Bounded A n q) (o a b c) (h : Weighs o a b c) (x) :
    (wired L A x).Calls (onPrim o) ((256 * a + 4 * c) * n + b * q) := by
  have := Prog.Calls.serve_sum (o' := onPrim o) (univ : Finset Bool) (fun i => if i then isMessage else isG)
    (fun i => if i then 256 * a + 4 * c else b) (h := wire L x.2.W) (fun y s => by simpa using calls_wire h L _ y s)
    (p := A x) (m := fun i => if i then n else q) (fun i _ => by
      cases i
      · exact (hA.hashes x).of_le fun y => by cases y <;> exact id
      · exact (hA.messages x).of_le fun y => by cases y <;> exact id) (desk L x.2.W)
  exact Prog.Calls.map (by simpa using this)
theorem calls_compileParts {b : F.Q → Bool} {t : Bool} {A : Asker F Γ α} {o : Move F Γ ⊕ Small Γ → Bool} {k n : ℕ}
    (ho : ∀ x, Join.weight b t x ≤ k * (o (.inl x)).toNat) (hA : ∀ i, Law.Calls o (A i) n) (x) :
    Law.Calls (Join.netMark b t) (compileParts L A x) (k * n) := by
  have base {γ : Type} {p : Net F γ} {m} (h : p.Calls (Join.netMark b t) m) :
      (toBase (Γ := Γ) p).Calls (Sum.elim (Join.netMark b t) fun _ => false) m := by
    unfold toBase; exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have tabs {γ : Type} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ) (m) :
      (toTables (R := Moulin.Engine.Move.Reply (F := F)) p).Calls (Sum.elim (Join.netMark b t) fun _ => false) m := by
    unfold toTables
    exact (Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0)).mono (Nat.zero_le _)
  refine Law.calls_map.2 (serve_calls (c := Sum.elim (Join.netMark b t) fun _ => false) (fun y T => ?_) (Law.calls_map.2
    (serve_calls (c := Sum.elim (Join.mark b t) fun _ => false) (fun y z => Prog.Calls.law ?_) (Law.calls_map.2
      (serve_weight (fun y w => ((MoulinUnaided.JoinedWhole.calls_wiring L _ y w).mono ?_).law) (hA _) _)) _)) _)
  · rcases y with y | y
    exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial]
  · have away (y : Op F ⊕ Prim Γ) := base ((calls_compiling (b := b) (t := t) L x.2 y z).mono (one_mul _).le)
    rcases y with (y | y) | y
    · exact away (.inl y)
    · cases y with
      | toss y =>
        refine Prog.Calls.map ?_
        rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact tabs _ _
        rw [tossingParts]
        split
        · exact (base (calls_move _ (n := t.toNat) le_rfl)).bind_le (b := 0) (fun _ => (base (calls_move .look le_rfl)).bind_le
            (b := 0) (fun _ _ _ => tabs _ _) le_rfl) le_rfl
        · exact tabs _ _
      | _ => exact away (.inr _)
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rcases y with y | y
    exacts [ho y, Nat.zero_le _]
end Graupel.Keygen.Program.Fixed
