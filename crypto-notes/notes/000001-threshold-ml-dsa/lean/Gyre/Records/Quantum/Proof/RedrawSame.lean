import Gyre.Records.Quantum.Proof.RedrawPath
import Common.Threshold.Proof.Simulate
/-! # Moves outside dealing keep the batches

A move other than a dealing keeps the party, the batch and the task of each process, and a last vector stays sent. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α : Type}

/-- The process keeps its party, batch and task, and a last vector stays sent. -/
def KP (x y : Proc p π) : Prop := y.party = x.party ∧ y.batch = x.batch ∧ y.duty = x.duty ∧ (Told x → Told y)
/-- Each process is kept, and so is each link key. -/
structure Same (t t' : State p π) : Prop where
  keep : ∀ (n : ℕ) (x : Proc p π), t.procs[n]? = some x → ∃ y : Proc p π, t'.procs[n]? = some y ∧ KP x y
  seeds : t.seeds <+: t'.seeds
theorem Same.refl (t : State p π) : Same t t := ⟨fun _ x h => ⟨x, h, rfl, rfl, rfl, id⟩, List.prefix_rfl⟩
theorem Same.procs {t t' : State p π} (h : t'.procs = t.procs) (e : t.seeds <+: t'.seeds := by exact List.prefix_rfl) : Same t t' :=
  ⟨fun n x hx => ⟨x, by rw [h]; exact hx, rfl, rfl, rfl, id⟩, e⟩
theorem Same.set {t t' : State p π} {n : ℕ} {x y : Proc p π} (hx : t.procs[n]? = some x) (hp : KP x y)
    (h : t'.procs = t.procs.set n y) (e : t.seeds <+: t'.seeds := by exact List.prefix_rfl) : Same t t' := by
  refine ⟨fun k w hw => ?_, e⟩
  rw [h, List.getElem?_set]
  by_cases e : n = k
  · subst e; rw [hx] at hw; cases hw; exact ⟨y, by simp [(List.getElem?_eq_some_iff.1 hx).1], hp⟩
  · rw [if_neg e]; exact ⟨w, hw, rfl, rfl, rfl, id⟩
theorem Same.append {t t' : State p π} {y : Proc p π} (h : t'.procs = t.procs ++ [y]) (e : t.seeds <+: t'.seeds := by exact List.prefix_rfl) :
    Same t t' :=
  ⟨fun k w hw => ⟨w, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1]; exact hw, rfl, rfl, rfl, id⟩, e⟩
theorem Same.trans {t t' t'' : State p π} (h : Same t t') (h' : Same t' t'') : Same t t'' := by
  refine ⟨fun n x hx => ?_, h.seeds.trans h'.seeds⟩
  obtain ⟨y, hy, e1, e2, e3, e4⟩ := h.keep n x hx
  obtain ⟨w, hw, f1, f2, f3, f4⟩ := h'.keep n y hy
  exact ⟨w, hw, f1.trans e1, f2.trans e2, f3.trans e3, f4 ∘ e4⟩
/-- A dealer stays at its address. -/
theorem KP.dealer {t t' : State p π} {x y : Proc p π} (k : KP x y) (hy : y ∈ t'.procs) {a} (h : DealerAt t a x) : DealerAt t' a y :=
  ⟨⟨hy, rfl, by rw [k.2.1]; exact h.1.2.2⟩, by rw [Proc.num, k.1, k.2.2.1]; exact h.2⟩
theorem leaves_any {Q : Type} {R : Q → Type} {β : Type} (c : Prog Q R β) : Leaves (fun _ => True) c := Leaves.of_forall (fun _ => trivial) c
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem kp_test {x : Proc p π} (hx : ¬ x.seen.isSome) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) (sg : Sigs p π) (a : Party p → Option (π.kem.CT × Key)) :
    Leaves (fun r => KP x r.2) (test enc mat x b D h w sg a) := by
  have no {y : Proc p π} : Told x → Told y := fun ⟨W, hW, _⟩ => (hx (by rw [Option.mem_def.1 hW]; rfl)).elim
  unfold test
  refine Leaves.bind (leaves_any _) fun v _ => ?_
  try dsimp only
  split
  · exact ⟨rfl, rfl, rfl, no⟩
  refine Leaves.bind (leaves_any _) fun o _ => ?_
  obtain ⟨ok, γ⟩ := o
  try dsimp only
  split
  · exact ⟨rfl, rfl, rfl, no⟩
  refine Leaves.bind (leaves_any _) fun keys _ => ?_
  try dsimp only
  split
  · exact Leaves.bind (leaves_any _) fun _ _ => ⟨rfl, rfl, rfl, no⟩
  refine Leaves.bind (leaves_any _) fun _ _ => ?_
  split
  · split
    · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl, rfl, no⟩) _)
    · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl, rfl, no⟩) _)
  · exact ⟨rfl, rfl, rfl, no⟩

theorem sm_step {n : ℕ} {x : Proc p π} (b : Batch p π) (mv : Move p π) {t : State p π} (hx : t.procs[n]? = some x) :
    Leaves (fun r => Same t r.2) (step enc mat Γ H E n x b mv t) := by
  have put (y : Proc p π) (hy : KP x y) : Same t { t with procs := t.procs.set n y } := Same.set hx hy rfl
  unfold step
  generalize place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · split
    · refine Leaves.bind (leaves_any _) fun _ _ => ?_
      split
      · exact Same.refl t
      · exact Leaves.bind (leaves_any _) fun _ _ => Same.refl t
    · exact Same.refl t
  · split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => Same.refl t) _)
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · exact Same.refl t
    · exact Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl, rfl, id⟩) _)
  · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => Same.refl t
  · split
    · exact Same.refl t
    · next h => exact Leaves.map _ ((kp_test enc mat (fun e => h (.inr e)) ..).mono fun r h => put _ h)
  split
  swap
  · exact Same.refl t
  rename_i V _ hV
  have fwd {y : Proc p π} {e D d} (h : y.seen = some ⟨D, V.rest ++ [e], d⟩) : Told x → Told y := fun ⟨W, hW, k⟩ =>
    ⟨_, h, by cases hV.symm.trans hW; exact List.mem_append_left _ k⟩
  split
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · split
      · exact Same.refl t
      exact Leaves.bind (leaves_any _) fun _ _ => Same.refl t
    · exact Same.refl t
  · split
    · split
      · exact Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl, rfl, fwd rfl⟩) _))
      · exact Same.refl t
    · exact Same.refl t
  · split
    · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl, rfl, fwd rfl⟩) _))
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl, rfl, id⟩) _)
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · refine Leaves.bind (leaves_any _) fun _ _ => ?_
      split
      · exact Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl, rfl, fwd rfl⟩) _))
      · exact Same.refl t
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · split
      · exact Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl, rfl, fwd rfl⟩) _))
      · exact Same.refl t
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · exact Leaves.bind (leaves_any _) fun _ _ => by
        show Same t _
        dsimp only
        split
        · exact (put { x with said := _ :: x.said } ⟨rfl, rfl, rfl, id⟩).trans (Same.procs rfl)
        · exact put _ ⟨rfl, rfl, rfl, id⟩
    · refine Leaves.bind (leaves_any _) fun _ _ => ?_
      split
      swap
      · exact Same.refl t
      exact Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (P := fun y => KP x y)
        (Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl, rfl, fwd rfl⟩) _)) fun y hy => Leaves.bind (leaves_any _) fun _ _ => by
        show Same t _
        dsimp only
        split
        · exact (put y hy).trans (Same.procs rfl)
        · exact put y hy
    · exact Leaves.bind (P := fun y => KP x y) (Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl, rfl, fwd rfl⟩) _)) fun y hy => by
        show Same t _
        dsimp only
        split
        · exact (put y hy).trans (Same.procs rfl)
        · exact put y hy
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · refine Leaves.bind (leaves_any _) fun _ _ => ?_
      split
      · exact Same.refl t
      refine Leaves.bind (P := fun y => KP x y) (Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl, rfl, fwd rfl⟩) _)) fun y hy => ?_
      split
      · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => (put y hy).trans (Same.procs rfl)
      · exact put y hy
    · exact Same.refl t
  · exact Same.refl t

theorem leaves_elim {Q : Type} {R : Q → Type} {γ β : Type} {P : β → Prop} (o : Option γ) {a : Prog Q R β} {f : γ → Prog Q R β}
    (ha : Leaves P a) (hf : ∀ c, Leaves P (f c)) : Leaves P (o.elim a f) := by
  cases o
  · exact ha
  · exact hf _
theorem sm_drive [Inhabited π.kem.EK] (keys : Public p.N π) (mv : Move p π) (t : State p π) (hmv : NoDeal mv t) :
    Leaves (fun r => Same t r.2) (drive enc mat Γ H E keys mv t) := by
  unfold drive
  split
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => Same.procs rfl (List.prefix_append ..)
    · exact Same.refl t
  · exact Leaves.map _ (Leaves.of_forall (fun _ => Same.refl t) _)
  · split
    exacts [Same.refl t, Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => Same.procs rfl]
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · split
      · exact Same.refl t
      exact Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => Same.append rfl
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · refine Leaves.bind (leaves_any _) fun _ _ => ?_
      split
      · exact Leaves.map _ (Leaves.of_forall (fun _ => by exact Same.procs rfl) _)
      · exact Same.refl t
    · exact Same.refl t
  · exact Same.refl t
  · rename_i n mm x e1
    have hx : t.procs[n]? = some x := e1
    split
    · exact Leaves.map _ (Leaves.of_forall (fun d => by exact Same.set hx (y := { x with approved := some d }) ⟨rfl, rfl, rfl, id⟩ rfl) _)
    · exact Same.refl t
  · next n M a o x e => exact absurd ((hmv n M a o rfl).symm.trans e) (by simp)
  · exact leaves_elim _ (Same.refl t) fun b => sm_step enc mat Γ H E b _ (by assumption)
  · exact Same.refl t
end Gyre.Records.Typed.Lifted.Redraw
