import Graupel.Flat.Proof.Costs.Steps
import Graupel.Flat.Statement.Claim
/-! # Flat Graupel: the calls that reach the ideal signer -/
noncomputable section
namespace Graupel.Flat.Count
open Classical Function Common Common.Threshold
open Graupel.Proof
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each
  costs_drawn costs_sample)
variable {E : Evaluator} {Z γ β : Type} {k n : ℕ}

/-- A weight for each kind of call to the ideal signer, or of request for a sum. -/
structure Fee where (ora more fix opens tell close : ℕ)
variable (f : Fee)
def Fee.call : Signer.Call Z γ → ℕ
  | .ora _ => f.ora | .more _ => f.more | .use (.fix _) => f.fix | .use (.opens ..) => f.opens | .use (.tell ..) => f.tell
  | .use (.close _) => f.close
def Fee.sum : Sums.Call → ℕ
  | .ora _ => f.ora | .more _ => f.more | .fix _ => f.fix | .opens .. => f.opens | .tell .. => f.tell | .close .. => f.close
/-- The weights of requests for sums, above toSigner. -/
def Fee.up : Fee :=
  ⟨f.ora, f.more + 17 * f.ora, f.fix, 2 * f.ora + f.opens, 32 * f.ora + f.tell, 37 * f.ora + f.tell + f.close⟩
/-- The weights of the parties' acts, above toSums. -/
def Fee.rate : Rate := ⟨f.ora, 0, 0, f.more, 0, f.fix, f.opens, f.tell, f.close⟩

/-! ## The layer toSums -/
variable (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem cell (c) : Weighs (sided f.sum 0) (Flat.cell c) 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem read (s : Commit.State seals) (st seed) : Weighs (sided f.sum 0) (s.read Flat.cell st seed) 0 := by
  unfold Commit.State.read
  cases s.place st seed
  exacts [trivial, cell f _]
theorem send (s : Late) (j) (x : Place E) (m c) {sum : Lower (Masked.Pad m)} (h : Weighs (sided f.sum 0) sum n) :
    Weighs (sided f.sum 0) (s.send C j x m c sum) n := costs_map (costs_ite (fun _ => costs_map h) (costs_sample _))
attribute [local irreducible] Whole.Costs in
theorem look (s : Late) (st c) : Weighs (sided f.sum 0) (s.look st c) 0 := dite (fun _ => pure) fun _ => costs_call _ le_rfl
attribute [local irreducible] Whole.Costs in
theorem piece (s : Late) (j t tid L) : Weighs (sided f.sum 0) (s.piece C j t tid L) f.more := by
  have more (x) : Weighs (sided f.sum 0) (summed (.more x)) f.more := costs_call _ le_rfl
  unfold Late.piece
  refine ite (costs_le (costs_each (n := 0) fun _ => ite (look f ..) pure) (fun _ => costs_add (m := 0) (more _) fun _ => pure)
    (by omega)) (costs_map (costs_sample _))
theorem pays_toSums : Pays (toSums F C) f.sum 0 f.rate.op 0 0 := by
  refine ⟨fun _ => trivial, fun x s => ?_, fun _ _ => trivial⟩
  rcases x with (z | z) | _ | _ | _ | _ | _ | _ | _ | _ <;> dsimp only [toSums, imitating]
  · exact costs_map (costs_call _ le_rfl)
  · exact costs_then (read f ..) (Nat.zero_le _)
  · trivial
  · refine costs_elim trivial fun _ => costs_map ?_
    unfold Commit.State.lot
    split
    exacts [ite (costs_drawn fun _ => costs_drawn fun _ => trivial) trivial, trivial]
  · refine costs_elim trivial fun _ => costs_add (m := 0) (piece f C ..) fun _ => costs_map ?_
    unfold Commit.State.opens
    split
    exacts [costs_map (costs_sample _), trivial]
  · exact costs_map (costs_ite (fun _ => trivial) (costs_map (read f ..)))
  · exact send f C _ _ _ _ _ (costs_map (costs_call _ le_rfl))
  · exact send f C _ _ _ _ _ (costs_map (costs_call _ le_rfl))
  · exact send f C _ _ _ _ _ (costs_map (costs_call _ le_rfl))
  · refine ite (costs_add (m := 0) (costs_map (costs_call _ le_rfl)) fun _ => ?_) (costs_le (n := 0) (m := 0) pure (fun _ => ?_)
      (Nat.zero_le _)) <;>
    exact costs_add (n := 0) (m := 0) (send f C _ _ _ _ _ pure) fun _ =>
      costs_add (n := 0) (m := 0) (send f C _ _ _ _ _ pure) fun _ => pure

/-! ## The layer toSigner -/
section
variable (table : Table) (z : Party → RQ)
theorem below (x) : Weighs (sided f.call 0) (Sums.below x) (f.call x) := costs_call _ le_rfl
theorem closed (h m agreed) :
    Weighs (sided f.call 0) ((Sums.calling E C table z).closed h m agreed) (5 * f.ora + f.close) := by
  dsimp only [Sums.calling]
  split
  · exact costs_add (matrices (fun y => below f (.ora (.inner y))) ..) fun _ => costs_drawn fun _ => costs_drawn fun _ =>
      costs_add (m := 0) (below f _) fun _ => trivial
  · trivial
theorem served (caps : Sign.Caps) (x s) :
    Weighs (sided f.call 0) ((Sums.calling E C table z).serve E caps T C table x s) (f.up.sum x) := by
  have H (y) : Weighs (sided f.call 0) ((Sums.calling E C table z).up y) f.ora := below f (.ora y)
  cases x <;> dsimp only [Sums.Code.serve, Fee.sum, Fee.up]
  · exact costs_map (H _)
  · exact costs_ite (fun _ => costs_le (n := f.more) (costs_map (below f _)) (fun _ => costs_add (H _) fun _ =>
      costs_map (few (Fin.isLt _) fun _ => costs_add (H _) fun _ => costs_map (H _))) (by omega)) trivial
  · split
    · refine costs_ite (fun _ => costs_map ?_) trivial
      dsimp only [Sums.calling]
      split
      exacts [costs_drawn fun _ => costs_map (below f _), trivial]
    · trivial
  · split
    · exact costs_add (digest (fun _ => H _) ..) fun _ => costs_map
        (costs_add (m := 0) (below f _) fun _ => costs_map (costs_sample _))
    · trivial
  · split
    · refine costs_ite (fun _ => costs_add (pick (fun _ => H _) ..) ?_) trivial
      rintro (_ | o)
      exacts [trivial, costs_map (costs_add (m := 0) (below f _) fun _ => costs_map (costs_sample _))]
    · trivial
  · split
    · exact costs_then (closed f C ..) (by omega)
    · refine costs_ite (fun _ => costs_le (m := f.tell + (5 * f.ora + f.close)) (pick (fun _ => H _) ..) ?_ (by omega)) trivial
      rintro (_ | o)
      exacts [trivial, costs_add (costs_map (below f _)) fun _ => costs_map (closed f C ..)]
    · trivial
end
theorem pays_toSigner (caps name) : Pays (Sums.toSigner E caps T C name) f.call 0 f.up.sum (5 * f.ora) 0 := by
  have H (y) := below f (.ora (.inr y))
  exact ⟨fun _ => costs_le (costs_add (H _) fun _ => costs_add (H _) fun _ => costs_add (H _) fun _ => costs_add (H _) fun _ =>
    costs_add (m := 0) (H _) fun _ => trivial) (fun _ => costs_drawn (n := 0) fun _ => trivial) (by simp [Fee.call]; omega),
    fun x s => costs_map (served f T C ..), fun _ _ => trivial⟩

/-! ## The layers toCore and toInner -/
theorem written {Q' : Type} {R : Q' → Type} {w : Q' → ℕ} (name T) {other : (z : Fixed) → Prog Q' R z.Ans}
    (h : ∀ z, Weighs w (other z) n) (z) : Weighs w (Signer.written name T other z) n := by
  cases z <;> exact costs_ite (fun _ => trivial) (h _)
theorem pays_toCore (name) : Pays (Signer.toCore name) f.call 0 f.call 0 0 := by
  refine ⟨fun _ => costs_map (costs_sample _), ?_, fun _ _ => trivial⟩
  rintro ((z | z) | x | u) s
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine costs_map (written _ _ (fun _ => ?_) _)
    exact costs_call _ (Nat.zero_le _)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases u <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem rewrite {Q' : Type} {R : Q' → Type} {w : Q' → ℕ} {make : Prog Q' R (Streams × β)} (h : Weighs w make n) (ids x T) :
    Weighs w (Signer.rewrite make ids x T) ((x.extra + 1) * n) :=
  costs_drawn fun _ => costs_add (m := 0) (costs_each fun _ => h) fun _ => trivial
theorem pays_toInner : Pays Signer.toInner f.call 0 f.call 0 0 := by
  refine ⟨fun _ => trivial, ?_, fun _ _ => trivial⟩
  rintro ((z | z) | x | u) s
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_map (costs_elim (costs_call _ (Nat.zero_le _)) fun _ => trivial)
  · refine ⟨le_rfl, ?_⟩
    rintro (_ | ids)
    exacts [trivial, costs_then (rewrite (n := 0) (costs_map (costs_sample _)) _ _ _) (Nat.zero_le _)]
  · cases u <;> exact ⟨le_rfl, fun _ => trivial⟩

/-! ## The chains -/
variable {F T N} {A : Adversary F T N} {qH M : ℕ} (b : Bounded F T N A qH M)
include b
theorem steps (r : Rate) (c : r.Covers k) (i) : Weighs r.op ((toSteps F T N C).run A i) (r.ora * qH + k * M) :=
  (run (pays_toSteps F T N C c) (fun i => two (b i).1 (b i).2) i).mono (by omega)
variable (c : f.up.rate.Covers k)
include c
theorem central (i) : Weighs f.call (Flat.central F T N C A i) (f.ora * (qH + 5) + k * M) :=
  (run (pays_toSigner f T C ..) (run (pays_toSums f.up F C) (steps C b _ c)) i).mono
    (by simp only [Fee.rate, Fee.up, Nat.mul_add]; omega)
theorem tableless (i) : Weighs f.call (Flat.tableless F T N C A i) (f.ora * (qH + 5) + k * M) :=
  (run (pays_toCore f _) (central f C b c) i).mono (by omega)
theorem freshBlocks (i) : Weighs f.call (Flat.freshBlocks F T N C A i) (f.ora * (qH + 5) + k * M) :=
  (run (pays_toInner f) (tableless f C b c) i).mono (by omega)
end Graupel.Flat.Count
