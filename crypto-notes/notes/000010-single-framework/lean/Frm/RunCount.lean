import Frm.RunMore
namespace Frm
open Skel Skel.Prog Comp
variable {Q Y Pt Pb In Sl X O HX HY A C : Type}

/-- Make the calls of the list in turn. -/
def asks : List Q → Prog Q Y Unit
  | [] => .ret ()
  | q :: l => .ask q fun _ => asks l
/-- A simulator that makes the calls f a for the call a. -/
def caller {A' C' : Type} (f : A' → List A) (y : C') : Simu A' C' A C := ⟨Unit, (), fun _ a => (asks (f a)).bind fun _ => .ret (y, ())⟩
theorem budget_asks_ret [Nonempty Y] {α : Type} (c : Q → Nat) (x : α) :
    ∀ (l : List Q) (n : Nat), Budget c ((asks l : Prog Q Y Unit).bind fun _ => .ret x) n ↔ (l.map c).sum ≤ n
  | [], n => ⟨fun _ => Nat.zero_le n, fun _ => trivial⟩
  | q :: l, n => by
    simp only [asks, Prog.bind, Budget, forall_const, budget_asks_ret c x l, List.map_cons, List.sum_cons]; omega
/-- A computation that calls H k times. -/
def hashes {α : Type} (x : HX) (v : α) : Nat → HP HX HY α
  | 0 => .ret v
  | k + 1 => .ask x fun _ => hashes x v k
theorem budget_hashes [Nonempty HY] {α : Type} (x : HX) (v : α) :
    ∀ k n, Budget (fun _ => 1) (hashes (HY := HY) x v k).prog n ↔ k ≤ n
  | 0, n => ⟨fun _ => Nat.zero_le n, fun _ => trivial⟩
  | k + 1, n => by simp only [hashes, HP.prog, Budget, forall_const, budget_hashes x v k]; omega
/-- **The costs count calls.** A simulator that makes j calls of H, k binds and l openings for each call has cost at most n exactly if
j h + k b + l o ≤ n. A program that calls H k times in each step makes at most L calls exactly if k ≤ L. -/
theorem costs_count (h b o : Nat) (c : A → Nat) (x : HX) (a : Sl) (m : In) (p : List Pb) (j k l n : Nat) :
    ((caller (C := IC Pt Pb In O HY C) (fun _ : Unit => List.replicate j (.inr (.inr x)) ++ List.replicate k (.inl (.bind a m)) ++
        List.replicate l (.inl (.opn a m))) ()).Cost (fun _ => n) (iCost (Pt := Pt) h b o c) ↔ j * h + k * b + l * o ≤ n) ∧
    ∀ (Γ : Prg Pt Pb In Sl X O HX HY) (_ : Nonempty HY) v L, Γ.next = (fun _ _ _ _ => hashes x v k) → (Γ.Calls L ↔ k ≤ L) := by
  have : Nonempty (IC Pt Pb In O HY C) := ⟨.inl (.bit true)⟩
  refine ⟨?_, fun Γ _ v L e => ⟨fun z => (budget_hashes x v k L).1 (by have := z a p m []; rwa [e] at this),
    fun z _ _ _ _ => by rw [e]; exact (budget_hashes x v k L).2 z⟩⟩
  simp only [Simu.Cost, caller, forall_const, budget_asks_ret, List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate_nat, iCost]

end Frm
