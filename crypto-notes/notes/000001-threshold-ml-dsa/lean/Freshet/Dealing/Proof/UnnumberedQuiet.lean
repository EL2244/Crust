import Freshet.Dealing.Proof.UnnumberedTables
import Freshet.Dealing.Proof.CountsTools
/-! # Unnumbered tables: what the other moves leave alone

No step but the request for a table calls the digest of a plan or of a table, and no step but the echo of a plan and the
request for a key changes a party's plan or keys. -/
noncomputable section
namespace Freshet.Dealing.Unnumbered
open Common ShortLived Classical Finset Function _root_.Freshet.Dealing.Count
open Showing (Code up)

variable {G : Setting} {α β : Type}
/-! ## Calls -/
theorem read_quiet {z : Point G} (h : markedB z = false) : (read z : O G z.Ans).Calls markedB 0 := Prog.Calls.call_zero h 0
theorem hash_quiet (x : Bytes) : (read (.h x) : O G Out).Calls markedB 0 := read_quiet rfl
theorem digest_quiet (pk : PK) (m : Bytes) : (digest (fun x => (read (.h x) : O G Out)) pk m).Calls markedB 0 :=
  Prog.Calls.digest (k := 0) hash_quiet pk m
theorem challengeOf_quiet (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (challengeOf (fun x => (read (.h x) : O G Out)) mu w1).Calls markedB 0 := Prog.Calls.challengeOf (k := 0) hash_quiet mu w1
theorem onH_quiet (p : P α) : (p.via fun x => (read (.h x) : O G Out)).Calls markedB 0 := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem up_quiet {p : O G α} (h : p.Calls markedB 0) : (up p).Calls marked 0 := by
  have := Prog.Calls.via (o' := marked) (g := fun z => Showing.read (.base z)) (k := 1)
    (fun z => by rw [Nat.one_mul]; exact Prog.Calls.call _) h
  exact this
section
variable (A : Mat) (s : Fin G.U) (i : Party G) (c : Coins G)
theorem lot_quiet (a : Lot G) : (lot s i c a).Calls markedB 0 := calls0_bind (read_quiet rfl) fun _ => trivial
theorem sealed_quiet (a : Lot G) : (sealed A s i c a).Calls markedB 0 :=
  calls0_bind (lot_quiet s i c a) fun _ => calls0_bind (read_quiet rfl) fun _ => trivial
theorem listed_quiet (a : Lot G) : (listed s i c a).Calls markedB 0 :=
  calls0_ite trivial (calls0_bind (lot_quiet s i c a) fun _ => calls0_bind (read_quiet rfl) fun _ => trivial)
theorem holding_quiet (l : Party G) : (holding s i c l).Calls markedB 0 :=
  calls0_bind (calls0_each fun a => lot_quiet s i c a) fun _ => trivial
theorem rootOf_quiet (h : Holding G) (l : Party G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) :
    (rootOf s i h l m).Calls markedB 0 := calls0_bind (read_quiet (z := .salt s i l) rfl) fun _ => read_quiet rfl
end
theorem ownRow_quiet (s : State G) (κ : Fin G.U) (l : Party G) (d : Deal G) (v : Fin G.V) (k : Fin 4) :
    (ownRow s κ l d v k).Calls markedB 0 := calls0_ite (calls0_map (read_quiet rfl)) trivial
/-- A request for a table. -/
def Ask.isTable : Ask G → Prop | .table .. => True | _ => False
theorem act_quiet (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) (hx : ¬ Ask.isTable x) :
    (act s κ l a x).Calls markedB 0 := by
  cases x with
  | table => exact absurd trivial hx
  | _ =>
    simp only [act]
    repeat' first
      | exact Prog.Calls.pure _ _
      | exact read_quiet rfl
      | exact lot_quiet ..
      | exact sealed_quiet ..
      | exact listed_quiet ..
      | exact holding_quiet ..
      | exact rootOf_quiet ..
      | exact ownRow_quiet ..
      | with_reducible exact digest_quiet ..
      | with_reducible exact challengeOf_quiet ..
      | (with_reducible refine calls0_ite ?_ ?_)
      | (with_reducible refine calls0_each fun _ => ?_)
      | (with_reducible refine calls0_bind ?_ fun _ => ?_)
      | exact calls0_each fun _ => by exact read_quiet rfl
      | split
theorem passes_quiet (a : Rho × Mat) (pub : Keys G) (F : Forgery G) : (passes a pub F).Calls markedB 0 :=
  calls0_bind (calls0_each fun _ => onH_quiet _) fun _ =>
    calls0_bind (Prog.Calls.accepts hash_quiet _ _ _ _) fun _ => Prog.Calls.pure _ _
theorem host_ask (a : Rho × Mat) (sk : Party G → G.Γ.SK) (s : State G) (κ : Fin G.U) (l : Party G) (x : Ask G) :
    Showing.host a sk (.base (.ask κ l x)) s = up (if l ∈ G.C then pure (none, s) else act s κ l a x) := by
  rw [Showing.host, Dealing.host, via_ite, via_via]
  exact congrArg _ (congrArg _ (via_self _))

/-! ## Plans and keys -/
/-- The plans and keys of all processes are those of `s`. -/
def Keeps (s s' : State G) : Prop := ∀ κ l, (s'.proc κ l).plan = (s.proc κ l).plan ∧ (s'.proc κ l).keys = (s.proc κ l).keys
theorem Keeps.refl (s : State G) : Keeps s s := fun _ _ => ⟨rfl, rfl⟩
theorem proc_put (s : State G) (κ κ' : Fin G.U) (l l' : Party G) (p : Process G) :
    (s.put κ l p).proc κ' l' = if κ' = κ ∧ l' = l then p else s.proc κ' l' := by
  show update s.proc κ (update (s.proc κ) l p) κ' l' = _
  by_cases e : κ' = κ
  · subst e
    rw [update_self]
    by_cases e' : l' = l
    · subst e'; rw [update_self, if_pos ⟨rfl, rfl⟩]
    · rw [update_of_ne e', if_neg fun c => e' c.2]
  · rw [update_of_ne e, if_neg fun c => e c.1]
theorem Keeps.put {s : State G} {κ : Fin G.U} {l : Party G} {p : Process G} (h1 : p.plan = (s.proc κ l).plan)
    (h2 : p.keys = (s.proc κ l).keys) : Keeps s (s.put κ l p) := fun κ' l' => by
  rw [proc_put]
  split_ifs with c
  · rw [c.1, c.2]; exact ⟨h1, h2⟩
  · exact ⟨rfl, rfl⟩
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Naming.leaves_bind (g x) fun r => ih r (h r)
theorem leaves_map {Q : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) :
    Leaves P (f <$> p) := Naming.leaves_bind p h
theorem leaves_ite {Q : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Leaves P p)
    (h' : Leaves P p') : Leaves P (if c then p else p') := by split <;> assumption
/-- The requests after which the reduction notes something. -/
def Ask.isNoted : Ask G → Prop | .echoPlan _ | .key .. | .table .. => True | _ => False
theorem act_keeps (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) (hx : ¬ Ask.isNoted x) :
    Leaves (fun r => Keeps s r.2) (act s κ l a x) := by
  cases x with
  | table | echoPlan | key => exact absurd trivial hx
  | _ =>
    simp only [act]
    repeat' first
      | exact Keeps.refl _
      | exact Keeps.put rfl rfl
      | exact fun _ _ => ⟨rfl, rfl⟩
      | (with_reducible refine leaves_ite ?_ ?_)
      | (with_reducible refine Naming.leaves_bind _ fun _ => ?_)
      | split

/-- The moves that the reduction passes on as they are, with no note. -/
def Plain : Showing.Move G → Prop
  | .base (.call z) => markedB z = false | .base (.ask _ _ x) => ¬ Ask.isNoted x | _ => True
theorem host_quiet (a : Rho × Mat) (sk : Party G → G.Γ.SK) (s : State G) (x : Showing.Move G) (hx : Plain x) :
    (Showing.host a sk x s).Calls marked 0 ∧ Leaves (fun r => Keeps s r.2) (Showing.host a sk x s) := by
  have rd : ∀ z : Showing.Point G, marked z = false → (Showing.read z).Calls marked 0 := fun z h => Prog.Calls.call_zero h 0
  cases x with
  | base x =>
    cases x with
    | call z =>
      refine ⟨up_quiet ?_, leaves_via (leaves_via ?_ _) _⟩
      · cases z <;> simp only [Dealing.host, via_ite, via_map, via_pure, via_call, below] <;>
          first
            | exact Prog.Calls.pure _ _
            | exact calls0_map (read_quiet hx)
            | exact calls0_ite (calls0_map (read_quiet hx)) (Prog.Calls.pure _ _)
      · cases z <;> simp only [Dealing.host] <;>
          repeat' first | exact Keeps.refl _ | exact leaves_map _ fun _ => Keeps.refl _ | split
    | submit κ i sub =>
      refine ⟨trivial, ?_⟩
      show Keeps s (ite _ _ _ : Bool × State G).2
      split <;> exact fun _ _ => ⟨rfl, rfl⟩
    | sign i m =>
      refine ⟨up_quiet ?_, leaves_via (leaves_via ?_ _) _⟩
      · simp only [Dealing.host, via_ite, via_map, via_pure, via_call, below]
        exact calls0_ite (calls0_map (onH_quiet _)) (Prog.Calls.pure _ _)
      · simp only [Dealing.host]
        split
        exacts [leaves_map _ fun _ => Keeps.refl _, Keeps.refl _]
    | ask κ l y =>
      rw [host_ask]
      refine ⟨up_quiet (calls0_ite (Prog.Calls.pure _ _) (act_quiet s κ l a y fun c => hx ?_)), leaves_via ?_ _⟩
      · cases y <;> first | exact c.elim | trivial
      · split
        exacts [Keeps.refl _, act_keeps s κ l a y hx]
  | salt p =>
    simp only [Showing.host]
    split
    exacts [⟨calls0_map (rd _ rfl), leaves_map _ fun _ => Keeps.refl _⟩, ⟨trivial, Keeps.refl _⟩]
  | leaf p r x => exact ⟨calls0_map (rd _ rfl), leaves_map _ fun _ => Keeps.refl _⟩
  | leaves κ i =>
    simp only [Showing.host]
    split
    · exact ⟨calls0_bind (up_quiet (read_quiet rfl)) fun _ => calls0_bind (up_quiet (calls0_each fun _ => holding_quiet ..)) fun _ =>
        calls0_bind (calls0_each fun _ => calls0_each fun _ => calls0_bind (rd _ rfl) fun _ => rd _ rfl) fun _ => trivial,
        Naming.leaves_bind _ fun _ => Naming.leaves_bind _ fun _ => Naming.leaves_bind _ fun _ => Keeps.refl _⟩
    · exact ⟨trivial, Keeps.refl _⟩
  | «show» κ l =>
    simp only [Showing.host]
    split
    · split
      · exact ⟨calls0_bind (calls0_each fun _ => calls0_each fun _ => calls0_ite (calls0_map (rd _ rfl)) trivial) fun _ => trivial,
          Naming.leaves_bind _ fun _ => Keeps.refl _⟩
      · exact ⟨trivial, Keeps.refl _⟩
    · exact ⟨trivial, Keeps.refl _⟩
end Freshet.Dealing.Unnumbered
