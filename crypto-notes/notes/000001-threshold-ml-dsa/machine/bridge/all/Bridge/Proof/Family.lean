import Bridge.Played
import Moulin.Stmt
import Lang.MachineFacts
/-! Programs whose draws have mass 1, and the game on the program as a family of one machine. -/
namespace Bridge
open Threshold Threshold.Moulin Skel
variable {Q Q' A α β : Type}

theorem Whole.of_noCoin {T : Prog Q A α} (h : NoCoin T) : Whole T := by
  induction T with
  | ret => trivial
  | ask x k ih => exact fun y => ih y (h y)
  | coin => exact h.elim
theorem Whole.bind {T : Prog Q A α} {f : α → Prog Q A β} (h : Whole T) (hf : ∀ a, Whole (f a)) : Whole (T.bind f) := by
  induction T with
  | ret a => exact hf a
  | ask x k ih => exact fun y => ih y (h y)
  | coin d k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem Whole.map {T : Prog Q A α} (h : Whole T) (f : α → β) : Whole (T.map f) := h.bind fun _ => trivial

/-- Whole, as a relation that the lemmas on monads carry through code. -/
def whole : Lang.MRel Orc _root_.Id := { R := fun x _ => Whole x, pure := fun _ => trivial, bind := fun hx hf => hx.bind hf }
theorem whole_hash (d x n) : Whole (hash d x n) := .of_noCoin (Lang.hash_noCoin d x n)
theorem whole_events (p : Lang.Proc) (ins : List Bytes) : Whole (p.events ins) := by
  let M : Lang.MRel (StateT Lang.Events Orc) _root_.Id :=
    { R := fun x _ => ∀ tr, Whole (x.run tr), pure := fun _ _ => trivial, bind := fun hx hf tr => (hx tr).bind fun a => hf a.1 a.2 }
  exact (M.run (emit := Lang.emitP) (ask := Lang.askP) (emit' := fun _ => ()) (ask' := fun _ _ => 0) (fun _ _ => trivial)
    (fun _ _ _ => trivial) p ins []).map _

attribute [local irreducible] Threshold.hash List.mapM in
theorem whole_verify (k M s : Bytes) : Whole (Fips.verify k M s) := by
  have r (x) : Whole (Fips.rejNTTPoly x) := (whole_hash ..).bind fun _ => trivial
  have a (ρ) : Whole (Fips.expandA ρ) := whole.mapM (g := fun _ => []) (fun _ => r _) _
  have v (n) : Whole (OnLists.verify (hash .shake256) (hash .shake128) n k M s) := by
    unfold OnLists.verify
    split
    · trivial
    generalize Standards.Fips204.pkDecode _ = x, Standards.Fips204.sigDecode _ = y
    obtain ⟨_, _, _ | _⟩ := y
    · trivial
    refine (a _).bind fun _ => (whole_hash ..).bind fun _ => (whole_hash ..).bind fun _ =>
      Whole.bind ((whole_hash ..).bind fun _ => trivial) fun _ => ?_
    split
    · trivial
    · exact (whole_hash ..).bind fun _ => trivial
  unfold Fips.verify
  first | exact v _ | exact iteInduction (motive := Whole) (fun _ => trivial) fun _ => v _

theorem family_code (code : Entry → Lang.Proc) : Family (codeMachine code) fun _ : Unit => codeMachine code :=
  fun _ => ⟨rfl, fun _ _ _ => whole_events ..⟩

theorem via_mapQ {B τ : Type} {Z : Type} (e : Q → Q') (h : τ → Q' → Prog Z A (B × τ)) (T : Prog Q B α) (t : τ) :
    (T.mapQ e).via h t = T.via (fun t c => h t (e c)) t := by
  induction T generalizing t with
  | ret => rfl
  | ask x k ih => simp only [Prog.mapQ, Prog.via, ih]
  | coin d k ih => simp only [Prog.mapQ, Prog.via, ih]
theorem played_one {σ : Type} (m : Machine XQ σ) (W v) (A : Prog (Cmd XQ × Unit) Ans Forgery) :
    played m (fun _ => m) W v A = succ m W v (A.mapQ (·.1)) := by
  rw [played, succ, via_mapQ]
  congr
  exact Subsingleton.elim ..
theorem budget_mapQ {e : Q → Q'} {c : Q' → Nat} {T : Prog Q A α} {n} (h : T.Budget (fun x => c (e x)) n) : (T.mapQ e).Budget c n := by
  induction T generalizing n with
  | ret => trivial
  | ask x k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b s => ih b (h b s)

end Bridge
