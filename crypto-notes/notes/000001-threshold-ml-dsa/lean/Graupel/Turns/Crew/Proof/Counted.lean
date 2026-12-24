import Graupel.Proof.Top.NumCostsPrf
import Graupel.Proof.WholeCountDown
import Graupel.Turns.Crew.Proof.Hosting
/-! # Graupel by turns: the calls of the wrapper -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold
open Graupel.Proof
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each
  costs_via costs_serve costs_sample costs_of_calls)
variable {I Q I' Q' α α' β : Type} {R : Q → Type} {R' : Q' → Type} {a b d g n : ℕ}

/-- A layer's run costs its first step, its caller's calls at their weights, and its last step. -/
theorem costs_run {L : Layer I R α I' R' α'} {w : Q → ℕ} {w' : Q' → ℕ} (h : Pays L w' 0 w a b) {A : I → Prog Q R α}
    (u : ∀ i, Whole.Costs w (A i) n) (i : I') : Whole.Costs w' (L.run A i) (a + (n + b)) := by
  refine costs_map (costs_serve (w := sided w' 0) ?_
    (costs_add (h.first i) fun y => costs_add (costs_serve h.host (u _) _) fun _ => h.last ..) _)
  rintro (z | z) T
  · exact costs_map (costs_call _ le_rfl)
  · rcases e : T z with _ | v <;> simp only [keeps, e]
    exacts [costs_map (costs_sample _), trivial]
theorem costs_two {o : Q → Bool} {p : Prog Q R α} {q M : ℕ} (h : Law.Calls o p q) (h' : Law.Calls (!o ·) p M) :
    Whole.Costs (fun x => if o x then a else b) p (a * q + b * M) :=
  ((costs_of_calls (w := fun x => a * (o x).toNat) h fun _ => le_rfl).plus
    (costs_of_calls (w := fun x => b * (!o x).toNat) h' fun _ => le_rfl)).weaken (fun x => by cases o x <;> simp) le_rfl

variable {E : Evaluator} {F : Primitives E} {Z : Sizes} (C : Finset Party)
/-- An oracle call in Graupel's game weighs d, a message weighs g, and a private call is free. -/
abbrev Paid (d g : ℕ) (p : Below F Z β) (n : ℕ) : Prop := Whole.Costs (sided (fun x => if Move.isOracle x then d else g) 0) p n
theorem paid_ask (z) : Paid d g (ask (F := F) (Z := Z) z) d := costs_call _ le_rfl
theorem paid_read (z) : Paid d g (read (F := F) (Z := Z) z) 0 := costs_call _ le_rfl
theorem paid_pass (i r x) : Paid d g (pass (F := F) (Z := Z) i r x) g := costs_map (costs_call _ le_rfl)
theorem paid_digest (pk msg) : Paid d g (digest (fun y => ask (F := F) (Z := Z) (.H y)) pk msg) (d + d) :=
  costs_add (paid_ask _) fun _ => costs_add (m := 0) (paid_ask _) fun _ => trivial
theorem paid_unmasked (p u x k) : Paid d g (unmasked (F := F) (Z := Z) C p u x k) d := costs_map (paid_ask _)
/-- Only a call of Graupel's oracles weighs. -/
def heavy (d : ℕ) : Call E ⊕ Extra → ℕ | .inl (.oracle _) => d | _ => 0
theorem paid_valued (p) {c : Code E β} (h : Whole.Costs (heavy d) c n) : Paid d g (valued (F := F) (Z := Z) C p c) n := by
  refine costs_via ?_ h
  rintro ((z | x | ⟨j, x⟩) | (q | ⟨j, x⟩))
  · exact paid_ask z
  · trivial
  · refine costs_ite (fun _ => trivial) ?_
    cases x <;> first | exact paid_read _ | trivial
  · exact paid_read _
  · exact costs_ite (fun _ => trivial) (paid_read _)
theorem light_among {D : Finset Party} {f : Party → Code E Key} (h : ∀ j, Whole.Costs (heavy d) (f j) 0) : Whole.Costs (heavy d) (among D f) 0 :=
  costs_each (n := 0) fun _ => costs_ite (fun _ => costs_map (h _)) trivial
theorem light_gate (p view j k) : Whole.Costs (heavy d) (gateValue (E := E) p view j k) 0 := costs_call _ le_rfl
theorem light_approval (p rid S μ j k) : Whole.Costs (heavy d) (approvalValue (E := E) p rid S μ j k) 0 := costs_call _ le_rfl
theorem light_maskKeys (p x) : Whole.Costs (heavy d) (maskKeys (E := E) p x) 0 :=
  costs_add (m := 0) (light_among fun _ => light_gate ..) fun _ => costs_map (light_among fun _ => light_approval ..)
theorem paid_copied (p s r x l) : Paid d g (copied (F := F) (Z := Z) C p (Graupel.step s r x) l) (8960 * d) := by
  refine (costs_serve (w := callRate d 0) ?_ (rated_step s r x) l).mono (by omega)
  rintro (z | x | ⟨j, x⟩) l
  · exact costs_map (paid_ask z)
  · trivial
  · exact costs_map (costs_ite (fun _ => trivial) trivial)
theorem paid_answer (z s u) : Paid d g (answer (F := F) (Z := Z) C z s u) d := by
  rcases z with z | q
  · exact costs_map (paid_ask z)
  · refine costs_ite (fun _ => costs_le (paid_valued C _ (light_maskKeys ..)) (fun _ => costs_ite (fun _ => ?_)
      (costs_then (paid_read _) d.zero_le)) (by omega)) (costs_then (paid_read _) d.zero_le)
    refine costs_le (m := d) (paid_read _) (fun _ => ?_) (by omega)
    dsimp only
    split_ifs
    exacts [costs_add (m := 0) (paid_unmasked ..) fun _ => trivial, trivial]
theorem paid_act (r x s u) : Paid d g (act (F := F) (Z := Z) C r x s u) (17920 * d + g) := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [act]
    split
    swap; · trivial
    refine costs_ite (fun _ => ?_) trivial
    refine costs_le (m := g + 56 * d) (paid_digest ..) (fun _ => costs_add (paid_pass ..) fun _ => ?_) (by omega)
    refine costs_le (m := 56 * d) (paid_valued C _ (light_among fun _ => light_gate ..)) (fun _ => ?_) (by omega)
    refine costs_add (m := 0) (costs_each fun _ => costs_ite (fun _ => trivial) ?_) fun _ => trivial
    exact costs_le (paid_read _) (fun _ => costs_map (costs_ite (fun _ => paid_unmasked ..) trivial)) (by omega)
  · refine costs_ite (fun _ => ?_) trivial
    exact costs_le (m := 0) (paid_digest ..)
      (fun _ => costs_add (m := 0) (paid_valued C _ (light_among fun _ => light_approval ..)) fun _ => trivial) (by omega)
  · refine costs_le (m := 8960 * d + (8960 * d + 0)) (paid_pass ..) (fun y => ?_) (by omega)
    split
    exacts [trivial, trivial, costs_add (paid_copied ..) fun _ => costs_add (paid_copied ..) fun _ => trivial]
theorem pays_toGraupel : Pays (toGraupel F Z C) (fun x => if Move.isOracle x then d else g) 0
    (fun x => if Move.isOracle x then d else 17920 * d + g) 0 (d + d) := by
  refine ⟨fun _ => trivial, ?_, fun _ _ => costs_map (paid_digest ..)⟩
  rintro (z | ⟨i, r, x⟩ | i | ⟨_, x⟩) ⟨c, u⟩
  · exact costs_map (paid_answer C ..)
  · exact costs_ite (fun _ => costs_map (costs_elim trivial fun _ => paid_act C ..)) trivial
  · trivial
  · exact x.elim
theorem counted : Counted := fun _ F Z C A qH M h x => by
  have run (d g : ℕ) := costs_run (pays_toGraupel (F := F) (Z := Z) C (d := d) (g := g))
    (fun i => costs_two (h i).1 (h i).2) x
  exact ⟨((run 1 0).mono (by omega)).calls fun y => by cases Move.isOracle y <;> simp,
    ((run 0 1).mono (by omega)).calls fun y => by cases Move.isOracle y <;> simp⟩
end Graupel.Turns.Crew
