import Block.Requests.Joined.Statement
import Block.Joined.Proof.Game.Counts
/-! # The calls of the reduction -/
noncomputable section
namespace Block.Listed
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol' forgery' unlist)
open Common Common.Threshold Moulin Classical Function
open MoulinUnaided.Joined (serve_calls via_calls Cnt)
open Moulin.Engine (family below)
open MoulinBlock.Engine (Rules Crs Face Mid Top Mode World advance inTop trapdoor crs hybrid simulator inIdeal)
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} (a b : Bool)
/-- Calls of oracles get the mark `a` and other moves of the scheme the mark `b`. -/
def onScheme (x : Move (lists Q)) : Bool := bif x.isOracle then a else b
/-- The calls of the ideal game that may lead to such a move. -/
def onIdeal : (face Q Z C R).Q → Bool | .inl x => onScheme a b x | .inr (_, .toss ..) => false | .inr (_, .final ..) => b
/-- The moves past the rules around the engine that may lead to such a call. -/
def onPlay : Play Q Z C R → Bool | .base (.inl x) => onScheme a b x | .reply .. | .pass .. => b | _ => false
attribute [local irreducible] crs trapdoor MoulinBlock.Engine.answer layout names
theorem admit_calls (x : Play Q Z C R) (n : ℕ) :
    Law.Calls (onPlay a b) (admit Q x n) (bif isOracle Q x then a else b).toNat := by
  have one (y : Play Q Z C R) {γ : Type} (f : y.Reply → γ) {k : ℕ} (h : (onPlay a b y).toNat ≤ k) :
      Law.Calls (onPlay a b) (f <$> (call y : Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply _)) k := ⟨h, fun _ => trivial⟩
  rcases x with (x | x) | ⟨j, ⟨_ | _ | _⟩⟩ | _ | _ | _ | _ | _
  · rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact one _ _ le_rfl | trivial
  · exact one _ _ (Nat.zero_le _)
  · exact one _ _ (Nat.zero_le _)
  · refine ⟨Nat.zero_le _, fun l => ⟨le_rfl, fun r => ?_⟩⟩
    show Law.Calls _ (ite _ _ _) _
    split_ifs
    exacts [one _ _ (Nat.zero_le _), trivial]
  · exact one _ _ (Nat.zero_le _)
  · exact one _ _ (Nat.zero_le _)
  · exact one _ _ (Nat.zero_le _)
  · exact ⟨Nat.zero_le _, fun l => one _ _ le_rfl⟩
  · refine ⟨Nat.zero_le _, fun l => ?_⟩
    show Law.Calls _ (ite _ _ _) _
    split_ifs
    exacts [one _ _ le_rfl, trivial, one _ _ le_rfl]
  · exact one _ _ (Nat.zero_le _)
theorem ideal_calls {β : Type} {q : Mid (face Q Z C R) β} {m}
    (h : Cnt (fun | .base y => onIdeal a b y | _ => false) q m) : Law.Calls (onBelow (onIdeal a b)) (inIdeal q) m :=
  via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
theorem simulator_calls (n : ℕ) (x : Play Q Z C R) (t) {k : ℕ} (hk : (∀ c r h o, x ≠ .reply c r h o) → (onPlay a b x).toNat ≤ k) :
    Law.Calls (onBelow (onIdeal a b)) ((simulator (α := Forgery τ') (rules n)).host x t) k :=
  ideal_calls a b (.map _ (cnt_answer (F := face Q Z C R) (e := fun | .base y => onIdeal a b y | _ => false) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => rfl) _ _ _ _ _ _ x
    (fun _ _ h _ _ _ => by subst h; exact ⟨hk nofun, fun _ => trivial⟩)
    (fun y h o => by subst h; cases y; exacts [hk nofun, nomatch o]) _))
theorem tossing_calls (n : ℕ) (x : Play Q Z C R) (t) :
    Law.Calls (onBelow (onIdeal a b)) ((tossing Q n).host x t) (onPlay a b x).toNat := by
  cases x with
  | reply c r h o =>
    refine Hop.calls_le (n := 0) (m := b.toNat) (simulator_calls a b n _ t fun h => absurd rfl (h _ _ _ _)) (fun y => ?_) (by simp [onPlay])
    exact calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
  | _ => exact simulator_calls a b n _ t fun _ => le_rfl
theorem translator_calls (x : (face Q Z C R).Q) (w) : Law.Calls (onScheme a b) (translator Q Z C R x w) (onIdeal a b x).toNat := by
  rcases x with x | ⟨_ | v, _ | _⟩
  · have : Law.Calls (onScheme a b) ((fun r => (patch Q w.1 x r, w.1, w.2.1, heard Q w.2.2 x r)) <$>
      (call x : Prog (Move (lists Q)) Move.Reply _)) (onScheme a b x).toNat := ⟨le_rfl, fun _ => trivial⟩
    cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
  · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · exact calls_ite (calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial) trivial
theorem reduce_calls {A : Attacker Q Z C R} {k} (hA : ∀ i, Law.Calls (fun x => bif isOracle Q x then a else b) (A i) k) (n i) :
    Law.Calls (onScheme a b) (reduce Q n A i) k := by
  unfold reduce translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (translator_calls a b) (Law.calls_map.2
    (serve_calls (c := onBelow (onIdeal a b)) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal_calls a b ?_) (fun y => ?_) (by omega)
    · exact cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => trivial
    · refine Hop.calls_le (m := 0) (serve_calls (tossing_calls a b n) ?_ _) (fun _ => trivial) le_rfl
      exact Law.calls_map.2 (serve_calls (admit_calls a b) (hA y.1) 0)
attribute [local irreducible] reduce Law.Calls
omit p in
theorem counted : Counted := fun Q Z C R n A k M h1 h2 => by
  have e1 {X : Type} (f : X → Bool) : (fun x => bif f x then true else false) = f := funext fun x => by cases f x <;> rfl
  have e2 {X : Type} (f : X → Bool) : (fun x => bif f x then false else true) = (!f ·) := funext fun x => by cases f x <;> rfl
  exact ⟨fun i => e1 Move.isOracle ▸ reduce_calls true false (by rw [e1]; exact h1) n i,
    fun i => e2 Move.isOracle ▸ reduce_calls false true (by rw [e2]; exact h2) n i⟩
end Block.Listed
