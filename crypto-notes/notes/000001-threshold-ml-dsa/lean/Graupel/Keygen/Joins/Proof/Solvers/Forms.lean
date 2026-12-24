import Graupel.Keygen.Joins.Proof.Solvers.Layers
import Graupel.Turns.Whole.Proof.CostsSteps
/-! # The calls of Graupel, of form 0 and of tokens as later games -/
noncomputable section
namespace Graupel.Keygen.Joins.Paths
open Classical Function Common Common.Threshold Turns
open Links.Counts (Full Weighs full_step)
open Graupel.Proof.Whole (costs_call costs_map costs_add costs_le costs_ite costs_elim costs_each costs_via)
variable {E : Evaluator} {β : Type} {n : ℕ}

theorem checked {Q : Type} {R : Q → Type} {hash : Bytes → Prog Q R Out} (h : ∀ x, All (hash x) 1) (pk msg σ) :
    All (accepts hash 55 pk msg σ) 4 := Prog.Calls.accepts h 55 pk msg σ
theorem short {H : Type} (n) (a : H × Bytes × List Sig) : (first n a).2.2.length ≤ n := List.length_take_le ..
theorem raised {O Ask : Type} {RO : O → Type} {Ans : Ask → Type} {p : Prog O RO β} (h : All p n) : All (onOracles (Ans := Ans) p) n :=
  h.via fun _ => one _
theorem elim {Q γ : Type} {R : Q → Type} {x : Option γ} {a : β} {f : γ → Prog Q R β} (h : ∀ y, All (f y) n) : All (x.elim (pure a) f) n := by
  cases x; exacts [trivial, h _]

/-! ## Graupel -/
theorem plain_step (F : Primitives E) (T N i r x c s) : All ((scheme F T N).step i r x c s) 8960 := by
  refine raised (elim fun y => (coded (full_step ..) (rated_step (d := 1) (e := 0) ..) fun y => ?_).map)
  cases y; exacts [one _, trivial, trivial]
theorem plain_cheap (F : Primitives E) (T N C) : Cheap (plain F T N C) (some 4) :=
  ⟨Empty.elim, fun _ => one _, nofun, plain_step F T N, by
    rintro _ ⟨⟩ l a g
    show All (Release.goal F T N l a g) 4
    unfold Release.goal
    exact forged_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) ..⟩
theorem lists_cheap (F : Primitives E) (T N C form n) : Cheap (lists F T N C form n) (listed n form) :=
  ⟨Empty.elim, fun _ => one _, nofun, plain_step F T N, by
    cases form <;> rintro _ ⟨⟩ _ _ _
    exact more_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) _ _ _ (short ..)⟩

/-! ## Form 0 -/
theorem crew_full (Z : Crew.Sizes) (s : State E) (r x) : Full (Crew.step Z s r x) := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  pick_goal 3; · exact Full.map (Full.via (full_step ..) fun _ _ => trivial)
  all_goals
    unfold Crew.step Crew.maskKeys Crew.among Crew.gateValue Crew.approvalValue Crew.old digest shake oracle Graupel.hash
    dsimp only
    repeat' first
      | with_reducible first
        | exact .pure _ | exact .call _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_ | refine .map ?_
        | refine .each fun _ => ?_ | refine .elim ?_ fun _ => ?_ | refine .via ?_ fun _ => ?_
      | split
/-- A call of an oracle weighs 1, and all other calls are free. -/
def crewRate : Call E ⊕ Crew.Extra → ℕ | .inl x => callRate 1 0 x | .inr (.mask _) => 1 | .inr (.approval ..) => 0
theorem crew_rate (Z : Crew.Sizes) (s : State E) (r x) : Weighs crewRate (Crew.step Z s r x) 8960 := by
  have old {β : Type} {p : Code E β} {n} (h : Rated 1 0 p n) : Weighs crewRate (Crew.old p) n := costs_via (fun _ => costs_call _ le_rfl) h
  have among (D) {f : Party → Crew.Code E Key} (h : ∀ j, Weighs crewRate (f j) 0) : Weighs crewRate (Crew.among D f) 0 :=
    costs_each (n := 0) fun _ => costs_ite (fun _ => costs_map (h _)) trivial
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [Crew.step]; split
    swap; · trivial
    refine costs_ite (fun _ => costs_le (old (rated_digest ..)) (m := 56) (fun _ => costs_le (old (rated_hash _)) (m := 56) (fun _ =>
      costs_le (n := 0) (m := 56) ?_ (fun _ => costs_le (among _ fun _ => costs_call _ le_rfl) (m := 56) (fun _ => ?_) le_rfl) le_rfl) le_rfl)
      (by norm_num)) trivial
    · exact costs_add (n := 0) (m := 0) (among _ fun _ => costs_call _ le_rfl) fun _ => costs_map (among _ fun _ => costs_call _ le_rfl)
    · exact costs_add (m := 0) (costs_each (n := 1) fun _ => costs_elim trivial fun _ => costs_map (costs_call _ le_rfl)) fun _ => trivial
  · exact costs_ite (fun _ => costs_le (old (rated_digest ..)) (m := 0) (fun _ => costs_map (among _ fun _ => costs_call _ le_rfl))
      (by norm_num)) trivial
  · exact costs_map (old (rated_step ..))
theorem crew_step (F : Crew.Primitives E) (Z i r x c s) : All ((Crew.scheme F Z).step i r x c s) 8960 := by
  refine raised (elim fun y => (coded (crew_full ..) (crew_rate ..) fun y => ?_).map)
  rcases y with (_ | _ | _) | _ | _
  exacts [(one _).via fun _ => one _, trivial, trivial, one _, trivial]
theorem crews_cheap (F : Crew.Primitives E) (Z C) : Cheap (crews C F Z) (some 4) :=
  ⟨Empty.elim, fun _ => one _, fun _ => one _, crew_step F Z, by
    rintro _ ⟨⟩ _ _ _; exact forged_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) ..⟩
theorem crewLists_cheap (F : Crew.Primitives E) (Z C form n) : Cheap (crewLists C F Z form n) (listed n form) :=
  ⟨Empty.elim, fun _ => one _, fun _ => one _, crew_step F Z, by
    cases form <;> rintro _ ⟨⟩ _ _ _
    exact more_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) _ _ _ (short ..)⟩

/-! ## Tokens -/
theorem token_full (Z : Turns.Whole.Sizes) (s : Turns.Whole.State E) (r x) : Full (Turns.Whole.step Z s r x) := by
  unfold Turns.Whole.step Turns.Whole.commitW Turns.Whole.shareLock Turns.Whole.shareResponse Turns.Whole.padResponse Turns.Whole.maskKeys
    Turns.Whole.among Turns.Whole.gateValue Turns.Whole.approvalValue Turns.Whole.new Turns.Whole.old shareValue pickChallenge openAll forEach
    digest shake Graupel.pad coins oracle Graupel.hash
  dsimp only
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .call _ | exact .unif | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_ | refine .map ?_
      | refine .each fun _ => ?_ | refine .elim ?_ fun _ => ?_ | refine .mapM (fun _ => ?_) _ | refine .via ?_ fun _ => ?_
    | split
theorem token_step (F : Turns.Whole.Primitives E) (Z i r x c s) : All ((Turns.Whole.scheme F Z).step i r x c s) 8960 := by
  refine raised (elim fun y => (coded (token_full ..) (Turns.Whole.Priced.rate_step (d := 1) (e := 0) (a := 0) ..) fun y => ?_).map)
  rcases y with (_ | _ | _) | _ | _ | _ | _
  exacts [one _, trivial, trivial, one _, trivial, trivial, trivial]
theorem tokens_cheap (F : Turns.Whole.Primitives E) (Z C) : Cheap (tokens C F Z (Turns.Whole.Pass.goal F Z) id) (some 4) :=
  ⟨Empty.elim, fun _ => one _, fun _ => one _, token_step F Z, by
    rintro _ ⟨⟩ l a g
    show All (Turns.Whole.Pass.goal F Z l a g) 4
    unfold Turns.Whole.Pass.goal
    exact forged_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) ..⟩
theorem tokenLists_cheap (F : Turns.Whole.Primitives E) (Z C) (form : Keys.Strong.Form) (n) :
    Cheap (tokens C F Z (form.goal F Z) (first n)) (listed n form) :=
  ⟨Empty.elim, fun _ => one _, fun _ => one _, token_step F Z, by
    cases form <;> rintro _ ⟨⟩ _ _ _
    exact more_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) _ _ _ (short ..)⟩
theorem _root_.Graupel.Keygen.Joins.light : Light := fun _ _ _ _ _ =>
  ⟨fun _ => ⟨(plain_cheap ..).light _ _ _ _, ((plain_cheap ..).held _).light _ _ _ _, fun _ _ => ⟨(lists_cheap ..).light _ _ _ _, ((lists_cheap ..).held _).light _ _ _ _⟩⟩,
    fun _ _ => ⟨(crews_cheap ..).light _ _ _ _, ((crews_cheap ..).held _).light _ _ _ _,
      fun _ _ => ⟨(crewLists_cheap ..).light _ _ _ _, ((crewLists_cheap ..).held _).light _ _ _ _⟩⟩,
    fun _ _ => ⟨(tokens_cheap ..).light _ _ _ _, fun _ _ => (tokenLists_cheap ..).light _ _ _ _⟩⟩
end Graupel.Keygen.Joins.Paths
