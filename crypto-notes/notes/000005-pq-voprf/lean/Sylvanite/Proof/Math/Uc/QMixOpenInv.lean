import Sylvanite.Spec.Uc.QMixEngine
import Sylvanite.Proof.Math.Uc.QMixWorld
import Sylvanite.Proof.Math.Quantum.OpenDefs
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Uc.QMixPass
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-! What the calls of the open engine keep and return. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Wrap
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] (K : Kit S O)

theorem ends_sim {X Y σ α : Type} {RX : X → Type} {RY : Y → Type} {P : α → Prop} {c : Comp X RX α}
    (h : c.Ends P) (k : ∀ x, σ → Comp Y RY (RX x × σ)) (s) : (c.sim k s).Ends fun o => P o.1 := by
  induction h generalizing s with
  | pure a h => exact .pure _ h
  | query q f _ ih => exact .bind' _ fun o => ih _ _
  | sample p f _ ih => exact .sample _ _ fun b => ih b s

theorem ends_sub {X Y α : Type} {RX : X → Type} {RY : Y → Type} {P : α → Prop} {c : Comp X RX α}
    (h : c.Ends P) (g : ∀ x, Comp Y RY (RX x)) : (c.subst g).Ends P := by
  induction h with
  | pure a h => exact .pure _ h
  | query q k _ ih => exact .bind' _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem ends_on {X α : Type} {RX : X → Type} {P : α → Prop} {c : Comp X RX α} (h : c.Ends P) (ok) :
    c.EndsOn ok P := by
  induction h with
  | pure a h => exact .pure _ h
  | query q k _ ih => exact .query _ _ fun r _ => ih r
  | sample p k _ ih => exact .sample _ _ fun b _ => ih b

/-- The references that the core's clients have validated. -/
def Core.val (s : Core S) : List Bytes := s.clients.valid.map Prod.fst

/-- How a call changes them. -/
def ValGrows : ∀ q : SimQ, Core S → q.Ans Leak × Core S → Prop
  | .load (.full _ (some r)), s, o => o.2.val ⊆ r :: s.val
  | .load (.full _ none), _, _ => True
  | .load (.short _ r), s, o => o.2.val = s.val ∧ (o.1.2.isSome → r ∈ s.val)
  | _, s, o => o.2.val = s.val

variable {M : Model Q R}
  (hp : ∀ pk r, (S.validate pk (some r)).Ends fun o => ∀ ck ∈ o.2, S.cref ck = r)
include hp

theorem core_grows (q : SimQ) (s : Core S) : (core (M := M) K q s).Ends (ValGrows q s) := by
  cases q
  case load l =>
    refine Ends.bind (ends_sub (ends_sub (P := fun o => ValGrows (.load l) s (o.1, { s with clients := o.2 })) ?_ _) _)
      fun _ h => .pure _ h
    rcases l with ⟨pk, _ | r⟩ | ⟨sh, r⟩
    · exact .triv _
    · refine (hp pk r).bind fun o ho => .pure _ fun x hx => ?_
      simp only [Core.val, List.map_append, List.mem_append, List.map_map, List.mem_map, Option.mem_toList] at hx
      rcases hx with hx | ⟨k, hk, rfl⟩
      · exact .tail _ (List.mem_map.2 hx)
      · exact ho k hk ▸ .head _
    · simp only [Scheme.clients]; split_ifs with e
      · exact .bind' _ fun _ => .pure _ ⟨rfl, fun _ => e⟩
      · exact .pure _ ⟨rfl, nofun⟩
  all_goals
    dsimp only [core]
    repeat' first
      | exact .pure _ rfl
      | exact .pure _ (by rename_i o; obtain ⟨_, _ | _⟩ := o <;> rfl)
      | refine .bind' _ fun _ => ?_
      | split

theorem callOn_grows {W : World Q R O} {ι : Type} (eng) (q : SimQ) (s : Core S × ι × Purse O) :
    (callOn (M := M) (W := W) K eng q s).Ends fun o => ValGrows q s.1 (o.1, o.2.1) := by
  have h : ∀ q, (coreOn (M := M) (W := W) K eng q s).Ends fun o => ValGrows q s.1 (o.1, o.2.1) := fun q =>
    (ends_sim (core_grows K hp q s.1) _ _).bind fun _ h => .pure _ h
  cases q
  case permit => exact .bind' _ fun _ => .pure _ rfl
  case verdict => exact .bind' _ fun _ => .pure _ rfl
  case finish j resp =>
    refine (h _).bind fun o ho => ?_
    dsimp only; split
    · exact .bind' _ fun _ => .pure _ ho
    · exact .pure _ ho
  all_goals exact h _

end Sylvanite.Final.Uc.Wrap

namespace Sylvanite.Final.Uc.Wrap
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O Leak Q' C : Type} {R : Q → Type} {R' : Q' → Type} {RC : C → Type} {S : Scheme Q R Leak}
  [Fintype O] [Nonempty O] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] (K : Kit S O) {M : Reg Q} (X : Final.QSim R R' M Leak)
  (blank : O)

/-- Classical calls of the two oracles are answered by `G`. -/
def okO (G : ∀ q, RT R R' q) : ∀ x : Op (Wide (RT R R') R O) (openReg X) ⊕ (((Q ⊕ Q') ⊕ C) ⊕ YQ Q),
    SumR OpR (SumR (RE R R' RC) (YR R O)) x → Prop
  | .inr (.inl (.inl q)), r => r = G q
  | _, _ => True

/-- Counts the further calls. -/
def wC : Op (Wide (RT R R') R O) (openReg X) ⊕ (((Q ⊕ Q') ⊕ C) ⊕ YQ Q) → ℕ
  | .inr (.inl (.inr _)) => 1
  | _ => 0

theorem run_on {α} (G) {c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)} {s} {P}
    (h : (c s.1).EndsOn (under fun q => G (.inr q)) P) :
    ((openRun RC K X blank c s).subst (openRegroup RC K X blank)).EndsOn (okO X G) fun o => P (o.1, o.2.1) := by
  unfold openRun
  rw [subst_map]
  refine .map ?_
  generalize s.2 = b, X.corrupt s.1 = cs
  generalize c s.1 = c at h
  induction h generalizing b with
  | pure a h => exact .pure _ h
  | sample p k _ ih => exact .sample _ _ fun x hx => ih x hx b
  | query x k _ ih =>
    rw [sim_query, subst_bind]
    rcases x with (I | q) | q | p
    case inr.inl => exact .query _ _ fun r e => ih r e b
    all_goals exact (EndsOn.triv _ _).bind fun o _ => ih _ trivial _

theorem quiet_closed : Closed (WO RC K X blank) fun c => (c.subst (openRegroup RC K X blank)).Cost (wC X) 0 where
  pure _ := .pure ..
  bind h h' := by rw [subst_bind]; exact Cost.bind (n := 0) (m := 0) h h'
  sample p _ h := .sample _ _ _ h
  read _ := .query _ _ 0 fun _ => .pure ..

theorem run_quiet {α} (c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)) (s) :
    ((openRun RC K X blank c s).subst (openRegroup RC K X blank)).Cost (wC X) 0 := by
  have hP := quiet_closed (RC := RC) K X blank
  refine hP.map (hP.sim (w := fun _ => 0) (fun y b _ => ?_) (Cost.zero _) _) _
  rcases y with (I | q) | q | p
  any_goals exact hP.map (.query _ _ 0 fun _ => .pure ..) _
  dsimp only [openOp]; unfold purchase; dsimp only
  repeat' first
    | exact hP.map (hP.read _) _
    | exact hP.pure _
    | exact hP.map (.query _ _ 0 fun _ => .pure ..) _
    | split

variable (fgn : List Bytes → Q → Bool) (ld : Bytes → C)

theorem opened_quiet : (∀ s, ((opened RC K X blank fgn ld).wake s).Cost (wC X) 0) ∧
    (∀ q s, ((opened RC K X blank fgn ld).query q s).Cost (wC X) 0) ∧
    (∀ x s, ((opened RC K X blank fgn ld).call (.inl x) s).Cost (wC X) 0) := by
  have hP := quiet_closed (RC := RC) K X blank
  have r := fun {α} => run_quiet (RC := RC) K X blank (α := α)
  refine ⟨fun s => hP.map (hP.map (r _ _) _) _, fun q s => hP.bind (hP.map (r _ _) _) fun t =>
    hP.bind (.query _ _ 0 fun _ => .pure ..) fun _ => hP.map (r _ _) _, ?_⟩
  rintro (q | q) s
  · change ((openCall RC K X blank fgn ld _ s).subst _).Cost _ _
    dsimp only [openCall]; split
    exacts [hP.map (.query _ _ 0 fun _ => .pure ..) _, hP.map (r _ _) _]
  · exact hP.map (hP.callOn K (fun _ _ => r _ _) (fun _ _ _ => r _ _) _ _) _

/-- Operations and hash calls keep the names and the core. -/
theorem opened_keeps (s) : ((opened RC K X blank fgn ld).wake s).Ends (fun t => t.1 = s.1 ∧ t.2.1 = s.2.1) ∧
    (∀ q, ((opened RC K X blank fgn ld).query q s).Ends fun t => t.1 = s.1 ∧ t.2.1 = s.2.1) ∧
    ∀ b, ((opened RC K X blank fgn ld).call (.inl (.inl b)) s).Ends fun o => o.2.1 = s.1 ∧ o.2.2.1 = s.2.1 := by
  refine ⟨ends_sub (.bind' _ fun _ => .pure _ ⟨rfl, rfl⟩) _, fun q => ends_sub (.bind' _ fun _ =>
    .bind' _ fun _ => .bind' _ fun _ => .pure _ ⟨rfl, rfl⟩) _, fun b => ends_sub ?_ _⟩
  dsimp only [openCall]; split <;> exact .bind' _ fun _ => .pure _ ⟨rfl, rfl⟩

theorem opened_grows (hp : ∀ pk r, (S.validate pk (some r)).Ends fun o => ∀ ck ∈ o.2, S.cref ck = r) (q s) :
    ((opened RC K X blank fgn ld).call (.inl (.inr q)) s).Ends fun o =>
      o.2.1 = s.1 ∧ ValGrows q s.2.1 (o.1, o.2.2.1) :=
  ends_sub ((callOn_grows K hp _ q s.2).bind fun _ h => .pure _ ⟨rfl, h⟩) _

theorem opened_key (G src s) {P}
    (h : (X.call (.inr (.key src)) s.2.2.1).EndsOn (under fun q => G (.inr q)) P) :
    ((opened RC K X blank fgn ld).call (.inl (.inr (.key src))) s).EndsOn (okO X G) fun o =>
      P (o.1, o.2.2.2.1) := by
  have := run_on (RC := RC) K X blank G (c := X.call (.inr (.key src))) (s := s.2.2) h
  change ((_ <$> (_ <$> ((_ <$> low _ : Comp _ _ _).sim _ _))).subst _).EndsOn _ _
  simp only [sim_map, low, call, sim_ask, lowOn]
  erw [subst_map, subst_map, subst_map, subst_map]
  exact .map (.map (.map (.map this)))

end Sylvanite.Final.Uc.Wrap
