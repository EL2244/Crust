import Gyre.Async.Proof.Keys.LevelCount
import Gyre.Async.Quantum.Proof.Attackers.Stock
import Gyre.Async.Quantum.Proof.Attackers.StockCost
import Gyre.Async.Statement.Game.Strong
open Gyre.Async.Arith Gyre.Async.Circuit Common Common.Coin Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical Common
open Gyre.Async.Arith.Top (opHash)
open Gyre.Async.Game.Level (noHash_prepare finish_calls)
variable {G β : Type} {RG : G → Type}
attribute [local irreducible] prepare finish
set_option maxRecDepth 8000
local notation "any" => fun _ => True

def passing (hash : Bytes → Common.Prog G RG Common.Out) (b : Bool) : (x : Ask) → Common.Prog G RG x.Reply
  | .hash y => halting hash b y
  | .omega _ | .tee _ | .commit .. => pure 0
  | .step .. | .message .. => pure []
abbrev isK : Ask → Bool := (· matches .hash _)
def Light (g : Many) (j : ℕ) : Prop := (∀ κ i, ((g.st κ).attempts i).Calls opHash 2) ∧ g.order.length ≤ j

theorem costs_get (g : Many) (κ : ℕ) : Costs (g.get κ) 0 fun r => r.2.st = g.st ∧ r.2.order = g.order := by
  unfold Many.get
  split
  · exact Costs.pure ⟨rfl, rfl⟩
  · exact (costs_box _ _ _).step le_rfl fun _ => (costs_box _ _ _).step le_rfl fun _ => (Costs.unif _).step le_rfl fun _ =>
      Costs.pure ⟨rfl, rfl⟩
theorem costs_hash (s : St) (x : Bytes) : Costs (s.hash x) 1 any := by
  unfold St.hash
  cases s.set x with
  | none => exact Costs.call x
  | some o => exact Costs.pure trivial
theorem costs_stStep {s : St} (hs : ∀ i, (s.attempts i).Calls opHash 2) (i : ℕ) :
    Costs (s.step i) 2 fun r => ∀ i, (r.2.attempts i).Calls opHash 2 :=
  Costs.map.2 ((costs_next _ (costs_hash s) _ 2 (hs i)).mono le_rfl fun ⟨_, _⟩ h => calls_update hs i h)
theorem Light.put {g : Many} {j : ℕ} (h : Light g j) (κ : ℕ) {s : St} (hs : ∀ i, (s.attempts i).Calls opHash 2) :
    Light { g with st := Function.update g.st κ s } j := ⟨fun κ' i => by
  rcases eq_or_ne κ' κ with rfl | e
  · simpa using hs i
  · simpa [Function.update_of_ne e] using h.1 κ' i, h.2⟩
theorem Light.succ {g : Many} {j : ℕ} (h : Light g j) : Light g (j + 1) := ⟨h.1, h.2.trans (Nat.le_succ j)⟩
theorem light_init : Light .init 0 := ⟨fun _ _ => trivial, le_rfl⟩
theorem costs_many {out : (x : Arith.Call) → Coin.Prog G RG x.Reply} (ho : ∀ x, Costs (out x) 1 any) (u : Public) {mix : Mix}
    (hm : ∀ k p, mix k = some p → Costs p 0 any) (outer) (x : Ask) {g : Many} {j : ℕ} (h : Light g j) :
    Costs (many out u mix outer x g) 4 fun r => Light r.2 (j + 1) := by
  have lift' {α : Type} {p : Coin.P α} {n P} (v : Costs p n P) : Costs (Game.lift out p) n P := v.through fun x => ho (.hash x)
  cases x with
  | hash x => exact Costs.map.2 ((ho _).mono (by omega) fun _ _ => h.succ)
  | commit κ c l v =>
    simp only [many]
    split
    · exact Costs.map.2 ((Costs.unif _).mono (by omega) fun _ _ => h.succ)
    · next p e => exact lift' ((hm _ p e).step (by omega) fun _ => ((costs_get _ κ).bind (m := 0) fun r hr =>
        Costs.pure ⟨hr.1 ▸ h.1, hr.2 ▸ h.succ.2⟩).le (by omega))
  | omega κ =>
    have h' : Light (if κ ∉ g.order then { g with order := g.order ++ [κ] } else g) (j + 1) := by
      split
      · exact ⟨h.1, by simpa using h.2⟩
      · exact h.succ
    simp only [many]
    generalize (if κ ∉ g.order then { g with order := g.order ++ [κ] } else g) = g' at h' ⊢
    split
    · exact Costs.pure h'
    · refine lift' (((costs_get _ κ).bind (m := 0) fun r hr => Costs.pure ?_).le (by omega))
      have hr' : Light r.2 (j + 1) := ⟨hr.1 ▸ h'.1, hr.2 ▸ h'.2⟩
      dsimp only
      split
      · exact hr'.put κ fun _ => Calls.mono (noHash_prepare _) (Nat.zero_le _)
      · exact hr'
  | tee κ => exact Costs.pure h.succ
  | step κ i =>
    refine costs_ite (Costs.map.2 ((ho _).mono (by omega) fun _ _ => h.succ)) (lift' (Costs.le (n := 2 + 0) ?_ (by omega)))
    exact (costs_stStep (h.1 κ) i).bind fun ⟨_, _⟩ hs => Costs.pure (h.succ.put κ hs)
  | message κ i m =>
    refine costs_ite (Costs.map.2 ((ho _).mono (by omega) fun _ _ => h.succ)) ?_
    cases g.known κ with
    | none => exact Costs.pure h.succ
    | some b =>
      refine lift' ((Costs.call _).step (by omega) fun _ => Costs.bind (n := 3) (m := 0)
        (P := fun r : List Fq × St => ∀ i, (r.2.attempts i).Calls opHash 2) ?_ fun ⟨_, _⟩ hs => Costs.pure (h.succ.put κ hs))
      unfold Arith.respond
      dsimp only
      split
      · exact (costs_hash _ _).step (by omega) fun _ =>
          costs_stStep (s := ⟨_, _, _⟩) (calls_update (h.1 κ) i (finish_calls _ _ _ _ _)) i
      · exact Costs.pure (h.1 κ)

variable (Ex : Game.Rho → Arith.Mat) {hash : Bytes → Common.Prog G RG Common.Out} {f c l l' : ℕ}
attribute [local irreducible] many
theorem once_routed (i : ℕ) (u : In) :
    RunsOnce isK (passing hashC) 0 4 0 0 fun 𝒮 : User => routed Ex 𝒮 i u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  unfold routed
  refine (RunsOnce.first (Costs.unif _) fun B => RunsOnce.first (Costs.unif _) fun h => RunsOnce.first (Costs.unif _) fun ω =>
    RunsOnce.serve (c := 4) (l := 0) (l' := 0) _ (fun r => pure r.1) _ _ Light ?_ light_init
      (fun x _ _ _ h => costs_many Costs.call _ (fun _ _ e => by cases e) _ x h) (fun _ _ => Light.succ) fun _ _ _ _ => Costs.pure trivial).mono
    le_rfl le_rfl le_rfl le_rfl
  rintro (x | _ | _ | _ | _ | _) s h <;> first | (unfold many; rfl) | cases h
theorem once_toHide {test : Test} (ht : ∀ ks y, Costs (test Coin.call ks y) (l + l' * ks.length) any) (j B y) :
    RunsOnce isK (passing hashP) 0 4 l l' fun 𝒮 : User => toHide Ex 𝒮 test j B y := by
  unfold toHide world
  refine (RunsOnce.first (Costs.unif _) fun h => RunsOnce.serve (c := 4) (l := l) (l' := l') _ _ _ _ Light ?_
    light_init (fun x _ _ _ h => costs_many ?_ _ ?_ _ x h) (fun _ _ => Light.succ) fun a g k h =>
      (ht _ a).le (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((List.length_filterMap_le _ _).trans h.2)) _)).mono
    le_rfl le_rfl le_rfl le_rfl
  · rintro (x | _ | _ | _ | _ | _) s h <;> first | (unfold many; rfl) | cases h
  · rintro (x | _ | _); exacts [Costs.call x, Costs.pure trivial, Costs.pure trivial]
  · intro k p e
    split at e
    · cases e
    · cases e
      exact costs_ite (Costs.pure trivial) (Costs.map.2 (Costs.unif _))
theorem costs_forged (ks y) : Costs (forged Coin.call ks y) (0 + 4 * ks.length) any := by
  unfold forged
  induction ks with
  | nil => exact Costs.pure trivial
  | cons k ks ih =>
    exact ((costs_verify' _ Costs.call _ _ _ _).bind fun _ _ => ih.bind (m := 0) fun _ _ => Costs.pure trivial).le
      (by simp only [List.length_cons]; omega)
theorem costs_marked (ks y) : Costs (Strong.marked Coin.call ks y) (0 + 0 * ks.length) any := Costs.pure trivial
theorem plain_passing {a : G → Bool} (hh : ∀ y, Law.Plain a (hash y) 1) (b : Bool) (x : Ask) (hx : isK x) :
    Law.Plain a (passing hash b x) 1 := by
  rcases x with x | _ | _ | _ | _ | _ <;> first | (cases b; exacts [hh x, trivial]) | trivial
theorem hide_forged (j B y) : RunsOnce isK (passing hashP) 0 4 0 4 fun 𝒮 : User => toHide Ex 𝒮 forged j B y :=
  once_toHide Ex costs_forged j B y
theorem hide_marked (j B y) : RunsOnce isK (passing hashP) 0 4 0 0 fun 𝒮 : User => toHide Ex 𝒮 Strong.marked j B y :=
  once_toHide Ex costs_marked j B y
end Gyre.Async.Quantum
