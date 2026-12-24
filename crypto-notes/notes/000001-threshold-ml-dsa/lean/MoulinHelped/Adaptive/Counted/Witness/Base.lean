import MoulinHelped.Adaptive.Counted.Witness.Spec
import MoulinHelped.Adaptive.Witness.Won
/-! # Steps whose messages are short, and scripts behind the front -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Front
variable {G : Setup} {O Q α β : Type} {R : Q → Type}

/-- Each message fits the task t where the party's state meets ok, each service asked meets pre, and each result meets post, where
services answer within ans. -/
def Fine (t : Task G) (ok : O → Prop) (pre : Q → Prop) (ans : ∀ x, R x → Prop) (post : β → Prop) : PartySteps G O Q R β → Prop
  | .done b => post b | .fail => True
  | .send m k => (∀ o, ok o → Said t (.sent (m.body o))) ∧ Stepped m.step ∧ ∀ r l, Fine t ok pre ans post (k r l)
  | .ask x k => pre x ∧ ∀ y, ans x y → Fine t ok pre ans post (k y)
variable {t : Task G} {ok : O → Prop} {pre : Q → Prop} {ans : ∀ x, R x → Prop} {P : α → Prop} {P' : β → Prop}
theorem Fine.bind {f : α → PartySteps G O Q R β} (hf : ∀ a, P a → Fine t ok pre ans P' (f a)) :
    ∀ {p : PartySteps G O Q R α}, Fine t ok pre ans P p → Fine t ok pre ans P' (p >>= f)
  | .done a, h => hf a h
  | .fail, _ => trivial
  | .send _ _, h => ⟨h.1, h.2.1, fun r l => Fine.bind hf (h.2.2 r l)⟩
  | .ask _ _, h => ⟨h.1, fun y hy => Fine.bind hf (h.2 y hy)⟩
/-- The outputs are short, and 0 under the names that a fall does not list. -/
def Outs (o : OutputShares) : Prop := ∀ x, Short (o x) ∧ (x ∉ outputs → o x = 0)
/-- Steps before the commit point, at any state of the party. -/
abbrev FinePre (t : Task G) (post : β → Prop) (p : PreCommit G β) : Prop := Fine t (fun _ => True) (fun _ => True) (fun _ _ => True) post p
def Result (κ : PrepResult G) : Prop := ∀ j o, Outs (κ.out j o)
/-- A stored share is short and its key has numbers under N. A message has at most B bits. -/
def Asks (N B : ℕ) : Ask → Prop
  | .store key share => (∀ o, Short (share o)) ∧ key.runNo < N ∧ key.keyNo < N | .spend _ _ m => (code m).size ≤ B | _ => True
def Served : (x : Ask) → x.Ans → Prop | .offsets .., y => Past 32 none y | _, _ => True
/-- Steps after the commit point. -/
abbrev FinePost (t : Task G) (N B : ℕ) (post : β → Prop) (p : PostCommit G β) : Prop := Fine t Outs (Asks N B) Served post p

theorem front_script (o : Win) (xs : List (Call G)) :
    (front G Win).run (fun _ => script o xs) = fun _ => Adaptive.Witness.script o (xs.map Call.act) := by
  have go : ∀ (xs : List (Call G)) b T, Prod.fst <$> ((script o xs).serve (front G Win).host b >>= fun r => (front G Win).last r.1 r.2).serve
      (Common.keeps (front G Win).ν) T = Adaptive.Witness.script o (xs.map Call.act) := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons x xs ih => exact fun b T => congrArg (Prog.ask x.act) (funext fun y => ih _ T)
  exact funext fun _ => go xs _ _
end MoulinHelped.Adaptive.Counted.Witness
