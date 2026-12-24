import Twins.LastStepAnchor
import Twins.MidRunCalls
/-! # The end of the unfolding theorem with the anchor at the last step; the judge. Definitions only. -/
open Classical
noncomputable section
namespace LazyTwins
/-- the log up to and with the first call of x -/
def upto {C V} : Log C V → C → Log C V
  | [], _ => []
  | p :: D, x => if p.1 = x then p :: D else upto D x
namespace Sys
variable {T : Ty} (S : Sys T)
/-- the table W satisfies the circuit of u at its statement -/
def Sat (D : L T) (u : Node T) (W : T.W) : Prop :=
  ∃ x ∈ run (get D) (S.stm S.reg u.id u.rk u.root u.acc), S.valid ⟨u.id, u.rk, x⟩ W
/-- what the theorem says of one object with node z and table W -/
structure FineLast (D : L T) (u : Node T) (W : T.W) (z : T.C) : Prop where
  tab : S.tab D u = some W
  node : S.At D u (S.len u.id) z
  acc : ∃ o ∈ run (get D) (S.ver S.reg u), S.True' u o.2
  valid : ∃ x ∈ run (get D) (S.stm S.reg u.id u.rk u.root u.acc), S.valid ⟨u.id, u.rk, x⟩ W ∧
    ∃ out, S.Holds (get (upto D z)) ⟨u.id, u.rk, x⟩ (S.Lam u.id W) (S.frame u.id W) out
  gates : ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∃ v ∈ get (upto D z) q.1, S.ok q.2 v ∧ ¬ S.trap q.1 v
  words : (S.frame u.id W).root = u.root ∧
    (S.leaf u.id = false → (S.frame u.id W).key = S.reg ∧ (S.frame u.id W).acc = u.acc)
  app : run (get (upto D z)) (S.app u.id W ((S.frame u.id W).kids.map (·.root))) = some u.root
inductive UnfLast (D : L T) : Node T → Prop
  | mk {u W z} : S.FineLast D u W z → (∀ c ∈ (S.frame u.id W).kids, UnfLast D c) → UnfLast D u
/-- At every moment D each accepted object unfolds; below it each object has one node, children have older
nodes, the table depends on the node only and never changes; there are at most size D nodes. -/
def AlwaysLast (acc : L T → Node T → Prop) (D0 E : L T) : Prop := ∀ D, D0 <:+ D → D <:+ E →
  (∀ u, acc D u → S.UnfLast D u ∧ ∀ a, Relation.ReflTransGen (S.Child D) u a → (∃! z, S.At D a (S.len a.id) z) ∧
    (∀ c y z, S.Child D a c → S.At D c (S.len c.id) y → S.At D a (S.len a.id) z → (get (older D z) y).isSome) ∧
    (∀ a' o z, run (get D) (S.ver S.reg a') = some o → S.At D a (S.len a.id) z → S.At D a' (S.len a'.id) z →
      S.tab D a' = S.tab D a) ∧
    ∀ D', D <:+ D' → D' <:+ E → S.tab D' a = S.tab D a) ∧
  ∀ Z : Finset T.C, (∀ z ∈ Z, ∃ a, S.At D a (S.len a.id) z) → Z.card ≤ S.size D
/-- the judge's state: its copy of the log, the marks of finished nodes -/
abbrev JS (T : Ty) := L T × List (Tag T)
def every (f : Node T → JS T → P T (Option (JS T))) : List (Node T) → JS T → P T (Option (JS T))
  | [], s => .ret (some s)
  | c :: cs, s => (f c s).bind fun r => match r with | none => .ret none | some s' => every f cs s'
/-- **The judge.** It returns none if it concedes or goes deeper than n; it refuses at a false pair. -/
def jud : ℕ → Node T → JS T → P T (Option (JS T))
  | 0, _, _ => .ret none
  | n + 1, u, s => match run (get s.1) (S.ver S.reg u), S.tab s.1 u with
    | some o, some W => if (u.id, u.rk, o.1) ∈ s.2 then .ret (some s) else if S.Sat s.1 u W then
        (logged (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs u.id (S.Lam u.id W))) s.1).bind fun r =>
          if run (get r.2) (S.app u.id W ((S.frame u.id W).kids.map (·.root))) = some u.root ∧
            ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∀ v ∈ get r.2 q.1, ¬ S.trap q.1 v
          then (every (jud n) (S.frame u.id W).kids (r.2, s.2)).bind fun x =>
            .ret (x.map fun s' => (s'.1, (u.id, u.rk, o.1) :: s'.2))
          else .ret none
      else .ret none
    | _, _ => .ret none
/-- Check, then the judge, with the number of entries in classes as depth limit -/
def hear (u : Node T) (s : JS T) : P T (Option (JS T)) :=
  (logged ((S.ver S.reg u).bind fun o => test (S.True' u o.2)) s.1).bind fun y => S.jud (S.size y.2) u (y.2, s.2)
end Sys
/-- All parties and the judge (records are ignored). The result is none once the judge concedes, else the
objects that it passed, each with the log at that time. -/
def World.court {T} (S : Sys T) : World T → Sys.JS T → List (Sys.L T × Node T) → Sys.P T (Option (List (Sys.L T × Node T)))
  | .stop, _, l => .ret (some l)
  | .call c k, s, l => .call c fun v => (k v).court S (if get s.1 c = none then (c, v) :: s.1 else s.1, s.2) l
  | .check u _ k, s, l => (logged (S.hear u s).try s.1).bind fun r => match r.1 with
    | none => (k false).court S (r.2, s.2) l
    | some none => .ret none
    | some (some s') => (k true).court S (r.2, s'.2) ((r.2, u) :: l)
end LazyTwins
