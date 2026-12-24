import Sylvanite.Spec.Final.Client
import Sylvanite.Spec.Final.Poprf
/-!
The classical POPRF simulator for a scheme whose output is read from one last hash query, and the rewriting of
classical hash queries by programs.
-/
open ENNReal
namespace Sylvanite.Final
open Model

/-- The servers and clients, the response that was just computed, and the names of the keys. -/
structure Played (SK St : Type) where
  srv : Servers SK St := {}
  resp : Bytes := []
  names : List (Option Bytes) := []

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}

/-- The scheme in which a derived seed is replaced by a fresh one. -/
def fresh : Scheme Q R Leak := { S with derive := fun _ _ => Comp.coin S.seed }

/-- How outputs sit in the hash function. -/
structure Last where
  /-- How last queries name the key with a given reference. -/
  name : (ref : Bytes) → Comp Q R Bytes
  /-- The key name, tag and input in a last query. -/
  parse : Q → Option (Bytes × Bytes × Bytes)
  /-- The last query of a direct evaluation. -/
  point : S.SK → (tag input : Bytes) → Comp Q R (Option Q)
  /-- The output in an answer, and the answer with another output in its place. -/
  out : ∀ q, R q → Bytes
  patch : ∀ q, R q → Bytes → R q
  /-- What a direct evaluation and a test show, from the lengths and the verdict. -/
  permit : (ref tag : Bytes) → (len : ℕ) → Comp Q R (Leak × Bool)
  verdict : (ref tag : Bytes) → (len outLen : ℕ) → Bool → Comp Q R Leak

variable (L : S.Last) (X : S.ClientSim)

/-- The same with clients that compute no outputs. The simulator runs these. -/
abbrev muted : Scheme Q R Leak := S.fresh.simulated { X with fn := fun _ _ _ _ => pure none } true

/-- The first key with the name `nm`, and its number. -/
def find (keys : List (Option (S.SK × Bytes))) (names : List (Option Bytes)) (nm : Bytes) :
    Option (S.SK × ℕ) :=
  (names.idxOf? (some nm)).bind fun i => (keys.getD i none).map fun k => (k.1, i)

/-- The name of an announced key. -/
def nameOf (k : Option (Bytes × Bytes)) : Comp Q R (Option Bytes) :=
  k.elim (pure none) fun k => some <$> L.name k.2

/-- Inputs of the given lengths. The simulated client uses only their lengths. -/
def blanks (lens : List ℕ) : List Bytes := lens.map (List.replicate · 0)

abbrev Played := Final.Played S.SK (S.muted X).St

/-- A call of the servers and clients that the simulator runs. -/
noncomputable def relay (q : Srv) (s : S.Played X) : Comp Q R (q.Ans Leak × S.Played X) :=
  (fun o => (o.1, { s with srv := o.2 })) <$> (S.muted X).servers q s.srv

noncomputable def simCall : ∀ q : SimQ, S.Played X → Comp Q R (q.Ans Leak × S.Played X)
  | .key src, s => do
    let (r, s) ← S.relay X (.key src) s
    (fun n => (r, { s with names := s.names ++ [n] })) <$> S.nameOf L r.2
  | .corrupt i, s => S.relay X (.corrupt i) s
  | .upkeep i, s => S.relay X (.upkeep i) s
  | .accept i t req, s => (fun o => ((o.1.1, o.1.2.isSome), { o.2 with resp := o.1.2.getD [] })) <$>
      S.relay X (.eval i t req) s
  | .respond .., s => pure (s.resp, s)
  | .permit i t len, s => (fun o => (o.1, s)) <$> (S.muted X).onKey s.srv i ([], false) fun sk _ =>
      (fun r => ([r.1], r.2)) <$> L.permit (S.ref sk) t len
  | .verdict i t len n b, s => (fun o => (o.1, s)) <$>
      (S.muted X).onKey s.srv i [] fun sk _ => ([·]) <$> L.verdict (S.ref sk) t len n b
  | .session i t lens, s => (fun o => ((o.1.1, o.1.2.1, o.1.2.2.1, o.1.2.2.2.isSome), o.2)) <$>
      S.relay X (.session i t (blanks lens) true) s
  | .start i t lens, s => S.relay X (.start i t (blanks lens)) s
  | .finish j resp, s => S.relay X (.finish j resp) s

open Classical in
/-- The last query of an evaluation under one of the keys gets the value of the random function
in place of the output. -/
noncomputable def simHash (s : S.Played X) (q : Q) :
    M.Adv Triple (fun _ => Option Bytes) (R q) := do
  let r ← alone (hon (Comp.ask q))
  let some (nm, t, x) := L.parse q | pure r
  let some (sk, i) := S.find s.srv.keys s.names nm | pure r
  if (← alone (hon (L.point sk t x))) = some q then
    (fun o => o.elim r (L.patch q r)) <$> call (RG := fun _ => Option Bytes) (i, t, x)
  else pure r

noncomputable def simulator : Simulator M M Leak where
  σ := S.Played X
  init := {}
  step
    | .inl (.inl e), s => (·, s) <$> alone (Comp.ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inl e))
    | .inl (.inr q), s => (·, s) <$> S.simHash L X s q
    | .inr q, s => alone (hon (S.simCall L X q s))

/-- The adversary whose classical hash queries are answered by the programs `n`. -/
def _root_.Sylvanite.Final.Model.rewrite {G : Type} {RG : G → Type} (n : ∀ q, Comp Q R (R q))
    (A : M.Adv G RG α) : M.Adv G RG α :=
  A.subst fun
    | .inl (.inr q) => alone (hon (n q))
    | q => Comp.ask q

/-- The simulator that first rewrites each classical hash query with `n`. -/
def _root_.Sylvanite.Final.Simulator.after {Q' R'} {M' : Model Q' R'} (Y : Simulator M M' Leak)
    (n : ∀ q, Comp Q R (R q)) : Simulator M M' Leak :=
  { Y with
    step := fun
      | .inl (.inr q), s => (n q).sim (fun q => Y.step (.inl (.inr q))) s
      | q, s => Y.step q s }

end Scheme
end Sylvanite.Final
