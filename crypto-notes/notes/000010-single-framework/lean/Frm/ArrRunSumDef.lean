import Frm.ArrRunEchoDef
import Frm.SumSim
namespace Frm.Arr
open Skel Comp Frm.Sum
variable {Pt Pb In Sl X O HX HY A C : Type}

abbrev SumA (Pt In Sl X O HX A : Type) := (Pt × Sum.Act Sl In O) ⊕ ((GReq Pt (Lab Sl In) X O ⊕ A) ⊕ HX)
/-- Activate the parties of the list in turn. -/
def wake (x : Sum.Act Sl In O) : List Pt → Prog (SumA Pt In Sl X O HX A) (Arr.Echo.NC O HY C) Unit
  | [] => .ret ()
  | i :: l => .ask (.inl (i, x)) fun _ => wake x l
/-- The remaining steps of a session: compute the map, activate the honest members, take the sum (or the value said, in a claimed
step) and report it. -/
noncomputable def rounds (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (cor : Pt → Bool) (q : Call Pt Pb In Sl O) :
    Nat → Sum.Act Sl In O → List (Claim X O) → Prog (SumA Pt In Sl X O HX A) (Arr.Echo.NC O HY C) (List O)
  | 0, _, cl => .ret (vals cl)
  | j + 1, x, cl => (inR (inR (Γ.next q.a q.p q.m (vals cl)).prog)).bind fun o => (wake x (honest cor q.W)).bind fun _ => match o with
    | none => .ret (vals cl)
    | some φ => (if kind (cl.length + 1) = .silent then .ret (q.said (vals cl))
        else inR (inL (inL (call (req Γ kind q.a q.W q.m cl φ))))).bind fun v => rounds Γ kind cor q j (.report q.a v) (cl ++ [(φ, v)])
/-- **The coordinator** for sums and conditional release. -/
noncomputable def sumNet (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (cor : Pt → Bool) (A C : Type) :
    Simu (Call Pt Pb In Sl O ⊕ (A ⊕ HX)) (List O ⊕ (C ⊕ HY)) (SumA Pt In Sl X O HX A) (Arr.Echo.NC O HY C) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inl q => (rounds Γ kind cor q q.d (.begin q.a q.m) []).map fun vs => (.inl vs, ())
    | .inr (.inl a) => (inR (inL (inR (call a)))).map fun c => (.inr (.inl c), ())
    | .inr (.inr x) => (inR (inR (call x))).map fun y => (.inr (.inr y), ())

/-- The values of the claimed steps are those that the call names. -/
def Said (kind : Nat → Kind) (q : Call Pt Pb In Sl O) (vs : List O) : Prop :=
  ∀ k v, vs[k]? = some v → kind (k + 1) = .silent → v = q.said (vs.take k)
/-- The set of the slot runs, its honest members approved the input, and the layer takes the requests of the session. -/
structure SumMay (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (Q' : GReq Pt (Lab Sl In) X O → Prop)
    (q : Call Pt Pb In Sl O) (l : List (Appr Pt In)) : Prop where
  all : q.V = q.W
  set : Γ.W q.a q.p = some q.W
  nodup : q.W.Nodup
  ok : P.ok q.W
  pos : 0 < q.d
  appr : ∀ i ∈ honest P.cor q.W, Approved l i q.W q.m
  takes : ∀ cl φ, cl.length < q.d → (∀ c ∈ cl, ∃ vs, Yields (Γ.next q.a q.p q.m vs) (some c.1)) →
    Yields (Γ.next q.a q.p q.m (vals cl)) (some φ) → kind (cl.length + 1) ≠ .silent → Q' (req Γ kind q.a q.W q.m cl φ)
/-- A request that a party can make. -/
def Made (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (x : GReq Pt (Lab Sl In) X O) : Prop :=
  ∃ a p W m cl φ, x = req Γ kind a W m cl φ ∧ Yields (Γ.next a p m (vals cl)) (some φ)
/-- A record of masks serves one step of one slot. -/
def OneGate (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (γ : GReq Pt (Lab Sl In) X O → Nat) : Prop :=
  ∀ x y, Made Γ kind x → Made Γ kind y → x.gate = true → y.gate = true → γ x = γ y → x.r.lab.1 = y.r.lab.1 ∧ x.r.lab.2.2 = y.r.lab.2.2

end Frm.Arr
