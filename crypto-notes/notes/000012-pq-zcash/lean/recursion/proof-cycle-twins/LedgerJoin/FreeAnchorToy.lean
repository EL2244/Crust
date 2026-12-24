import PrunedLedger.Derivations
import PrunedLedger.RowsMintToy
/-! The derived chain of the toy steps over free anchors. -/
namespace PrunedLedger.M
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
section
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat) (r : Row)
instance dL : ∀ a l b, Decidable (Lifts T H a l b)
  | _, [], _ => Nat.decEq .. | _, l :: ls, b => have := dL (l.hi H) ls b; by unfold Lifts; infer_instance
instance dA (x m) : ∀ l n t n' t', Decidable (Adds H S x m l n t n' t')
  | [], _, _, _, _ => by unfold Adds; infer_instance
  | s :: l, n, t, n', t' => have := dA x m l (n - 1) (s.place :: t) n' t'; by unfold Adds; infer_instance
instance (e h x) : Decidable (Swept T H e h x) := by unfold Swept; split <;> infer_instance
instance (o x) : Decidable (Bound H o x) := by unfold Bound; split <;> infer_instance
instance (a b x) : Decidable (Joined a b x) := @List.decidableBEx _ _ (fun _ => @List.decidableBEx _ _
  (fun _ => by split <;> infer_instance) _) _
instance (o s) : Decidable (CStep.Ok T H dc o s) := by unfold CStep.Ok; split <;> infer_instance
instance (o s) : Decidable (Take.Ok T H S G r o s) := by unfold Take.Ok; split <;> infer_instance
instance dT (W) : ∀ l k, Decidable (Takes T H S G r W l k)
  | [], _ => by unfold Takes; infer_instance
  | t :: l, k => have := dT W l (t.adds H ++ k); by unfold Takes; infer_instance
instance (l : List Take) (k) : Decidable (∃ n m avk t t', .grow n m avk t t' ∈ l ∧ k = okW H n t m avk) :=
  decidable_of_iff (l.any fun | .grow n m avk t _ => k == okW H n t m avk | _ => false) (by
    rw [List.any_eq_true]
    refine ⟨fun ⟨x, a, b⟩ => ?_, fun ⟨_, _, _, _, _, a, b⟩ => ⟨_, a, by simpa using b⟩⟩
    cases x <;> simp at b
    exact ⟨_, _, _, _, _, a, b⟩)
instance (o s) : Decidable (Step.Ok T H S G dc r o s) := by unfold Step.Ok; split <;> infer_instance
instance dD : ∀ l, Decidable (Der T H S G dc r l)
  | [] => isTrue trivial | _ :: l => have := dD l; by unfold Der; infer_instance
instance (c s) : Decidable (Stamp.Ok T H S G dc c s) := by unfold Stamp.Ok; infer_instance
instance (d) : Decidable (DChain.Ok T H S G dc d) := by unfold DChain.Ok; infer_instance
end
namespace ToyDerivedChain
open PrunedLedger.ToySizeRuns hiding addr
def r : Row := ⟨0, 1, 2, 5, 6, 4, .Cy, 1, 2, []⟩
def T : Table := ⟨P, 1, [r]⟩
theorem T_ok : T.Ok := ⟨rfl, ⟨r, .head _, rfl⟩, by decide, List.forall_mem_singleton.2 P_ok⟩
def G : Tokens := ⟨fun _ _ _ => 0, fun _ _ _ => false⟩
def R : Roster := ⟨2, [(S.pub 1, 5), (S.pub 2, 6), (S.pub 3, 7)], 9⟩
section
variable (H : Hash Nat)
def addr (K : Keys Nat) (k : Nat) : Nat := (K.full H k ⟨0, 0, 0, 0⟩).pk H
def K : Keys Nat := { keys H S 1001 with avk := R.avk H }
def note (id : Nat) : Note Nat := ⟨addr H (K H) 0, 9, H .mint [id], id⟩
def κ (id : Nat) : Nat := ((note H id).tri H).κ
def c0 : Chain := [[(mint H (κ H 7) 7 9).toForm, (mint H (κ H 8) 8 9).toForm], [], [], [], []]
def Y (id ℓ : Nat) : WForm := pform P H S (K H) 0 ⟨[(0, note H id)], [(addr H (keys H S 1002) 0, 6)], addr H (K H) 1, 3, 2, 0, 0, [1], 9, []⟩ id [] (c0 H) ℓ 1
def a (ℓ : Nat) : Nat := an T H (c0 H) ℓ
def sp (ℓ : Nat) : Nat := span T H (ancs T H (c0 H) ℓ)
/-- the lift from an_4 to an_5 -/
def up : Lift := ⟨a H 4, 1, rt P H (c0 H), hist P H (c0 H), sibs (H .spn) 2 [a H 4] 0 ++ [(true, tree (H .spn) 2 ((List.range 4).map (a H)))]⟩
def child (x : Fact) : Child := ⟨0, a H 4, tree (H .ct) 1 [x.word H], [(x, [(false, 0)])]⟩
def χ (id : Nat) : Nat := ((K H).full H 0 (note H id)).mk' H
def sv : Fact := .sv 0 1 (trail H 3 0 [H .nf [χ H 7, 0]])
/-- a service reads a word; the wallet binds it to the key χ id -/
def cache (id : Nat) : List Step := let o := { child H (.un 0 1 (χ H id)) with lo := a H 4 }
  [.cache (.update o o (a H 4) [.un 0 1 (χ H id)]), .cache (.bind { child H (sv H) with lo := a H 4 } [(.un 0 1 (χ H id), 3)]),
   .cache (.read (a H 4) 1 (rt P H ((c0 H).take 4)) (hist P H ((c0 H).take 4)) (sp H 4) []
     [(sv H, 3, (readOf P H ((c0 H).take 4) (H .nf [χ H 7, 0]) 0).toList.map (H .nf [χ H 7, 0], ·))])]
/-- places i, then j, sign in two steps at the anchor 0 -/
def auth (Y : WForm) (i j : Nat) : List Step :=
  let m := msg H (Y.eff.tx H) 0 1; let p := R.pol H
  let sl := fun i => (⟨S.pub (i + 1), 5 + i, sibs (H .mem) 4 (R.leaves H) i, S.sign (i + 1) m, 0⟩ : Slot)
  let ok := okW H 1 [i] m (K H).avk
  [.node 0 [(ok, 0, [])] [.ok p m (some (1, [i])) [sl j] 0 [j, i], .si (Y.eff.a 0) (Y.eff.tx H) 0 (Y.eff.a 0)
      { (default : Au) with pol := p, γ := (Y.s 0).γ, rest := (Y.s 0).rest, β := (Y.s 0).β, hi := 1 } [j, i]] (Y.eff.s H 0),
   .node 0 [] [.ok p m none [sl i] 1 [i]] ok]
def d (id i j : Nat) (l : List Lift) : DChain :=
  let X := Y H id 4; let Z := Y H (15 - id) 5; let v := fun Y : WForm => H .iv (Y.inst P 0 0).body
  let w := fun Y : WForm => word T H r (fun _ => 0) Y.toForm
  ⟨c0 H ++ [[X.toForm, Z.toForm]], [⟨5, 5, [Z.toForm, X.toForm], fun _ => 0,
    [.node (a H 5) [(w X, a H 4, l), (w Z, a H 5, [])] [.join false 0 (w Z), .join false (H .ls [0, w Z]) (w X)] (top H [w Z, w X]),
     .node (a H 4) [(v X, a H 4, []), (X.eff.s H 0, 0, [])] [.join true (v X) (X.eff.s H 0)] (w X),
     .node (a H 5) [(v Z, a H 5, []), (Z.eff.s H 0, 0, [])] [.join true (v Z) (Z.eff.s H 0)] (w Z),
     .pay (X.inst P (a H 4) 0) { X.v 0 with ev := (X.v 0).ev.map fun e => ⟨e.π, []⟩ } (sp H 4)
       (some ({ child H (.un 0 1 (χ H id)) with lo := a H 4 }, [])),
     .pay (Z.inst P (a H 5) 0) (Z.v 0) (sp H 5) none] ++ auth H X i j ++ auth H Z 0 1 ++ cache H id⟩], [κ H 7, κ H 8]⟩
end
theorem good : (d H 7 2 0 [up H]).Ok T H S G 1 ∧ ¬ (d H 8 2 0 [up H]).Ok T H S G 1 ∧ ¬ (d H 7 2 2 [up H]).Ok T H S G 1 ∧
    ¬ (d H 7 2 0 []).Ok T H S G 1 := by decide +kernel
#guard finder H ((d H 7 2 0 [up H]).calls T H 1 ++ calls T H ((d H 7 2 0 [up H]).wit T H)).dedup = none
end ToyDerivedChain
end PrunedLedger.M
