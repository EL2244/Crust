import Adaptive.Records.Statement.Link
import Adaptive.Tables.Statement.Static
/-! # Lasting links under static corruption

If the set C of fallen parties is fixed, the terms of the KEM count once each, outside the root, and only for the pairs
with no end in C, among all pairs that may ever meet. The game is that of Statement/Link, and so are its limits: the
protocol's code cannot reach the identity keys, which the relay holds. The forgers are those of Statement/Link, counted in
Statement/Weak, and the constants of the search are in Adaptive.Tables.Statement.Static. The relay differs in one thing: it treats
the secret of each pair with an end in C as shown from the start. -/
noncomputable section
namespace Adaptive.Records
open Classical Common Quantum Tables Net Link
variable {G I α K S T : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] (L : Link N K S T)
/-- The pairs with no end in C. -/
def Link.hidden (C : Set N.P) : Finset L.E := Finset.univ.filter fun e => L.who (L.lo e) ∉ C ∧ L.who (L.hi e) ∉ C
/-- The relay, with the pairs outside H exposed at the start. -/
def Link.relayFor [Fintype K] [Nonempty K] (H : Finset L.E) :
    Layer L.Input (Call.Reply (L := L)) α I (Real.Reply (N := N) (S := S) (T := T)) α :=
  { L.relay with first := fun i => (fun y => (y.1, { y.2 with box := { y.2.box with seen := {e | e ∉ H} } })) <$> L.relay.first i }
/-- **Lasting links realize frames, with the KEM's terms linear.** The term search is at most (4 q + 4 h)/|K|. -/
def LastsFixed : Prop := EachLink fun {_ _ _ K _ T _ N _ _ _ _} L E r A _ q d h n => ∀ C : Set N.P, (∀ s p, N.fell s p ↔ p ∈ C) →
  let P := player r A; let H := L.hidden C; let μ : ℝ := 1 / Fintype.card K; let search := (√((q + 2 * h) * μ) + √(q * μ)) ^ 2
  let p := E.Pr (N.ideal ((simulator r).run ((L.relayFor H).run A.shadow)))
  real E r A ≤ ∑ j, (L.Γ.scheme _).euf E (Scheme.forger ((Box.game Box.State.point Prop).run P.shadow ()) j) +
    (∑ e ∈ H, Box.edge (L.Γ.beside L.n True E) P H id e + Fintype.card L.E * L.box.fails +
      (√(p + (n + r) / Fintype.card T + search) + 2 * √(d * search)) ^ 2)
/-- The solvers ask for no decapsulation, and this relay keeps the counts of the other. Its host is the same. -/
def ThriftyFixed : Prop := EachLink fun {_ _ _ _ _ _ _ N _ _ _ _} L _ r A _ _ _ _ _ => ∀ H,
  (∀ e i, Law.Calls (· matches .inl (.inr _)) ((Box.hybrid (player r A) H id e).shadow i) 0) ∧
  ∀ (B : L.Input → Prog L.Call Call.Reply _) i (k : ℕ),
    (∀ o : N.O → Bool, (∀ j, Law.Calls (fun | .pub (.ask y) => o y | _ => false) (B j) k) →
      Law.Calls (fun | .pub (.ask y) => o y | _ => false) ((L.relayFor H).run B i) k) ∧
    ((∀ j, Law.Calls (fun | .pub (.act _) | .pub (.inject ..) | .open .. => true | _ => false) (B j) k) →
      Law.Calls (fun | .pub (.act _) | .pub (.inject ..) | .open .. => true | _ => false) ((L.relayFor H).run B i) k)
def FixedClaim : Prop := LastsFixed ∧ ThriftyFixed
end Adaptive.Records
