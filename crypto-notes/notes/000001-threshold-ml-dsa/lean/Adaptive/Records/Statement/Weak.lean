import Adaptive.Records.Statement.Link
import Adaptive.Tables.Statement.Named
/-! # Lasting links by weak tests

The claim Lasts with the step to tables by weak tests, in its named form. The factor on the root of the advantages is of
the order of log d in place of 2 sqrt d. On the advantages themselves it is about 2^10.9 at d = 2^64, since both walks
are paid. With e^(J s) = sqrt d the search costs more than 63 d q ρ, about 2^-57 at q = h = 2^128 and d = 2^64 with
secrets of 256 bits. B bounds the summed advantages of the 2 J + 3 families that walk or count classical finds, and B'
those of the families that read a place. There are 6 J + 9 families in all, and the premise is 8 d q + 2 h < |K|. The limits are those of Adaptive.Tables.Statement.Named. -/
noncomputable section
namespace Adaptive.Records
open Common Tables Tables.Box Net Link
def LastsWeak : Prop := EachLink fun {_ _ _ K _ T _ N _ _ _ _} L E r A _ q d h n => ∀ (s : ℝ) (J : ℕ) (B B' : ℝ), 0 < s →
  let P := player r A; let E' := L.Γ.beside L.n True E
  Walks symbols E' P s J B → Walks State.entry E' P s J B → AtCalls State.entry E' P B →
  (Passes s J fun y => Reads symbols E' P q (2 * h) (Real.tanh y) B' ∧ Reads State.entry E' P q (2 * h) (Real.tanh y) B') →
  Reads State.entry E' P q (2 * h) 1 B' →
  let pairs : ℝ := Fintype.card L.E; let μ : ℝ := 1 / Fintype.card K; let κ := pairs * (pairs - 1) / Fintype.card K
  let ρ := rate q d (2 * h) μ (2 * (1 + B') + κ); (8 * d * q + 2 * h) * μ < 1 →
  let p := E.Pr (N.ideal ((simulator r).run (L.relay.run A.shadow)))
  Link.real E r A ≤ ∑ j, (L.Γ.scheme _).euf E (Scheme.forger ((game State.point Prop).run P.shadow ()) j) +
    (√(p + (n + r) / Fintype.card T + (B + κ + 2 * h * ρ + pairs * L.box.fails + L.box.twins)) + 2 * reach s J d (B + κ) (q * ρ)) ^ 2
/-- The player never asks the box for a decapsulation, and the reductions by weak tests never ask their challenger for
one. The box answers a query by one call at most, with no draw and no change of state. With Steps and Logged, each layer
of a forger is pointwise. No claim names the forger as a quantum program, and its private oracle needs a quantum-secure PRF,
at one term for each party, or an independent family on a finite domain. -/
def Unopened : Prop := EachLink fun {G _ _ _ _ _ _ _ _ _ _ _} L _ r A a _ _ _ _ =>
  (∀ pub, Law.Calls (· matches .open ..) ((player r A).tree pub).skel 0 ∧ Law.Calls (· matches .open ..) ((player r A).shadow pub) 0) ∧
  (∀ pt e b w i, 0 ≤ w → w ≤ 1 → Law.Calls (· matches .inl (.inr _)) ((wsolver pt (player r A) e b w).shadow i) 0 ∧
    ∀ m, Law.Calls (· matches .inl (.inr _)) ((namer pt (player r A) e b m w).shadow i) 0) ∧
  Law.Pointwise (Box.queried (Sum.elim a fun _ => false)) (Sum.elim (Sum.elim a fun _ => false) fun _ => true) 1
    (game (M := L.box) (G := G ⊕ L.Γ.Call L.n) (RG := Side.Reply L) State.point Prop).host
/-- A forger asks for one signature at most for each call of card, wrap or sign. -/
def Signs : Prop := EachLink fun _ _ r A _ _ _ _ _ => ∀ m,
  (∀ i, Law.Calls (· matches .admin (.card _) | .admin (.wrap ..) | .admin (.sign ..)) (A.shadow i) m) →
  ∀ j vk, Law.Calls Sum.isRight (Scheme.forger ((game State.point Prop).run (player r A).shadow ()) j vk) m
def WeakClaim : Prop := LastsWeak ∧ Unopened ∧ Signs
end Adaptive.Records
