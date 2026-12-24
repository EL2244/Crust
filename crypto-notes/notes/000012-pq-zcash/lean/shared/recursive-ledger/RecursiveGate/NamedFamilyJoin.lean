import RecursiveGate.Join
import RecursiveVerifier.LateWindowFormats
/-! A finite family of accepted, named objects whose slots show later members meets the join's premise. -/
namespace RecursiveGate.Rg
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep List
variable (R : Rg)
/-- what a slot shows of a child: header, digest, last state, claims -/
def sl (n : Nm) : List (List K) := [n.m, n.d.l, (R.st n).l, n.v1, n.v2]
variable {R} {T : Rd} {B : Log Wi ChildLayoutSteps.Cell} {X : Nm → Asg} (l : ¬ sig.Col B) (np : ∀ e, B e → dg e ≠ R.key)
theorem l_inj {a b : Rows.D} (h : a.l = b.l) : a = b := by cases a; cases b; cases h; rfl
include l np
/-- one end state, one run -/
theorem sl_inj {y z : Nm} {a b} (p : R.lay.Run B y.id a y.G (R.st y)) (q : R.lay.Run B z.id b z.G (R.st z)) (e : R.sl y = R.sl z) : y = z := by
  simp only [sl, cons.injEq, and_true] at e
  obtain ⟨u, p, -, p'⟩ := p; obtain ⟨v, q, -, q'⟩ := q; cases p.uniq l np q (l_inj e.2.2.1)
  obtain ⟨m, d, G, v1, v2⟩ := y; obtain ⟨_, _, _, _, _⟩ := z; obtain ⟨⟨⟩, e, -, ⟨⟩, ⟨⟩⟩ := e; cases l_inj e; cases p'.symm.trans q'; rfl
theorem gd_all (r : R.Reads T) {n} {ν : ℕ → Nm} (h : ∀ j < n, let y := ν j; let w := T.nar y.id (X y); (R.Acc B y ∧ R.Tru y ∧ R.Named B y (X y) ∧ ∃ a, R.lay.Run B y.id a y.G (R.st y)) ∧ ((∀ e, T.Ms y.id w e → B e) ∧ T.Ex y.id w) ∧
    (T.Rows y.id w → w4 (T.hd y.id w) 2 = R.key → ∀ z ∈ T.kd y.id w, ∃ k, (j < k ∧ k < n) ∧ R.sl z = R.sl (ν k))) : ∀ d j, j < n → n ≤ j + d → R.Gd T B X (ν j).id (T.nar (ν j).id (X (ν j)))
  | 0, _, a, b => absurd a (by omega)
  | d + 1, j, a, b => by
    obtain ⟨⟨c, -, f, -⟩, m, s⟩ := h j a
    obtain ⟨t, e⟩ := opens r c.1 f; obtain ⟨p, -, q⟩ := (r _ c.1).1 _ t
    have ky := (c.2.2.1.uniq l (p.mono m.1) e.d.symm) ▸ c.2.1
    have : ∀ z ∈ T.kd _ _, ∃ k, (j < k ∧ k < n) ∧ z = ν k := fun z u => (s t ky z u).imp fun k v => ⟨v.1, by
      obtain ⟨i, g, rfl⟩ := getElem_of_mem u; obtain ⟨_, x⟩ := (h k v.1.2).1.2.2.2
      exact sl_inj l np (((q ky).1.get (i := i) ((q ky).1.length_eq ▸ g) g).mono m.1).2.2.1 x v.2⟩
    refine .mk m (fun _ _ _ z u => ?_) (fun z u _ => ?_) fun z u _ => ?_ <;> obtain ⟨k, v, rfl⟩ := this z u
    exacts [⟨(h k v.2).1.1.2.2.2.1, (h k v.2).1.2.1⟩, (h k v.2).1.2.2.1, gd_all r h d k v.2 (by omega)]
#print axioms gd_all
end RecursiveGate.Rg
