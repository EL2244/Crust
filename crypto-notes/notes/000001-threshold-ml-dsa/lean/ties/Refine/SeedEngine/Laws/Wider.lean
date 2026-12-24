import Refine.SeedEngine.Laws.Places
import Refine.SeedEngine.Statement.Check
import Refine.SeedEngine.Statement.RingCheck
import Refine.SeedEngine.Proof.Plan.Facts
/-! # Records from the lanes that a run holds

TrueOf speaks of all lanes and of rows in all rings. A run holds bits only in the lanes that its wires on bits have. -/
noncomputable section
namespace Refine.SeedEngine.Laws
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit

/-- The record is true of the gates, and of the rows on bits with no star, dot or part, in the lanes that they have. -/
def OnLanes (x u : ℕ → ℕ → Bit) (P : Plan) : Prop :=
  (∀ w, ∀ n ∈ P.nodes.val[w]?, ∀ l < n.count.val, ∀ v ∈ gate x u l n.op, x w l = v) ∧
  ∀ L ∈ P.lines.val, L.ring = .Bit → L.form.star = none → L.dot = none → L.parts.val = [] → ∀ l < L.count.val,
    (L.form.products.val.map fun a => x a.1.val l * x a.2.val l).sum + L.form.linear.elim 0 (x ·.val l) =
      L.wire.elim 0 (x ·.val l) + L.public.elim 0 (u ·.val l)
/-- A row names wires and public vectors of its ring, and on bits of its count. -/
def Even (P : Plan) (L : Line) : Prop :=
  (∀ w ∈ formWires L.form ++ L.wire.toList.map (·.val), ∃ k, IsWire P w L.ring k ∧ (L.ring = .Bit → k = L.count.val)) ∧
  ∀ p ∈ L.public, IsShown P p.val L.ring L.count.val
/-- On a plan that keeps these rules, bits that are true in the lanes that are there go on to a record that is true of the program. -/
def Widens : Prop := ∀ (c : Program) x u, let P := c.plan
  (∀ w < P.nodes.val.length, NodeOk P w) → (∀ L ∈ P.lines.val, Even P L) → OnLanes x u P → ∃ x' u', TrueOf x' u' c ∧
    (∀ w k, IsWire P w .Bit k → ∀ l < k, x' w l = x w l) ∧ ∀ p k, IsShown P p .Bit k → ∀ l < k, u' p l = u p l
/-- The rows that a check takes keep the rule, and under these rules gates and rows name what is there. -/
def Evens : Prop := ∀ c : Program, let P := c.plan
  (∀ (R : Type) [CommRing R] (C : Check.Checks R) L, C.whole ≠ .Bit → Check.RowOk C P L → Even P L) ∧
  (∀ n f i, Check.Wide.LineOk n P f i → Even P (line P i)) ∧
  ((∀ w < P.nodes.val.length, NodeOk P w) → (∀ L ∈ P.lines.val, Even P L) → Closed c)

theorem widens : Widens := fun c x u nodes rows ⟨g, r⟩ => by
  let cut (k l : ℕ) := if l < k then l else 0
  have cut_lt {k l} (h : 0 < k) : cut k l < k := by simp only [cut]; split <;> omega
  have cut_eq {k l} (h : l < k) : cut k l = l := if_pos h
  let x' w l := if (node c.plan w).ring = .Bit then x w (cut (node c.plan w).count.val l) else 0
  let u' p l := if (shown c.plan p).ring = .Bit ∧ 0 < (shown c.plan p).count.val then u p (cut (shown c.plan p).count.val l) else 0
  have ex {w k} (a : (node c.plan w).ring = .Bit) (b : (node c.plan w).count.val = k) (l) : x' w l = x w (cut k l) := by simp [x', a, b]
  have eu {p k} (a : IsShown c.plan p .Bit k) (b : 0 < k) (l) : u' p l = u p (cut k l) := by simp [u', a.2.1, a.2.2.1, b]
  refine ⟨x', u', ⟨fun w n m l v hv => ?_, fun L m s d p l => ?_⟩, fun w k a l h => by rw [ex a.2.1 a.2.2, cut_eq h],
    fun p k a l h => by rw [eu a (by omega), cut_eq h]⟩
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 m
    obtain rfl : n = node c.plan w := e.symm.trans (Batch.Proof.node_eq lt)
    obtain ⟨-, pos, -, -, h⟩ := nodes w lt
    have := g w _ m _ (cut_lt (l := l) pos)
    generalize e : (node c.plan w).op = op at h hv this
    have same {a : Wire} (h : Feeds c.plan w a.val ∧ (node c.plan a.val).count = (node c.plan w).count) := ex h.1.2.1 (congrArg (·.val) h.2) l
    cases op <;> simp only [gate, Option.mem_def, Option.some.injEq, reduceCtorEq, forall_eq'] at h hv this
    case Xor => rw [ex h.1 rfl, this, ← hv, same h.2.1, same h.2.2]
    case Not => rw [ex h.1 rfl, this, ← hv, same h.2]
    case And => rw [ex h.1 rfl, this, ← hv, same h.2.1, eu h.2.2.1 pos]
    case Flip => rw [ex h.1 rfl, this, ← hv, same h.2.1, eu h.2.2.1 pos]
    case Sum => rw [ex h.1 rfl, this, ← hv, List.map_congr_left fun a q => same (h.2.2 a q)]
    case Concat s =>
      have lt : l < (node c.plan w).count.val := by
        simpa [List.length_flatMap, ← h.2.1] using (List.getElem?_eq_some_iff.1 hv).1
      rw [ex h.1 rfl]
      refine this v ?_
      rw [cut_eq lt, ← hv, List.flatMap_congr fun y q => List.map_congr_left fun i hi => ?_]
      rw [ex (h.2.2 y q).1.2.1 rfl, cut_eq (by have := (h.2.2 y q).2; have := List.mem_range.1 hi; omega)]
  · obtain ⟨a, b⟩ := rows L m
    suffices ∃ y v : ℕ → Bit, (∀ w ∈ formWires L.form ++ L.wire.toList.map (·.val), x' w l = y w) ∧ (∀ p ∈ L.public, u' p.val l = v p.val) ∧
        (L.form.products.val.map fun a => y a.1.val * y a.2.val).sum + L.form.linear.elim 0 (y ·.val) =
          L.wire.elim 0 (y ·.val) + L.public.elim 0 (v ·.val) by
      obtain ⟨y, v, hy, hv, e⟩ := this
      simp only [formWires, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at hy
      rw [List.map_congr_left fun a q => by rw [hy _ (.inl (.inl ⟨a, q, by simp⟩)), hy a.2.val (.inl (.inl ⟨a, q, by simp⟩))]]
      have one {o : Option Usize} {f g : ℕ → Bit} (h : ∀ w ∈ o, f w.val = g w.val) : o.elim 0 (f ·.val) = o.elim 0 (g ·.val) := by
        cases o with | none => rfl | some w => exact h w rfl
      rw [one (f := (x' · l)) fun w q => hy _ (.inl (.inr ⟨w, q, rfl⟩)), one (f := (x' · l)) fun w q => hy _ (.inr ⟨w, q, rfl⟩), one (f := (u' · l)) hv, e]
    by_cases h : L.ring = .Bit ∧ 0 < L.count.val
    · refine ⟨(x · (cut L.count.val l)), (u · (cut L.count.val l)), fun w q => ?_, fun p q => eu (h.1 ▸ b p q) h.2 l, r L m h.1 s d p _ (cut_lt h.2)⟩
      obtain ⟨k, i, e⟩ := a w q
      exact ex (i.2.1.trans h.1) (i.2.2.trans (e h.1)) l
    · refine ⟨0, 0, fun w q => if_neg fun bit => ?_, fun p q => if_neg (by rw [(b p q).2.1, (b p q).2.2.1]; exact h), ?_⟩
      · obtain ⟨k, i, e⟩ := a w q
        have ring := i.2.1.symm.trans bit
        exact h ⟨ring, by rw [← e ring, ← i.2.2]; exact (nodes w i.1).2.1⟩
      · cases L.form.linear <;> cases L.wire <;> cases L.public <;> simp

theorem closed {c : Program} (nodes : ∀ w < c.plan.nodes.val.length, NodeOk c.plan w) (rows : ∀ L ∈ c.plan.lines.val, Even c.plan L) : Closed c := by
  refine ⟨fun op m => ?_, fun L m => ⟨fun a q => ?_, fun a q => ?_, fun p q => ((rows L m).2 p q).1⟩⟩
  · obtain ⟨n, q, rfl⟩ := List.mem_map.1 m
    clear m
    obtain ⟨w, lt, rfl⟩ := List.getElem_of_mem q
    obtain ⟨-, -, -, -, h⟩ := nodes w lt
    rw [Batch.Proof.node_eq lt]
    generalize (node c.plan w).op = op at h
    cases op <;> simp only [operands, coefficients, Feeds, IsShown, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil] at h ⊢ <;> grind
  · exact ((rows L m).1 a (List.mem_append_left _ q)).elim fun _ h => h.1.1
  · exact ((rows L m).1 a.val (List.mem_append_right _ (List.mem_map_of_mem (Option.mem_toList.2 q)))).elim fun _ h => h.1.1

theorem evens : Evens := fun c => by
  intro P
  have of {L : Line} (a : ∀ w ∈ formWires L.form, IsWire P w L.ring L.count.val) (b : ∀ w ∈ L.wire, IsWire P w.val L.ring L.count.val) :
      ∀ w ∈ formWires L.form ++ L.wire.toList.map (·.val), ∃ k, IsWire P w L.ring k ∧ (L.ring = .Bit → k = L.count.val) := fun w q => by
    refine ⟨_, (List.mem_append.1 q).elim (a w) fun q => ?_, fun _ => rfl⟩
    obtain ⟨y, m, e⟩ := List.mem_map.1 q
    exact e ▸ b y (Option.mem_toList.1 m)
  refine ⟨fun R _ C L ne h => ?_, fun n f i h => ⟨of h.2.2.2.2.1 h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, closed⟩
  unfold Check.RowOk at h
  split at h
  · exact ⟨of h.2.2.1.2.2 h.2.2.2.1, h.2.2.2.2⟩
  · obtain ⟨ring, -, e, -, w, p, a, q, i⟩ := h
    refine ⟨fun y m => ⟨P.terms.slots.val, ?_, fun bit => absurd (ring ▸ bit) ne⟩, by simp [p]⟩
    obtain rfl : y = a.val := by simpa [formWires, e, w, show L.form.linear = some a from q] using m
    exact i

end Refine.SeedEngine.Laws
