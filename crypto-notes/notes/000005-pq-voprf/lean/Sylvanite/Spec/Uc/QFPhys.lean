import Sylvanite.Spec.Math.Uc.QFTrans
import Sylvanite.Spec.Lemmas.Math.Quantum.PhysAlgMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.PhysAlg
/-!
The transformer of the foreign hop (Spec/Math/Uc/QForeignDefs.lean) as a quantum program. It keeps
`K` as a compressed database. To answer a query to `T` it finds the key of the column and the name of the input coherently, in a work
register, queries the outer oracle at the name, and clears the work register again.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

/-! ### Running a program without coins in superposition -/
section Walk
variable {Z β : Type} {RZ : Z → Type} [DecidableEq Z] (dom : Finset Z)

variable (RZ) in
/-- A place for one query and its answer. -/
abbrev Slot := Option (Σ z : dom, RZ z)

variable {dom}
/-- The continuation, if the slot holds an answer to `z`. -/
def Slot.feed {z : Z} (k : RZ z → Comp Z RZ β) : Slot RZ dom → Option (Comp Z RZ β)
  | some ⟨z', r⟩ => if h : z'.1 = z then some (k (h ▸ r)) else none
  | none => none

/-- What remains of the program after the first `j` slots. -/
def slotWalk (f : ℕ → Slot RZ dom) : ℕ → Comp Z RZ β → Option (Comp Z RZ β)
  | 0, c => some c
  | j + 1, c => (slotWalk f j c).bind fun
    | .query _ k => (f j).feed k
    | c => some c

/-- Query number `j`. -/
def nextQ (f : ℕ → Slot RZ dom) (j : ℕ) (c : Comp Z RZ β) : Option dom :=
  (slotWalk f j c).bind fun
    | .query z _ => if h : z ∈ dom then some ⟨z, h⟩ else none
    | _ => none

/-- The result after `n` slots. -/
def result (f : ℕ → Slot RZ dom) (n : ℕ) (c : Comp Z RZ β) : Option β :=
  (slotWalk f n c).bind fun
    | .pure a => some a
    | _ => none

variable (RZ dom) in
abbrev Work (n : ℕ) := Fin n → Slot RZ dom
noncomputable instance (n) : DecidableEq (Work RZ dom n) := Classical.decEq _
noncomputable instance : DecidableEq (Slot RZ dom) := Classical.decEq _

def Work.get {n} (w : Work RZ dom n) (i : ℕ) : Slot RZ dom := if h : i < n then w ⟨i, h⟩ else none

/-- Writes or erases the answer at `z` in slot `j`. -/
noncomputable def Work.flip {n} (H : ∀ z, RZ z) (j : Fin n) (z : Option dom) (w : Work RZ dom n) :
    Work RZ dom n :=
  Function.update w j (Equiv.swap none (z.map fun z => ⟨z, H z⟩) (w j))

theorem slotWalk_congr {f f' : ℕ → Slot RZ dom} {j} (h : ∀ i < j, f i = f' i) (c : Comp Z RZ β) :
    slotWalk f j c = slotWalk f' j c := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [slotWalk, ih fun i hi => h i (by omega), h j (by omega)]

theorem nextQ_flip {n} (H j z) (w : Work RZ dom n) (c : Comp Z RZ β) :
    nextQ (w.flip H j z).get j c = nextQ w.get j c := by
  rw [nextQ, nextQ, slotWalk_congr fun i hi => ?_]
  simp only [Work.get, Work.flip]
  split_ifs with h
  · rw [Function.update_of_ne fun e => by cases e; simp at hi]
  · rfl

theorem Work.flip_flip {n} (H j z) (w : Work RZ dom n) : (w.flip H j z).flip H j z = w := by
  simp [flip]
end Walk

def Query.ext {Q : Type} {R : Q → Type} {M : Reg Q} {X : Type} [Fintype X] [DecidableEq X]
    (q : Query R M) (x₀ : X) : Query R (M.ext x₀) where
  at' b := q.at' b.1
  σ H := Equiv.prodCongr (q.σ H) (Equiv.refl _)
  dom b := q.dom b.1
  reads H H' b h := Prod.ext (q.reads H H' b.1 h) rfl
  keeps H b := q.keeps H b.1

theorem onDb_mul {Q : Type} {R : Q → Type} {M : Reg Q} [DecidableEq Q] [∀ q, Fintype (R q)]
    (A B : Matrix M.W M.W ℂ) : onDb R A * onDb R B = onDb R (A * B) := by
  ext v w
  by_cases h : v.2 = w.2
  · simp [onDb, Matrix.mul_apply, Fintype.sum_prod_type, h]
  · have : ∀ d, ¬ (d = w.2 ∧ v.2 = d) := fun d e => h (e.2.trans e.1)
    simp [onDb, Matrix.mul_apply, h, ← ite_and, this]

namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  (F : Foreign RK T RZ N Ref Key Ld CK) [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A]
  [DecidableEq A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N]
  {M : Reg (Q3 K T Z)} {dom : Finset Z} {n : ℕ}

/-- Where an input of `T` is read: at its name under the key fixed for its column or, if nothing is
fixed, under the key that the view `p` names; in place if there is no key or no name. -/
def place (s : Ren.Fixed Ref Key) (p : Part RK) (t : T) : Comp Z RZ (T ⊕ N) := do
  let some k ← (s.lookup (F.col t)).elim (F.find p (F.col t)) pure | pure (.inl t)
  (·.elim (.inl t) .inr) <$> F.name k t

variable (N M dom) in
/-- The inputs of the outer oracle that are read in superposition. -/
noncomputable def outerD : Finset (Q2 T N Z) :=
  (Finset.univ : Finset (T ⊕ N)).disjSum (dom ∪ M.D.toRight.toRight)

variable (A M dom n) in
noncomputable abbrev wide : Reg K := (base A M).ext (fun _ => none : Work RZ dom n)
variable (RK A N M dom n) in
noncomputable abbrev joint : Reg (Q2 T N Z) := (wide (RZ := RZ) A M dom n).withDb RK (outerD N M dom)
variable (RK RZ A N M dom n) in
abbrev OProg := Prog (R2 A RZ) (joint (RZ := RZ) RK A N M dom n) (Q2 T N Z) (R2 A RZ)
variable (RK RZ A N M dom) in
abbrev Mix := Mixed RK (base A M) (R2 A RZ : Q2 T N Z → Type) (outerD N M dom)

/-- The classical table of `K` and the fixed keys. -/
abbrev St (RK : K → Type) (Ref Key : Type) := Log K RK × Ren.Fixed Ref Key

def tOf : Option (Q2 T N Z) → Option T
  | some (.inl (.inl t)) => some t
  | _ => none

variable (m : Mix RK RZ A N M dom) (s : St RK Ref Key)

/-- The query that slot `j` answers in basis state `b`. -/
noncomputable def need (j : ℕ) (b : (joint (RZ := RZ) RK A N M dom n).W) : Option dom :=
  (tOf (m.rgt b.1.1)).bind fun t => nextQ (Work.get b.1.2) j (F.place s.2 (view s.1 b.2) t)

theorem need_flip (H) (j : Fin n) (z w k db) : F.need (n := n) m s j ((w, Work.flip H j z k), db) =
    F.need m s j ((w, k), db) := by simp only [need, nextQ_flip]

/-- One step of the search for the name. -/
noncomputable def slotQ (j : Fin n) : Query (R2 A RZ) (joint (RZ := RZ) RK A N M dom n) where
  at' b := (F.need m s j b).map fun z => .inr z.1
  σ H := Function.Involutive.toPerm
    (fun b => ((b.1.1, Work.flip (fun z => H (.inr z)) j (F.need m s j b) b.1.2), b.2))
    fun ⟨⟨w, k⟩, db⟩ => by dsimp only; rw [F.need_flip, Work.flip_flip]
  dom b c h := by
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [outerD]
  reads H H' b h := by
    cases e : F.need m s j b with
    | none => simp [e, Work.flip]
    | some z => simp [e, Work.flip, h (.inr z) (by simp [e])]
  keeps H b := congrArg (Option.map _) (F.need_flip m s _ j _ _ _ _)

/-- The outer input at which `x` is read, by the work register. -/
noncomputable def moved (k : Work RZ dom n) (p : Part RK) : Q2 T N Z → Q2 T N Z
  | .inl (.inl t) => .inl ((result k.get n (F.place s.2 p t)).getD (.inl t))
  | x => x

/-- The function `H` read at the moved inputs. -/
noncomputable def through (k : Work RZ dom n) (p : Part RK) (H : ∀ x : Q2 T N Z, R2 A RZ x) :
    ∀ x : Q2 T N Z, R2 A RZ x
  | .inl (.inl t) => H (.inl ((result k.get n (F.place s.2 p t)).getD (.inl t)))
  | x => H x

/-- The query itself. -/
noncomputable def midQ : Query (R2 A RZ) (joint (RZ := RZ) RK A N M dom n) where
  at' b := (m.rgt b.1.1).map (F.moved s b.1.2 (view s.1 b.2))
  σ H := Equiv.prodCongrLeft fun db => Equiv.prodCongrLeft fun k =>
    (m.q (F.through s k (view s.1 db) H)).σ (view s.1 db).total
  dom b c h := by
    obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 h
    rcases x with (t | x) | z
    · simp [moved, outerD]
    · exact m.dom _ _ e
    · exact m.dom _ _ e
  reads H H' b h := Prod.ext (Prod.ext (m.reads _ _ _ _ fun c e => by
    have := h _ (by rw [e]; rfl)
    rcases c with (t | x) | z <;> exact this) rfl) rfl
  keeps H b := congrArg (Option.map _) (m.keeps _ _ _)

def op (o : Op (R2 A RZ) (joint (RZ := RZ) RK A N M dom n)) : OProg RK RZ A N M dom n (OpR o) :=
  ask (Q := Op _ _ ⊕ Q2 T N Z) (R := SumR OpR (R2 A RZ)) (.inl o)

noncomputable def slots : List (Fin n) → OProg RK RZ A N M dom n Unit
  | [] => pure ()
  | j :: l => op (.query (F.slotQ m s j)) >>= fun _ => slots l

/-- Decompress, find the name, query, clear, compress. -/
noncomputable def renamed : OProg RK RZ A N M dom n Unit := do
  let sw := COp.swap (β := Unit) s.1 (.ofQuery (m.any.ext fun _ => none))
  sw.run
  F.slots m s (List.finRange n)
  op (.query (F.midQ m s))
  F.slots m s (List.finRange n).reverse
  sw.run

/-- A query of the context. -/
noncomputable def ofQ (q : Query (R3 RK A RZ) M) : Mix RK RZ A N M dom where
  q H := (mixQ (N := N) (fun z => H (.inr z)) q).q fun x => H (.inl x)
  rgt b := (q.at' b.1).bind fun
    | .inl _ => none
    | .inr (.inl t) => some (.inl (.inl t))
    | .inr (.inr z) => some (.inr z)
  same _ _ := rfl
  dom b c h := by
    rcases e : q.at' b.1 with _ | _ | t | z <;> simp [e] at h <;> subst h
    · simp [outerD]
    · have := q.dom _ _ e
      simp [outerD, this]
  reads G H H' b h := Prod.ext (q.reads _ _ b.1 fun c e => by
    rcases c with c | t | z
    · rfl
    · exact h (.inl (.inl t)) (by simp [e])
    · exact h (.inr z) (by simp [e])) rfl
  keeps G H b := by simp [mixQ, q.keeps]

/-- A classical query to `T`, made into the ancilla. -/
noncomputable def ofT (t : T) : Mix RK RZ A N M dom where
  q H := (mixT (N := N) t).q fun x => H (.inl x)
  rgt _ := some (.inl (.inl t))
  same _ _ := rfl
  dom _ _ h := by cases h; simp [outerD]
  reads G H H' b h := by simp [mixT, h _ rfl]
  keeps _ _ _ := rfl

/-- A classical read of `K` or `Z`. An entry found empty gives a default value. -/
noncomputable def readC : ∀ x : K ⊕ Z, Log K RK → OProg RK RZ A N M dom n (SumR RK RZ x × Log K RK)
  | .inl c, L => (·.getD (Classical.arbitrary _, L)) <$> (AP.compile (β := Unit) (.ask c) L).run
  | .inr z, L => (·, L) <$> ask (Q := Op _ _ ⊕ Q2 T N Z) (R := SumR OpR (R2 A RZ)) (.inr (.inr z))

/-- The classical calls. The first load under a reference fixes the extractor's outcome for good;
`none` leaves the column as it is, like a pin. -/
noncomputable def callP : ∀ x : Q3 K T Z ⊕ FQ Ref Ld, St RK Ref Key →
    OProg RK RZ A N M dom n (SumR (R3 RK A RZ) (FR CK) x × St RK Ref Key)
  | .inl (.inl c), s => (fun o => (o.1, o.2, s.2)) <$> readC (.inl c) s.1
  | .inl (.inr (.inr z)), s => (fun o => (o.1, o.2, s.2)) <$> readC (.inr z) s.1
  | .inl (.inr (.inl t)), s => do
    F.renamed (ofT t) s
    (fun j => (cleared (A := A) (M := M) j, s)) <$> (COp.act (β := Unit) ((clear A M).ext fun _ => none)).run
  | .inr (.pin l), s => pure ((), s.1, l.map (·, none) ++ s.2)
  | .inr (.load l), s => do
    let (o, L) ← (F.load l).sim readC s.1
    let some (ck, e) := o | pure (none, L, s.2)
    if (s.2.lookup (F.ref ck)).isSome then pure (some ck, L, s.2) else
    (fun k => (some ck, L, (F.ref ck, k) :: s.2)) <$> (COp.meas e L).run

/-! ### Locality -/
section Local
variable {m} {B : Matrix (base A M).W (base A M).W ℂ}

/-- `B ⊗ 1` on the joint register. -/
noncomputable abbrev big (B : Matrix (base A M).W (base A M).W ℂ) :=
  onDb (M := wide (RZ := RZ) A M dom n) RK (onLeft (Equiv.refl _) B)

theorem big_ne {v w} (h : big (RK := RK) (RZ := RZ) (dom := dom) (n := n) B v w ≠ 0) :
    v.2 = w.2 ∧ v.1.2 = w.1.2 ∧ B v.1.1 w.1.1 ≠ 0 := by
  simp only [onDb, onLeft, Matrix.of_apply, Equiv.refl_apply] at h
  split_ifs at h <;> simp_all

theorem big_zero {v w} (h : ¬ (v.2 = w.2 ∧ v.1.2 = w.1.2)) :
    big (RK := RK) (RZ := RZ) (dom := dom) (n := n) B v w = 0 :=
  not_not.1 fun e => h ⟨(big_ne e).1, (big_ne e).2.1⟩

theorem big_eq {v w} (h : v.2 = w.2) (h' : v.1.2 = w.1.2) :
    big (RK := RK) (RZ := RZ) (dom := dom) (n := n) B v w = B v.1.1 w.1.1 := by
  simp [onDb, onLeft, h, h']

theorem need_eq (h : m.Commutes B) {v w} (e : big B v w ≠ 0) (j) :
    F.need (n := n) m s j v = F.need m s j w := by
  obtain ⟨a, b, c⟩ := big_ne e
  simp only [need, a, b, h.rgt _ _ c]

theorem slotQ_local (h : m.Commutes B) (j : Fin n) : (Op.query (F.slotQ m s j)).Commutes (big B) := by
  have key : ∀ H v w, big B v w ≠ 0 →
      big B ((F.slotQ m s j).σ H v) ((F.slotQ m s j).σ H w) = big B v w := fun H v w e => by
    obtain ⟨a, b, -⟩ := big_ne e
    rw [big_eq a b]
    exact big_eq (v := ((v.1.1, _), v.2)) (w := ((w.1.1, _), w.2)) a
      (by dsimp only; rw [F.need_eq s h e, b])
  refine ⟨fun H v w => ?_, fun v w e => congrArg (Option.map _) (F.need_eq s h e j)⟩
  by_cases e : big B v w = 0
  · by_contra e'
    have := key H _ _ (e ▸ e')
    have inv : ∀ v, (F.slotQ m s j).σ H ((F.slotQ m s j).σ H v) = v := ((F.slotQ m s j).σ H).left_inv
    rw [inv, inv] at this
    exact e' this.symm
  · exact key H v w e

theorem midQ_local (h : m.Commutes B) : (Op.query (F.midQ (n := n) m s)).Commutes (big B) := by
  refine ⟨fun H v w => ?_, fun v w e => ?_⟩
  · by_cases a : v.2 = w.2
    · by_cases b : v.1.2 = w.1.2
      · rw [big_eq a b, big_eq (by exact a) (by exact b)]
        show B (Query.σ _ _ v.1.1) (Query.σ _ _ w.1.1) = _
        rw [a, b]; exact (h.q _).1 ..
      · exact (big_zero (by exact fun e => b e.2)).trans (big_zero fun e => b e.2).symm
    · exact (big_zero (by exact fun e => a e.1)).trans (big_zero fun e => a e.1).symm
  · obtain ⟨a, b, c⟩ := big_ne e
    simp only [midQ, a, b, h.rgt _ _ c]

theorem ext_local {Q : Type} {R : Q → Type} {M : Reg Q} {X : Type} [Fintype X] [DecidableEq X]
    {q : Query R M} {B} (h : (Op.query q).Commutes B) (x₀ : X) :
    (Op.query (q.ext x₀)).Commutes (onLeft (Equiv.refl _) B) :=
  ⟨fun H v w => if_congr Iff.rfl (h.1 ..) rfl, fun v w e => h.2 _ _ fun e' => e (by
    simp [onLeft, e'])⟩

theorem renamed_local (h : m.Commutes B) : (F.renamed (n := n) m s).Commutes (big B) := by
  have sl : ∀ l, (F.slots (n := n) m s l).Commutes (big B) := fun l => by
    induction l with
    | nil => exact .pure _
    | cons j l ih => exact (Prog.Commutes.askOp (F.slotQ_local s h j)).bind fun _ => ih
  have sw := COp.swap_commutes (β := Unit) (RY := (R2 A RZ : Q2 T N Z → Type)) (R₂ := R2 A RZ)
    (D₂ := outerD N M dom) (M := wide (RZ := RZ) A M dom n)
    (m := .ofQuery (m.any.ext fun _ => none)) ⟨fun _ => ext_local (h.q _) _, fun _ _ _ => rfl⟩ s.1
  exact sw.bind fun _ => (sl _).bind fun _ =>
    (Prog.Commutes.askOp (F.midQ_local s h)).bind fun _ => (sl _).bind fun _ => sw

theorem readC_local (x L) :
    (readC (RK := RK) (RZ := RZ) (N := N) (dom := dom) (n := n) x L).Commutes (big B) := by
  cases x
  exacts [(AP.compile_commutes _ _).map _, (Prog.Commutes.askCall _).map _]

variable {C : Matrix M.W M.W ℂ}

theorem clear_local (j) : onLeft (Equiv.refl _) C * (clear A M).K j =
    (clear A M).K j * onLeft (Equiv.refl _) C :=
  toMatrix_comm fun ψ => by
    funext b
    generalize (Fintype.equivFin (Option A)).symm j = o
    by_cases h : b.2 = none <;> cases o <;>
      simp [clearK, h, Matrix.mulVec, dotProduct, onLeft, Fintype.sum_prod_type]

theorem callP_local (x) : (F.callP (dom := dom) (n := n) x s).Commutes
    (big (A := A) (onLeft (Equiv.refl _) C)) := by
  rcases x with (c | t | z) | l | l
  · exact (readC_local _ _).map _
  · refine (F.renamed_local s ⟨fun H => ⟨fun G v w => ?_, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩).bind
      fun _ => (perform_commutes fun j ψ => ?_).map _
    · exact if_congr (Equiv.apply_eq_iff_eq _) rfl rfl
    · rw [← onDb_mulVec, ← onDb_mulVec, ← onDb_mulVec, ← onDb_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, onDb_mul, onDb_mul]
      exact congrArg (onDb RK · |>.mulVec ψ) ((onLeft_mul ..).trans
        ((congrArg _ (clear_local j).symm).trans (onLeft_mul ..).symm))
  · exact (readC_local _ _).map _
  · exact .pure _
  · refine (Prog.Commutes.sim readC_local _ _).bind ?_
    rintro ⟨_ | ⟨ck, e⟩, L⟩
    · exact .pure _
    · dsimp only; split_ifs
      exacts [.pure _, (COp.meas_commutes _ _).map _]
end Local

variable (M n) in
/-- The joint basis as the context's basis times the rest. -/
def split : (joint (RZ := RZ) RK A N M dom n).W ≃
    M.W × (Option A × Work RZ dom n × Db RK (wide (RZ := RZ) A M dom n)) where
  toFun b := (b.1.1.1, b.1.1.2, b.1.2, b.2)
  invFun b := (((b.1, b.2.1), b.2.2.1), b.2.2.2)

theorem onLeft_split [i : DecidableEq (Option A × Work RZ dom n × Db RK (wide (RZ := RZ) A M dom n))]
    (C : Matrix M.W M.W ℂ) : onLeft (split (RK := RK) (RZ := RZ) (A := A) (N := N) (dom := dom) M n) C =
      big (onLeft (Equiv.refl _) C) := by
  ext v w
  by_cases a : v.2 = w.2 <;> by_cases b : v.1.2 = w.1.2 <;> by_cases c : v.1.1.2 = w.1.1.2 <;>
    simp [onDb, onLeft, split, a, b, c]

variable (A M dom) in
/-- The transformer, for searches and names of at most `d` queries each. -/
noncomputable def phys (d : ℕ) : Renamer (RK := RK) (T := T) (RZ := RZ) (N := N) (Ref := Ref)
    (Key := Key) (Ld := Ld) (CK := CK) A M where
  Z := Option A × Work RZ dom (2 * d) × Db RK (wide (RZ := RZ) A M dom (2 * d))
  decZ := Classical.decEq _
  reg := joint (RZ := RZ) RK A N M dom (2 * d)
  e := split M _
  z₀ := (none, fun _ => none, fun _ => none)
  init_eq w := by
    simp only [start, split, Equiv.coe_fn_mk, Prod.mk.injEq]
    split_ifs <;> simp_all
  σ := St RK Ref Key
  init := ([], [])
  query q s := (fun _ => s) <$> F.renamed (ofQ q) s
  call := F.callP
  query_local q s C h := by
    rw [@onLeft_split]
    exact (F.renamed_local s ⟨fun H => ext_local (q := q.left _) ⟨fun _ => h.1 _, fun v w e => by
      simp [Query.left, h.2 v w e]⟩ none, fun v w e => by
        simp [ofQ, h.2 v.1 w.1 fun e' => e (by simp [onLeft, e'])]⟩).map _
  call_local x s C := by rw [@onLeft_split]; exact F.callP_local s x
  key s r := (s.2.lookup r).join

end Foreign
end Sylvanite.Quantum
