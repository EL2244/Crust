import Refine.GyreHelpedBatch.Proof.Play.Good
import Refine.GyreHelpedBatch.Proof.SoundRun
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Circuit.Natural
/-! # The shape of a batch's plan does not depend on what a helper holds -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

abbrev nil : Fq →ₗ[Fq] PUnit.{1} := 0
/-- The plan of a batch of `t` groups with all held values forgotten. -/
def skel (c : Scene) (t : ℕ) : Plan c.k PUnit.{1} (Fin t → Circuit.Out c.k PUnit.{1}) :=
  batch c.g 0 (t * Circuit.size c.k) (t * Circuit.shows c.k) 0 0 (Circuit.groups 0 t 0 0)
abbrev forget {t : ℕ} (o : Fin t → Circuit.Out c.k Fq) : Fin t → Circuit.Out c.k PUnit.{1} := fun b => (o b).map nil
theorem groups_nil {κ : ℕ} (B : ℕ) (A : Mat) :
    Circuit.groups (0 : (Fin κ → Fq) →ₗ[Fq] PUnit.{1}) B A 0 = Circuit.groups 0 B 0 0 := by
  have e : (Gyre.Circuit.matAct A : Vec 5 PUnit.{1} → Vec 6 PUnit.{1}) = Gyre.Circuit.matAct 0 := Subsingleton.elim _ _
  unfold Circuit.groups Circuit.prepare Circuit.prepareBy
  rw [e]
theorem plan_skel (j : Fin c.M) (t : ℕ) (A : Mat) (τ τ' : ℕ → Fq) :
    (batch c.g (At c.k (helperPt j)) (t * Circuit.size c.k) (t * Circuit.shows c.k) τ τ'
      (Circuit.groups (At c.k (helperPt j)) t A τ)).map nil forget = skel c t := by
  rw [Check.natural, Circuit.natural, skel, ← groups_nil t A]
  congr 1 <;> first | exact Subsingleton.elim _ _ | (congr 1 <;> exact Subsingleton.elim _ _)
theorem sizes_randoms (κ B : ℕ) : (sizes κ B).randoms = B * Circuit.size κ := by
  simp only [sizes, Sizes.randoms, Circuit.size, Nat.mul_add]
theorem sizes_covers (κ B : ℕ) : (sizes κ B).covers = B * Circuit.shows κ := by
  have : (Circuit.keptList κ).length ≤ Circuit.shows κ := Nat.le_add_left _ _
  simp only [sizes, Sizes.covers, ← Nat.mul_add, Nat.add_sub_cancel' this]
variable {O key}
theorem node_part (O : Oracles) (e : Entry c) (A : Mat) (y : Helper c.g) : y.node O (e.part key A) =
    (batch c.g (At c.k (helperPt e.j)) (e.t * Circuit.size c.k) (e.t * Circuit.shows c.k) (y.held O (e.part key A) 0).1
      (y.held O (e.part key A) 1).1 (Circuit.groups (At c.k (helperPt e.j)) e.t A (y.held O (e.part key A) 0).1)).run y.view := by
  rw [← sizes_randoms, ← sizes_covers]; rfl
theorem node_skel (O : Oracles) (e : Entry c) (A : Mat) (y : Helper c.g) :
    (y.node O (e.part key A)).map nil forget = (skel c e.t).run y.view := by
  rw [node_part, ← Plan.run_map, plan_skel]
theorem blank_skel (e : Entry c) : (e.blank O key).map nil forget = (skel c e.t).run e.y.view := node_skel O e 0 e.y

/-- The model's process that an entry stands for. -/
def procOf (O : Oracles) (key : Keys c) (e : Entry c) (pk : Rho × Vec 6 Fq) : Proc c.p c.k :=
  ⟨.inl e.j, e.r, e.t, some e.ns, pk, (List.range e.y.counts.length).map (e.named O key · true), e.y.counts,
    (List.range e.y.got.length).map (e.named O key · false), e.y.got.map fun v => Sum.elim v fun _ => [], e.y.view, false⟩
variable {ω : Table c.p lock} {e : Entry c} {m : Proc c.p c.k}
theorem Live.eq (h : Live O key ω e m) {pk} (f : m.party = .inl e.j ∧ m.run = e.r ∧ m.task = e.t ∧ m.pk = pk) : m = procOf O key e pk := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := f
  cases m
  simp only at *
  subst_vars
  rfl
theorem sign_skel (e : Entry c) (pk) (V) :
    ((procOf O key e pk).signAt GyreHelped.expand ω V).map nil forget = (skel c e.t).run V := by
  rw [← plan_skel e.j e.t (GyreHelped.expand pk.1), Plan.run_map]; rfl
/-- **At a passed view** the plan on public values passes with the same `D` and void flags. -/
theorem blank_pass (h : Live O key ω e m) {pk} (f : m.party = .inl e.j ∧ m.run = e.r ∧ m.task = e.t ∧ m.pk = pk)
    {outs : Fin e.t → Circuit.Out c.k Fq} (p : HEq (m.signAt GyreHelped.expand ω m.view) (Plan.pass outs : Plan c.k Fq _)) :
    ∃ o, e.blank O key = .pass o ∧ ∀ g, (o g).d = (outs g).d ∧ (o g).void = (outs g).void := by
  obtain rfl := h.eq f
  have e1 := (blank_skel (O := O) (key := key) e).trans (sign_skel (O := O) (key := key) (ω := ω) e pk e.y.view).symm
  rw [show (procOf O key e pk).signAt GyreHelped.expand ω e.y.view = .pass outs from eq_of_heq p] at e1
  obtain ⟨o, e2, e3⟩ := Plan.map_eq_pass e1
  exact ⟨o, e2, fun g => ⟨(congrArg (·.d) (congrFun e3 g)).symm, (congrArg (·.void) (congrFun e3 g)).symm⟩⟩

/-! ## At most two dealings and two takes -/

/-- On each path the plan deals at most `d` times and takes at most `t` times. -/
def Few {κ : ℕ} {S α : Type} : Plan κ S α → ℕ → ℕ → Prop
  | .deal _ _ k, d, t => 1 ≤ d ∧ Few k (d - 1) t
  | .take k, d, t => 1 ≤ t ∧ Few k d (t - 1)
  | .show _ k, d, t => ∀ o, Few (k o) d t
  | .echo k, d, t => Few k d t
  | .list _ k, d, t => ∀ o, Few (k o) d t
  | .coin _ k, d, t => ∀ o, Few (k o) d t
  | .sealed _ k, d, t => ∀ o, Few (k o) d t
  | .pass _, _, _ => True
  | .stop, _, _ => True
section Few
variable {S α : Type} [AddCommGroup S] [Module Fq S] {g : Geometry} (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
theorem few_folds (τ' last) (hl : ∀ i F G H, Few (last i F G H : Plan g.κ S α) 0 0) (fuel f i len u v z) :
    Few (foldsTo g pub τ' last fuel f i len u v z) 0 0 := by
  induction fuel generalizing f i len u v z with
  | zero => trivial
  | succ n ih =>
    unfold foldsTo
    split_ifs <;> intro o ps r <;> dsimp only <;> split_ifs <;> first | trivial | exact ih .. | exact hl ..
theorem few_batch (n nC τ τ') (x : Circ g.κ S α) : Few (batch g pub n nC τ τ' x) 2 2 := by
  have plan (x : Circ g.κ S α) (log) : Few (x.plan (fun a log => check g pub n τ τ' log (.pass a)) log) 1 1 := by
    induction x generalizing log with
    | ask v k ih => exact fun o => ih o _
    | ret a =>
      show Few (check g pub n τ τ' log (.pass a)) 1 1
      simp only [check_to]
      unfold checkTo
      dsimp only
      split_ifs
      · trivial
      · refine ⟨le_rfl, le_rfl, fun _ γ => few_folds pub _ _ (fun i F G H => ?_) _ _ _ _ _ _ _⟩
        intro δ ps
        dsimp only
        split_ifs <;> trivial
  unfold batch
  split_ifs
  · trivial
  · exact ⟨by omega, by omega, plan x []⟩
omit [AddCommGroup S] [Module Fq S] in
theorem Few.run {κ : ℕ} {K : Plan κ S α} {d t} (h : Few K d t) (V : List (Input κ)) (ne : K.run V ≠ .stop) :
    ∃ d' t', Few (K.run V) d' t' ∧ dealsOf V + d' = d ∧ takesIn V + t' = t := by
  induction V generalizing K d t with
  | nil => exact ⟨d, t, h, by simp [dealsOf], by simp [takesIn]⟩
  | cons i V ih =>
    have ne' : (K.after i).run V ≠ .stop := ne
    have go {d₁ t₁} (h₁ : Few (K.after i) d₁ t₁) (e1 : (if i = .dealt then 1 else 0) + d₁ = d) (e2 : (if i = .taken then 1 else 0) + t₁ = t) :
        ∃ d' t', Few (K.run (i :: V)) d' t' ∧ dealsOf (i :: V) + d' = d ∧ takesIn (i :: V) + t' = t := by
      obtain ⟨d', t', h2, h3, h4⟩ := ih h₁ ne'
      refine ⟨d', t', h2, ?_, by rw [Shape.takesIn_cons]; omega⟩
      rw [dealsOf, List.countP_cons, ← dealsOf]; simp only [decide_eq_true_eq]; omega
    cases K <;> cases i <;> first
      | exact absurd (Shape.run_stop V) ne'
      | exact go h.2 (by have := h.1; simp; omega) (by simp)
      | exact go h.2 (by simp) (by have := h.1; simp; omega)
      | exact go (d₁ := d) (t₁ := t) h (by simp) (by simp)
      | exact go (d₁ := d) (t₁ := t) (h _) (by simp) (by simp)
      | exact go (d₁ := d) (t₁ := t) (by simp only [Plan.after]; split_ifs; exacts [h _, trivial]) (by simp) (by simp)
end Few
theorem Few.deal {κ : ℕ} {S α : Type} {r s} {k : Plan κ S α} {d t} (h : Few (.deal r s k) d t) : 1 ≤ d := h.1
attribute [local irreducible] Few batch in
theorem few_skel (c : Scene) (t : ℕ) : Few (skel c t) 2 2 := by unfold skel; exact few_batch (g := c.g) _ _ _ _ _ _
attribute [irreducible] skel
theorem skel_takes {t V} (ne : (skel c t).run V ≠ .stop) : takesIn V ≤ 2 := by
  obtain ⟨_, _, -, -, h⟩ := Few.run (few_skel c t) V ne; omega
theorem skel_deals {t V r s k} (h : (skel c t).run V = .deal r s k) : dealsOf V < 2 := by
  obtain ⟨_, _, f, h1, -⟩ := Few.run (few_skel c t) V (fun e => by cases h.symm.trans e)
  rw [h] at f
  have := f.deal; omega
end Refine.GyreHelpedBatch.Play
