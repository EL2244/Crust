import Graupel.Flat.Proof.Agree.Host
import Graupel.Flat.Proof.Seals.Via
/-! # Flat Graupel, from pads to sums: the first and last steps, and lost runs -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Up (val_call avg_under host_on law_side yields_side val_route val_yields)
open scoped ENNReal
open Graupel.Proof.Commit (leaves_then late_keeps)
open Graupel.Proof.Up (first_under first_on fin_on kept_law)
variable {E : Evaluator} {δ : Type} (G : Ground E)

/-! ## Lost runs -/
def Dead (t : Left E) : Prop := ¬ Apart G.F t.1.2.1.listed ∨ t.1.2.2.1.clash
theorem leaves_via {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) {P : α → Prop}
    {p : Prog Z V α} (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact Commit.leaves_bind (Commit.leaves_true _) fun a _ => ih a (h a)
theorem sending_keeps (d) (x : Op E) (s : Notes E × Commit.Late seals) : Leaves
    (fun r => s.1.listed ⊆ r.2.1.listed ∧ (s.2.1.clash → r.2.2.1.clash)) (sending G.F G.C d lotL upL drawL padL x s) := by
  have same := List.Subset.refl s.1.listed
  have lot (y) : Leaves (fun r => s.2.1.clash → r.2.1.clash) (lotL y s.2) :=
    leaves_via _ (Commit.leaves_mono (late_keeps ..) fun _ k => k.clash)
  rcases x with z | y | n | n | _ | _ | _ | _ | _ <;> rw [sending]
  · exact leaves_then (lot _) fun _ k => ⟨same, k⟩
  · exact ⟨List.subset_cons_self .., id⟩
  · cases handle n; exacts [⟨same, id⟩, leaves_then (lot _) fun _ k => ⟨same, k⟩]
  · cases handle n; exacts [⟨same, id⟩, leaves_then (lot _) fun _ k => ⟨same, k⟩]
  · exact leaves_then (lot _) fun _ k => ⟨same, k⟩
  all_goals exact Commit.leaves_map _ fun _ => ⟨same, id⟩
theorem stay (x t) (d : G.Dead t) : ∀ r ∈ (G.HL x t).support, G.Dead r.2 := by
  intro r m
  obtain ⟨u, mu, e⟩ := (PMF.mem_support_map_iff ..).1 m
  subst e
  have := (kept_law (P := fun _ => True)
    (P' := fun r => t.1.2.1.listed ⊆ r.2.2.1.listed ∧ (t.1.2.2.1.clash → r.2.2.2.1.clash)) (fun _ _ _ _ _ => trivial)
    (leaves_then (G.sending_keeps _ x t.1.2) fun a k => k) t.2 trivial u mu).2
  exact d.imp (mt fun a => Apart.mono a this.1) this.2

/-! ## The last steps -/
/-- The output is a forgery on a message whose μ is not in l. -/
def Won (pk : PK) (o : Signer.Output) (l : List Bytes) : Prop :=
  ∃ f ∈ o, Sign.Valid (shakeAt G.top) pk f ∧ Hops.Core.muOf (shakeAt G.top) pk f.1 ∉ l
theorem yields_forges {Q X : Type} {R : Q → Type} {ev : Prog Q R δ → X} {up : (z : Top) → Prog Q R z.Ans}
    (h : ∀ z, Yields ev (up z) (G.top z)) (pk o l) :
    Yields ev (Signer.forges pk (fun y => up (.inner (.inl (.H y)))) l o) (decide (G.Won pk o l)) := by
  rcases o with _ | f
  · exact (by simp [Won] : false = decide (G.Won pk none l)) ▸ .pure _
  · refine (Sign.yields_verify (v := shakeAt G.top) (fun _ => h _) _ _ _).bind
      ((Sign.yields_digest (v := shakeAt G.top) (fun _ => h _) _ _).bind ?_)
    convert Yields.pure (ev := ev) _ using 2
    simp [Won]
theorem left_fin (o) (t : Left E) : (leftBox G.F G.T G.C G.g).fin o t ≤
    if G.Won t.1.1.table.pk o (t.1.2.1.freed G.C t.1.1.κ) ∧ ¬ G.Dead t then 1 else 0 := by
  refine ((val_map ..).trans ((val_map ..).trans (val_yields (G.yields_forges (G.yields_upL _ _) _ _ _)))).trans_le ?_
  refine (fin_on ..).trans_le ?_
  split_ifs with c
  · exact PMF.coe_le_one ..
  · refine le_of_eq ((PMF.pure_apply_of_ne _ _ fun e => c ?_))
    have e := e.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
    exact ⟨e.1.1.1, fun d => d.elim (· e.1.1.2) (by simp [e.1.2])⟩
theorem right_fin (o) (t : Right) (won : G.Won t.2.1.1.table.pk o (freedOf t.2.1.1.κ t.2.1.2.closed)) (nd : t.2.2.Nodup) :
    (rightBox G.F G.T G.C G.g).fin o t = 1 := by
  refine (val_pure ..).trans ((val_map ..).trans ((val_yields (G.yields_forges (G.yields_upH _ _) _ _ _)).trans ((fin_on ..).trans ?_)))
  simp only [won, nd, decide_true, Bool.and_self]
  exact PMF.pure_apply_self _
theorem lost (o t) (d : G.Dead t) : (leftBox G.F G.T G.C G.g).fin o t = 0 :=
  le_antisymm ((G.left_fin o t).trans_eq (if_neg fun c => c.2 d)) zero_le
theorem freed_le {w : World E} (z : G.Boxed w) :
    freedOf G.d.κ w.t.closed ⊆ Notes.freed G.C (⟨w.log.listed, w.closed⟩ : Notes E) G.d.κ := fun μ u => by
  simp only [freedOf, Notes.freed, List.mem_map, List.mem_filter, decide_eq_true_eq] at u ⊢
  obtain ⟨m, ⟨u, h⟩, v⟩ := u
  obtain ⟨k, P, i, all⟩ := z.closed m u
  exact ⟨(k, P, m), ⟨i, h, all⟩, v⟩
theorem fin_le {w : World E} (z : G.Boxed w) (o) :
    (leftBox G.F G.T G.C G.g).fin o (G.left w) ≤ (rightBox G.F G.T G.C G.g).fin o (G.right w) := by
  refine (G.left_fin ..).trans ?_
  split_ifs with c
  swap; · exact zero_le
  obtain ⟨f, e, a, b⟩ := c.1
  exact (G.right_fin o (G.right w) ⟨f, e, a, fun u => b (G.freed_le z u)⟩ z.once).ge

/-! ## The first steps -/
theorem left_first (F) : avg (leftBox G.F G.T G.C G.g).first F = avg (fixed G.top (dealing G.F G.T call)) fun d =>
    F ((d.table, d.z), left { G with d := d } start) := by
  refine (first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ((val_map ..).trans ?_)))
  refine (congrArg (Hop.val _ _ · _) ?_).trans (val_route (r := upL) (fun _ _ => law_side ..) ..)
  rw [via_dealing]; simp only [Commit.via_call]; rfl
theorem right_first (F) : avg (rightBox G.F G.T G.C G.g).first F = avg (fixed G.top (dealing G.F G.T call)) fun d =>
    F ((d.table, d.z), right { G with d := d } start) := by
  refine (first_under ..).trans ((first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans
    ((val_map ..).trans ?_))))
  refine (congrArg (Hop.val _ _ · _) ?_).trans ((val_route (r := upH) (fun _ _ => law_side ..) ..).trans
    (congrArg _ (funext fun d => val_pure ..)))
  rw [via_dealing]; simp only [Commit.via_call]; rfl

/-! ## A joint step and the record -/
variable {G}
theorem Step.exact {w w' : World E} {x r} (s : G.Step w x r w') :
    Exact G.F G.top x r ∧ w'.log = w.log.note G.top G.table x r := by
  rcases x with (z | c) | y | n | n | _ | _ | _ | _ | _
  · exact ⟨s.1, s.2 ▸ rfl⟩
  · exact ⟨trivial, congrArg World.log s⟩
  · exact ⟨s.1, s.2 ▸ rfl⟩
  · obtain ⟨_, _, -, -, rfl⟩ := s; exact ⟨trivial, rfl⟩
  · obtain ⟨_, _, _, _, _, -, -, -, rfl⟩ := s
    refine ⟨trivial, ?_⟩
    unfold revealed; split_ifs <;> rfl
  · obtain ⟨_, -, rfl⟩ := s; exact ⟨trivial, rfl⟩
  · obtain ⟨_, _, _, -, rfl, -⟩ := s; exact ⟨trivial, rfl⟩
  · obtain ⟨_, _, _, -, rfl, -⟩ := s; exact ⟨trivial, rfl⟩
  · obtain ⟨_, _, _, -, rfl, -⟩ := s; exact ⟨trivial, rfl⟩
  · obtain ⟨_, _, _, _, -, rfl, -⟩ := s; exact ⟨trivial, rfl⟩
end Graupel.Flat.Agree.Ground
