import MoulinMajority.Proof.AllKeys.Plan
import MoulinMajority.Proof.AllKeys.SetShift
import MoulinMajority.Proof.Reduction.SetLayer
open Common.Hop Moulin.Proof.Box Moulin.Proof.Chain MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.SetMany
open Classical Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover read eCell Good)
open Moulin.Proof.Chain.SetAt (blank carry down_via fixed_read down_map down_pure layer chance_proj)
open Common (Nothing)
open Shared.Gauss.Core.Anew (Low askLow down look fixed_peek down_askLow)
variable (C : Caps)

def total (l : List Kept) : ℕ := (l.map (·.tries.mus.length)).sum
def others (l : List Kept) (i : ℕ) : ℕ := ((l.eraseIdx i).map (·.tries.mus.length)).sum
def hostAll : (x : Ask) → List Kept → Shared.Gauss.Core.Anew.Low Chain.SetAt.W (x.Reply × List Kept)
  | .f y, l => (·, l) <$> askLow y
  | .join cls rho A s, l => pure (if Moulin.Proof.Passes cls.row s ∧ Good cls A then (true, l ++ [⟨cls, rho, A, s, ⟨[], []⟩⟩])
      else (false, l))
  | .use i u, l => match l[i]? with
    | some k => (fun | some x => (some x.1, l.set i { k with tries := x.2 }) | none => (none, l)) <$>
        Reduction.SetAt.tries (share C l i) k.s k.cls.row k.pk k.T u k.tries
    | none => pure (none, l)
def closeAll (o : Box.Output) (l : List Kept) : Shared.Gauss.Core.Anew.Low Chain.SetAt.W Bool := (ending o (l, blank)).via askLow
def begins : PMF (Unit × List Kept) := PMF.pure ((), [])
def projAll (σ : Store) : List Kept × ℕ × Cover := (σ.1, total σ.1, σ.2)

theorem total_at : ∀ {l : List Kept} {i : ℕ} {k : Kept}, l[i]? = some k → total l = k.tries.mus.length + others l i
  | [], _, _, h => by simp at h
  | a :: l, 0, k, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [total, others]
  | a :: l, i + 1, k, h => by
    simp only [List.getElem?_cons_succ] at h
    have := total_at h
    simp only [total, others, List.map_cons, List.sum_cons, List.eraseIdx_cons_succ] at this ⊢; omega
theorem total_set : ∀ {l : List Kept} {i : ℕ} {k : Kept} (k' : Kept), l[i]? = some k →
    total (l.set i k') = k'.tries.mus.length + others l i
  | [], _, _, _, h => by simp at h
  | a :: l, 0, k, k', h => by simp [total, others]
  | a :: l, i + 1, k, k', h => by
    simp only [List.getElem?_cons_succ] at h
    have := total_set k' h
    simp only [total, others, List.set_cons_succ, List.map_cons, List.sum_cons, List.eraseIdx_cons_succ] at this ⊢; omega

section Via
variable {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out)
theorem via_apart (pk mus m σ) : (apart call pk mus m σ : P Bool).via H = apart H pk mus m σ := by
  simp only [apart, Common.via_bind, Common.via_pure, Common.via_map, Listed.via_verify, Listed.via_digest, via_call]
end Via
theorem via_ending (o : Box.Output) (l : List Kept) (X : Cover) : (ending o (l, blank)).via (Chain.read X) = ending o (l, X) := by
  obtain ⟨f, gs⟩ := o
  rcases f with _ | ⟨i, m, s⟩
  · rfl
  · cases h : l[i]? with
    | none => simp only [ending, h]; rfl
    | some k => simp only [ending, h]; exact (Common.via_bind ..).trans (congrArg₂ _ (via_apart ..) rfl)

variable (new : Bool) (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)
theorem host_eq (x : Ask) (σ : Store) :
    (Shared.Gauss.Core.Anew.down C.opens eCell new g (hostAll C x (projAll σ).1) (projAll σ).2).map (fun r => (r.1.1, r.1.2, r.2)) =
      (fixed (fun y => g (.inr y)) (reply C (fun _ => Chain.SetAt.mode new) x σ)).map fun r => (r.1, projAll r.2) := by
  obtain ⟨l, X⟩ := σ
  cases x with
  | f y =>
    simp only [hostAll, reply, projAll, down_map, down_askLow, fixed_map, PMF.pure_map]
    rw [show fixed _ (Chain.read X y) = _ from fixed_peek _ X y]
    simp only [PMF.pure_map]
  | join cls rho A s =>
    simp only [hostAll, reply, projAll, down_pure, fixed_pure, PMF.pure_map]
    split_ifs <;> simp [total]
  | use i u =>
    cases h : l[i]? with
    | none => simp only [hostAll, reply, projAll, h, down_pure, fixed_pure, PMF.pure_map]
    | some k =>
      have e := Reduction.SetAt.tries_eq (share C l i) new g k.s k.cls.row k.pk k.T u k.tries X
      simp only [hostAll, reply, projAll, h, down_map, fixed_map, PMF.map_comp, Reduction.SetAt.code_eq]
      rw [total_at h, down_shift, show C.opens - others l i = (share C l i).opens from rfl, e, PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun y => ?_)
      rcases y with _ | y
      · simp [carry, lift, total_at h]
      · simp [carry, lift, total_set _ h]
theorem close_eq (o : Box.Output) (σ : Store) :
    (Shared.Gauss.Core.Anew.down C.opens eCell new g (closeAll o (projAll σ).1) (projAll σ).2).map Prod.fst =
      fixed (fun y => g (.inr y)) (ending o σ) := by
  obtain ⟨l, X⟩ := σ
  rw [closeAll, down_via, PMF.map_comp, ← via_ending o l X, fixed_read]; exact PMF.map_id _
theorem chance_eq (T : Tools) (B : Inner) :
    (Redraw.game Out new C.opens eCell).chance ((layer begins (hostAll C) closeAll).run B) =
      (core C fun _ => Chain.SetAt.mode new).chance B := by
  refine chance_proj T projAll (fun G => ?_) (host_eq C new) (close_eq C new) B
  simp only [begins, fixed_pure, PMF.pure_map]; rfl
end MoulinMajority.AllKeys.SetMany
