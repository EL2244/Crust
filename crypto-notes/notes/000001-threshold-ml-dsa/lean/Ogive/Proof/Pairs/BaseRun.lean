import Ogive.Proof.Pairs.BaseSafe
import Ogive.Proof.Pairs.BaseSeats
/-! # Values and traces of code on names, and real code run on names -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
variable {slots : Bool} {Γ : Setting} {α β σ ι : Type} (ans : Answers slots Γ) (t : Shadow (.pairs slots) Γ)

/-! ## Values and traces -/
section
variable (x : Code slots Γ α)
@[simp] theorem eval_codePure (a : α) : eval ans ((pure a : Code slots Γ α) t) = (a, t) := rfl
@[simp] theorem eval_codeBind (f : α → Code slots Γ β) : eval ans ((x >>= f) t) = eval ans (f (eval ans (x t)).1 (eval ans (x t)).2) := eval_bind ..
@[simp] theorem eval_codeMap (j : α → β) : eval ans ((j <$> x) t) = (j (eval ans (x t)).1, (eval ans (x t)).2) := eval_bind ..
@[simp] theorem eval_codeDiscard : eval ans (discard x t) = ((), (eval ans (x t)).2) := eval_bind ..
@[simp] theorem eval_get : eval ans ((get : Code slots Γ _) t) = (t, t) := rfl
@[simp] theorem eval_modify (j) : eval ans ((modify j : Code slots Γ _) t) = ((), j t) := rfl
@[simp] theorem eval_op (y : Op slots Γ) : eval (α := no_index (y.Reply × _)) ans (op y t) = (ans y, t) := rfl
@[simp] theorem eval_mark (e) : eval ans (mark e t) = ((), t) := rfl
@[simp] theorem eval_check (c) : eval ans (check c t) = ((), t) := rfl
theorem eval_codeIte (c : Prop) [Decidable c] (y : Code slots Γ α) : eval ans ((if c then x else y) t) = if c then eval ans (x t) else eval ans (y t) := by
  split_ifs <;> rfl
theorem eval_codeElim (o : Option β) (y : β → Code slots Γ α) : eval ans ((o.elim x y) t) = o.elim (eval ans (x t)) fun b => eval ans (y b t) := by
  cases o <;> rfl
@[simp] theorem asked_codePure (a : α) : asked ans ((pure a : Code slots Γ α) t) = [] := rfl
@[simp] theorem asked_codeBind (f : α → Code slots Γ β) :
    asked ans ((x >>= f) t) = asked ans (f (eval ans (x t)).1 (eval ans (x t)).2) ++ asked ans (x t) := asked_bind ..
@[simp] theorem asked_codeMap (j : α → β) : asked ans ((j <$> x) t) = asked ans (x t) := asked_bind ..
@[simp] theorem asked_codeDiscard : asked ans (discard x t) = asked ans (x t) := asked_bind ..
@[simp] theorem asked_get : asked ans ((get : Code slots Γ _) t) = [] := rfl
@[simp] theorem asked_modify (j) : asked ans ((modify j : Code slots Γ _) t) = [] := rfl
@[simp] theorem asked_op (y : Op slots Γ) : asked (α := no_index (y.Reply × _)) ans (op y t) = [y] := rfl
@[simp] theorem asked_mark (e) : asked ans (mark e t) = [.mark e] := rfl
@[simp] theorem asked_check (c) : asked ans (check c t) = [.check c] := rfl
theorem asked_codeIte (c : Prop) [Decidable c] (y : Code slots Γ α) : asked ans ((if c then x else y) t) = if c then asked ans (x t) else asked ans (y t) := by
  split_ifs <;> rfl
theorem asked_codeElim (o : Option β) (y : β → Code slots Γ α) : asked ans ((o.elim x y) t) = o.elim (asked ans (x t)) fun b => asked ans (y b t) := by
  cases o <;> rfl
end
section
variable (x : OptionT (Code slots Γ) α)
theorem eval_stepBind (f : α → OptionT (Code slots Γ) β) : eval ans ((x >>= f).run t) =
    (eval ans (x.run t)).1.elim (none, (eval ans (x.run t)).2) fun a => eval ans ((f a).run (eval ans (x.run t)).2) := by
  refine (eval_bind ans (x.run t) _).trans ?_
  rcases eval ans (x.run t) with ⟨_ | a, t'⟩ <;> rfl
theorem asked_stepBind (f : α → OptionT (Code slots Γ) β) : asked ans ((x >>= f).run t) =
    ((eval ans (x.run t)).1.elim [] fun a => asked ans ((f a).run (eval ans (x.run t)).2)) ++ asked ans (x.run t) := by
  refine (asked_bind ans (x.run t) _).trans (congrArg (· ++ _) ?_)
  rcases eval ans (x.run t) with ⟨_ | a, t'⟩ <;> rfl
@[simp] theorem eval_stepPure (a : α) : eval ans ((pure a : OptionT (Code slots Γ) α).run t) = (some a, t) := rfl
@[simp] theorem eval_stepFail : eval ans ((failure : OptionT (Code slots Γ) α).run t) = (none, t) := rfl
@[simp] theorem eval_stepNeed (o : Option α) : eval ans ((need o : OptionT (Code slots Γ) α).run t) = (o, t) := rfl
@[simp] theorem eval_stepTest (c : Prop) : eval ans ((test c : OptionT (Code slots Γ) Unit).run t) = (if c then some () else none, t) := rfl
@[simp] theorem eval_stepLift (y : Code slots Γ α) : eval ans ((OptionT.lift y).run t) = (some (eval ans (y t)).1, (eval ans (y t)).2) := eval_bind ..
@[simp] theorem eval_stepMk (y : Code slots Γ (Option α)) : eval ans ((OptionT.mk y).run t) = eval ans (y t) := rfl
@[simp] theorem eval_stepOrElse (s : σ) (y : OptionT (Code slots Γ) (α × σ)) : eval ans (orElse s y t) =
    ((eval ans (y.run t)).1.elim (none, s) fun r => (some r.1, r.2), (eval ans (y.run t)).2) := eval_bind ..
@[simp] theorem asked_stepPure (a : α) : asked ans ((pure a : OptionT (Code slots Γ) α).run t) = [] := rfl
@[simp] theorem asked_stepFail : asked ans ((failure : OptionT (Code slots Γ) α).run t) = [] := rfl
@[simp] theorem asked_stepNeed (o : Option α) : asked ans ((need o : OptionT (Code slots Γ) α).run t) = [] := rfl
@[simp] theorem asked_stepTest (c : Prop) : asked ans ((test c : OptionT (Code slots Γ) Unit).run t) = [] := rfl
@[simp] theorem asked_stepLift (y : Code slots Γ α) : asked ans ((OptionT.lift y).run t) = asked ans (y t) := asked_bind ..
@[simp] theorem asked_stepMk (y : Code slots Γ (Option α)) : asked ans ((OptionT.mk y).run t) = asked ans (y t) := rfl
@[simp] theorem asked_stepOrElse (s : σ) (y : OptionT (Code slots Γ) (α × σ)) : asked ans (orElse s y t) = asked ans (y.run t) := asked_bind ..
end

/-! ## No draws -/
/-- The code draws nothing, from any shadow. -/
def Still (x : Code slots Γ α) : Prop := ∀ t, NoDraw (x t)
namespace Still
variable {x y : Code slots Γ α}
theorem pure (a : α) : Still (Pure.pure a : Code slots Γ α) := fun _ => trivial
theorem bind {f : α → Code slots Γ β} (h : Still x) (h' : ∀ a, Still (f a)) : Still (x >>= f) := fun t => noDraw_bind (h t) fun r => h' r.1 r.2
theorem map (j : α → β) (h : Still x) : Still (j <$> x) := fun t => noDraw_bind (h t) fun _ => trivial
theorem discard (h : Still x) : Still (Functor.discard x) := fun t => noDraw_bind (h t) fun _ => trivial
theorem get : Still (MonadState.get : Code slots Γ _) := fun _ => trivial
theorem modify (j) : Still (_root_.modify j : Code slots Γ _) := fun _ => trivial
theorem op (z : Op slots Γ) : Still (Sym.op z) := fun _ _ => trivial
theorem mark (e : Event slots Γ) : Still (Sym.mark e) := op _
theorem check (c : Prop) : Still (Sym.check c : Code slots Γ _) := op _
theorem ite {c : Prop} [Decidable c] (h : Still x) (h' : Still y) : Still (if c then x else y) := by split_ifs <;> assumption
theorem elim {o : Option β} {f : β → Code slots Γ α} (h : Still x) (h' : ∀ b, Still (f b)) : Still (o.elim x f) := by cases o; exacts [h, h' _]
theorem each {n : ℕ} {f : Fin n → Code slots Γ α} (h : ∀ i, Still (f i)) : Still (Common.each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem forM {l : List ι} {f : ι → Code slots Γ Unit} (h : ∀ i, Still (f i)) : Still (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons i l ih => exact (h i).bind fun _ => ih
theorem look (z : Ora slots Γ) : Still (Sym.look z) := by
  rcases z with y | z
  exacts [op _, (op _).bind fun _ => (modify _).bind fun _ => pure _]
theorem run {p : Pairs.Code slots Γ α} (h : NoDraw p) : Still (Sym.run p) := fun t => noDraw_serve h (fun z s => look z s) t
theorem optionBind {x : OptionT (Code slots Γ) α} {f : α → OptionT (Code slots Γ) β} (h : Still x.run) (h' : ∀ a, Still (f a).run) : Still (x >>= f).run :=
  fun t => noDraw_bind (h t) fun | (some a, t') => h' a t' | (none, _) => trivial
theorem lift (h : Still x) : Still (OptionT.lift x).run := h.bind fun _ => pure _
theorem need (o : Option α) : Still (Ogive.need o : OptionT (Code slots Γ) α).run := pure _
theorem test (c : Prop) : Still (Ogive.test c : OptionT (Code slots Γ) Unit).run := pure _
theorem orElse {s : σ} {x : OptionT (Code slots Γ) (α × σ)} (h : Still x.run) : Still (Ogive.orElse s x) := h.map _
end Still

/-! ## Real code on names -/
/-- The shadow after public calls at the points l, the last one first. -/
def grown (G : Table slots Γ) (t : Shadow (.pairs slots) Γ) (l : List (Ora slots Γ)) : Shadow (.pairs slots) Γ := { t with
  table := fun z => if .inr z ∈ l then some (G (.inr z)) else t.table z }
variable {ans} {G : Table slots Γ}
theorem grown_table (l) (z) : (grown G t l).table z = if .inr z ∈ l then some (G (.inr z)) else t.table z := rfl
@[simp] theorem grown_nil : grown G t [] = t := by simp [grown]
@[simp] theorem grown_fails (l) : (grown G t l).fails = t.fails := rfl
@[simp] theorem grown_sent (l) : (grown G t l).sent = t.sent := rfl
@[simp] theorem grown_opens (l) : (grown G t l).opens = t.opens := rfl
@[simp] theorem grown_tosses (l) : (grown G t l).tosses = t.tosses := rfl
@[simp] theorem grown_number (l) : (grown G t l).number = t.number := rfl
@[simp] theorem grown_ready (l) : (grown G t l).ready = t.ready := rfl
theorem grown_grown (l l') : grown G (grown G t l) l' = grown G t (l' ++ l) := by
  simp only [grown, List.mem_append]; congr 1; funext z; split_ifs <;> simp_all
section
variable (h : ∀ z, ans (.pub z) = G z)
include h
theorem eval_look (z : Ora slots Γ) : eval ans (look z t) = (G z, grown G t [z]) := by
  rcases z with y | z
  · exact Prod.ext (h _) (by simp [look, grown])
  · simp only [look, eval_codeBind, eval_op, eval_modify, eval_codePure, h, grown]
    congr 2; funext y; by_cases e : y = z
    · subst e; simp
    · simp [e]
theorem eval_run (p : Pairs.Code slots Γ α) : eval ans (run p t) = (eval G p, grown G t (asked G p)) := by
  induction p generalizing t with
  | ret a => exact Prod.ext rfl (grown_nil t).symm
  | draw q k ih => exact ih _ t
  | ask z k ih =>
    refine (eval_bind ans (look z t) _).trans ?_
    rw [eval_look t h]; exact (ih _ _).trans (Prod.ext rfl (grown_grown t _ _))
theorem asked_run (p : Pairs.Code slots Γ α) : asked ans (run p t) = (asked G p).map .pub := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact ih _ t
  | ask z k ih =>
    refine (asked_bind ans (look z t) _).trans ?_
    rw [eval_look t h]
    have e : asked ans (look z t) = [.pub z] := by rcases z with y | z <;> simp [look]
    rw [e]; exact (congrArg (· ++ _) (ih _ _)).trans (by simp [asked])
variable {D : Trace slots Γ → Op slots Γ → Prop} {C : Trace slots Γ → Prop} {ℓ : Trace slots Γ} {t}
/-- Real code whose points meet the duty. -/
theorem tri_run {p : Pairs.Code slots Γ α} {P} (n : NoDraw p) (c : C ℓ) (d : ∀ z ∈ asked G p, ∀ ℓ', ℓ <:+ ℓ' → D ℓ' (.pub z))
    (k : C ((asked G p).map .pub ++ ℓ) → P (eval G p, grown G t (asked G p)) ((asked G p).map .pub ++ ℓ)) : Tri ans D C (run p t) ℓ P := by
  refine .of_eval (Still.run n t) c (.of_asked (Still.run n t) fun x m => ?_) (by rwa [eval_run t h, asked_run t h])
  rw [asked_run t h] at m
  obtain ⟨z, m', rfl⟩ := List.mem_map.1 m; exact d z m'
end
theorem lawful_pub {ℓ} {g : Table slots Γ} {z} : Lawful ℓ g (.pub z) ↔ Askable z := ⟨And.right, fun h => ⟨trivial, h⟩⟩
theorem safe_run {A s} {g : Table slots Γ} {v ℓ t} {p : Pairs.Code slots Γ α} {P} (n : NoDraw p) (c : Clean ℓ g v) (d : ∀ z ∈ asked g p, Askable z)
    (k : Clean ((asked g p).map .pub ++ ℓ) g v → P (eval g p, grown g t (asked g p)) ((asked g p).map .pub ++ ℓ)) :
    Tri (answers A s g v) (Lawful · g) (Clean · g v) (run p t) ℓ P := tri_run (fun _ => rfl) n c (fun z m _ _ => lawful_pub.2 (d z m)) k
end Ogive.Pairs.Sym
