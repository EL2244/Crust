import Gyre.Async.Proof.Digests.Base
import Gyre.Async.Proof.Digests.NamedHide
import Gyre.Async.Statement.Game.Digests
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L}
variable {α β γ : Type}

theorem findSome_map_some (l : List α) (g : α → Option β) (k : β → γ) :
    l.findSome? (fun a => (g a).map k) = (l.findSome? g).map k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    cases g a <;> simp [ih]

theorem findSome_comp (l : List α) (F : α → α) {g' : α → Option β} (g : α → Option β) (k : β → β)
    (h : ∀ a, g' (F a) = (g a).map k) : (l.map F).findSome? g' = (l.findSome? g).map k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.findSome?_cons, h]
    cases g a <;> simp [ih]

theorem findSome_narrow (l : List α) (g g' : α → Option β) (z : β)
    (h1 : l.findSome? g = some z) (h2 : ∀ a w, g' a = some w → g a = some w) (h3 : ∀ a, g a = some z → g' a = some z) :
    l.findSome? g' = some z := by
  induction l with
  | nil => simp at h1
  | cons a l ih =>
    simp only [List.findSome?_cons] at h1 ⊢
    cases e : g a with
    | some w =>
      rw [e] at h1
      cases h1
      rw [h3 a e]
    | none =>
      rw [e] at h1
      cases e' : g' a with
      | some w => exact absurd (h2 a w e') (by rw [e]; simp)
      | none => exact ih h1

def sel (s : Sd L) (l : ℕ) (n : Name) : Fact ℕ (V L) → Option (Pay ℕ (V L))
  | .made s' l' y' => if s' = s ∧ l' = l ∧ y'.name = n then some y' else none
  | _ => none
def selVeil (p : Game.Setup L) (x : Proc ℕ (V L)) (s : Sd L) (l : ℕ) (w : Pay ℕ (V L)) : Fact ℕ (V L) → Option (Pay ℕ (V L))
  | .made s' l' y' => if s' = s ∧ l' = l ∧ p.veilPay s (positionOf x s) (p.pair s l l) y' = w then some y' else none
  | _ => none

theorem named_send (xs : List (Proc ℕ (V L))) (pid s l) (y : Pay ℕ (V L)) :
    named p xs (.loc pid (.send s l y)) = xs[pid]?.bind fun x =>
      (x.mem.findSome? (sel s l y.name)).map fun y' => .loc pid (.send s l y') := by
  simp only [named]
  congr 1
  funext x
  rw [← findSome_map_some]
  congr 1
  funext f
  cases f <;> simp only [sel] <;> (try split_ifs) <;> rfl

theorem resolve₂_send (τ ς o) (σ : State ℕ (V L)) (pid s l) (w : Pay ℕ (V L)) :
    p.resolve₂ τ ς o σ (.loc pid (.send s l w)) = (σ.running pid).bind fun x =>
      (x.mem.findSome? (selVeil p x s l w)).map fun y' => .loc pid (.send s l y') := by
  simp only [Setup.resolve₂]
  congr 1
  funext x
  rw [← findSome_map_some]
  congr 1
  funext f
  cases f <;> simp only [selVeil] <;> (try split_ifs) <;> rfl

omit [Field L] [Algebra Fq L] in
theorem sel_iff {s : Sd L} {l n f w} : sel s l n f = some w ↔ f = .made s l w ∧ w.name = n := by
  cases f <;> simp only [sel, reduceCtorEq, false_and]
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Fact.made.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl, h⟩, rfl⟩; exact ⟨⟨rfl, rfl, rfl⟩, h⟩
  · rintro ⟨⟨rfl, rfl, rfl⟩, h⟩; exact ⟨⟨rfl, rfl, h⟩, rfl⟩
theorem selVeil_iff {x : Proc ℕ (V L)} {s : Sd L} {l v f w} : selVeil p x s l v f = some w ↔
    f = .made s l w ∧ p.veilPay s (positionOf x s) (p.pair s l l) w = v := by
  cases f <;> simp only [selVeil, reduceCtorEq, false_and]
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Fact.made.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl, h⟩, rfl⟩; exact ⟨⟨rfl, rfl, rfl⟩, h⟩
  · rintro ⟨⟨rfl, rfl, rfl⟩, h⟩; exact ⟨⟨rfl, rfl, h⟩, rfl⟩
theorem selVeil_first (x : Proc ℕ (V L)) (s l n) (z : Pay ℕ (V L)) (h : x.mem.findSome? (sel s l n) = some z) :
    x.mem.findSome? (selVeil p x s l (p.veilPay s (positionOf x s) (p.pair s l l) z)) = some z := by
  refine findSome_narrow _ _ _ z h (fun a w e => ?_) fun a e => selVeil_iff.2 ⟨(sel_iff.1 e).1, rfl⟩
  obtain ⟨f, -, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨e1, e2⟩ := selVeil_iff.1 e
  refine sel_iff.2 ⟨e1, ?_⟩
  rw [← veilPay_name p s (positionOf x s) (p.pair s l l) w, e2, veilPay_name, (sel_iff.1 hf).2]
theorem sel_hide (x : Proc ℕ (V L)) (s l n) : (hideProc p x).mem.findSome? (sel s l n) =
    (x.mem.findSome? (sel s l n)).map (p.veilPay s (positionOf x s) (p.pair s l l)) := by
  refine findSome_comp _ _ _ _ fun a => ?_
  cases a <;> try rfl
  rw [hideProc_made]
  simp only [sel, veilPay_name]
  split_ifs with c
  · obtain ⟨rfl, rfl, -⟩ := c; rfl
  · rfl
theorem sel_proc (m : Mv Fq (V L) ℕ) (x : Proc ℕ (V L)) (s l n) : (m.proc x).mem.findSome? (sel s l n) =
    (x.mem.findSome? (sel s l n)).map (m.pay true s (Mv.position x.party s) l) := by
  refine findSome_comp _ _ _ _ fun a => ?_
  cases a <;> try rfl
  simp only [Mv.fact, sel, pay_name]
  split_ifs with c
  · obtain ⟨rfl, rfl, -⟩ := c; rfl
  · rfl
theorem send_resolve (τ ς) (σ : State ℕ (V L)) (pid s l) (y : Pay ℕ (V L)) :
    (named p (p.hide σ).procs (.loc pid (.send s l y))).bind (p.resolve τ ς σ) = (σ.running pid).bind fun x =>
      (x.mem.findSome? (sel s l y.name)).map fun y' => .loc pid (.send s l y') := by
  have e w : p.resolve τ ς σ (.loc pid (.send s l w)) = _ := resolve₂_send (p := p) τ ς ⟨⟨⟨0, .sign, .empty, 0, 0, []⟩, []⟩, .empty, none, [], []⟩ σ pid s l w
  rw [named_send, hide_procs, List.getElem?_map]
  unfold State.running at e ⊢
  cases hx : σ.procs[pid]? with
  | none => rfl
  | some x =>
    rw [hx] at e
    simp only [Option.map_some, Option.bind_some, sel_hide]
    cases hz : x.mem.findSome? (sel s l y.name) with
    | none => cases h : x.up <;> simp [Option.filter, h, hz, -List.map_findSome?]
    | some z =>
      simp only [Option.map_some, Option.bind_some, e]
      cases h : x.up <;> simp [Option.filter, h, hz, selVeil_first x s l _ z hz, -List.map_findSome?]
theorem running_mv (m : Mv Fq (V L) ℕ) (σ : State ℕ (V L)) (pid) :
    (m.state σ).running pid = (σ.running pid).map m.proc := by
  simp only [State.running, Mv.state, List.getElem?_map]
  cases σ.procs[pid]? with
  | none => rfl
  | some x => cases h : x.up <;> simp [Option.filter, Mv.proc, h]
theorem positionOf_proc (m : Mv Fq (V L) ℕ) (x : Proc ℕ (V L)) (s) : positionOf (m.proc x) s = positionOf x s := by
  simp only [positionOf, joinedAt_proc]

section
variable {P A : Type} (g g' : Leaf P A → Leaf P A)
theorem hd_hd (H : Header P A) : onHd g (onHd g' H) = onHd (g ∘ g') H := by simp [onHd, Function.comp_def]
theorem stmt_stmt (y : Stmt P A) : onStmt g (onStmt g' y) = onStmt (g ∘ g') y := by
  simp [onStmt, onSay, hd_hd, Function.comp_def]
  exact fun _ _ => rfl
theorem sts_sts (y : Stmts P A) : onSts g (onSts g' y) = onSts (g ∘ g') y := by simp [onSts, stmt_stmt, Function.comp_def]
theorem dg_dg (y : Digest P A) : onDigest g (onDigest g' y) = onDigest (g ∘ g') y := by simp [onDigest, sts_sts]
theorem pf_pf (y : Proof P A) : onProof g (onProof g' y) = onProof (g ∘ g') y := by
  simp [onProof, dg_dg, Function.comp_def]
theorem entry_entry (y : Entry P A) : onEntry g (onEntry g' y) = onEntry (g ∘ g') y := by
  cases y <;> simp [onEntry, sts_sts]
theorem msg_msg (y : Msg P A) : onMsg g (onMsg g' y) = onMsg (g ∘ g') y := by
  rcases y with ⟨_, _, _, _, _, y⟩ | _ | ⟨_, y⟩
  · cases y <;> simp [onMsg, onPay, hd_hd, stmt_stmt, sts_sts, dg_dg, pf_pf, entry_entry]
  · rfl
  · cases y <;> simp [onMsg, onSigned, stmt_stmt]
end

theorem unveil_mv (m : Mv Fq (V L) ℕ) (σ : State ℕ (V L)) (s st run j pf) :
    p.unveil (m.state σ) s st run j (onProof m.leaf pf) = onProof m.leaf (p.unveil σ s st run j pf) := by
  have v pf : p.veil s j (onProof m.leaf pf) = onProof m.leaf (p.veil s j pf) := rfl
  unfold Setup.unveil
  rw [v, ← Option.getD_map (onProof m.leaf)]
  congr 1
  refine findSome_comp σ.procs m.proc _ _ fun x => ?_
  refine findSome_comp x.mem (m.fact x.party) _ _ fun a => ?_
  cases a <;> try rfl
  simp only [Mv.fact, v, (onProof_injective leaf_inj).eq_iff]
  split_ifs <;> rfl
theorem used_mv (m : Mv Fq (V L) ℕ) (σ : State ℕ (V L)) :
    used (m.state σ) = (used σ).map fun y => (y.1, y.2.1, m.pub y.2.2) := by
  simp only [used, Mv.state, List.flatMap_map, List.map_flatMap, Mv.proc, List.filterMap_map, List.map_filterMap]
  refine List.flatMap_congr fun x _ => List.filterMap_congr fun a _ => ?_
  cases a <;> rfl
theorem capped_mv (m : Mv Fq (V L) ℕ) (σ : State ℕ (V L)) : p.Capped (m.state σ) ↔ p.Capped σ := by
  unfold Setup.Capped
  rw [used_mv, List.filterMap_map, List.filterMap_map, List.flatMap_map]
  refine and_congr (iff_of_eq ?_) (and_congr (iff_of_eq ?_) (iff_of_eq ?_)) <;> congr 4 <;> funext ⟨s, st, y⟩ <;>
    cases st <;> rfl
end Gyre.Async.Digests
