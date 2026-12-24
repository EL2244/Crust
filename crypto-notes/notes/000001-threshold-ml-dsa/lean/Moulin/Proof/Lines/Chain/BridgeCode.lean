import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Lines.Chain.Plan
import Moulin.Proof.Oracle.Lifted.Base
open Common Moulin.Proof.Lines.Chain
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Trees
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (RealPair coin)
open Common.Hop (leaves_bind leaves_true leaves_map)
variable {C : Caps} {m : Mode} {s : Pair} {r : Row} {pk : PK} {T : Vec 6 Fq} {t : Attempts} {set : Cover} {no : ℕ} {i : Slot}
  {τ : Attempt}

def opening (r : Row) (pk : PK) (set : Cover) (msg : Bytes) (aw : Fin 768 → Fp) (sh : Digits) :
    Common.P (Bytes × Vec 6 Fq × Option Pick) := do
  let mu ← digest (Chain.read set) pk msg; let w ← sample (unif (Vec 6 Fq)); let _ ← sample (unif (Fin 16 → Out))
  let p ← pickOffset r (Chain.read set) pk.A mu (digits w aw sh); pure (mu, w, p)
theorem leaves_each {Q α : Type} {R : Q → Type} {E : α → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ j, Leaves E (f j)) :
    Leaves (fun v => ∀ j, E (v j)) (each n f) := by
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih => exact leaves_bind (h 0) fun a ha => leaves_bind (ih fun j => h j.succ) fun v hv => Fin.cases ha hv
theorem steer_picked (A : Mat) (mu : Bytes) (wt : Digits) :
    Leaves (fun p => ∀ x ∈ p, Picked x.c) (pickOffset r (Chain.read set) A mu wt) := by
  refine leaves_bind (leaves_true _) fun ct _ => leaves_bind
    (leaves_each (E := fun c => ∃ o, c = sampleInBall o) fun j => leaves_map _ fun o => ⟨o, rfl⟩) fun c hc x hx => ?_
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact ⟨hc j, of_decide_eq_true (List.find?_some (p := fun j => decide (Filter (c j))) hj)⟩
theorem opening_picked (msg aw sh) : Leaves (fun x => ∀ y ∈ x.2.2, Picked y.c) (opening r pk set msg aw sh) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
    leaves_bind (steer_picked ..) fun _ h => h

theorem late_next1 (hm : m ≠ .set) (h : t.get no i = some τ) (made : τ.stage = .made) (room : t.mus.length < C.opens)
    (msg aw sh) : late C m s r pk T (.commit no i msg aw sh) (t, set) = (fun x => some (x.2.1,
      { t.put no i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus }, set)) <$>
      opening r pk set msg aw sh := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  subst made
  simp only [late, h, if_pos room, if_neg hm, opening, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
theorem late_next1_none {msg aw sh} (h : ∀ τ, t.get no i = some τ → τ.stage = .made → ¬ t.mus.length < C.opens) :
    late C m s r pk T (.commit no i msg aw sh) (t, set) = pure none := by
  simp only [late]
  split
  · exact if_neg (h _ ‹_› rfl)
  · rfl
theorem late_next2 {mu w p} (h : t.get no i = some τ) (st : τ.stage = .opened mu w p) (c) :
    late C m s r pk T (.test no i c) (t, set) =
      (fun gv => some (gv, t.put no i { τ with stage := .gated mu w p c gv }, set)) <$> sample (unif Fp) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  subst st
  simp only [late, Chain.simulate, h]
theorem late_next2_none {c} (h : ∀ τ, t.get no i = some τ → ∀ mu w p, τ.stage ≠ .opened mu w p) :
    late C m s r pk T (.test no i c) (t, set) = pure none := by
  simp only [late, Chain.simulate]
  split
  · exact (h _ ‹_› _ _ _ rfl).elim
  · rfl
theorem late_next3 {mu w p gv} (h : t.get no i = some τ) (st : τ.stage = .gated mu w (some p) p.c gv) :
    late C m s r pk T (.release no i) (t, set) = (do
      let acc ← sample (if m = .split then
        (unif Coin).map fun u => decide (Accepts r gv (gv - (logRatio r τ.x s p.c + u.gn))) else coin (rate r gv))
      let Z ← sample (blur r pk.A (centre r τ + if m = .split then
        ((fun k => (scale p.c s.1 k : ℤ), fun k => (scale p.c s.2 k : ℤ)) : RealPair) else 0) (w + scale p.c T))
      pure (some (if acc then some (modq Z.1) else none, t.put no i { τ with stage := .done }, set))) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  subst st
  simp only [late, h, if_true]
theorem late_next3_none (h : ∀ τ, t.get no i = some τ → ∀ mu w p gv, τ.stage ≠ .gated mu w (some p) p.c gv) :
    late C m s r pk T (.release no i) (t, set) = pure none := by
  simp only [late]
  split
  · exact if_neg fun e => h _ ‹_› _ _ _ _ (by rw [e])
  · rfl
theorem late_draw : late C m s r pk T (.draw no) (t, set) =
    if t.drawn.lookup no = none ∧ t.drawn.length < C.blocks then
      (fun p => some (p, { t with drawn := t.drawn ++ [(no, p)] }, set)) <$> sample (unif Kit.Pub)
    else pure none := rfl
theorem late_block (a) : late C m s r pk T (.block no a) (t, set) =
    match t.drawn.lookup no with
    | some p => if t.blocks.lookup no = none ∧ t.blocks.length < C.blocks then
        (fun τ => some (fun i => (τ i).e, { t with blocks := t.blocks ++ [(no, τ)] }, set)) <$> sample (made p a)
      else pure none
    | none => pure none := rfl
end Moulin.Proof.Lines.Trees
