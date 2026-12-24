import Moulin.Proof.Chain.BridgeCode
import MoulinMajority.Proof.Reduction.Plan
open Moulin.Proof.Chain
noncomputable section
namespace MoulinMajority.Reduction.Bridge
open Moulin.Proof Moulin.Proof.Trees MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common MoulinMajority.Reduction Moulin.Proof.Chain
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (RealPair coin)
open Common.Hop (leaves_bind leaves_true leaves_map)
variable {C : Caps} {m : Mode} {s : Pair} {r : Row} {pk : PK} {T : Vec 6 Fq} {t : Attempts} {set : Cover} {no : ℕ} {i : Fin 4}
  {τ : Attempt}

def opening (r : Row) (pk : PK) (set : Cover) (msg : Bytes) (Wq : Vec 6 Fq) :
    P (Bytes × Vec 6 Fq × Option Pick) := do
  let mu ← digest (Chain.read set) pk msg; let w ← sample (unif (Vec 6 Fq)); let _ ← sample (unif (Fin 16 → Out))
  let p ← pickOffset r (Chain.read set) pk.A mu (enc' 14 (w + Wq)); pure (mu, w, p)
theorem opening_picked (msg Wq) : Leaves (fun x => ∀ y ∈ x.2.2, Picked y.c) (opening r pk set msg Wq) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
    leaves_bind (steer_picked ..) fun _ h => h

theorem late_next1 (hm : m ≠ .set) (h : t.get no i = some τ) (made : τ.stage = .made) (room : t.mus.length < C.opens)
    (msg Wq) : late C m s r pk T (.commit no i msg Wq) (t, set) = (fun x => some (x.2.1,
      { t.put no i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus }, set)) <$>
      opening r pk set msg Wq := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  subst made
  simp only [late, h, if_pos room, if_neg hm, opening, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
theorem late_next1_none {msg Wq} (h : ∀ τ, t.get no i = some τ → τ.stage = .made → ¬ t.mus.length < C.opens) :
    late C m s r pk T (.commit no i msg Wq) (t, set) = pure none := by
  simp only [late]
  split
  · exact if_neg (h _ ‹_› rfl)
  · rfl
theorem late_next2 {mu w p} (h : t.get no i = some τ) (st : τ.stage = .opened mu w p) (c) :
    late C m s r pk T (.test no i c) (t, set) =
      (fun gv => some (gv, t.put no i { τ with stage := .gated mu w p c gv }, set)) <$> sample (unif Moulin.Fp) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  subst st
  simp only [late, simulate, h]
theorem late_next2_none {c} (h : ∀ τ, t.get no i = some τ → ∀ mu w p, τ.stage ≠ .opened mu w p) :
    late C m s r pk T (.test no i c) (t, set) = pure none := by
  simp only [late, simulate]
  split
  · exact (h _ ‹_› _ _ _ rfl).elim
  · rfl
theorem late_next3 {mu w p gv} (h : t.get no i = some τ) (st : τ.stage = .gated mu w (some p) p.c gv) :
    late C m s r pk T (.release no i) (t, set) = (do
      let acc ← sample (if m = .split then
        (unif Coin).map fun u => decide (Accepts r gv (gv - (logRatio r τ.x s p.c + u.gn))) else coin (rate r gv))
      let Z ← sample (blur r pk.A i (centre r τ + if m = .split then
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
theorem late_block (a) : late C m s r pk T (.block no a) (t, set) =
    if t.blocks.lookup no = none ∧ t.blocks.length < C.blocks then
      (fun τ => some (fun i => (τ i).e, { t with blocks := t.blocks ++ [(no, τ)] }, set)) <$> sample (made a)
    else pure none := rfl
end MoulinMajority.Reduction.Bridge
