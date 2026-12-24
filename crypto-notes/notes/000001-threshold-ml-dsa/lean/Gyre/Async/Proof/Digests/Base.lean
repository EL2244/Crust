import Gyre.Async.Proof.Digests.BaseProc
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename
open Classical Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} {au au' : P → Signed P A → Bool}
theorem leaf_inj : Function.Injective m.leaf := leaf_injective
theorem pay_name (ex s a b) (y : Pay P A) : (m.pay ex s a b y).name = y.name := Mv.pay_name ex s a b y
theorem joinedAt_proc (s) : (m.proc x).joinedAt s = x.joinedAt s := joinedAt_proc' x s
theorem fixOk_key (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (F : Faults) (s : Sid P A) (acks : Acks A) :
    Ctx.fixOk F au' s acks = Ctx.fixOk F au s acks := by
  unfold Ctx.fixOk
  congr 1
  congr 1
  funext y
  congr 1
  funext p
  have h1 := ha p (.ack s y.2.1 y.2.2)
  simp only [onSigned] at h1
  rw [h1]
  cases s.out with
  | none => rfl
  | some o =>
    have h2 := ha p (.ack o.sid y.2.1 y.2.2)
    simp only [onSigned] at h2
    simp only [Option.any_some, h2]
theorem valid_key (R : Rel m c') (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (w) (lg : Log P A) (e) :
    c'.valid .none au' w (lg.map (onEntry m.leaf)) (onEntry m.leaf e) = m.c.valid .none au w lg e := by
  have hc : c'.maxAttemptSets = m.c.maxAttemptSets := by rw [R.same]; rfl
  have hi := leaf_injective (m := m)
  cases e with
  | opn s => rfl
  | cls s => rfl
  | msg s j mm => simp only [onEntry, Ctx.valid, isOpen_map hi, decision_map hi, Option.isNone_map, hc]
  | fix s acks => simp only [onEntry, Ctx.valid, isOpen_map hi, decision_map hi, Option.isNone_map, fixOk_key ha]
  | cert o js =>
    have hs : ∀ p, au' p (.out o) = au p (.out o) := fun p => ha p (.out o)
    simp only [onEntry, Ctx.valid, isOpen_map hi, Ctx.signedBy, hs]
  | deal s b sts =>
    simp only [onEntry, Ctx.valid, isOpen_map hi, decision_map hi, Option.isNone_map, Option.isSome_map, counted_onSts hi,
      List.length_map]
    congr 2
    · simp only [onSts, List.map_map, Function.comp_def]
    · simp only [onSts, List.all_map, Function.comp_def]
      congr 1
      funext z
      exact stmtOk_on hi .none ha s b z.1 z.2
theorem leaf_names (lf : Leaf P A) : (m.leaf lf).sid = lf.sid ∧ (m.leaf lf).b = lf.b ∧ (m.leaf lf).i = lf.i ∧
    (m.leaf lf).l = lf.l ∧ (m.leaf lf).h = lf.h ∧ (m.leaf lf).frag = lf.frag := by
  unfold Mv.leaf; split <;> simp
theorem leaf_other {lf : Leaf P A} (h : ¬ m.At lf.sid lf.i lf.l) : m.leaf lf = lf := if_neg fun e => h e.1
theorem leaf_corrupt (R : Rel m c') {lf : Leaf P A} (h0 : lf.h ≠ 0) (h : m.c.honest lf.sid lf.h = false) :
    m.leaf lf = lf := by
  unfold Mv.leaf
  split
  · rename_i e
    rw [R.corrupt _ _ e.1.1 (e.2.resolve_left h0) h, zero_smul, add_zero]
  · rfl
theorem key_length (s : Sid P A) (b i l : ℕ) (k : List A) : (m.key s b i l k).length = k.length := by
  unfold Mv.key; split <;> simp

namespace Rel
variable (R : Rel m c')
include R
theorem I_eq : c'.I = m.c.I := by rw [R.same]; rfl
theorem layout_eq : c'.layout = m.c.layout := by rw [R.same]; rfl
end Rel
theorem myPt_proc (R : Rel m c') (s : Sid P A) (i : ℕ) (H : Header P A) :
    c'.myPt (m.proc x) s i (onHd m.leaf H) = m.c.myPt x s i H := by
  funext v
  simp only [Ctx.myPt, ptsOn_proc, R.layout_eq, onHd_prev]
end Gyre.Async.Rename
