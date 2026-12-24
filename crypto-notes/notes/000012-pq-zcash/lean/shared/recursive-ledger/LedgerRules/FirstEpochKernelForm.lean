import LedgerRules.NodeKernelForm
import LedgerRules.GameRun
/-! The cores in a form that the kernel evaluates at the standard settings, for runs with spends: before the first epoch closes,
    the builder's history rows are recognised instead of checked. -/
namespace LedgerRules.ChainCircuits.Fast
open List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool) (Hs : Hist)
def Rs : Fact W → Wit W → Option (List (W × W))
  | .v x, .v ls w => let A := val o; let ps := (x.on.zip w.pos).map fun q => (A.and q.1 (q.2.key A P w.e).1, (q.2.key A P w.e).2)
    if ps.length = P.C ∧ ps.all (fun p => !p.1 || p.2.2.toNat ≤ P.x 0 + 1) = true ∧ w.hr = Hs.root o Hs.init ∧ w.e = .ofNat (P.x 0) ∧ Hs.build o [] ps = some w.hist then
      R o P { Hs with shape := [], chk := fun _ _ _ _ _ => [] } box (.v x) (.v ls { w with hist := [] }) else R o P Hs box (.v x) (.v ls w)
  | f, w => R o P Hs box f w
theorem Rs_eq (law : Law o P Hs) : Rs o P Hs = R o P Hs box := by
  funext f w
  unfold Rs; split
  · dsimp only; split
    · rename_i x ls w h
      obtain ⟨a, b⟩ := law.build_ok .nil h.1 (fun p m q => by have := all_eq_true.1 h.2.1 p m; simpa [q] using this) h.2.2.2.2 nofun
      rw [← h.2.2.1, length_nil, ← h.2.2.2.1] at b
      have e : ∀ a, P.ok (V (val o) P Hs { x with anc := a } w) = P.ok (V (val o) P { Hs with shape := [], chk := fun _ _ _ _ _ => [] } { x with anc := a } { w with hist := [] }) := fun _ => by
        unfold V; unfold Par.ok at b ⊢; rw [all_append]; erw [b]; rw [all_append (ys := [])]; rfl
      simp only [R, e, VWit.shape, a, beq_self_eq_true, map_nil]
    · rfl
  · rfl
abbrev quickV : Core W := coreF o P em Hs (srt o) (Rs o P Hs)
abbrev quickN : Core W := profF o (srt o) (quickV o P em Hs)
theorem quickV_eq (law : Law o P Hs) : coreV o P em Hs (fun _ => 0) (arch o P Hs) = quickV o P em Hs := by rw [quickV, srt_eq, Rs_eq o P Hs law]; rfl
theorem quickN_eq (law : Law o P Hs) : node P Hs em none W o = quickN o P em Hs := by
  rw [quickN, ← quickV_eq o P em Hs law, srt_eq]; rfl

/-! What the coalition writes is tested word by word; repeated history rows are tested once. -/
def squash {α} [DecidableEq α] : List α → List α
  | a :: b :: r => if a = b then squash (b :: r) else a :: squash (b :: r)
  | l => l
theorem mem_squash {α} [DecidableEq α] {x : α} : ∀ {l}, x ∈ l → x ∈ squash l
  | [_], h => h
  | a :: b :: r, h => by
    rw [squash]; split
    · rename_i e; subst e; exact mem_squash (by simpa using h)
    · exact (mem_cons.1 h).elim (· ▸ .head _) fun h => .tail _ (mem_squash h)
def light : Wit W → Doc W | .v ls w => dWit (.v ls { w with hist := squash w.hist }) | x => dWit x
theorem words_dl {α} (f : α → Doc W) : ∀ l, (dl f l).words = l.flatMap fun a => (f a).words
  | [] => rfl | _ :: l => congrArg _ (words_dl f l)
theorem light_ok (x : Wit W) : (dWit x).words ⊆ (light x).words := by
  cases x with
  | v ls w =>
    simp only [light, dWit, dVW, Doc.tup, Doc.list, Doc.words, words_dl dRow]
    intro y; simp only [mem_append, mem_flatMap]
    rintro (h | h | (h | h | h | h | h | h | ⟨a, m, h⟩ | h) | h) <;> simp_all
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, mem_squash m, h⟩))))))
  | _ => exact fun _ => id
section
variable {c : Core W} (lt : c.Wit → Doc W) (E : Env W) (w : World c)
def known (st : Steps c) : Bool := st.all fun
  | .own f x => can E w.K (lt x) && can E w.K (c.docFact f) | .via op ps => can E w.K (c.docOp op) && ps.all fun f => can E w.K (c.docFact f)
def stepQ : Move c → Option (World c)
  | .forge t b st => if known lt E w st then do
      guard (can E w.K (c.docBlk b)); let tb ← runSteps E w none w.KS w.KF st; pure (addBlock E w t b tb w.KS [] false) else step E w (.forge t b st)
  | .offer k st => if known lt E w st then do
      guard (can E w.K (c.docPack k) && (c.claims k).2.all (sigOk E w w.KS))
      let cl ← (runSteps E w none w.KS w.KF st).bind (restrict · (c.claims k).1)
      pure ({ w with packs := w.packs ++ [some (⟨k, cl, none, 0, 0, false, [], oksIn k w.KC, w.t⟩ : PackRec c)], KF := cl ++ w.KF, taint := w.packs.length :: w.taint }.emit (.offer w.packs.length
        ((c.packTxs k).filterMap fun t => (planOf w (c.head t).txid).map fun r => (r, (c.head t).fee, verOf w t))) (.cons (relW E w.t) (c.docPack k))) else step E w (.offer k st)
  | m => step E w m
def runQ (ms : List (Move c)) : Option (World c) := ms.foldlM (stepQ lt E) w
variable {lt} (h : ∀ x, (c.docWit x).words ⊆ (lt x).words)
include h
theorem steps_known {held} : ∀ {st tab}, known lt E w st = true → runSteps E w (some w.K) held tab st = runSteps E w none held tab st
  | [], _, _ => rfl
  | .own f x :: r, tab, k => by
    simp only [known, all_cons, Bool.and_eq_true] at k
    have a : can E w.K (c.docWit x) = true := all_eq_true.2 fun y m => all_eq_true.1 k.1.1 y (h x m)
    have ih : ∀ t, runSteps E w (some w.K) held t r = runSteps E w none held t r := fun _ => steps_known k.2
    simp only [runSteps, Option.all_some, Option.all_none, a, k.1.2, Bool.and_self, ih]
  | .via op ps :: r, tab, k => by
    simp only [known, all_cons, Bool.and_eq_true] at k
    have ih : ∀ t, runSteps E w (some w.K) held t r = runSteps E w none held t r := fun _ => steps_known k.2
    simp only [runSteps, Option.all_some, Option.all_none, k.1.1, k.1.2, Bool.and_self, ih]
theorem stepQ_eq (m) : stepQ lt E w m = step E w m := by
  unfold stepQ; split
  · split; rename_i k; simp only [step, steps_known E w h k]; rfl
  · split; rename_i k; simp only [step, steps_known E w h k]; rfl
  · rfl
theorem runQ_eq (ms) : runQ lt E w ms = run E w ms := by rw [runQ, run, show stepQ lt E = step E from funext fun w => funext (stepQ_eq E w h)]
end
end LedgerRules.ChainCircuits.Fast
