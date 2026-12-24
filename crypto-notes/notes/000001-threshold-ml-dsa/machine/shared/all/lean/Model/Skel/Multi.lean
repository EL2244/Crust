import Model.Skel.FSMain
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

theorem budget_ret {Q A α : Type} (c : Q → Nat) (x : α) (n : Nat) :
    Budget c (Prog.ret x : Prog Q A α) n := trivial

variable {Msg X Y W1 J I O KQ B F σ κ : Type}
  [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J]

/-- State of one key: signed messages, key generation, blocks. -/
abbrev PS (Msg Y J σ κ : Type) := List Msg × (κ × List (σ × (J → Option Y)))

/-- The functionality for one key, as a program over the oracle. -/
def Pubs.realImpl (P : Pubs Msg X Y W1 I B F) (ks : Step κ KQ B) (Bk : Block J I O Y B σ)
    (s : PS Msg Y J σ κ) : AQ Msg X J I O KQ → Prog X Y ((Y ⊕ B) × PS Msg Y J σ κ)
  | .hash x => .ask x (fun y => .ret (.inl y, s))
  | .kg q => .coin (ks s.2.1 q) (fun r => .ret (.inr r.1, (s.1, (r.2, s.2.2))))
  | .oth i o => .coin (vecStep (P.told Bk).step s.2.2 (i, .oth o))
      (fun r => .ret (.inr r.1, (s.1, (s.2.1, r.2))))
  | .opn i j m inp =>
    match s.2.2[i]? with
    | none => Prog.fail
    | some e => .ask (P.muPt m) (fun μ => .coin (Bk.opn e.1 j inp) (fun w =>
        (pickProg P.pass (P.pts μ inp w.1)).bind (fun oy => .ret (.inr w.1,
          (if P.opened w.1 then m :: s.1 else s.1,
           (s.2.1, s.2.2.set i (w.2, if P.opened w.1 then upd e.2 j oy else e.2)))))))

theorem Pubs.realImpl_eq (P : Pubs Msg X Y W1 I B F) (ki : Dist κ) (ks : Step κ KQ B)
    (Bk : Block J I O Y B σ) (s : PS Msg Y J σ κ) (τ : Table X Y) (q : AQ Msg X J I O KQ) (G) :
    ((P.realImpl ks Bk s q).run (lazy P.uY) τ).E (fun r => G (r.1.1, ((r.2, r.1.2.1), r.1.2.2)))
      = (P.realStep ⟨κ, ki, ks⟩ Bk ((τ, s.1), s.2) q).E G := by
  cases q with
  | hash x => simp [Pubs.realImpl, Pubs.realStep, run]
  | kg q => simp [Pubs.realImpl, Pubs.realStep, run]
  | oth i o => simp [Pubs.realImpl, Pubs.realStep, run]
  | opn i j m inp =>
    simp only [Pubs.realImpl, Pubs.realStep]
    cases s.2.2[i]? <;> simp [run, E_run_bind]

/-- Run a program over the oracle through the adversary's hash calls. -/
def liftH {α : Type} : Prog X Y α → Prog (AQ Msg X J I O KQ) (Y ⊕ B) α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) (fun a => match a with | .inl y => liftH (k y) | .inr _ => Prog.fail)
  | .coin d k => .coin d (fun b => liftH (k b))

theorem E_liftH {α : Type} (P : Pubs Msg X Y W1 I B F) (KR : Sys KQ B) (Bk : Block J I O Y B σ)
    (T : Prog X Y α) (τ : Table X Y) (sg ls G) :
    ((liftH T).run (P.realStep KR Bk) ((τ, sg), ls)).E G
      = (T.run (lazy P.uY) τ).E (fun r => G (r.1, ((r.2, sg), ls))) := by
  induction T generalizing τ with
  | ret x => simp [liftH, run]
  | ask x k ih =>
    simp only [liftH, run, Pubs.realStep, E_bind, E_map]; exact E_congr _ (fun r => ih r.1 r.2)
  | coin d k ih => simp only [liftH, run, E_bind]; exact E_congr _ (fun b => ih b τ)

end Skel
