import SpongeKem.CastStep
/-! The games. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX
variable {K : Kem1} {Z : Alt K}

variable {α β : Type}
def tZ (Z : Alt K) (z : ZA K) : ZA Z.kem := ⟨z.U, z.met, z.gone, tW Z z.s⟩
def tCA (Z : Alt K) : RCmdA K → RCmdA Z.kem | .c x => .c (tCmd Z x) | .corrupt p => .corrupt p
theorem tR_ask (q) (k : RAnsA K → Prog (RCmdA K) (RAnsA K) α) : tR Z (.ask q k) = .ask (tCA Z q) fun a => tR Z (k (bAnsA Z a)) := by
  cases q <;> rfl
theorem fail_bind {Q A : Type} (k : α → Prog Q A β) : (Prog.fail : Prog Q A α).bind k = Prog.fail :=
  congrArg (Prog.coin _) (funext fun b => nomatch b)
theorem tA_fail : tA Z (Prog.fail : AP K α) = Prog.fail := congrArg _ (funext fun b => nomatch b)
theorem tA_fail' {γ : Type} (k : α → AP K β) (k' : γ → AP Z.kem β) : tA Z (Prog.bind Prog.fail k) = Prog.bind Prog.fail k' :=
  congrArg _ (funext fun b => nomatch b)
theorem tA_bind (T : AP K α) (k : α → AP K β) : tA Z (T.bind k) = (tA Z T).bind fun x => tA Z (k x) := by
  induction T with
  | ret x => rfl
  | ask q g ih => exact congrArg _ (funext fun a => ih _)
  | coin d g ih => exact congrArg _ (funext ih)
theorem tA_up (T : BP K α) : tA Z (up T) = up (tp Z T) := by
  induction T with
  | ret x => rfl
  | ask q g ih => rw [up, tp, up, tA]; exact congrArg (Prog.ask _) (funext fun a => by cases a <;> first | exact ih _ | exact tA_fail)
  | coin d g ih => exact congrArg _ (funext ih)
theorem up_bind' {L : Kem1} (T : BP L α) (k : α → BP L β) : up (T.bind k) = (up T).bind fun x => up (k x) := by
  induction T with
  | ret x => rfl
  | ask q g ih =>
    rw [Prog.bind, up, up, Prog.bind]
    exact congrArg (Prog.ask _) (funext fun a => by cases a <;> first | exact ih _ | exact (fail_bind _).symm)
  | coin d g ih => exact congrArg _ (funext ih)
theorem partySlot_tW (s : RWorld K) (x : RCmd K) : partySlot (tW Z s) (tCmd Z x) = partySlot s x := by
  have e : ∀ h : Nat, ((tW Z s).procs[h]?).map (·.p) = (s.procs[h]?).map (·.p) := fun h => by
    simp only [tW, List.getElem?_map, Option.map_map]; rfl
  cases x <;> first | exact e _ | rfl
section
variable {cap : Caps} {E : Env} {np : Nat} {named : Bool} {k : RAnsA K × ZA K → AP K β} {k' : RAnsA Z.kem × ZA Z.kem → AP Z.kem β}
  (h : ∀ a z, tA Z (k (bAnsA Z a, z)) = k' (a, tZ Z z))
include h
theorem go_like (z : ZA K) (U : Setup) (x : RCmd K) (l : List Party) :
    tA Z (((up (rctrl U cap E np named z.s x)).map fun r => (RAnsA.a r.1, { z with s := r.2, met := l ++ z.met })).bind k) =
      ((up (rctrl U cap E np named (tW Z z.s) (tCmd Z x))).map fun r => (RAnsA.a r.1, { tZ Z z with s := r.2, met := l ++ z.met })).bind k' := by
  rw [show rctrl U cap E np named (tW Z z.s) (tCmd Z x) = _ from step_like Z U cap E np named z.s x]
  unfold Prog.map
  rw [up_bind', bind_assoc, bind_assoc, bind_assoc, tA_bind, tA_up]
  refine congrArg _ (funext fun r => ?_)
  have := h (.a (tAns Z r.1)) { z with s := r.2, met := l ++ z.met }
  rw [bAnsA, bAns_tAns] at this
  exact this
theorem ctrl_like (z : ZA K) (q : RCmdA K) :
    tA Z ((rctrlA cap E np named z q).bind k) = (rctrlA cap E np named (tZ Z z) (tCA Z q)).bind k' := by
  have no : tA Z (k (.a .quiet, z)) = k' (.a .quiet, tZ Z z) := h (.a .quiet) z
  cases q with
  | c x =>
    have e : (∃ p, partySlot (tZ Z z).s (tCmd Z x) = some p ∧ Cor (tZ Z z).U p) ↔ ∃ p, partySlot z.s x = some p ∧ Cor z.U p := by
      rw [show (tZ Z z).s = tW Z z.s from rfl, partySlot_tW]; rfl
    simp only [tCA, rctrlA]
    by_cases c : ∃ p, partySlot z.s x = some p ∧ Cor z.U p
    · rw [if_pos c, if_pos (e.2 c)]; exact no
    rw [if_neg c, if_neg (mt e.1 c)]
    cases x with
    | ro y =>
      refine congrArg _ (funext fun a => ?_)
      cases a with
      | adv b n => exact h (.a (.big b)) z
      | _ => exact tA_fail' _ _
    | setEk p y =>
      simp only [tCmd]
      by_cases d : Cor (z.U.less z.gone) p
      · rw [if_pos d, if_pos (show Cor ((tZ Z z).U.less (tZ Z z).gone) p from d)]; exact go_like h z _ (.setEk p y) []
      · rw [if_neg d, if_neg (show ¬ Cor ((tZ Z z).U.less (tZ Z z).gone) p from d)]; exact no
    | task p hd nm per sd =>
      simp only [tCmd]
      by_cases d : Keyed (z.U.less z.gone) z.met p hd
      · rw [if_pos d, if_pos (show Keyed ((tZ Z z).U.less (tZ Z z).gone) (tZ Z z).met p hd from d)]; exact go_like h z _ (.task p hd nm per sd) []
      · rw [if_neg d, if_neg (show ¬ Keyed ((tZ Z z).U.less (tZ Z z).gone) (tZ Z z).met p hd from d)]; exact no
    | _ => exact go_like h z _ _ _
  | corrupt p =>
    simp only [tCA, rctrlA]
    by_cases c : ¬ z.U.Can p
    · rw [if_pos c, if_pos (show ¬ (tZ Z z).U.Can p from c)]
      have u : Unread (tZ Z z).s p.1 ↔ Unread z.s p.1 := ⟨fun a P m => a (tP Z P) (List.mem_map_of_mem m), fun a P m => by
        obtain ⟨Q, n, rfl⟩ := List.mem_map.1 m; exact a Q n⟩
      have v : (tZ Z z).free p = tZ Z (z.free p) := by
        unfold ZA.free
        by_cases d : p ∈ z.gone ∧ Unread z.s p.1
        · rw [if_pos d, if_pos ⟨d.1, u.2 d.2⟩]; rfl
        · rw [if_neg d, if_neg fun a => d ⟨a.1, u.1 a.2⟩]
      rw [v]; exact h (.a .quiet) _
    rw [if_neg c, if_neg (show ¬ ¬ (tZ Z z).U.Can p from c)]
    by_cases d : p ∈ z.met
    · rw [if_pos d, if_pos (show p ∈ (tZ Z z).met from d)]
      refine congrArg _ (funext fun a => ?_)
      cases a with
      | opened e x y => exact h (.opened (some (e, x, y))) _
      | _ => exact tA_fail' _ _
    · rw [if_neg d, if_neg (show p ∉ (tZ Z z).met from d)]
      exact h (.opened none) _
end
theorem via_like {cap E np named} (T : Prog (RCmdA K) (RAnsA K) α) {f : α × ZA K → AP K β} {f' : α × ZA Z.kem → AP Z.kem β}
    (h : ∀ o z, tA Z (f (o, z)) = f' (o, tZ Z z)) (z : ZA K) :
    tA Z ((T.via (rctrlA cap E np named) z).bind f) = ((tR Z T).via (rctrlA cap E np named) (tZ Z z)).bind f' := by
  induction T generalizing z with
  | ret x => exact h x z
  | coin d k ih => exact congrArg _ (funext fun b => ih b z)
  | ask q k ih =>
    rw [tR_ask, Prog.via, Prog.via, bind_assoc, bind_assoc]
    exact ctrl_like (fun a z => ih _ z) z q
theorem game_like (Z : Alt K) : StGame Z := fun U cap np named pr pr' α A fin fin' E h1 h2 => by
  refine via_like (A E) (fun o z => ?_) { U := U }
  by_cases c : pr z.U z.s
  · rw [if_pos c, if_pos (show pr' (tZ Z z).U (tZ Z z).s from (h1 _ _).2 c), tA_up]
    exact congrArg _ (h2 ..).symm
  · rw [if_neg c, if_neg (show ¬ pr' (tZ Z z).U (tZ Z z).s from mt (h1 _ _).1 c)]; rfl
theorem viaS_like {U cap E np named} (T : Prog (RCmd K) (RAns K) α) {f : α × RWorld K → BP K β} {f' : α × RWorld Z.kem → BP Z.kem β}
    (h : ∀ o s, tp Z (f (o, s)) = f' (o, tW Z s)) (s : RWorld K) :
    tp Z ((T.via (rctrl U cap E np named) s).bind f) = ((tS Z T).via (rctrl U cap E np named) (tW Z s)).bind f' := by
  induction T generalizing s with
  | ret x => exact h x s
  | coin d k ih => exact congrArg _ (funext fun b => ih b s)
  | ask q k ih =>
    rw [tS, Prog.via, Prog.via, bind_assoc, bind_assoc, tp_bind, show rctrl U cap E np named (tW Z s) (tCmd Z q) = _ from step_like Z U cap E np named s q,
      Prog.map, bind_assoc]
    refine congrArg _ (funext fun r => (ih r.1 r.2).trans ?_)
    rw [Prog.bind, bAns_tAns]
theorem forged_tW {exc exc'} (E o) (s : RWorld K) (e : exc' (tW Z s) o.1 o.2.1 ↔ exc s o.1 o.2.1) :
    rforged exc' E o (tW Z s) = tp Z (rforged exc E o s) := by
  unfold rforged
  by_cases c : RBorn s o.1 ∧ ¬ exc s o.1 o.2.1
  · rw [if_pos c, if_pos ⟨c.1, mt e.1 c.2⟩, tp_liftB]
  · rw [if_neg c, if_neg fun a => c ⟨a.1, mt e.2 a.2⟩]; rfl

end E2E.AO
