import Model.AN.Step
import Model.PM.End
/-! The game, its ends, the clock and the budgets. -/
namespace E2E.AN
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX E2E.AC
variable {K : Kem1} {Z : Seeds K}

variable {α β : Type}
def tZ (Z : Seeds K) (z : ZA K) : ZA Z.kem := ⟨z.U, z.met, z.gone, tW Z z.s⟩
def tCA (Z : Seeds K) : RCmdA K → RCmdA Z.kem | .c x => .c (tCmd Z x) | .corrupt p => .corrupt p
def tCC (Z : Seeds K) : CCmdA K → CCmdA Z.kem
  | .c (.tick d) => .c (.tick d) | .c (.base x) => .c (.base (tCmd Z x)) | .corrupt p => .corrupt p
theorem tR_ask (q) (k : RAnsA K → Prog (RCmdA K) (RAnsA K) α) : tR Z (.ask q k) = .ask (tCA Z q) fun a => tR Z (k (bAnsA Z a)) := by
  cases q <;> rfl
theorem tT_ask (q) (k : RAnsA K → Prog (CCmdA K) (RAnsA K) α) : tT Z (.ask q k) = .ask (tCC Z q) fun a => tT Z (k (bAnsA Z a)) := by
  rcases q with (_ | _) | _ <;> rfl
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
theorem game_like (Z : Seeds K) : StGame Z := fun U cap np named pr pr' α A fin fin' E h1 h2 => by
  refine via_like (A E) (fun o z => ?_) { U := U }
  by_cases c : pr z.U z.s
  · rw [if_pos c, if_pos (show pr' (tZ Z z).U (tZ Z z).s from (h1 _ _).2 c), tA_up]
    exact congrArg _ (h2 ..).symm
  · rw [if_neg c, if_neg (show ¬ pr' (tZ Z z).U (tZ Z z).s from mt (h1 _ _).1 c)]; rfl
theorem borne_tW (U : Setup) (s : RWorld K) : BorneA U (tW Z s) ↔ BorneA U s := Iff.rfl
theorem forged_tW (E o U) (s : RWorld K) : rforgedA E o U (tW Z s) = tp Z (rforgedA E o U s) := by
  unfold rforgedA rforged
  by_cases c : RBorn s o.1 ∧ ¬ RSigned U s o.1 o.2.1
  · rw [if_pos c, if_pos (show RBorn (tW Z s) o.1 ∧ ¬ RSigned U (tW Z s) o.1 o.2.1 from c), tp_liftB]
  · rw [if_neg c, if_neg (show ¬ (RBorn (tW Z s) o.1 ∧ ¬ RSigned U (tW Z s) o.1 o.2.1) from c)]; rfl
theorem calm_tW (C : Clock) (E o U) (s : RWorld K) : calmOrA C rforgedA E o U (tW Z s) = tp Z (calmOrA C rforgedA E o U s) := by
  unfold calmOrA
  by_cases c : CalmA C U o.2.1 ∨ BorneA U s
  · rw [if_pos c, if_pos (show CalmA C U o.2.1 ∨ BorneA U (tW Z s) from c), forged_tW]
  · rw [if_neg c, if_neg (show ¬ (CalmA C U o.2.1 ∨ BorneA U (tW Z s)) from c)]; rfl
theorem target_t (q : RCmd K) : (tCmd Z q).target = q.target := by cases q <;> rfl
theorem copy_t (q : RCmd K) (h : Nat) : tCmd Z q = .copy h ↔ q = .copy h := by cases q <;> simp [tCmd]
section
variable {C : Clock} {k : RAnsA K × CS → Prog (RCmdA K) (RAnsA K) β} {k' : RAnsA Z.kem × CS → Prog (RCmdA Z.kem) (RAnsA Z.kem) β}
  (h : ∀ a c, tR Z (k (bAnsA Z a, c)) = k' (a, c))
include h
theorem one_like (l : List Party) (q : RCmd K) {f : RAns K → Prog (RCmd K) (RAns K) (RAns K × CSt)} {f'}
    (e : ∀ a, ∃ a' c, f (bAns Z a) = .ret (bAns Z a', c) ∧ f' a = .ret (a', c)) :
    tR Z (((upC (.ask q f)).map fun r => (RAnsA.a r.1, r.2, l)).bind k) =
      ((upC (.ask (tCmd Z q) f')).map fun r => (RAnsA.a r.1, r.2, l)).bind k' := by
  rw [upC, upC]
  refine congrArg (Prog.ask _) (funext fun a => ?_)
  cases a with
  | a y =>
    obtain ⟨a', c, e1, e2⟩ := e y
    show tR Z (((upC (f (bAns Z y))).bind _).bind k) = ((upC (f' y)).bind _).bind k'
    rw [e1, e2]; exact h (.a a') (c, l)
  | opened o => exact congrArg (Prog.coin _) (funext fun b => nomatch b)
theorem clk_like (c : CS) (q : CCmdA K) : tR Z ((clkA C c q).bind k) = (clkA C c (tCC Z q)).bind k' := by
  have no : ∀ c, tR Z (k (.a .quiet, c)) = k' (.a .quiet, c) := h (.a .quiet)
  rcases q with (d | x) | p
  · simp only [tCC, clkA]
    rw [if_neg (show ¬ Struck c (.tick d : CCmd K) from id), if_neg (show ¬ Struck c (.tick d : CCmd Z.kem) from id)]; exact no _
  · have e : Struck c (.base (tCmd Z x)) ↔ Struck c (.base x) := by simp only [Struck, target_t, copy_t]
    simp only [tCC, clkA]
    by_cases s : Struck c (.base x)
    · rw [if_pos s, if_pos (e.2 s)]; exact no _
    rw [if_neg s, if_neg (mt e.1 s)]
    have tg : ∀ n : Nat, tR Z (((upC (match c.1.procs[n]? with
          | none => .ret (.quiet, c.1)
          | some X => if X.born + C.life ≤ c.1.now then .ask (.drop n) fun _ => .ret (.quiet, c.1) else .ask x fun a => .ret (a, c.1.took n X))).map
            fun r => (RAnsA.a r.1, r.2, c.2)).bind k) = ((upC (match c.1.procs[n]? with
          | none => .ret (.quiet, c.1)
          | some X => if X.born + C.life ≤ c.1.now then .ask (.drop n) fun _ => .ret (.quiet, c.1)
            else .ask (tCmd Z x) fun a => .ret (a, c.1.took n X))).map fun r => (RAnsA.a r.1, r.2, c.2)).bind k' := fun n => by
      cases c.1.procs[n]? with
      | none => exact no _
      | some X =>
        dsimp only
        split
        · exact one_like h _ (.drop n) fun _ => ⟨.quiet, _, rfl, rfl⟩
        · exact one_like h _ x fun a => ⟨a, _, rfl, rfl⟩
    cases x with
    | task p hd nm per sd => exact one_like h _ (.task p hd nm _ sd) fun a => by cases a <;> exact ⟨_, _, by rfl, rfl⟩
    | first n | reply n | handed n | fin n | request n | «unseal» n | phase n | check n | free n => exact tg n
    | _ => exact one_like h _ _ fun a => ⟨a, _, rfl, rfl⟩
  · refine congrArg _ (funext fun a => ?_)
    cases a with
    | a y => exact h (.a y) _
    | opened o => exact h (.opened o) _
end
theorem tR_clk (C : Clock) (T : Prog (CCmdA K) (RAnsA K) α) (c : CS) : tR Z (T.via (clkA C) c) = (tT Z T).via (clkA C) c := by
  induction T generalizing c with
  | ret x => rfl
  | coin d k ih => exact congrArg _ (funext fun b => ih b c)
  | ask q k ih => rw [tT_ask, Prog.via, Prog.via]; exact clk_like (fun a c => ih _ c) c q
theorem bud_tR {c : RCmd K → Nat} {c' : RCmd Z.kem → Nat} (e : ∀ q, c' (tCmd Z q) = c q) {m n : Nat} {T : Prog (RCmdA K) (RAnsA K) α}
    (h : T.Budget (RCmdA.cost c m) n) : (tR Z T).Budget (RCmdA.cost c' m) n := by
  induction T generalizing n with
  | ret x => trivial
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | ask q k ih =>
    have u : RCmdA.cost c' m (tCA Z q) = RCmdA.cost c m q := by cases q <;> first | exact e _ | rfl
    rw [tR_ask]; exact ⟨u ▸ h.1, fun a => u ▸ ih _ (h.2 _)⟩
theorem bud_tT {c : RCmd K → Nat} {c' : RCmd Z.kem → Nat} (e : ∀ q, c' (tCmd Z q) = c q) {m n : Nat} {T : Prog (CCmdA K) (RAnsA K) α}
    (h : T.Budget (CCmdA.cost c m) n) : (tT Z T).Budget (CCmdA.cost c' m) n := by
  induction T generalizing n with
  | ret x => trivial
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | ask q k ih =>
    have u : CCmdA.cost c' m (tCC Z q) = CCmdA.cost c m q := by rcases q with (_ | _) | _ <;> first | exact e _ | rfl
    rw [tT_ask]; exact ⟨u ▸ h.1, fun a => u ▸ ih _ (h.2 _)⟩
theorem costs_t (q : RCmd K) : (tCmd Z q).isHash = q.isHash ∧ (tCmd Z q).isRo = q.isRo ∧ (tCmd Z q).isMsg = q.isMsg ∧
    (tCmd Z q).isKeyed = q.isKeyed := by cases q <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem within_tR {A : RAdvA K α} {a b c d : Nat} (h : WithinA A a b c d) : WithinA (fun E => tR Z (A E)) a b c d := fun E =>
  ⟨bud_tR (fun q => (costs_t q).1) (h E).1, bud_tR (fun q => (costs_t q).2.1) (h E).2.1, bud_tR (fun q => (costs_t q).2.2.1) (h E).2.2.1,
    bud_tR (fun q => (costs_t q).2.2.2) (h E).2.2.2⟩
theorem within_tT {A : CAdvA K α} {a b c d : Nat} (h : CWithinA A a b c d) : CWithinA (fun E => tT Z (A E)) a b c d := fun E =>
  ⟨bud_tT (fun q => (costs_t q).1) (h E).1, bud_tT (fun q => (costs_t q).2.1) (h E).2.1, bud_tT (fun q => (costs_t q).2.2.1) (h E).2.2.1,
    bud_tT (fun q => (costs_t q).2.2.2) (h E).2.2.2⟩

end E2E.AN
