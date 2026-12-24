import SpongeKem.CastGame
import Model.AC.Game
/-! The clock, over the other KEM. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX E2E.AC
variable {K : Kem1} {α β : Type}
section
variable (Z : Alt K)
def tClk {α : Type} : Prog (AC.CCmdA K) (RAnsA K) α → Prog (AC.CCmdA Z.kem) (RAnsA Z.kem) α
  | .ret x => .ret x
  | .ask q k => .ask (match q with | .c (.tick d) => .c (.tick d) | .c (.base x) => .c (.base (tCmd Z x)) | .corrupt p => .corrupt p) fun a =>
      tClk (k (bAnsA Z a))
  | .coin d k => .coin d fun b => tClk (k b)
end
variable {Z : Alt K}
def tCC (Z : Alt K) : CCmdA K → CCmdA Z.kem
  | .c (.tick d) => .c (.tick d) | .c (.base x) => .c (.base (tCmd Z x)) | .corrupt p => .corrupt p
theorem tClk_ask (q) (k : RAnsA K → Prog (CCmdA K) (RAnsA K) α) : tClk Z (.ask q k) = .ask (tCC Z q) fun a => tClk Z (k (bAnsA Z a)) := by
  rcases q with (_ | _) | _ <;> rfl
theorem tR_bind (T : Prog (RCmdA K) (RAnsA K) α) (k : α → Prog (RCmdA K) (RAnsA K) β) : tR Z (T.bind k) = (tR Z T).bind fun x => tR Z (k x) := by
  induction T with
  | ret x => rfl
  | ask q g ih => exact congrArg _ (funext fun a => ih _)
  | coin d g ih => exact congrArg _ (funext ih)
theorem tR_map (T : Prog (RCmdA K) (RAnsA K) α) (f : α → β) : tR Z (T.map f) = (tR Z T).map f := tR_bind T _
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
theorem tR_clk (C : Clock) (T : Prog (CCmdA K) (RAnsA K) α) (c : CS) : tR Z (T.via (clkA C) c) = (tClk Z T).via (clkA C) c := by
  induction T generalizing c with
  | ret x => rfl
  | coin d k ih => exact congrArg _ (funext fun b => ih b c)
  | ask q k ih => rw [tClk_ask, Prog.via, Prog.via]; exact clk_like (fun a c => ih _ c) c q
theorem bud_tClk {c : RCmd K → Nat} {c' : RCmd Z.kem → Nat} (e : ∀ q, c' (tCmd Z q) = c q) {m n : Nat} {T : Prog (CCmdA K) (RAnsA K) α}
    (h : T.Budget (CCmdA.cost c m) n) : (tClk Z T).Budget (CCmdA.cost c' m) n := by
  induction T generalizing n with
  | ret x => trivial
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | ask q k ih =>
    have u : CCmdA.cost c' m (tCC Z q) = CCmdA.cost c m q := by rcases q with (_ | _) | _ <;> first | exact e _ | rfl
    rw [tClk_ask]; exact ⟨u ▸ h.1, fun a => u ▸ ih _ (h.2 _)⟩
theorem costs_t (q : RCmd K) : (tCmd Z q).isHash = q.isHash ∧ (tCmd Z q).isRo = q.isRo ∧ (tCmd Z q).isMsg = q.isMsg ∧
    (tCmd Z q).isKeyed = q.isKeyed := by cases q <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem within_tClk {A : CAdvA K α} {a b c d : Nat} (h : CWithinA A a b c d) : CWithinA (fun E => tClk Z (A E)) a b c d := fun E =>
  ⟨bud_tClk (fun q => (costs_t q).1) (h E).1, bud_tClk (fun q => (costs_t q).2.1) (h E).2.1, bud_tClk (fun q => (costs_t q).2.2.1) (h E).2.2.1,
    bud_tClk (fun q => (costs_t q).2.2.2) (h E).2.2.2⟩
end E2E.AO
