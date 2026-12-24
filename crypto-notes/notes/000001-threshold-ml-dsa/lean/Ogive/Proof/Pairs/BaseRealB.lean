import Ogive.Proof.Pairs.BaseReal
/-! # The chain of a party of B has the values of the real code -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
variable {slots : Bool} {Γ : Setting}
/-- A chain with its names, read as values. -/
def readChain (v : Vals slots Γ) (pid : Hash) (S : Seats slots Γ) (node : Option Node) (sym : ℕ → Option (Hash ⊕ Node)) (gone : ℕ → Option Kept) (c : Chain) :
    Chain := { c with
  ch := node.elim c.ch fun e => v (.ch pid S c.d e)
  kept := fun n => (c.kept n <|> gone n).map fun z => { z with shown := (sym n).elim z.shown fun e => v (.sho pid S c.d e n) } }
theorem After.read_eq (v : Vals slots Γ) (y : After slots Γ) : y.read v = ⟨y.w, y.chain.map (readChain v y.pid y.S y.node y.sym y.gone)⟩ := rfl
abbrev Run.read (v : Vals slots Γ) (pid : Hash) (S : Seats slots Γ) (r : Run) : Chain := readChain v pid S r.node r.sym r.gone r.c
theorem put_congr {out m used sent full flag pad key} {slot slot' : Slot} (h : full = true → slot = slot') :
    put out m used sent full flag pad key slot = put out m used sent full flag pad key slot' := by
  cases full
  · simp only [put, Bool.false_eq_true, false_and, if_false]
  · rw [h rfl]
theorem readChain_kept (v : Vals slots Γ) (pid S node node' sym gone c ch ch' n z z' e)
    (hc : node'.elim ch (fun e => v (.ch pid S c.d e)) = ch') (hz : z' = { z with shown := e.elim z.shown fun e => v (.sho pid S c.d e n) }) :
    readChain v pid S node' (update sym n e) gone { c with ch := ch, kept := update c.kept n (some z) } =
      { readChain v pid S node sym gone c with ch := ch', kept := update (readChain v pid S node sym gone c).kept n (some z') } := by
  simp only [readChain, hc, Chain.mk.injEq, true_and]
  funext k; by_cases m : k = n
  · subst m; simp only [update_self, hz]; rfl
  · simp only [update_of_ne m]
theorem readChain_gone (v : Vals slots Γ) (pid S node node' sym gone c n z e) (hn : c.kept n = none) :
    readChain v pid S (some node') (update sym n (some e)) (update gone n (some z)) c =
      { readChain v pid S node sym gone c with
        ch := v (.ch pid S c.d node'), kept := update (readChain v pid S node sym gone c).kept n (some { z with shown := v (.sho pid S c.d e n) }) } := by
  simp only [readChain, Option.elim_some, Chain.mk.injEq, true_and]
  funext k; by_cases m : k = n
  · subst m; simp only [update_self, hn]; rfl
  · simp only [update_of_ne m]

namespace Agrees
variable {A : Mat} {s : Pair} {ans : Answers slots Γ} {G : Table slots Γ} {v : Vals slots Γ} (h : Agrees A s ans G v)
  (rest : Pair) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (w : ℕ) (t : Shadow (.pairs slots) Γ)
include h
theorem passed (c : Chain) (y : Place) (full : Bool) : (eval ans (passed A rest pid S p x c y full t)).1 =
    let shown := showsAt G c.ch (eval G (keys pid S (hidden Γ) c.d y.1 true))
    if (eval G (tested S A (fun _ => rest) (hidden Γ + 1) y.2.1 y.2.2.c)).1 then (some shown, slotAt G c.ch shown (S p) x, none)
    else (none, if full then slotAt G c.ch shown (S p) x else 0, some (nextAt G c.ch true (eval G (keys pid S (hidden Γ) c.d y.1 false)))) := by
  simp only [Sym.passed, eval_codeBind, eval_codeMap, eval_mark, h.run]
  cases (eval G (tested S A (fun _ => rest) (hidden Γ + 1) y.2.1 y.2.2.c)).1
  · have k : ans (.get (.slo pid S c.d (.inl c.ch) y.1 p x)) = slotAt G c.ch (showsAt G c.ch (eval G (keys pid S (hidden Γ) c.d y.1 true))) (S p) x :=
      (h.get _ rfl).trans ((h.keeps.slo ..).trans (congrArg (slotAt G c.ch · (S p) x) (h.keeps.sho ..)))
    cases full <;> simp only [Bool.false_eq_true, if_false, if_true, eval_codeBind, eval_codePure, eval_op, h.run, h.pairOf_key, eval_next, k]
  · simp only [if_true, eval_codeBind, eval_codePure, h.run, h.pairOf_key, eval_shows, eval_slot]
variable {p} (e : groupOf p = hidden Γ)
include e
/-- The start of Flags at a party of B. -/
theorem enterB (d₁ node sym gone c coin) (first : ∀ d, Fits G v (.ch pid S d .first)) (empty : c = none → ∀ n, gone n = none) :
    (eval ans ((enterB pid S p x d₁ node c coin).run t)).1.map (fun r => (r.1, readChain v pid S r.2.2 sym gone r.2.1)) =
      eval G (enter pid S p x d₁ (c.map (readChain v pid S node sym gone)) coin).run := by
  rcases c with _ | c <;> rcases coin with _ | coin <;> try rfl
  simp only [Sym.enterB, enter, Option.map_none, eval_stepBind, eval_stepLift, eval_stepTest, h.pieceOf_real, Option.elim_some, eval_optionBind, eval_up,
    eval_test, Option.bind_some, e]
  split_ifs
  · have m (d) : ans (.get (.str pid S (.mate d (S p)))) = eval G (stream pid S (hidden Γ) (.mate d (S p))) := (h.get _ rfl).trans (h.keeps.mate ..)
    have b (d) : beginAt G d (S.group (hidden Γ)) (ans (.get (.str pid S (.mate d (S (inB Γ 0))))), ans (.get (.str pid S (.mate d (S (inB Γ 1))))))
        (v (.under pid S (inA Γ 0) 0 (.start d)), v (.under pid S (inA Γ 1) 0 (.start d))) = eval G (Pairs.begin pid S (hidden Γ) d) := by
      rw [h.get _ rfl, h.get _ rfl, ← h.keeps.first pid S d (first d)]; exact (first d).symm
    simp only [Option.elim_some, Option.bind_some]
    rw [eval_codeBind, h.run, eval_bind, eval_opened]
    generalize openedAt G d₁ coin = d
    simp only [eval_codeBind, eval_mark, eval_op, h.run, eval_bind, eval_pure]
    split_ifs <;>
      simp only [eval_codeBind, eval_codePure, eval_op, h.run, h.via, h.pairOf, eval_begin, Option.map_some, readChain, Option.elim_none, Option.elim_some,
        empty rfl, m, b, h.keeps.first pid S d (first d)] <;> rfl
  · rfl
/-- The live places. how gives the flags of the list live, and the responses where a flag is 1. -/
theorem alive (live : List Bool) (how : Place → Pairs.Code slots Γ (Bool × Vec 5 ℤ)) (root : ∀ d z k, Fits G v (.ch pid S d (.root z k))) (l m) (r : Run)
    (hw : ∀ y ∈ l, (eval G (how y)).1 = live.getD y.1 false ∧
      (live.getD y.1 false → (eval G (how y)).2 = ans (.look (.resp y.2.1.pid S y.2.1.j y.2.2.c))))
    (ok : ∀ q, .check q ∈ asked ans (alive A rest pid S p x w live l m r t) → q) :
    let r' := (eval ans (alive A rest pid S p x w live l m r t)).1
    eval G (bodies pid S p x w how l m r.used r.out (r.read v pid S)) = (r'.out, r'.read v pid S) ∧ r'.used = usedBy G w how l r.used ∧ r'.gone = r.gone := by
  induction l generalizing m r t with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons y l ih =>
    obtain ⟨f, z⟩ := hw y List.mem_cons_self
    replace ih t m r := ih t m r fun y m => hw y (List.mem_cons_of_mem _ m)
    have n : r.node = none := (ok (r.node = none ∧ y.1 < 64) (by simp only [Sym.alive, asked_codeBind, asked_check, List.mem_append, List.mem_singleton, or_true])).1
    have c : (r.read v pid S).ch = r.c.ch := by simp only [readChain, n, Option.elim_none]
    have d : (r.read v pid S).d = r.c.d := rfl
    rw [eval_bodies_cons, usedBy, f, c, d, e]
    rw [Sym.alive] at ok ⊢
    cases b : live.getD y.1 false
    · simp only [b, Bool.false_eq_true, if_false, eval_codeBind, asked_codeBind, eval_codeMap, eval_codePure, eval_check, h.run, h.via, eval_body, eval_next,
        List.mem_append, and_false, decide_false] at ok ⊢
      refine (fun k => ⟨Eq.trans ?_ k.1, k.2⟩) (ih _ _ _ fun q m => ok q (by simp only [m, true_or]))
      simp only [Option.getD_some, Option.isSome_some, if_true, Option.isSome_none, Bool.false_eq_true, if_false, Run.read]
      rw [readChain_kept v pid S r.node none r.sym r.gone r.c _ _ y.1 _ _ _ rfl rfl, put_congr (full := false) nofun]
      simp only [Option.elim_some, h.keeps.sho]; rfl
    · simp only [b, if_true, eval_codeBind, asked_codeBind, eval_check, h.run, h.via, eval_body, List.mem_append, response, eval_mark, eval_op, h.passed,
        ← z b] at ok ⊢
      refine (fun k => ⟨Eq.trans ?_ k.1, k.2⟩) (ih _ _ _ fun q m => ok q (by simp only [m, true_or]))
      cases (eval G (tested S A (fun _ => rest) (hidden Γ + 1) y.2.1 y.2.2.c)).1
      · simp only [Bool.false_eq_true, if_false, Option.getD_some, Option.isSome_some, if_true, Option.isSome_none, Run.read]
        rw [readChain_kept v pid S r.node none r.sym r.gone r.c _ _ y.1 _ _ _ rfl rfl]
        refine congrArg₂ (fun o c => eval G (bodies pid S p x w how l (m + 1) _ o c)) (put_congr fun k => by rw [if_pos k]) ?_
        simp only [Option.elim_some, h.keeps.sho]; rfl
      · simp only [if_true, Option.getD_some, Option.getD_none, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, if_false, Run.read]
        rw [readChain_kept v pid S r.node (some _) r.sym r.gone r.c _ _ y.1 _ _ _ (h.keeps.root pid S _ (root ..)) rfl]; rfl
omit e in
/-- The dead places, on one oracle that all names solve. -/
theorem dead (e : groupOf p = hidden Γ) (all : Solves G v) (once : ∀ k, ans (.once k) = v k) (how : Place → Pairs.Code slots Γ (Bool × Vec 5 ℤ)) (l m) (r : Run)
    (hw : ∀ y ∈ l, eval G (how y) = (ans (.look (.flag y.2.1.pid S y.2.1.j y.2.2.c)), ans (.look (.resp y.2.1.pid S y.2.1.j y.2.2.c))))
    (new : ∀ y ∈ l, r.c.kept y.1 = none) (n : l ≠ [] → r.node.isSome) :
    let r' := (eval ans (dead pid S p x w l m r t)).1
    eval G (bodies pid S p x w how l m r.used r.out (r.read v pid S)) = (r'.out, r'.read v pid S) ∧ r'.used = usedBy G w how l r.used ∧ r'.c = r.c := by
  induction l generalizing m r t with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons y l ih =>
    obtain ⟨c, n⟩ := Option.isSome_iff_exists.1 (n nofun)
    have ch : (r.read v pid S).ch = v (.ch pid S r.c.d c) := by simp only [readChain, n, Option.elim_some]
    have d : (r.read v pid S).d = r.c.d := rfl
    have b : ans (.once (.bod pid S r.c.d c p x)) = bodyAt G (v (.ch pid S r.c.d c)) (S p) x := (once _).trans (all _)
    have o : v (.sho pid S r.c.d (.inr c) y.1) = showsAt G (v (.ch pid S r.c.d c)) (eval G (keys pid S (hidden Γ) r.c.d y.1 true)) :=
      h.keeps.sho_of pid S _ (all _)
    have a : ans (.once (.slo pid S r.c.d (.inr c) y.1 p x)) = slotAt G (v (.ch pid S r.c.d c)) (v (.sho pid S r.c.d (.inr c) y.1)) (S p) x :=
      (once _).trans (all _)
    rw [eval_bodies_cons, usedBy, hw y List.mem_cons_self, ch, d, e, Sym.dead]
    obtain ⟨flag, hf⟩ : ∃ f : Bool, ans (.look (.flag y.2.1.pid S y.2.1.j y.2.2.c)) = f := ⟨_, rfl⟩
    rw [show r.node.getD .first = c by rw [n]; rfl]
    simp only [eval_codeBind, eval_check, eval_mark, eval_op, h.via, b, hf]
    have ih t (r' : Run) (k : r'.c = r.c) (k' : r'.node.isSome) :=
      ih t (m + 1) r' (fun y m => hw y (List.mem_cons_of_mem _ m)) (fun y m => k ▸ new y (List.mem_cons_of_mem _ m)) fun _ => k'
    by_cases full : decide (0 < w ∧ decide (w = 0 ∨ r.used < w) ∧ flag) = true
    all_goals
      simp only [full, if_true, Bool.false_eq_true, if_false, eval_codeBind, eval_op, eval_codePure]
      refine (fun k => ⟨Eq.trans ?_ k.1, k.2⟩) (ih _ ⟨_, _, r.c, some _, _, _⟩ rfl rfl)
      simp only [Run.read]
      rw [readChain_gone v pid S r.node _ r.sym r.gone r.c _ _ _ (new y List.mem_cons_self), h.keeps.next pid S _ (all _), ← o]
    · rw [a]; rfl
    · rw [put_congr (full := false) nofun]; rfl
end Agrees
end Ogive.Pairs.Sym
