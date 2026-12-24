import Graupel.Proof.Strong.Plan
import Graupel.Proof.Top.NumCostsPrf
import Graupel.Proof.Top.OutMu
import Graupel.Statement.Reductions.Lifting
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: the calls of the test on marks, and two messages with one μ -/
noncomputable section
namespace Graupel.Marked.Up
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out Graupel.Out.Mu
open Common (Game Gains Sends onSide onBelow)
open Common.Hop (logger)
open Common (avg Tab)
open Graupel.OneMore (toPrfMarked)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {Z σ : Type} {V : Z → Type}

/-- The number of steps in a list of events. -/
def isStep : Event (scheme F T N) → Bool | .step .. => true | _ => false
def steps (w : Log (scheme F T N)) : ℕ := w.events.countP (isStep F T N)
theorem calls_mapM' {Q α β : Type} {R : Q → Type} {c : Q → Bool} {f : α → Prog Q R β} {P : α → Bool} {k : ℕ}
    (h : ∀ a, Law.Calls c (f a) (k * (P a).toNat)) : ∀ l : List α, Law.Calls c (l.mapM f) (k * l.countP P)
  | [] => calls_pure _
  | a :: l => by
    rw [List.mapM_cons]
    refine calls_le (h a) (fun _ => calls_add (m := 0) (calls_mapM' h l) fun _ => calls_pure _) ?_
    rw [List.countP_cons]
    cases P a <;> simp [Nat.mul_add, Nat.add_comm]
section
variable {c : Call E → Bool} {j : ℕ} (h : ∀ rid a i o, (c (.oracle (.wCommit rid a i o))).toNat ≤ j)
include h
theorem calls_pickOf (A μ S rid x o a) : Law.Calls c (pickOf (E := E) A μ S rid x o a) (128 * j + 32) := by
  refine calls_add (Law.calls_map.2 (calls_each fun i => calls_ite (Law.calls_map.2 (calls_call _ (h ..))) (calls_pure _)))
    fun y => ?_
  cases y
  · exact calls_pure _
  · exact calls_add (n := 16 * 1) (m := 16 * 1 + 0) (calls_each fun _ => calls_one _) fun _ =>
      calls_add (calls_each fun _ => Law.calls_map.2 (calls_one _)) fun _ => calls_pure _
theorem calls_marks (w : Log (scheme F T N)) (hd msg) :
    Law.Calls c (marks F T N w hd msg) (2 + 56 * (128 * j + 32) * steps F T N w) := by
  refine calls_add (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ =>
    calls_pure _) fun μ => Law.calls_map.2 (calls_mapM' (fun e => ?_) _)
  split
  · next i run o _ _ =>
    rw [show (isStep F T N _).toNat = 1 from rfl, mul_one]
    rcases requestOf F T N w i run with _ | ⟨r, rid⟩
    · exact calls_pure _
    show Law.Calls c ((bodiesOf F T N w i rid).elim _ _) _
    cases bodiesOf F T N w i rid
    · exact calls_pure _
    · exact Law.calls_map.2 (calls_each fun a => calls_ite (calls_pickOf h ..) (calls_pure _))
  · exact calls_pure _
end
/-- The test, where c marks calls of oracles and a commitment to w counts at most j. -/
theorem calls_unmarked {c : Oracle → Bool} {j : ℕ} (h : ∀ rid a i o, (c (.wCommit rid a i o)).toNat ≤ j) (f g) :
    Law.Calls c (unmarked F T N f g) (6 + 56 * (128 * j + 32) * steps F T N g.log) := by
  have v : Law.Calls c (verify (fun x => (call (Oracle.H x) : Prog Oracle Oracle.Ans Out)) f.origin.key f.msg f.sig) 4 :=
    calls_add (n := 3) (m := 1) (calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
      calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _) fun _ => calls_add (m := 0) (calls_one _) fun _ =>
      calls_pure _) fun ⟨_, _, _⟩ => calls_add (m := 0) (calls_one _) fun _ => calls_pure _
  have m := calls_via (c' := c) (k := 1) (r := primitives F fun _ => 0)
    (calls_marks F T N (c := fun | .oracle z => c z | _ => false) h g.log f.origin f.msg) (by
      rintro (z | _ | _); exacts [calls_call _ (one_mul _).ge, calls_pure _, calls_pure _])
  exact calls_le (n := 4) (calls_le (n := 4) (m := 0) (calls_le (n := 4) (m := 0) v (fun _ => calls_pure _) le_rfl)
    (fun _ => calls_pure _) le_rfl) (fun _ => calls_add (m := 0) m fun _ => calls_pure _) (by omega)
theorem hosting_grows (ora : (z : Oracle) → Prog Z V z.Ans) (ans : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ)) (x s) :
    Leaves (fun y => steps F T N y.2.1.log ≤ steps F T N s.1.log + 1 ∧ y.2.1.log.events.length ≤ s.1.log.events.length + 1)
      (hosting F T N ora ans x s) := by
  obtain ⟨g, u⟩ := s
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact leaves_map _ fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩
  · unfold hosting
    dsimp only
    split_ifs
    · exact leaves_map _ fun _ => ⟨(List.countP_cons_of_pos rfl).le, le_rfl⟩
    · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · exact y.elim
theorem opening_empty (ora : (z : Oracle) → Prog Z V z.Ans) :
    Leaves (fun y => steps F T N y.2.log = 0 ∧ y.2.log.events.length ≤ 128) (opening F T N C ora) := by
  refine leaves_map _ fun d => ⟨List.countP_eq_zero.2 fun e m => ?_, ?_⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Bool.false_ne_true
  · simp only [List.length_map, Finset.length_toList]
    exact (Finset.card_le_univ C).trans (by simp)

/-! ## The reduction to the PRF -/
theorem profile_toPrfMarked : (toPrfMarked F T N C).Profile Move.isOracle (fun _ => false) fun _ => 1 :=
  Graupel.profile_toPrf F T N .answered C
/-- The reduction makes at most 2 ^ 15 calls of its own oracles for each message. -/
theorem budget_toPrfMarked (M : ℕ) : (toPrfMarked F T N C).Budget Move.isOracle (Solver.oracles fun _ => false)
    (fun s m => 17920 * m + 8960 * steps F T N s.1.log + 6) M (2 ^ 15 * (M + 2)) := by
  have pay := Graupel.pays_toPrf F T N .answered C (d := 1) (e := 0)
  have mark : ∀ y : PrfCall ⊕ Oracle, (Solver.oracles (fun _ => false) y).toNat ≤ Whole.sided (fun _ => 0) 1 y := by
    rintro (_ | _) <;> exact le_rfl
  refine ⟨fun i => spends_more ((pay.first i).calls mark) (P := fun y => steps F T N y.2.1.log = 0 ∧ y.2.1.log.events.length ≤ 128)
    (Keygen.leaves_fmap (opening_empty F T N C _)) (by omega) fun y r h e => ?_, fun x s m hx => spends_more (((pay.host x s).mono (if_neg hx).le).calls mark)
      (P := fun y => steps F T N y.2.1.log ≤ steps F T N s.1.log + 1 ∧ y.2.1.log.events.length ≤ s.1.log.events.length + 1)
      (by dsimp only [toPrfMarked, Graupel.toPrf]; exact hosting_grows F T N _ _ x s) (by omega) fun y r h e => ?_, fun f s m => Law.calls_map.2 (Law.calls_mono (calls_via (k := 1)
        (calls_unmarked F T N (c := fun _ => true) (j := 1) (fun _ _ _ _ => le_rfl) f s.1) fun _ => calls_one _) (by omega))⟩
  · have := h.1; omega
  · have := h.1; omega
variable {A : Adversary F T N} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends in
theorem own_toPrfMarked : (toPrfMarked F T N C).Own Move.isOracle (Solver.oracles fun _ => false) A (2 ^ 15 * (M + 2)) :=
  (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.1 _ _ (budget_toPrfMarked F T N C M)
include sends in
theorem asks_toPrfMarked : Asks ((toPrfMarked F T N C).run A ()) (2 ^ 14 * (M + 2)) := by
  have pay := Graupel.pays_toPrf F T N .answered C (d := 0) (e := 1)
  have mine : Whole.Pays (toPrfMarked F T N C) (fun _ => 1) 0
      (fun x => if x.isOracle then 0 else 8960 * 0 + 14504 * 1) (0 * 3) 0 := ⟨pay.first, pay.host, fun f s => by
    refine Whole.costs_map (Whole.costs_via (w := fun _ => 0) (fun _ => Whole.costs_call _ le_rfl) ?_)
    induction unmarked F T N f s.1 with
    | ret _ => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask _ _ ih => exact ⟨le_rfl, ih⟩⟩
  exact Pass.sends_layer (profile_toPrfMarked F T N C) (mine.own (k := 2 ^ 14) sends (fun x hx => by simp [hx])
    (by rintro (_ | _) <;> simp) (by omega)) ()

/-! ## Two messages with one μ -/
def last0 (strict : Bool) (f : Forgery types) (g : Out.Conf F T N × Graupel.Seen E) : Prog Cell Cell.Ans Bool :=
  (unmarked F T N f g.1).via ora' >>= fun ok => closing F T N strict (decide ok) f g
theorem last_split (G : (z : Cell) → z.Ans) (f s) (lg : Hop.Seen Cell.Ans) (inst : ∀ l, Decidable (¬ Hop.Apart Mu.marks l)) :
    fixed G (last0 F T N false f s) true ≤ fixed G (last0 F T N true f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (last0 F T N false f s).serve (logger watch) lg) true := by
  have proj : (fixed G (((unmarked F T N f s.1).via ora').serve (logger watch) lg)).map Prod.fst =
      fixed G ((unmarked F T N f s.1).via ora') := by rw [← fixed_map, fst_logger]
  rw [last0, last0, fixed_bind, fixed_bind, ← proj, PMF.bind_map, PMF.bind_map, Text.serve_then, fixed_map, fixed_bind,
    PMF.map_bind, bind_true, bind_true, bind_true, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  simp only [Function.comp_apply, ← fixed_map]
  exact closing_split F T N G _ f s r.2 inst
theorem chance_split (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A +
      ((ideal F T N C false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart Mu.marks l).chance A := by
  have e (b : Bool) := chance_on Cell.dist (first0 F T N C) (host0 F T N C) (last0 F T N b) A
  have e' := logged_chance Cell.dist (first0 F T N C) (host0 F T N C) (last0 F T N false) Move.isOracle watch
    (fun _ _ l => ¬ Hop.Apart Mu.marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (first0 F T N C) (host0 F T N C) (last0 F T N false)
    Move.isOracle watch, ← play_logged (first0 F T N C) (host0 F T N C) (last0 F T N true) Move.isOracle watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => last_split F T N G r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _
theorem calls_last (strict : Bool) (f : Forgery types) (s : Out.Conf F T N × Graupel.Seen E) :
    Law.Calls watch (last0 F T N strict f s) (1792 * steps F T N s.1.log + 2 * s.1.log.events.length + 8) :=
  calls_le (calls_ora (calls_unmarked F T N (j := 0) (fun _ _ _ _ => le_rfl) f s.1)) (fun _ => calls_add (calls_mu ..) fun _ =>
    calls_add (m := 0) (calls_mapM ..) fun _ => calls_pure _) (by have := others_length F T N f s.1; omega)
theorem first_empty : Leaves (fun y => steps F T N y.2.1.log = 0 ∧ y.2.1.log.events.length ≤ 128) (first0 F T N C) :=
  Keygen.leaves_fmap (opening_empty F T N C _)
theorem budget (M : ℕ) : (ideal F T N C false).Budget Move.isOracle (onSide watch)
    (fun s m => 3600 * m + 1792 * steps F T N s.1.log + 2 * s.1.log.events.length + 8) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (first_calls F T N C))
    (Text.leaves_via (first_empty F T N C) _) (Nat.zero_le _) fun y r h e => by
      obtain ⟨a, b⟩ := h; omega
  host x s m hx := spends_more (calls_lower (host_calls F T N C x s (by simpa using hx)).1)
    (Text.leaves_via (hosting_grows F T N _ _ x s) _) (by omega) fun y r h e => by obtain ⟨a, b⟩ := h; omega
  last a s m := Law.calls_mono (calls_lower (calls_last F T N false a s)) (by omega)
theorem profile : (ideal F T N C false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
theorem spread : Spread (ideal F T N C false) watch Mu.marks (1 / 2 ^ 512) := fun z z' y' h h' n =>
  Out.Mu.spread F T N .answered C z z' y' h h' n
end Graupel.Marked.Up
namespace Graupel.Marked
open Common.Threshold Graupel.Proof.Hops.Tool
theorem mus : Mus := fun _ F T N C A _ _ _ v M gains sends => by
  have own : (ideal F T N C false).Own Move.isOracle (onSide Out.Mu.watch) A (2 ^ 14 * (M + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ (ideal F T N C false) Move.isOracle (onSide Out.Mu.watch) A M sends).2.1
      _ _ (Up.budget F T N C M)
  refine le_trans (Up.chance_split F T N C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (ideal F T N C false) Move.isOracle Out.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2))
      (Up.profile F T N C) gains).1 (Fin 64 → Fin 256) Out.Mu.marks (1 / 2 ^ 512) (by positivity)
      (Up.spread F T N C)).1 own)
end Graupel.Marked
