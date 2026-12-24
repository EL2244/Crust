import LargeRobust.Proof.Wire.Board.Third
import MoulinCores.Proof.Counts

/-! # On the last board a guess is right once in #E -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
open LargeTables (Profile)
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (reads_off reads_each reads_sample test_stays reads_mono)
open LargeTables.Wire.Thin (reads_via reads_all)
open LargeFew.Wire (Fair)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {α β : Type} {B : Rec W} {M : Notes W} {S : Sup W} {K : Cells R}

variable (C B) in
def Free : Table R → Prop | .key v _ => B.Shown R C v | .vote w i _ => i ∈ B.voted w | _ => True
theorem Free.after {y : Post W} (r) {z : Table R} (h : Free C B z) : Free C (B.after y r) z := by
  cases z <;> first | trivial | exact shown_after r h | exact (grows r).2.2.2 _ h
theorem reads_supply {A : Table R → Prop} {m v c} (h : m = .shown → ∀ l u c, S.lam v.attempt = some (l, some (u, c)) → ∀ j, A (.key u j)) : Reads A (supply C S m v c) := by
  refine Reads.bind (by rcases S.ref v.attempt with _ | ρ; exacts [reads_sample _, trivial]) fun ρ => ?_
  cases m
  · trivial
  · exact Reads.map _ (reads_sample _)
  · dsimp only
    rcases e : S.lam v.attempt with _ | ⟨l, _ | ⟨u, c⟩⟩
    exacts [Reads.map _ (reads_sample _), trivial, Reads.map _ (Reads.map _ (reads_each fun j => ⟨h rfl l u c e j, fun _ => trivial⟩))]
theorem reads_sub {B : Rec W} {v b} {hide : Prop} (h : ¬ hide → B.Shown R C v) (q : Bare R α) : Reads (Free C B) (ev (sub v b hide) q) := by
  refine reads_via (A' := fun _ => True) (fun z _ => ?_) (reads_all q)
  rcases z with z | z
  · exact z.elim
  cases z <;> first | exact ⟨trivial, fun _ => trivial⟩ | trivial | skip
  dsimp only [sub]; split_ifs with c
  exacts [⟨c.1 ▸ h c.2, fun _ => trivial⟩, trivial]
theorem reads_thin (h : Kept R C B M S) {y : Post W} (al : B.Allows R C y) (r) : Reads (Free C (B.after y r)) (thin R C C' y B (M, S)) := by
  cases y with
  | hash z =>
    refine Reads.map _ ?_
    split_ifs; · exact ⟨trivial, fun _ => trivial⟩
    dsimp only; rcases M.set z with _ | w; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  | key v j k ok => refine Reads.map _ ?_; split_ifs with c; exacts [⟨c, fun _ => trivial⟩, trivial]
  | count w j G t voted => exact Reads.map _ (reads_each fun i => by split_ifs with c; exacts [⟨c, fun _ => trivial⟩, trivial])
  | vote w j =>
    rw [thin, onCells_eq, ev_map, voting, ev_map, ev_each]
    refine Reads.map _ (Reads.map _ (reads_each fun i => ?_))
    rw [ev_ite]; split_ifs
    exacts [⟨by simp [Free, Rec.after], fun _ => trivial⟩, trivial]
  | send N v x j last =>
    refine (reads_supply fun m l u c e i => shown_after r ?_).bind fun b => Reads.map _ (reads_sub not_not.1 _)
    unfold mode at m; split_ifs at m with a b
    exact (h.leak _ _ _ _ e).2.2.2.2 _ v ((h.pads v a.2).1 b) (by unfold Opening.Big; split_ifs <;> simp) rfl
  | bare o N v x j s =>
    refine (reads_supply fun m l u c e i => h.bare_shown al (by split_ifs at m; assumption) e r).bind fun b => Reads.map _ (reads_sub (fun n => (shown_bare h.good al).2 (.inr ⟨rfl, ?_⟩)) _)
    have al := al.2.2.2.2.2.2
    cases o <;> simp [Opening.uses] at n
    exacts [(if_pos al.1).symm, (if_neg al.1.1).symm]
theorem leaves_run {P : α → Prop} {q : OnCells R α} (h : Leaves P q) (K : Cells R) : ∀ r ∈ (run q K).support, P r.1 := by
  induction q generalizing K with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) K r hr
  | ask z k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b.1 (h _) b.2 r hr
variable (R) in
def risk (log : List (Guess W)) (K : Cells R) : ℝ≥0∞ := (log.map fun q => lazy Table.law (q.check R) K True).sum
theorem lazy_bind (q : OnCells R α) (f : α → OnCells R Prop) : lazy Table.law (q >>= f) K True = mean (run q K) fun r => lazy Table.law (f r.1) r.2 True := by
  rw [Blur.lazy_seq, bind_at]
theorem lost_le (log : List (Guess W)) : lazy Table.law (lost R log) K True ≤ risk R log K := by
  induction log generalizing K with
  | nil => exact (pure_true False).trans_le (ind_false.trans_le zero_le)
  | cons q l ih =>
    have one (q : OnCells R Prop) (K : Cells R) : lazy Table.law q K True = mean (run q K) fun r => ind r.1 := by
      conv_lhs => rw [← bind_pure q, lazy_bind]
      exact mean_congr _ fun r _ => pure_true _
    rw [lost, lazy_bind, risk, List.map_cons, List.sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    rw [← test_stays (q.check R) (lost R l) K, one, ← mean_add]
    refine mean_mono _ fun r _ => ?_
    rw [lazy_bind, one, ← mean_const (run (lost R l) r.2) (ind r.1), ← mean_add]
    refine mean_mono _ fun r' _ => (pure_true _).trans_le ?_
    by_cases a : r.1 <;> by_cases b : r'.1 <;> simp [a, b, ind_pos, ind_neg]
theorem risk_stays (q : OnCells R α) (log : List (Guess W)) : mean (run q K) (fun r => risk R log r.2) = risk R log K := by
  induction log with
  | nil => exact mean_const ..
  | cons g l ih => simp only [risk, List.map_cons, List.sum_cons] at ih ⊢; rw [mean_add, ih, test_stays]
theorem check_new {q : Guess W} (n : K (q.cell R) = none) : lazy Table.law (q.check R) K True = (Fintype.card W.E : ℝ≥0∞)⁻¹ := by
  have e (x : W.E) : mean (unif W.E) (fun a => ind (x = a)) = (Fintype.card W.E : ℝ≥0∞)⁻¹ := by simp only [eq_comm (a := x)]; rw [mean_ind_eq, unif_apply]
  cases q <;> dsimp only [Guess.cell] at n <;> rw [Guess.check, ← bind_pure_comp, lazy_bind, run, lawWith_call, ro_none _ n, mean_map] <;> exact (mean_congr _ fun _ _ => pure_true _).trans (e _)
def cost (N : ℕ) : Post W → ℕ | .key .. | .count .. => N + 1 | .hash _ => 1 | _ => 0
theorem risk_new (h : ∀ z, K z ≠ none → Free C B z) (y : Post W) : risk R (guesses R C B y) K ≤ cost p.N y * (Fintype.card W.E : ℝ≥0∞)⁻¹ := by
  have all (l : List (Guess W)) (hl : ∀ q ∈ l, ¬ Free C B (q.cell R)) : risk R l K = l.length * (Fintype.card W.E : ℝ≥0∞)⁻¹ := by
    rw [risk, List.map_congr_left fun q hq => check_new (by_contra fun n => hl q hq (h _ n))]; simp
  rw [all]
  · gcongr
    cases y <;> simp only [guesses, cost] <;> try split_ifs
    all_goals simp
    exact (card_le_univ _).trans (by simp)
  · cases y <;> simp only [guesses] <;> try split_ifs with c
    all_goals simp [Guess.cell, Free]
    exacts [c.2, c, by rintro _ _ _ _ _ e rfl; exact e]
theorem rare {D : Prog (Post W) Post.Reply Prop} (fair : Fair (Rec.Allows R C) (fun _ _ => True) Rec.after D B) {n} (c : MoulinCores.Costs (cost p.N) D n) (h : Kept R C B M S)
    (free : ∀ z, K z ≠ none → Free C B z) (log) : lazy Table.law (D.serve (third R C C') ((M, S), B, log) >>= fun r => lost R r.2.2.2) K True ≤
      risk R log K + n * (Fintype.card W.E : ℝ≥0∞)⁻¹ := by
  induction D generalizing B M S K n log with
  | ret a => exact (lost_le log).trans le_self_add
  | draw l k ih =>
    rw [Prog.draw_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, lazy_bind, run, mean_lawWith_sample]
    exact mean_le _ fun b hb => ih b (fair b hb) (c b hb) h free log
  | ask y k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc, third, logged, bind_map_left, lazy_bind]
    refine (mean_mono (g' := fun r => risk R (guesses R C B y ++ log) r.2 + (n - cost p.N y : ℕ) * (Fintype.card W.E : ℝ≥0∞)⁻¹) _ fun r hr =>
      ih r.1.1 (fair.2 _ trivial) (c.2 _) (leaves_run (leaves_thin h fair.1) K r hr) (fun z hz => by_contra fun f => f ((free z (by
        rwa [← reads_off (reads_thin h fair.1 r.1.1) hr f])).after _)) _).trans ?_
    rw [mean_add_const, risk_stays, risk, List.map_append, List.sum_append, add_comm (List.sum _), add_assoc]
    refine add_le_add_right ((add_le_add_left (risk_new free y) _).trans_eq ?_) _
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' c.1]

end LargeRobust.Wire.Board
