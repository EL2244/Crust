import OracleKit.Compressed
/-! Open calls as programs, and the read-out of K4e in a run. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

namespace Prog

variable {q : Cfg X Y M C n T → Op X Y M C n T → Prop} {r r' : Cfg X Y M C n T → Prop} {g g' : Cfg X Y M C n T → ℝ}
theorem ends_of_all (keep : ∀ c o e, q c o → r c → r (c.next o e)) :
    ∀ {P : Prog X Y M C n T} {c}, P.All q c → r c → P.Ends r c
  | stop, _, _, h => h
  | step _ _, _, a, h => fun e => ends_of_all keep (a.2 e) (keep _ _ e a.1 h)
theorem Ends.mono (h : ∀ c, r c → r' c) : ∀ {P : Prog X Y M C n T} {c}, P.Ends r c → P.Ends r' c
  | stop, _, a => h _ a
  | step _ _, _, a => fun e => (a e).mono h
theorem Ends.sum_le (h : ∀ c, r c → g c ≤ g' c) :
    ∀ {P : Prog X Y M C n T} {c}, P.Ends r c → P.sum (fun _ _ => 0) g c ≤ P.sum (fun _ _ => 0) g' c
  | stop, _, a => h _ a
  | step _ _, _, a => add_le_add le_rfl (sum_le_sum fun e _ => (a e).sum_le h)
variable {Q : Prog X Y M C n T}
theorem all_andThen : ∀ {P : Prog X Y M C n T} {c}, P.All q c → P.Ends (Q.All q) c → (P.andThen Q).All q c
  | stop, _, _, b => b
  | step _ _, _, a, b => ⟨a.1, fun e => all_andThen (a.2 e) (b e)⟩
theorem ends_andThen : ∀ {P : Prog X Y M C n T} {c}, P.Ends (Q.Ends r) c → (P.andThen Q).Ends r c
  | stop, _, b => b
  | step _ _, _, b => fun e => ends_andThen (b e)
theorem sum_andThen : ∀ (P : Prog X Y M C n T) (c),
    (P.andThen Q).sum (fun _ _ => 0) g c = P.sum (fun _ _ => 0) (Q.sum (fun _ _ => 0) g) c
  | stop, _ => rfl
  | step _ k, _ => congrArg (0 + ·) (sum_congr rfl fun e _ => sum_andThen (k e) _)
end Prog

/-- The branch is alive only for oracles that satisfy φ. -/
def Cfg.Sure (φ : (X → Y) → (X → Y) → Prop) (c : Cfg X Y M C n T) : Prop := ∀ H H', c.ψ H H' ≠ 0 → φ H H'
theorem Cfg.Sure.next {φ : (X → Y) → (X → Y) → Prop} {c : Cfg X Y M C n T} (h : c.Sure φ) (o : Op X Y M C n T) (e : o.Out) :
    (c.next o e).Sure φ := fun H H' ne => h H H' fun z => ne (by
  show o.kraus _ H' e (c.ψ H H') = 0
  rw [z, kraus_zero])
theorem Cfg.Sure.ends {φ : (X → Y) → (X → Y) → Prop} {c : Cfg X Y M C n T} (h : c.Sure φ) (P : Prog X Y M C n T) :
    P.Ends (Cfg.Sure φ) c := Prog.ends_of_all (fun _ o e _ h => h.next o e) (P.all_true c) h

section ask
variable (c : Cfg X Y M C n T) (x : X) (j : Fin n)
/-- The node below an open call that passed, with the copies a and b. -/
def Cfg.asked (a b : Y) : Cfg X Y M C n T :=
  ((c.next (.read Y (·.2.2 j)) a).next (.round fun _ i => if i = j then some x else none) true).next (.read Y (·.2.2 j)) b
/-- An open call returns the value of the oracle. -/
theorem asked_sure (a b : Y) : (c.asked x j a b).Sure fun H H' => merge c.rel H' H x = b - a := fun H H' ne => by
  obtain ⟨w, ne⟩ := Function.ne_iff.1 ne
  have := on_cut (P := fun w : St Y M n T => w.2.2 j = b) (Q := fun w => w.2.2 j - merge c.rel H' H x = a)
    (v := query (merge c.rel H' H) (fun _ i => if i = j then some x else none) (cut (·.2.2 j = a) (c.ψ H H'))) (fun w ne => by
      unfold query at ne
      split_ifs at ne
      · simpa using cut_on (fun w : St Y M n T => w.2.2 j = a) _ _ ne
      · exact absurd rfl ne) w ne
  rw [← this.1, ← this.2, sub_sub_cancel]
variable {k : Y → Prog X Y M C n T} {no : Prog X Y M C n T}
theorem ask_ends {r : Cfg X Y M C n T → Prop} (yes : ∀ a b, (k (b - a)).Ends r (c.asked x j a b))
    (refused : ∀ a, no.Ends r ((c.next (.read Y (·.2.2 j)) a).next (.round fun _ i => if i = j then some x else none) false)) :
    (Prog.ask x j k no).Ends r c := fun a e => by
  cases e
  exacts [refused a, yes a]
omit [AddCommGroup Y] in
theorem wt_read {W E : Type} [Fintype W] [Fintype E] (f : W → E) (A : W → Prop) (v : W → ℂ) :
    ∑ e, wt A (cut (f · = e) v) = wt A v := by
  unfold wt
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (f w) (fun e _ ne => by simp [cut, ne.symm]) (by simp)]
  simp [cut]
/-- An open call costs one query: with r + 1 queries left it passes, and leaves r. -/
theorem ask_ge (H H' : X → Y) (r : ℕ) {g : Cfg X Y M C n T → ℝ} (g0 : ∀ c, 0 ≤ g c)
    (h : ∀ a b, merge c.rel H' H x = b - a →
      wt (·.1 + r ≤ T) ((c.asked x j a b).ψ H H') ≤ (k (b - a)).sum (fun _ _ => 0) g (c.asked x j a b)) :
    wt (·.1 + (r + 1) ≤ T) (c.ψ H H') ≤ (Prog.ask x j k no).sum (fun _ _ => 0) g c := by
  have nn := fun (P : Prog X Y M C n T) c => Prog.sum_nonneg (f := fun _ _ => 0) (fun _ _ => le_rfl) g0 P c
  have w1 : wid (fun i => if i = j then some x else none) = 1 := by
    rw [wid, card_eq_one]; exact ⟨j, by ext i; by_cases e : i = j <;> simp [e]⟩
  rw [← wt_read (·.2.2 j)]
  simp only [Prog.ask, Prog.sum, zero_add, Fintype.sum_bool]
  refine sum_le_sum fun a _ => le_trans ?_ (le_add_of_nonneg_right (nn _ _))
  refine le_trans ?_ (sum_le_sum fun b _ => show wt (·.1 + r ≤ T) ((c.asked x j a b).ψ H H') ≤ _ from ?_)
  · refine le_trans ?_ (wt_read (fun w : St Y M n T => w.2.2 j) _ _).ge
    have := query_sq (merge c.rel H' H) (fun _ i => if i = j then some x else none)
      (fun w : St Y M n T => if w.1 + r ≤ T then 1 else 0) (fun _ _ _ _ => rfl) (cut (·.2.2 j = a) (c.ψ H H'))
    simp only [ite_mul, one_mul, zero_mul, w1] at this
    refine le_trans (sum_le_sum fun w _ => ?_) (this.symm.trans (sum_congr rfl fun w _ => by congr)).le
    by_cases s : w.1 + (r + 1) ≤ T
    · rw [if_pos s, dif_pos (by rw [Fits, w1]; omega), if_pos (by omega)]
    · rw [if_neg s]; split_ifs <;> positivity
  · by_cases e : merge c.rel H' H x = b - a
    · exact h a b e
    · rw [show (c.asked x j a b).ψ H H' = 0 from by_contra fun ne => e (asked_sure c x j a b H H' ne)]
      simpa [wt] using nn _ _
end ask

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (H' : X → Y)
/-- K4e in a run: an event that implies Bad whenever the database holds the logged pairs. -/
theorem read_out (log : C → St Y M n T → Finset (X × Y)) {l : ℕ}
    (logged : P.Ends (fun c => ∀ w, #(log c.lab w) ≤ l ∧ ∀ H, c.ψ H H' w ≠ 0 → ∀ q ∈ log c.lab w, H q.1 = q.2) .start)
    (win Bad : C → St Y M n T → DB X Y → Prop)
    (imp : ∀ a w Γ, win a w Γ → (∀ q ∈ log a w, Γ q.1 = some q.2) → Bad a w Γ) :
    P.cpr H' win ≤ P.cpr H' Bad + 2 * l / Fintype.card Y := by
  have := logged.sum_le (g := fun c => compressed (c.ψ · H') (win c.lab)) (g' := fun c => compressed (c.ψ · H') (Bad c.lab)
      + 2 * l / Fintype.card Y * compressed (c.ψ · H') fun _ _ => True) fun c h => by
    refine le_trans ?_ (add_le_add le_rfl (k4e (c.ψ · H') (log c.lab) (fun w => (h w).1) (fun H w => (h w).2 H) fun _ => True))
    simp only [compressed, ← sum_add_distrib]
    refine sum_le_sum fun w _ => sum_le_sum fun Γ _ => ?_
    by_cases a : win c.lab w Γ
    · by_cases b : ∀ q ∈ log c.lab w, Γ q.1 = some q.2
      · rw [if_pos a, if_pos (imp _ _ _ a b)]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [if_pos a, if_pos (show True ∧ ∃ q ∈ log c.lab w, Γ q.1 ≠ some q.2 from ⟨trivial, by simpa using b⟩)]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    · rw [if_neg a]; split_ifs <;> positivity
  have s := Prog.sum_add (f := fun _ _ => 0) (f' := fun _ _ => 2 * l / Fintype.card Y * 0)
    (g := fun c => compressed (c.ψ · H') (Bad c.lab))
    (g' := fun c => 2 * l / Fintype.card Y * compressed (c.ψ · H') fun _ _ => True) P .start
  have v := cpr_view P H' fun _ _ => True
  simp only [Prog.pr_true, expect_const univ_nonempty] at v
  rw [Prog.sum_mul, show P.sum _ _ _ = 1 from v, mul_one] at s
  simp only [mul_zero, add_zero] at s
  exact this.trans_eq s
theorem win_le_bad (log : C → St Y M n T → Finset (X × Y)) {l : ℕ}
    (logged : P.Ends (fun c => ∀ w, #(log c.lab w) ≤ l ∧ ∀ H, c.ψ H H' w ≠ 0 → ∀ q ∈ log c.lab w, H q.1 = q.2) .start)
    (win : C → St Y M n T → Prop) (Bad : C → DB X Y → Prop)
    (imp : ∀ a w Γ, win a w → (∀ q ∈ log a w, Γ q.1 = some q.2) → Bad a Γ) :
    𝔼 H, P.pr H H' win ≤ (P.cpr H' fun a _ Γ => Bad a Γ) + 2 * l / Fintype.card Y :=
  cpr_view P H' win ▸ read_out P H' log logged (fun a w _ => win a w) _ imp

/-- Finding a collision of the oracle itself, with two queries left for the verifier. -/
theorem find_collision {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (P : Prog X Y M (Finset (X × Y)) n T)
    (plain : P.Plain) {D : ℕ} (depth : P.Depth D) (j : Fin n) (out : St Y M n T → X × X) :
    𝔼 H, P.pr H H' (fun _ w => w.1 + 2 ≤ T ∧ (out w).1 ≠ (out w).2 ∧ dig (H (out w).1) = dig (H (out w).2))
      ≤ min (12 * (D + 2) * T ^ 2 * p) (8 / 3 * T ^ 3 * p) + 4 / Fintype.card Y := by
  have en : P.Ends (fun c => c.rel = ∅ ∧ c.rounds ≤ D) .start :=
    Prog.ends_of_all (fun c o e h r => by
      cases o
      case round => exact ⟨r.1, h.2 trivial⟩
      case release Z => exact absurd rfl (h.1.2.2 Z)
      all_goals exact r) (Prog.All.and plain depth) ⟨rfl, Nat.zero_le _⟩
  have dp : (P.andThen (check out j)).Depth (D + 2) :=
    Prog.all_andThen (Prog.All.mono (fun _ _ h r => Nat.lt_add_right 2 (h r)) depth) (en.mono fun c h =>
      ⟨False.elim, fun q => ⟨False.elim, fun a => ⟨fun _ => Nat.lt_add_right 1 (Nat.lt_succ_of_le h.2), fun
        | false => ⟨False.elim, fun _ => trivial⟩
        | true => ⟨False.elim, fun b => ⟨False.elim, fun a => ⟨fun _ => Nat.succ_lt_succ (Nat.lt_succ_of_le h.2), fun
          | false => ⟨False.elim, fun _ => trivial⟩
          | true => ⟨False.elim, fun _ => ⟨False.elim, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩)
  let win : Finset (X × Y) → St Y M n T → Prop := fun a _ => ∃ q ∈ a, ∃ q' ∈ a, q.1 ≠ q'.1 ∧ dig q.2 = dig q'.2
  have lg : (P.andThen (check out j)).Ends (fun c => ∀ w, #c.lab ≤ 2 ∧ ∀ H, c.ψ H H' w ≠ 0 → ∀ q ∈ c.lab, H q.1 = q.2) .start := by
    refine Prog.ends_andThen (en.mono fun c h q => ?_)
    refine ask_ends (c.next (.read _ out) q) q.1 j (fun a b => ?_) fun _ _ _ =>
      ⟨Nat.zero_le _, fun _ _ _ k => absurd k (notMem_empty _)⟩
    refine ask_ends _ q.2 j (fun a' b' _ w => ⟨card_le_two, fun H ne z hz => ?_⟩) fun _ _ _ =>
      ⟨Nat.zero_le _, fun _ _ _ k => absurd k (notMem_empty _)⟩
    have ne' : (((c.next (.read _ out) q).asked q.1 j a b).asked q.2 j a' b').ψ H H' ≠ 0 := Function.ne_iff.2 ⟨w, ne⟩
    have s1 := (((asked_sure (c.next (.read _ out) q) q.1 j a b).next (.read Y (·.2.2 j)) a').next
      (.round fun _ i => if i = j then some q.2 else none) true).next (.read Y (·.2.2 j)) b' H H' ne'
    have s2 := asked_sure _ q.2 j a' b' H H' ne'
    change merge c.rel _ _ _ = _ at s1 s2
    rw [h.1, merge, if_neg (notMem_empty _)] at s1 s2
    rcases mem_insert.1 hz with rfl | hz
    exacts [s1, mem_singleton.1 hz ▸ s2]
  have a := win_le_bad (P.andThen (check out j)) H' (fun a _ => a) lg win (fun _ => Collide dig fun _ _ => True)
    fun a w Γ ⟨q, m, q', m', ne, e⟩ k => ⟨_, _, _, _, ne, trivial, k q m, k q' m', e⟩
  have b := collision_bound (P.andThen (check out j)) H' flat p0 (fun _ _ => True) dp
  push_cast at a b
  refine le_trans (expect_le_expect fun H _ => ?_) (a.trans (add_le_add b (by norm_num)))
  unfold Prog.pr Prog.leaves
  rw [Prog.sum_andThen]
  refine en.sum_le fun c h => ?_
  rw [← wt_read out, check, Prog.sum, zero_add]
  refine sum_le_sum fun q _ => ?_
  have g0 : ∀ c : Cfg X Y M (Finset (X × Y)) n T, 0 ≤ wt (win c.lab) (c.ψ H H') := fun _ => wt_nonneg _ _
  by_cases k : q.1 ≠ q.2 ∧ dig (H q.1) = dig (H q.2)
  · refine (wt_mono (fun w e => e.1) _).trans (ask_ge (c.next (.read _ out) q) q.1 j H H' 1 g0 fun a b s1 =>
      ask_ge _ q.2 j H H' 0 g0 fun a' b' s2 => ?_)
    change merge c.rel _ _ _ = _ at s1 s2
    rw [h.1, merge, if_neg (notMem_empty _)] at s1 s2
    simp only [Prog.sum, zero_add, Fintype.sum_unique]
    exact wt_mono (fun w _ => ⟨_, mem_insert_self _ _, _, mem_insert_of_mem (mem_singleton_self _), k.1, s1 ▸ s2 ▸ k.2⟩) _
  · refine le_trans (le_of_eq (sum_eq_zero fun w _ => ?_)) (Prog.sum_nonneg (fun _ _ => le_rfl) g0 _ _)
    split_ifs with e
    · rw [show cut (out · = q) (c.ψ H H') w = 0 from if_neg fun z : out w = q => k (z ▸ e.2)]; simp
    · rfl

end OracleKit
