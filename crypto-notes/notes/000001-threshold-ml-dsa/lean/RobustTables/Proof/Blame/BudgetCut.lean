import RobustTables.Proof.Blame.Counts
import RobustTables.Proof.Luck.RarePlan
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sound.Paths

/-! # Runs that stop at a budget of calls -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Luck
open scoped ENNReal

section General
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} (fee : Q → Count)
/-- The program, up to the first call that the budget does not cover. -/
def cut : Prog Q R α → Count → Prog Q R (Option α)
  | .ret a, _ => .ret (some a)
  | .draw l k, n => .draw l fun b => cut (k b) n
  | .ask x k, n => if fee x ≤ n then .ask x fun r => cut (k r) (n - fee x) else .ret none
variable {fee} {h : (x : Q) → σ → PMF (R x × σ)}
theorem cut_calls {o : Q → Bool} (π : Count → ℕ) (sub : ∀ a b, π (a - b) = π a - π b) (mono : ∀ a b, a ≤ b → π a ≤ π b)
    (ho : ∀ x, (o x).toNat = π (fee x)) (c : Prog Q R α) (n : Count) : Law.Calls o (cut fee c n) (π n) := by
  induction c generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b n
  | ask x k ih =>
    rw [cut]
    split
    · next e => exact ⟨(ho x).trans_le (mono _ _ e), fun r => by rw [ho, ← sub]; exact ih r _⟩
    · trivial
/-- A run that ends within the budget splits at each point. -/
theorem cut_bind {c : Prog Q R α} {f : α → Prog Q R β} {n : Count} {s : σ} {r} {b : β} (hr : r ∈ (lawWith h (cut fee (c >>= f) n) s).support)
    (e : r.1 = some b) : ∃ y ∈ (lawWith h c s).support, ∃ n' ≤ n, r ∈ (lawWith h (cut fee (f y.1) n') y.2).support := by
  induction c generalizing n s with
  | ret a => exact ⟨(a, s), mem_lawWith_pure.2 rfl, n, le_rfl, hr⟩
  | draw l k ih =>
    obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨y, hy, w⟩ := ih v hr
    exact ⟨y, (PMF.mem_support_bind_iff _ _ _).2 ⟨v, hv, hy⟩, w⟩
  | ask x k ih =>
    change r ∈ (lawWith h (cut fee (.ask x fun v => k v >>= f) n) s).support at hr
    rw [cut] at hr
    split at hr
    · obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨y, hy, n', le, w⟩ := ih v.1 hr
      exact ⟨y, (PMF.mem_support_bind_iff _ _ _).2 ⟨v, hv, hy⟩, n', le.trans tsub_le_self, w⟩
    · rw [mem_lawWith_pure.1 hr] at e; cases e
/-- The first call of such a run is covered. -/
theorem cut_ask {x : Q} {k : R x → Prog Q R α} {n : Count} {s : σ} {r} {a : α} (hr : r ∈ (lawWith h (cut fee (.ask x k) n) s).support)
    (e : r.1 = some a) : fee x ≤ n ∧ ∃ y ∈ (h x s).support, r ∈ (lawWith h (cut fee (k y.1) (n - fee x)) y.2).support := by
  rw [cut] at hr
  split at hr
  · next le => exact ⟨le, (PMF.mem_support_bind_iff _ _ _).1 hr⟩
  · rw [mem_lawWith_pure.1 hr] at e; cases e
/-- An end within the budget is an end of the whole program. -/
theorem mem_cut {c : Prog Q R α} {n : Count} {s : σ} {r} {a : α} (hr : r ∈ (lawWith h (cut fee c n) s).support) (e : r.1 = some a) :
    (a, r.2) ∈ (lawWith h c s).support := by
  induction c generalizing n s with
  | ret b => rw [mem_lawWith_pure.1 hr] at e ⊢; cases e; exact mem_lawWith_pure.2 rfl
  | draw l k ih =>
    obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨v, hv, ih v hr⟩
  | ask x k ih =>
    obtain ⟨-, y, hy, hr⟩ := cut_ask hr e
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨y, hy, ih y.1 hr⟩
theorem mean_cut (c : Prog Q R α) (n : Count) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (cut fee c n) s) (fun r => r.1.elim 0 fun a => φ (a, r.2)) ≤ mean (lawWith h c s) φ := by
  induction c generalizing n s with
  | ret b => exact (mean_pure _ _).le.trans (Eq.ge (mean_pure _ _))
  | draw l k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b n s).trans (mean_bind _ _ _).ge)
  | ask x k ih =>
    rw [cut]
    split
    · exact (mean_bind _ _ _).le.trans ((mean_mono _ fun y _ => ih y.1 _ y.2).trans (mean_bind _ _ _).ge)
    · exact (mean_pure _ _).le.trans zero_le
theorem serve_counting (x : Q) (k : R x → Prog Q R α) (m : Count) :
    (Prog.ask x k).serve (counting fee) m = .ask x fun r => (k r).serve (counting fee) (m + fee x) := rfl
theorem count_grows {c : Prog Q R α} {m : Count} {s : σ} {r} (hr : r ∈ (lawWith h (c.serve (counting fee) m) s).support) : m ≤ r.1.2 := by
  induction c generalizing m s with
  | ret b => rw [mem_lawWith_pure.1 hr]
  | draw l k ih => obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih v hr
  | ask x k ih =>
    rw [serve_counting] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact le_self_add.trans (ih y.1 hr)
/-- The ends whose counts keep within the budget are ends of the program that stops. -/
theorem counted_le (c : Prog Q R α) (m n : Count) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (c.serve (counting fee) m) s) (fun r => if r.1.2 ≤ m + n then φ (r.1.1, r.2) else 0) ≤
      mean (lawWith h (cut fee c n) s) fun r => r.1.elim 0 fun a => φ (a, r.2) := by
  induction c generalizing m n s with
  | ret b => exact (mean_pure _ _).le.trans ((if_pos le_self_add).le.trans (Eq.ge (mean_pure _ _)))
  | draw l k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b m n s).trans (mean_bind _ _ _).ge)
  | ask x k ih =>
    rw [serve_counting, cut]
    split
    · next e =>
      refine (mean_bind _ _ _).le.trans ((mean_mono _ fun y _ => ?_).trans (mean_bind _ _ _).ge)
      have := ih y.1 (m + fee x) (n - fee x) y.2
      rwa [add_assoc, add_tsub_cancel_of_le e] at this
    · next e =>
      refine (mean_bind _ _ _).le.trans ((mean_le _ fun y _ => mean_le _ fun r hr => ?_).trans zero_le)
      exact (if_neg fun le => e (le_of_add_le_add_left ((count_grows hr).trans le))).le
/-- The same under two hosts. -/
theorem mem_serve_cut {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Prog Q R α} {n : Count} {s : σ} {t : τ} {r} {a : α}
    (hr : r ∈ (lawWith g ((cut fee c n).serve k s) t).support) (e : r.1.1 = some a) : ((a, r.1.2), r.2) ∈ (lawWith g (c.serve k s) t).support :=
  mem_under.1 (mem_cut (r := (r.1.1, r.1.2, r.2)) (mem_under.2 hr) e)
theorem mem_fixed_cut {g : (y : Q') → R' y} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Prog Q R α} {n : Count} {s : σ} {r} {a : α}
    (hr : r ∈ (fixed g ((cut fee c n).serve k s)).support) (e : r.1 = some a) : (a, r.2) ∈ (fixed g (c.serve k s)).support := by
  rw [fixed_serve] at hr ⊢
  exact mem_cut hr e
end General

variable {p : Profile} {X : Firm p}
theorem cut_player {α : Type} (A : X.Player α) (h h' m : ℕ) : Firm.Player.Calls (cut moveFee A (h, h', m)) h h' m := by
  refine ⟨cut_calls (·.1) (fun _ _ => rfl) (fun _ _ e => e.1) (fun x => ?_) A _, cut_calls (·.2.1) (fun _ _ => rfl) (fun _ _ e => e.2.1) (fun x => ?_) A _,
    cut_calls (·.2.2) (fun _ _ => rfl) (fun _ _ e => e.2.2) (fun x => ?_) A _⟩ <;> rcases x with z | x <;>
    first | rfl | (simp only [moveFee]; cases x.Tries <;> rfl)
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key) (Z : X.Cheats) (next : Books p → Turn p) (n : ℕ)
/-- The run with the record of orders, up to the budget. -/
def stopped (b : Count) : X.Player (Option (Books p × X.Net Z.σ × X.Log)) := cut moveFee (noted C Z Q next n) b
/-- A test on an end within the budget. -/
def luckyAt {σ : Type} (r : Option (Books p × X.Net σ × X.Log) × X.State) (i : Fin 5) : X.Whole Prop :=
  r.1.elim (pure False) fun a => lucky C C' key (a, r.2) i
def chanceAt (H : Bytes → Out) (ν : Shares → PMF Pair) (b : Count) (i : Fin 5) : ℝ≥0∞ :=
  mean (lazy (cellLaw H ν) (played C C' Q key (stopped C Q Z next n b) >>= fun r => luckyAt C C' key r i) fun _ => none) ind
/-- At each end within the budget the table holds the cells of the record and those that the cheaters have called, and the budget bounds the record. -/
def LoggedAt : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (key : Key) (next : Books p → Turn p) (n : ℕ) (b : Count)
  (ν : (z : Cell X) → PMF z.Val) (P : Cell X → Prop) (g : X.Fixed),
  ∀ r ∈ (lawWith (mixed ν P g) (played C C' Q key (stopped C Q Z next n b)) fun _ => none).support, ∀ a, r.1.1 = some a →
    Read C P a.2.2 r.2 ∧ a.2.2.countP Counted ≤ b.2.1 ∧ ∀ z v, ¬ P (fore z) → a.2.1.asked z = some v → r.2 (fore z) = some v
/-- The bound on test number `i`. -/
def RareAt (i : Fin 5) (b : (p : Profile) → Firm p → ℝ → ℕ → ℕ → ℝ) : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ)
  (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε →
  chanceAt C C' Q key Z next n H ν (h, h', m) i ≤ .ofReal (b p X ε h' m)
variable {C C' key}
/-- A test holds on ends within the budget alone. -/
theorem luckyAt_le {σ τ : Type} {h : (z : Cell X) → τ → PMF (z.Val × τ)} {r : Option (Books p × X.Net σ × X.Log) × X.State} {i : Fin 5} {t : τ} {b : ℝ≥0∞}
    (k : ∀ a, r.1 = some a → mean (lawWith h (lucky C C' key (a, r.2) i) t) (fun y => ind y.1) ≤ b) :
    mean (lawWith h (luckyAt C C' key r i) t) (fun y => ind y.1) ≤ b := by
  obtain ⟨_ | a, s⟩ := r
  · exact (mean_lawWith_pure _ _ _ _).le.trans ((ind_neg id).le.trans zero_le)
  · exact k a rfl

end RobustTables.Blame
