import RobustTools.Proof.AccountsPlan
/-! From true messages to simulated ones. A run ignores the masks of each message that it has sent, up to a foul, so these masks may be
drawn again as the message is formed. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Checks Accounting
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Account
/-- A uniform value may take some entries from a second uniform value. -/
theorem mean_swap {W : Type} [Fintype W] [Nonempty W] (put : W → W → W) (inv : ∀ a b, put (put a b) (put b a) = a) (g : W → ℝ≥0∞) :
    mean (unif W) g = mean (unif W) fun a => mean (unif W) fun b => g (put a b) := by
  have i : Involutive fun p : W × W => (put p.1 p.2, put p.2 p.1) := fun p => Prod.ext (inv _ _) (inv _ _)
  have e := mean_unif_equiv i.toPerm fun p => g p.1
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [mean_const] at e
  exact e.symm

variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {Q σ α : Type} {R : Q → Type}
  (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (g : (x : Q) → σ → PMF (R x × σ)) (F : α → ℝ≥0∞)

/-- A host of the calls of a caller. -/
abbrev Host (G : Accounting H f) (R : Q → Type) := (x : Q ⊕ G.Act) → G.Log → Prog Q R (Two R Act.Ans x × G.Log)
/-- The mean score of a run. -/
def val (k : Host G R) (A : Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (L : G.Log) (s : σ) : ℝ≥0∞ :=
  mean (lawWith (under g k) A (L, s)) fun r => score F (r.1, r.2.1)
/-- The log after an answer. -/
def answered (L : G.Log) (j : H) (sm : G.Sm) (l : H) (y : G.Masks → H → G.veils.Vals) (m : G.veils.Vals) : G.Log :=
  { L with
    said := L.said.note j sm l m, first := update L.first j (update (L.first j) sm (some y)), foul := L.foul ∨ L.Fouls (.answer j sm l y) }

theorem val_ret (k : Host G R) (a : α) (L : G.Log) (s : σ) : val g F k (.ret a) L s = score F (a, L) := mean_pure _ _
theorem val_draw (k : Host G R) {β : Type} (p : PMF β) (A : β → Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (L s) :
    val g F k (.draw p A) L s = mean p fun b => val g F k (A b) L s := mean_bind _ _ _
theorem val_ask (k : Host G R) (x) (A : Two R Act.Ans x → Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (L s) :
    val g F k (.ask x A) L s = mean (lawWith g (k x L) s) fun r => val g F k (A r.1.1) r.1.2 r.2 :=
  (mean_bind _ _ _).trans (mean_map _ _ _)

theorem ideal_up (z : Q) (L : G.Log) (s : σ) (φ : (R z × G.Log) × σ → ℝ≥0∞) :
    mean (lawWith g (ideal hash (.inl z) L) s) φ = mean (g z s) fun r => φ ((r.1, L), r.2) := by
  rw [ideal, mean_lawWith_map, lawWith_call]
theorem ideal_prove (j st S h) (L : G.Log) (s : σ) (φ : (Option G.Talk × G.Log) × σ → ℝ≥0∞) :
    mean (lawWith g (ideal hash (.inr (.prove j st S h)) L) s) φ =
      mean (lawWith g (talk S hash (fun t => sample (drawn S t)) (depth S + 2) st []) s) fun r => φ ((r.1, proved L j st S h r.1), r.2) := by
  rw [ideal, mean_lawWith_seq]
  exact mean_congr _ fun r _ => mean_pure _ _
theorem ideal_answer (j sm l y) (L : G.Log) (s : σ) (φ : (G.veils.Vals × G.Log) × σ → ℝ≥0∞) :
    mean (lawWith g (ideal hash (.inr (.answer j sm l y)) L) s) φ = mean (unif G.veils.Vals) fun u =>
      φ ((L.said.next j sm l (fun l' => y 0 l') u, answered L j sm l y (L.said.next j sm l (fun l' => y 0 l') u)), s) := by
  rw [ideal, mean_lawWith_sample_seq]
  exact mean_congr _ fun r _ => mean_pure _ _
theorem mid_prove (w : G.Masks) (j st S h) (L : G.Log) (s : σ) (φ : (Option G.Talk × G.Log) × σ → ℝ≥0∞) :
    mean (lawWith g (mid hash w (.inr (.prove j st S h)) L) s) φ =
      mean (lawWith g (Checks.prove S hash (masked w j st S j (h j)) st) s) fun r => φ ((r.1, proved L j st S h r.1), r.2) := by
  rw [mid, mean_lawWith_map]
theorem mid_up (w : G.Masks) (z : Q) (L : G.Log) (s : σ) (φ : (R z × G.Log) × σ → ℝ≥0∞) :
    mean (lawWith g (mid hash w (.inl z) L) s) φ = mean (g z s) fun r => φ ((r.1, L), r.2) := ideal_up hash g z L s φ
theorem mid_answer (w : G.Masks) (j sm l y) (L : G.Log) (s : σ) (φ : (G.veils.Vals × G.Log) × σ → ℝ≥0∞) :
    mean (lawWith g (mid hash w (.inr (.answer j sm l y)) L) s) φ = mean (unif G.veils.Vals) fun u =>
      φ ((L.said.next j sm l (fun l' => y 0 l') u, answered L j sm l y (L.said.next j sm l (fun l' => y 0 l') u)), s) :=
  ideal_answer hash g j sm l y L s φ
theorem val_mid_up (w : G.Masks) (z : Q) (k : R z → Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (L : G.Log) (s : σ) :
    val g F (mid hash w) (.ask (.inl z) k) L s = mean (g z s) fun r => val g F (mid hash w) (k r.1) L r.2 := by rw [val_ask, mid_up]
theorem val_mid_prove (w : G.Masks) (j st S h) (k : Option G.Talk → Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (L : G.Log) (s : σ) :
    val g F (mid hash w) (.ask (.inr (.prove j st S h)) k) L s =
      mean (lawWith g (Checks.prove S hash (masked w j st S j (h j)) st) s) fun r =>
        val g F (mid hash w) (k r.1) (proved L j st S h r.1) r.2 := by rw [val_ask, mid_prove]
theorem val_mid_answer (w : G.Masks) (j sm l y) (k : G.veils.Vals → Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (L : G.Log) (s : σ) :
    val g F (mid hash w) (.ask (.inr (.answer j sm l y)) k) L s = mean (unif G.veils.Vals) fun u =>
      val g F (mid hash w) (k (L.said.next j sm l (fun l' => y 0 l') u))
        (answered L j sm l y (L.said.next j sm l (fun l' => y 0 l') u)) s := by rw [val_ask, mid_answer]
theorem proved_foul {L : G.Log} {j st S h t} : (proved L j st S h t).foul ↔ L.foul ∨ L.Fouls (.prove j st S h) := Iff.rfl
theorem answered_foul {L : G.Log} {j sm l y m} : (answered L j sm l y m).foul ↔ L.foul ∨ L.Fouls (.answer j sm l y) := Iff.rfl

variable {F}
theorem score_le (hF : ∀ a, F a ≤ 1) (r : α × G.Log) : score F r ≤ 1 := by unfold score; split_ifs; exacts [le_rfl, hF _]
theorem val_le (hF : ∀ a, F a ≤ 1) (k : Host G R) (A L s) : val g F k A L s ≤ 1 := mean_le_one _ fun _ => score_le hF _

/-- A foul stays in the simulation. -/
theorem val_ideal_foul (A : Prog (Q ⊕ G.Act) (Two R Act.Ans) α) {L : G.Log} (hL : L.foul) (s : σ) : val g F (ideal hash) A L s = 1 := by
  induction A generalizing L s with
  | ret a => exact (val_ret ..).trans (if_pos hL)
  | draw p k ih => rw [val_draw]; simp only [ih _ hL, mean_const]
  | ask x k ih =>
    rw [val_ask]
    rcases x with z | ⟨j, st, S, h⟩ | ⟨j, sm, l, y⟩
    · rw [ideal_up]; simp only [ih _ hL, mean_const]
    · rw [ideal_prove]; exact (mean_congr _ fun r _ => ih _ (proved_foul.2 (.inl hL)) _).trans (mean_const _ _)
    · rw [ideal_answer]; exact (mean_congr _ fun r _ => ih _ (answered_foul.2 (.inl hL)) _).trans (mean_const _ _)

/-- A foul stays in the middle game. -/
theorem val_mid_foul (w : G.Masks) (A : Prog (Q ⊕ G.Act) (Two R Act.Ans) α) {L : G.Log} (hL : L.foul) (s : σ) :
    val g F (mid hash w) A L s = 1 := by
  induction A generalizing L s with
  | ret a => exact (val_ret ..).trans (if_pos hL)
  | draw p k ih => rw [val_draw]; simp only [ih _ hL, mean_const]
  | ask x k ih =>
    rw [val_ask]
    rcases x with z | ⟨j, st, S, h⟩ | ⟨j, sm, l, y⟩
    · rw [mid_up]; simp only [ih _ hL, mean_const]
    · rw [mid_prove]; exact (mean_congr _ fun r _ => ih _ (proved_foul.2 (.inl hL)) _).trans (mean_const _ _)
    · rw [mid_answer]; exact (mean_congr _ fun r _ => ih _ (answered_foul.2 (.inl hL)) _).trans (mean_const _ _)

theorem masked_congr {w w' : G.Masks} {j : H} {st : G.Dg} (e : w j st = w' j st) : masked w j st = masked w' j st := by
  unfold masked; rw [e]

theorem proved_none {L : G.Log} {j j' : H} {st st' : G.Dg} {S h t} (e : (proved L j st S h t).proved j' st' = none) :
    L.proved j' st' = none ∧ (j', st') ≠ (j, st) := by
  by_cases a : j' = j
  · subst a
    by_cases b : st' = st
    · subst b; simp [proved] at e
    · exact ⟨by simpa [proved, b] using e, by simp [b]⟩
  · exact ⟨by simpa [proved, a] using e, by simp [a]⟩

/-- The middle game reads only the masks of messages that are still to come. -/
theorem val_mid_congr {w w' : G.Masks} (A : Prog (Q ⊕ G.Act) (Two R Act.Ans) α) {L : G.Log}
    (e : ∀ j st, L.proved j st = none → w j st = w' j st) (s : σ) : val g F (mid hash w) A L s = val g F (mid hash w') A L s := by
  induction A generalizing L s with
  | ret a => rw [val_ret, val_ret]
  | draw p k ih => rw [val_draw, val_draw]; exact mean_congr _ fun b _ => ih b e s
  | ask x k ih =>
    rw [val_ask, val_ask]
    rcases x with z | ⟨j, st, S, h⟩ | ⟨j, sm, l, y⟩
    · rw [mid_up, mid_up]; exact mean_congr _ fun r _ => ih _ e _
    · rw [mid_prove, mid_prove]
      by_cases n : L.proved j st = none
      · rw [masked_congr (e j st n)]
        exact mean_congr _ fun r _ => ih _ (fun j' st' k => e j' st' (proved_none k).1) _
      · have one (w : G.Masks) (r : Option G.Talk × σ) : val g F (mid hash w) (k r.1) (proved L j st S h r.1) r.2 = 1 :=
          val_mid_foul hash g w _ (proved_foul.2 (.inr (Or.inr (.inl n)))) _
        simp only [one, mean_const]
    · rw [mid_answer, mid_answer]; exact mean_congr _ fun r _ => ih _ (L := answered L j sm l y _) e _

/-- The table `a` with the masks of `j` under `st` from `b`. -/
def put (j : H) (st : G.Dg) (a b : G.Masks) : G.Masks := update a j (update (a j) st (b j st))

theorem masks_run (hM : OneMessage) (ok : G.Fine) (hF : ∀ a, F a ≤ 1) (A : Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (L : G.Log) (s : σ) :
    mean (unif G.Masks) (fun w => val g F (mid hash w) A L s) ≤ val g F (ideal hash) A L s := by
  induction A generalizing L s with
  | ret a => simp only [val_ret, mean_const, le_refl]
  | draw p k ih =>
    simp only [val_draw]
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b L s
  | ask x k ih =>
    rcases x with z | ⟨j, st, S, h⟩ | ⟨j, sm, l, y⟩
    · rw [val_ask, ideal_up, mean_congr (unif G.Masks) fun w _ => val_mid_up hash g F w z k L s, mean_comm]
      exact mean_mono _ fun r _ => ih _ _ _
    · rw [val_ask, ideal_prove]
      by_cases bad : L.Fouls (.prove j st S h)
      · refine (mean_le_one _ fun w => val_le g hF ..).trans (le_mean _ fun r _ => ?_)
        exact (val_ideal_foul hash g (k r.1) (L := proved L j st S h r.1) (proved_foul.2 (.inr bad)) r.2).ge
      · rw [mean_swap (put j st) fun a b => by simp [put]]
        have e (a b : G.Masks) : val g F (mid hash (put j st a b)) (.ask (.inr (.prove j st S h)) k) L s =
            mean (lawWith g (Checks.prove S hash (masked b j st S j (h j)) st) s)
              fun r => val g F (mid hash a) (k r.1) (proved L j st S h r.1) r.2 := by
          rw [val_mid_prove, masked_congr (w' := b) (by simp [put])]
          refine mean_congr _ fun r _ => val_mid_congr hash g _ (fun j' st' n => ?_) _
          have ne := (proved_none n).2
          by_cases c : j' = j
          · subst c
            have : st' ≠ st := fun e => ne (e ▸ rfl)
            simp [put, this]
          · simp [put, c]
        rw [mean_congr (unif G.Masks) fun a _ => (mean_congr (unif G.Masks) fun b _ => e a b).trans
          (hM H f G ok Q σ R g hash L j st S h s bad fun r => val g F (mid hash a) (k r.1) (proved L j st S h r.1) r.2), mean_comm]
        exact mean_mono _ fun r _ => ih _ _ _
    · rw [val_ask, ideal_answer, mean_congr (unif G.Masks) fun w _ => val_mid_answer hash g F w j sm l y k L s, mean_comm]
      exact mean_mono _ fun r _ => ih _ _ _

theorem law_val (E : Env Q R) (k : Host G R) (A : Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (L : G.Log) :
    mean (E.law (A.serve k L)) (score F) = mean E.start fun s => val E.answer F k A L s := by
  rw [Env.mean_law]
  exact mean_congr _ fun s _ => mean_lawWith_serve ..
end Account
open Account

theorem hopMasks_of (hM : OneMessage) : HopMasks := fun _ _ _ _ ok _ _ E hash _ A _ hF => by
  simp only [law_val]
  rw [mean_comm]
  exact mean_mono _ fun s _ => masks_run hash E.answer hM ok hF A _ s
end RobustTools.Proof
