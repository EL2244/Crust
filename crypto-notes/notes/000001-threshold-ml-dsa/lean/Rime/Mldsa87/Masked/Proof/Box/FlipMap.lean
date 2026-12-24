import Common.Hops.Proof.Basic
import Rime.Mldsa87.Masked.Proof.Box.Base
import Rime.Mldsa87.Masked.Proof.Box.FlipStep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Flip
open Classical Function Shared.Games Common
open Rime.Constants (coin)
open scoped ENNReal
variable {F : Frame} {G : Bytes → Out} (n i : ℕ)
def Up (l : List Att) : Prop := ∃ b, l[n]? = some b ∧ i < b.coins.length ∧ i ∉ b.seen ∧ b.coins.all id
def Down (l : List Att) : Prop := ∃ b, l[n]? = some b ∧ i < b.coins.length ∧ b.coins = (List.replicate b.coins.length true).set i false
def Only (s : State) (x : Bytes) : Prop :=
  (∃ p, (s.atts.map (·.pick))[n]? = some (some p) ∧ p.point = x) ∧
    ∀ m p, m ≠ n → (s.atts.map (·.pick))[m]? = some (some p) → p.point ≠ x
def turn (b : Att) : Att := { b with coins := b.coins.set i false, Z := none }
def flip (s : State) : State := { s with atts := s.atts.modify n (turn i) }
def up (G : Bytes → Out) (o : Bytes × Bytes) (s : State) : ℝ≥0∞ := if Up n i s.atts then ends G (Only n) o s else 0
def down (G : Bytes → Out) (o : Bytes × Bytes) (s : State) : ℝ≥0∞ := if Down n i s.atts then ends G (Only n) o s else 0
variable {n i}
theorem all_eq {l : List Bool} (h : l.all id) : l = List.replicate l.length true :=
  List.eq_replicate_iff.2 ⟨rfl, fun b hb => by simpa using List.all_eq_true.1 h b hb⟩
theorem picks_flip (s : State) : (flip n i s).atts.map (·.pick) = s.atts.map (·.pick) := by
  refine List.ext_getElem? fun m => ?_
  simp only [flip, List.getElem?_map, List.getElem?_modify]
  rcases s.atts[m]? with _ | b <;> by_cases h : n = m <;> simp [h, turn]
theorem up_le_down (o) (s : State) : up n i G o s ≤ down n i G o (flip n i s) := by
  unfold up down; split_ifs with h h'
  · unfold ends; exact le_of_eq (congrArg _ (funext fun r => by simp only [Only, picks_flip]; rfl))
  · obtain ⟨b, hb, hi, -, ha⟩ := h
    refine (h' ⟨turn i b, by simp [flip, hb], by simpa [turn] using hi, ?_⟩).elim
    simp only [turn, List.length_set]; rw [← all_eq ha]
  all_goals exact zero_le
theorem val_dead (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) (h : n < s.atts.length ∧ ¬ Up n i s.atts) :
    val (law F G) (up n i G) p s = 0 := by
  induction p generalizing s with
  | ret a => rw [val_ret, up, if_neg h.2]
  | draw q k ih => rw [val_draw]; simp [ih _ s h, avg]
  | ask x k ih =>
    rw [val_ask]
    refine le_antisymm (law_keeps (fun l => n < l.length ∧ ¬ Up n i l) ?_ ?_ x s h _ 0 fun r hr => (ih _ _ hr).le) zero_le
    · exact fun l b ⟨h, h'⟩ => ⟨by simp; omega, fun ⟨c, hc, u⟩ => h' ⟨c, by rwa [List.getElem?_append_left h] at hc, u⟩⟩
    · refine fun l m b j hb ⟨h, h'⟩ => ⟨by simpa using h, fun ⟨c, hc, u⟩ => h' ?_⟩
      by_cases e : m = n
      · subst e; rw [List.getElem?_set_self h] at hc; cases hc
        exact ⟨b, hb, u.1, fun k => u.2.1 (Finset.mem_insert_of_mem k), u.2.2⟩
      · exact ⟨c, by rwa [List.getElem?_set_ne e] at hc, u⟩
theorem peeked_flip {s : State} (h : Up n i s.atts) {m j : ℕ} (ne : m ≠ n ∨ j ≠ i) :
    peeked m j (flip n i s) = ((peeked m j s).1, flip n i (peeked m j s).2) := by
  obtain ⟨b, hb, hi, hs, -⟩ := h
  by_cases e : m = n
  · subst e
    have ji : j ≠ i := ne.resolve_left (by simp)
    have f : (flip m i s).atts[m]? = some (turn i b) := by simp [flip, hb]
    have u : ¬ Att.shown { b with seen := insert j b.seen } := fun k => by
      have := (k i hi).1; simp [hs, ji.symm] at this
    have u' : ¬ Att.shown { turn i b with seen := insert j b.seen } := fun k => by
      have := (k i (by simpa [turn] using hi)).1; simp [hs, ji.symm] at this
    simp only [peeked, hb, f, show (turn i b).pick = b.pick from rfl, show (turn i b).seen = b.seen from rfl,
      show (turn i b).coins.length = b.coins.length from List.length_set]
    split_ifs with k k'
    · exact (u' k').elim
    · refine Prod.ext (by simp [turn, List.getD, List.getElem?_set_ne ji.symm]) ?_
      simp only [flip]; congr 1
      refine List.ext_getElem? fun k => ?_
      by_cases e : m = k
      · subst e; have := (List.getElem?_eq_some_iff.1 hb).1
        simp [this, turn]
      · simp [List.getElem?_set_ne e, e]
    · rfl
  · have f : (flip n i s).atts[m]? = s.atts[m]? := by simp [flip, Ne.symm e]
    simp only [peeked, f]
    rcases hm : s.atts[m]? with _ | c
    · rfl
    · dsimp only
      split_ifs <;> first | rfl | skip
      all_goals
        refine Prod.ext rfl ?_
        simp only [flip]; congr 1
        refine List.ext_getElem? fun k => ?_
        by_cases e' : m = k
        · subst e'; simp [List.getElem?_set, Ne.symm e]
        · simp [List.getElem?_modify, List.getElem?_set_ne e']
theorem grown_flip {s : State} (h : n < s.atts.length) (a : Try F.t) (w o p l Z) :
    grown F (flip n i s) a w o p l Z = flip n i (grown F s a w o p l Z) := by
  simp only [grown, flip]; congr 1
  refine List.ext_getElem? fun k => ?_
  by_cases e : k < s.atts.length
  · simp [List.getElem?_append_left, e, List.getElem?_modify, List.getElem_modify]
  · have : n ≠ k := by omega
    simp [List.getElem?_append_right (not_lt.1 e), this,
      List.getElem?_append_right (show (s.atts.modify n (turn i)).length ≤ k by simpa using not_lt.1 e)]
theorem val_flip (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) (h : n < s.atts.length) :
    val (law F G) (up n i G) p s ≤ val (law F G) (down n i G) p (flip n i s) := by
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]; exact up_le_down a s
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s h
  | ask x k ih =>
    by_cases u : Up n i s.atts
    swap; · rw [val_dead _ s ⟨h, u⟩]; exact zero_le
    rw [val_ask, val_ask, avg_eq_mean, avg_eq_mean]
    rcases x with y | r | a | ⟨m, j⟩
    · rw [law_f, law_f, mean_map, mean_map]; exact mean_mono _ fun r _ => ih r s h
    · rw [law_deal, law_deal, mean_pure, mean_pure]
      by_cases d : s.dealt = none
      · rw [if_pos d, if_pos (show (flip n i s).dealt = none from d)]; exact ih _ _ h
      · rw [if_neg d, if_neg (show ¬ (flip n i s).dealt = none from d)]; exact ih _ _ h
    · have e : Ready F a (flip n i s) ↔ Ready F a s := by simp [Ready, flip]
      by_cases k' : s.dealt = none ∨ ¬ Ready F a s
      · rw [law_idle k', law_idle (s := flip n i s) (by rwa [e]), mean_pure, mean_pure]; exact ih _ _ h
      · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (not_or.1 k').1
        have r := not_not.1 (not_or.1 k').2
        rw [law_draw hd r, law_draw (s := flip n i s) hd (e.2 r)]
        refine mean_mono _ fun cs _ => mean_mono _ fun w _ => mean_mono _ fun o _ => mean_mono _ fun c _ => mean_mono _ fun Z _ => ?_
        exact (ih _ _ (by simp [grown]; omega)).trans (le_of_eq (congrArg _ (grown_flip h ..).symm))
    · rw [law_peek, law_peek, mean_pure, mean_pure]
      have len : n < (peeked m j s).2.atts.length := by
        unfold peeked; split
        · split_ifs <;> simpa using h
        · exact h
      by_cases e : m ≠ n ∨ j ≠ i
      · rw [peeked_flip u e]; exact ih _ _ len
      · obtain ⟨rfl, rfl⟩ : m = n ∧ j = i := by tauto
        obtain ⟨b, hb, hi, hs, ha⟩ := u
        by_cases k' : b.pick.isSome
        · refine (val_dead _ _ ⟨len, fun ⟨c, hc, _, u, _⟩ => ?_⟩).le.trans zero_le
          simp only [peeked, hb, k', hi, and_self, if_true, List.getElem?_set_self h, Option.some.injEq] at hc
          subst hc; simp at u
        · have f : (flip m j s).atts[m]? = some (turn j b) := by simp [flip, hb]
          simp only [peeked, hb, f, k', show (turn j b).pick = b.pick from rfl, false_and, if_false, Bool.false_eq_true]
          exact ih _ _ h
theorem each_flip {h : ℕ} {c M : ℝ} (hc : 1 < c) (hM : c ≤ M) (j : Fin h) :
    .ofReal (c - 1) * each h (fun _ => coin (1 / M)) (fun _ => true) ≤ each h (fun _ => coin (1 / M)) (update (fun _ => true) j false) := by
  have M0 : 0 < M := by linarith
  have r1 : 1 / M ≤ 1 := by rw [div_le_one M0]; linarith
  rw [each_apply, each_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← mul_assoc, update_self, coin_true r1, coin_false (by positivity) r1, ← ENNReal.ofReal_mul (by linarith)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_of_eq (Finset.prod_congr rfl fun k hk => ?_))
  · rw [mul_one_div, le_sub_iff_add_le, ← add_div, div_le_one M0]; linarith
  · rw [update_of_ne (Finset.ne_of_mem_erase hk), coin_true r1]
theorem mean_at {β : Type} (p : PMF β) (b : β) (g : β → ℝ≥0∞) : p b * g b ≤ mean p g := ENNReal.le_tsum (f := fun b => p b * g b) b
theorem val_before (hc : 1 < F.least) (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) (h : s.atts.length ≤ n) :
    .ofReal (F.least - 1) * val (law F G) (up n i G) p s ≤ val (law F G) (down n i G) p s := by
  induction p generalizing s with
  | ret a => rw [val_ret, up, if_neg fun ⟨b, hb, _⟩ => by simp [List.getElem?_eq_none h] at hb]; simp
  | draw q k ih => rw [val_draw, val_draw, avg_eq_mean, avg_eq_mean, ← mean_mul]; exact mean_mono _ fun b _ => ih b s h
  | ask x k ih =>
    rw [val_ask, val_ask, avg_eq_mean, avg_eq_mean, ← mean_mul]
    rcases x with y | r | a | ⟨m, j⟩
    · rw [law_f, mean_map, mean_map]; exact mean_mono _ fun r _ => ih r s h
    · rw [law_deal, mean_pure, mean_pure]; split_ifs <;> exact ih _ _ h
    · by_cases k' : s.dealt = none ∨ ¬ Ready F a s
      · rw [law_idle k', mean_pure, mean_pure]; exact ih _ _ h
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (not_or.1 k').1
      have r := not_not.1 (not_or.1 k').2
      rw [law_draw hd r, law_draw hd r]
      rcases h.lt_or_eq with h | h
      · refine mean_mono _ fun cs _ => mean_mono _ fun w _ => mean_mono _ fun o _ => mean_mono _ fun c _ => mean_mono _ fun Z _ => ?_
        exact ih _ _ (by simp [grown]; omega)
      have at' (w o p l Z) : (grown F s a w o p l Z).atts[n]? = some ⟨a.mu, p, l, Z, ∅⟩ := by simp [grown, ← h]
      have long (w o p l Z) : n < (grown F s a w o p l Z).atts.length := by simp [grown, ← h]
      have zero (l : List Bool) (hl : ¬ (i < l.length ∧ l.all id)) : rest F G s d a l (fun r =>
          .ofReal (F.least - 1) * val (law F G) (up n i G) (k r.1) r.2) ≤ 0 :=
        mean_le _ fun w _ => mean_le _ fun o _ => mean_le _ fun c _ => mean_le _ fun Z _ => by
          refine (mul_eq_zero_of_right _ (val_dead _ _ ⟨long .., fun ⟨b, hb, u⟩ => ?_⟩)).le
          rw [at'] at hb; cases hb; exact hl ⟨u.1, u.2.2⟩
      by_cases hi : i < a.h
      swap; · exact (mean_le _ fun cs _ => zero _ fun u => hi (by simpa using u.1)).trans zero_le
      let j : Fin a.h := ⟨i, hi⟩
      have e : List.ofFn (update (fun _ : Fin a.h => true) j false) = (List.ofFn fun _ : Fin a.h => true).set i false := by
        refine List.ext_getElem (by simp) fun k h1 h2 => ?_
        by_cases e : i = k
        · subst e; simp [j]
        · have : (⟨k, by simpa using h1⟩ : Fin a.h) ≠ j := fun u => e (congrArg Fin.val u).symm
          simp [List.getElem_set_ne e, update_of_ne this]
      have na : (List.ofFn (update (fun _ : Fin a.h => true) j false)).all id = false := by
        rw [← Bool.not_eq_true, List.all_eq_true]; exact fun u => by simpa using u false (List.mem_ofFn.2 ⟨j, update_self ..⟩)
      refine le_trans ?_ (mean_at _ (update (fun _ => true) j false) _)
      unfold mean
      rw [tsum_eq_single (fun _ => true) fun cs ne => mul_eq_zero_of_right _ (le_antisymm (zero _ fun u => ne (funext fun k => by
        simpa using List.all_eq_true.1 u.2 (cs k) (List.mem_ofFn.2 ⟨k, rfl⟩))) zero_le)]
      refine le_trans ?_ (mul_le_mul_left (each_flip hc r.2.2.2.2 j) _)
      rw [mul_comm (ENNReal.ofReal _), mul_assoc]
      refine mul_le_mul_right ?_ _
      unfold rest
      simp only [← mean_mul]
      refine mean_mono _ fun w _ => mean_mono _ fun o _ => mean_mono _ fun c _ => mean_le _ fun Z _ => ?_
      have z (p) : zLaw F s.A d.1 a w p false = PMF.pure none := by cases p <;> rfl
      rw [na, z, mean_pure]
      refine mul_le_mul_right ((val_flip _ _ (long ..)).trans (le_of_eq (congrArg _ ?_))) _
      simp only [flip, grown, e]; congr 1
      refine List.ext_getElem? fun m => ?_
      rcases lt_trichotomy m n with k | rfl | k
      · simp [List.getElem?_append_left (h ▸ k), k.ne']
      · simp [← h, turn]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [law_peek, mean_pure, mean_pure]; refine ih _ _ ?_
      unfold peeked; split
      · split_ifs <;> simpa using h
      · exact h
end Rime.Mldsa87.MaskedForm.Core.Flip
