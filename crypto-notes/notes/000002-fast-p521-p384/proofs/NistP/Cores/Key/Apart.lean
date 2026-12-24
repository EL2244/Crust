import NistP.Cores.Key.ApartCheck
import NistP.Cert.Shell.KeyMath
import NistP.Scalar.ExactSound
/-! # Combinations of the points that a number picks from four comb tables do not vanish -/
namespace NistP.Cores
open NistP.Sched NistP.Shell Finset

theorem testBit_index (x : ℕ) (s : Bool) : ∀ (l : List Sel) (u : ℕ), u < l.length →
    (index x s l).testBit u = ((l.getD u .one).eval x == s)
  | b :: l, 0, _ => by
    rw [index, Nat.testBit_zero]
    by_cases h : b.eval x = s <;> simp [h, Nat.add_mul_mod_self_left]
  | b :: l, u + 1, h => by
    rw [index, Nat.testBit_succ, show ((if b.eval x = s then 1 else 0) + 2 * index x s l) / 2 = index x s l by split <;> omega]
    exact testBit_index x s l u (by simpa using h)

variable {A : Type} [AddCommGroup A]

theorem pick_eval {k : KeyForm} {flips h i : ℕ} (P : A) (env : List A) (ht : 0 < k.teeth.getD (i % 4) 0) :
    (apartLook k.cols k.teeth flips i).eval (fun s j => (Api.comb k.cols (k.teeth.take s).sum (k.teeth.getD s 0)).entry j • P) h env =
      combPick k flips h i • P := by
  obtain ⟨t, e⟩ : ∃ t, k.teeth.getD (i % 4) 0 = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos ht).symm⟩
  simp only [apartLook, Step.eval, combPick, e, Nat.add_sub_cancel]
  generalize (k.teeth.take (i % 4)).sum = first
  generalize k.cols - 1 - i / 4 = j
  generalize flips.testBit (i / 4) = p
  let bit : ℕ → Bool := fun u => (if p = true then Sel.nbit (k.cols * (first + u) + j) else Sel.bit (k.cols * (first + u) + j)).eval h
  have q := entry_signs (cols := k.cols) (first := first) (t := t) (bit := bit)
    (row := index h (bit t) ((List.range t).map fun u => if p = true then Sel.nbit (k.cols * (first + u) + j) else Sel.bit (k.cols * (first + u) + j)))
    fun u hu => by rw [testBit_index _ _ _ _ (by simpa using hu)]; simp [List.getD_eq_getElem?_getD, hu, bit]
  have r : ∑ u ∈ range (t + 1), Shell.sgn (bit u) * 2 ^ (k.cols * (first + u)) = (if p = true then -1 else 1) *
      ∑ u ∈ range (t + 1), (if h.testBit (k.cols * (first + u) + j) then 1 else -1) * (2 : ℤ) ^ (k.cols * (first + u)) := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    cases p <;> cases c : h.testBit (k.cols * (first + u) + j) <;> simp [bit, Sel.eval, Shell.sgn, c]
  rw [← r, ← q]
  have z : ∀ (b : Bool) (x : ℤ), (if b = true then x • P else -(x • P)) = (Shell.sgn b * x) • P := fun b x => by cases b <;> simp [Shell.sgn]
  exact z (bit t) _

theorem run_looks {T : ℕ → ℕ → A} {x : ℕ} {f : ℕ → Step} {g : ℕ → A} {last : Step} : ∀ (l : List ℕ) (env : List A),
    (∀ i ∈ l, ∀ e, (f i).eval T x e = g i) → Sched.Safe T x env (l.map f ++ [last]) → last.Ok T x (env ++ l.map g)
  | [], _, _, h => by simpa using h.1
  | i :: l, env, e, h => by
    have := run_looks l _ (fun j m => e j (List.mem_cons_of_mem _ m)) h.2
    rwa [e i List.mem_cons_self, List.append_assoc] at this

theorem apartOn_sound {S n R} (h : apartOn S n R = true) {P : A} (hP : addOrderOf P = n) {T} (hT : S.TablesOk P T) {x}
    (lo : R.lo ≤ x) (hi : x ≤ R.hi) : S.Safe T x := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact (Schedule.decide_exact (eq_of_beq h) hP hT lo hi).2.2 (by simp)
  · exact (Schedule.accepts_sound h hP hT lo hi).2 (by simp)

/-- STATUS: if the check passes, no listed combination of the picked points is the point at infinity. -/
theorem apartOk_sound {k : KeyForm} {n flips nz} (ok : apartOk n k.cols k.teeth flips nz = true) {P : A} (hP : addOrderOf P = n) {h : ℕ}
    (hh : High n (k.cols * k.teeth.sum) h) : ∀ l ∈ nz, Lin.eval ((List.range (4 * k.cols)).map fun i => combPick k flips h i • P) l ≠ 0 := by
  simp only [apartOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos, b⟩, o1⟩, o2⟩ := ok
  have T : (apartSchedule k.cols k.teeth flips nz).TablesOk P fun s j => (Api.comb k.cols (k.teeth.take s).sum (k.teeth.getD s 0)).entry j • P :=
    fun s hs j _ => by
      have hs : s < 4 := by simpa [apartSchedule] using hs
      simp [apartSchedule, List.getD_eq_getElem?_getD, hs]
  have e : 2 ^ (k.cols * k.teeth.sum) = 2 * 2 ^ (k.cols * k.teeth.sum - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have safe : (apartSchedule k.cols k.teeth flips nz).Safe (fun s j => (Api.comb k.cols (k.teeth.take s).sum (k.teeth.getD s 0)).entry j • P) h := by
    rcases hh with hh | hh
    · exact apartOn_sound o1 hP T (by show _ / 2 ≤ h; omega) (by show h ≤ _ - 1; omega)
    · exact apartOn_sound o2 hP T (by show _ - n ≤ h; omega) (by show h ≤ _ / 2; omega)
  have := run_looks (g := fun i => combPick k flips h i • P) _ [] (fun i _ env => pick_eval P env (pos _ (Nat.mod_lt _ (by decide)))) safe
  exact this.1

end NistP.Cores
