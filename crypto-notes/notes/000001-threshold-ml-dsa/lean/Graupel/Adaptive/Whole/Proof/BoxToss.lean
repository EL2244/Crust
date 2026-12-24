import Common.Hops.Proof.TableName
import Graupel.Adaptive.Whole.Proof.Boxes
/-! # A coin that is due is fresh, unless a piece was guessed -/
noncomputable section
namespace Graupel.Falls.Toss
open Classical Function Common Common.Hop Common.Hop.Moment
open scoped ENNReal
variable {S : Setup}

/-- What a later hit can still cost, with n calls of the oracle to come. -/
def owed (s : Record S) (n : ℕ) : ℝ≥0∞ :=
  if s.hit then 1 else ((S.cap - s.draws) * (128 * (s.plain.length + n)) : ℕ) * (Fintype.card Digest : ℝ≥0∞)⁻¹
theorem owed_ask (s : Record S) (p : S.X) (due : Bool) {n : ℕ} (h : 1 ≤ n) : owed (s.ask p due) (n - 1) ≤ owed s n := by
  have l : (s.ask p due).plain.length + (n - 1) ≤ s.plain.length + n := by cases due <;> simp only [Record.ask, List.length_cons] <;> omega
  have e : (s.ask p due).hit = s.hit ∧ (s.ask p due).draws = s.draws := by cases due <;> exact ⟨rfl, rfl⟩
  simp only [owed, e.1, e.2]
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l))) _
/-- A uniform digest lies in a list with chance at most its length over the number of digests. -/
theorem unif_mem : ∀ l : List Digest, avg (unif Digest) (fun u => if u ∈ l then 1 else 0) ≤ l.length * (Fintype.card Digest : ℝ≥0∞)⁻¹
  | [] => by simp [avg]
  | a :: l => by
    have one : avg (unif Digest) (fun u => if u = a then 1 else 0) = (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
      rw [avg, tsum_eq_single a fun b h => by simp [h]]; simp [unif]
    calc _ ≤ avg (unif Digest) fun u => (if u = a then 1 else 0) + if u ∈ l then 1 else 0 := avg_le_avg fun u _ => by
          by_cases h : u = a <;> by_cases h' : u ∈ l <;> simp [h, h']
      _ = avg (unif Digest) (fun u => if u = a then 1 else 0) + avg (unif Digest) fun u => if u ∈ l then 1 else 0 := by
          simp only [avg, mul_add, ENNReal.tsum_add]
      _ ≤ _ := by rw [one, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]; exact add_le_add_left (unif_mem l) _
theorem owed_draw (s : Record S) (n : ℕ) : avg (unif Digest) (fun u => owed (s.draw u) n) ≤ owed s n := by
  by_cases h : s.hit
  · simp only [owed, Record.draw, h, Bool.true_or, if_true, avg_const, le_refl]
  by_cases c : s.draws < S.cap
  swap
  · have z : S.cap - (s.draws + 1) = S.cap - s.draws := by omega
    simp only [owed, Record.draw, h, c, false_and, decide_false, Bool.or_false, z, avg_const, le_refl]
  let l := s.plain.flatMap fun p => (S.pieces p).take 128
  have len : l.length ≤ 128 * s.plain.length := by
    rw [List.length_flatMap, mul_comm, ← smul_eq_mul, ← List.length_map (fun p => ((S.pieces p).take 128).length)]
    exact List.sum_le_card_nsmul _ _ fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact List.length_take_le ..
  let rest : ℝ≥0∞ := ((S.cap - (s.draws + 1)) * (128 * (s.plain.length + n)) : ℕ) * (Fintype.card Digest : ℝ≥0∞)⁻¹
  calc _ ≤ avg (unif Digest) fun u => (if u ∈ l then 1 else 0) + rest := avg_le_avg fun u _ => by
        by_cases m : u ∈ l
        · have : (s.draw u).hit := by
            obtain ⟨p, a, b⟩ := List.mem_flatMap.1 m
            simp only [Record.draw, Bool.or_eq_true, decide_eq_true_eq]; exact .inr ⟨c, p, a, b⟩
          rw [owed, if_pos this, if_pos m]; exact le_self_add
        · have : ¬ (s.draw u).hit := by
            simp only [Record.draw, Bool.or_eq_true, decide_eq_true_eq, not_or]
            exact ⟨h, fun ⟨_, p, a, b⟩ => m (List.mem_flatMap.2 ⟨p, a, b⟩)⟩
          rw [owed, if_neg this, if_neg m, zero_add]; exact le_rfl
    _ = avg (unif Digest) (fun u => if u ∈ l then 1 else 0) + avg (unif Digest) fun _ => rest := by
        simp only [avg, mul_add, ENNReal.tsum_add]
    _ ≤ _ := by
        rw [avg_const, owed, if_neg h]
        refine (add_le_add_left (unif_mem l) _).trans ?_
        rw [← add_mul, ← Nat.cast_add]
        refine mul_le_mul_left (Nat.cast_le.2 ?_) _
        rw [show S.cap - s.draws = S.cap - (s.draws + 1) + 1 by omega, add_mul, one_mul]
        omega

attribute [local irreducible] owed
theorem avg_add {α : Type} (q : PMF α) (F G : α → ℝ≥0∞) : avg q (fun a => F a + G a) = avg q F + avg q G := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem add {α : Type} (q : PMF α) (F : α → ℝ≥0∞) (c : ℝ≥0∞) : avg q (fun a => F a + c) = avg q F + c := by
  rw [avg_add, avg_const]
variable {Z : Type} {ν : Z → PMF Digest}
theorem rest_ret {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog Z (fun _ => Digest) (R x × σ)) (ok : σ → Prop) (b s T) :
    lazy ν (rest h ok (.ret b) s) T true = if b ∧ ok s then 1 else 0 := by
  show PMF.pure (b && @decide (ok s) (propDecidable _)) true = _
  by_cases c : ok s <;> cases b <;> simp [c]
theorem ask_none {k : Digest → Prog Z (fun _ => Digest) Bool} {z : Z} {T : Tab fun _ : Z => Digest} (h : T z = none) :
    lazy ν (.ask z k) T true = avg (ν z) fun v => lazy ν (k v) (update T z (some v)) true :=
  (congrFun (congrArg DFunLike.coe (lazy_ask_none _ h)) true).trans (bind_true ..)
theorem ask_some {k : Digest → Prog Z (fun _ => Digest) Bool} {z : Z} {T : Tab fun _ : Z => Digest} {v} (h : T z = some v) :
    lazy ν (.ask z k) T true = lazy ν (k v) T true := congrFun (congrArg DFunLike.coe (lazy_ask_some _ h)) true
variable (S) in
/-- The rest of a run of the real game, and of the ideal game. -/
abbrev left (p : Prog (Call S) (fun _ => Digest) Bool) (s : Record S) (T : Tab fun _ : S.X => Digest) : ℝ≥0∞ :=
  lazy (fun _ => unif Digest) (rest (host S call none) (fun s => s.bad → s.hit) p s) T true
variable (S) in
abbrev right (p : Prog (Call S) (fun _ => Digest) Bool) (s : Record S) (T : Tab fun _ : S.X ⊕ S.K × Digest => Digest) : ℝ≥0∞ :=
  lazy (fun _ => unif Digest) (rest (host S (fun p => call (Sum.inl p)) (some fun k u => call (Sum.inr (k, u)))) (¬ ·.bad) p s) T true
theorem left_ask (x : S.X) (due : Bool) (k s T) : left S (.ask (.ask x due) k) s T = lazy (fun _ => unif Digest)
    (.ask x fun v => rest (host S call none) (fun s => s.bad → s.hit) (k v) (s.ask x due)) T true := by
  rw [left, rest_ask]; cases due <;> rfl
theorem right_plain (x : S.X) (k s T) : right S (.ask (.ask x false) k) s T = lazy (fun _ => unif Digest) (.ask (.inl x) fun v =>
    rest (host S (fun p => call (Sum.inl p)) (some fun k u => call (Sum.inr (k, u)))) (¬ ·.bad) (k v) (s.ask x false)) T true := by
  rw [right, rest_ask]; rfl
theorem right_due (x : S.X) (k s T) : right S (.ask (.ask x true) k) s T = avg (unif Digest) fun u =>
    lazy (fun _ => unif Digest) (.ask (.inr (S.key x, u)) fun v =>
    rest (host S (fun p => call (Sum.inl p)) (some fun k u => call (Sum.inr (k, u)))) (¬ ·.bad) (k v) (s.ask x true)) T true := by
  rw [right, rest_ask]; exact bind_true ..
theorem left_draw (k s T) : left S (.ask .draw k) s T = avg (unif Digest) fun u => left S (k u) (s.draw u) T := by
  rw [left, rest_ask]; exact bind_true ..
theorem right_draw (k s T) : right S (.ask .draw k) s T = avg (unif Digest) fun u => right S (k u) (s.draw u) T := by
  rw [right, rest_ask]; exact bind_true ..
/-- Once the flag is set, the real game is won only by a hit. -/
theorem flagged (p : Prog (Call S) (fun _ => Digest) Bool) : ∀ n s T, Law.Calls Call.isAsk p n → s.bad → left S p s T ≤ owed s n := by
  induction p with
  | ret b =>
    intro n s T _ f
    by_cases h : s.hit
    · rw [owed, if_pos h]; exact PMF.coe_le_one ..
    · rw [left, rest_ret, if_neg fun u => h (u.2 f)]; exact zero_le
  | draw d k ih =>
    intro n s T c f
    exact (bind_true ..).trans_le ((avg_le_avg fun b hb => ih b n s T (c b hb) f).trans (avg_const ..).le)
  | ask x k ih =>
    intro n s T c f
    cases x with
    | ask x due =>
      have f' : (s.ask x due).bad := by cases due <;> simp [Record.ask, f]
      rw [left_ask]
      refine le_trans ?_ (owed_ask s x due c.1)
      cases e : T x with
      | some v => rw [ask_some e]; exact ih v _ _ _ (c.2 v) f'
      | none => rw [ask_none e]; exact (avg_le_avg fun v _ => ih v _ _ _ (c.2 v) f').trans (avg_const ..).le
    | draw =>
      rw [left_draw]
      exact (avg_le_avg fun u _ => ih u n (s.draw u) T (Law.calls_mono (c.2 u) (Nat.sub_le ..)) f).trans (owed_draw s n)
/-- The tables agree at the points that were never due, and they are undrawn where no call has read them. -/
structure Tied (s : Record S) (T : Tab fun _ : S.X => Digest) (T' : Tab fun _ : S.X ⊕ S.K × Digest => Digest) : Prop where
  same : ∀ p ∉ s.due, T p = T' (.inl p)
  new : ∀ p ∉ s.due, p ∉ s.plain → T p = none
  fresh : ∀ k u, (∀ p ∈ s.due, S.key p ≠ k) → T' (.inr (k, u)) = none
theorem run_le (p : Prog (Call S) (fun _ => Digest) Bool) : ∀ n s T T', Law.Calls Call.isAsk p n → ¬ s.bad → Tied s T T' →
    left S p s T ≤ right S p s T' + owed s n := by
  induction p with
  | ret b =>
    intro n s T T' _ f _
    refine le_add_right (le_of_eq ?_)
    rw [left, right, rest_ret, rest_ret]; simp [f]
  | draw d k ih =>
    intro n s T T' c f t
    exact (bind_true ..).trans_le ((avg_le_avg fun b hb => ih b n s T T' (c b hb) f t).trans
      ((add ..).trans (congrArg (· + _) (bind_true ..).symm)).le)
  | ask x k ih =>
    intro n s T T' c f t
    cases x with
    | draw =>
      rw [left_draw, right_draw]
      refine (avg_le_avg fun u _ => ih u n (s.draw u) T T' (Law.calls_mono (c.2 u) (Nat.sub_le ..)) f ⟨t.same, t.new, t.fresh⟩).trans ?_
      exact (avg_add ..).trans_le (add_le_add_right (owed_draw s n) _)
    | ask x due =>
      by_cases f' : (s.ask x due).bad
      · rw [left_ask]
        refine le_add_left (le_trans ?_ (owed_ask s x due c.1))
        cases e : T x with
        | some v => rw [ask_some e]; exact flagged _ _ _ _ (c.2 v) f'
        | none => rw [ask_none e]; exact (avg_le_avg fun v _ => flagged _ _ _ _ (c.2 v) f').trans (avg_const ..).le
      rw [left_ask]
      refine le_trans ?_ (add_le_add_right (owed_ask s x due c.1) _)
      cases due with
      | false =>
        have m : x ∉ s.due := fun m => f' (by simp [Record.ask, m])
        rw [right_plain]
        cases e : T x with
        | some v =>
          rw [ask_some e, ask_some ((t.same x m).symm.trans e)]
          exact ih v _ _ _ _ (c.2 v) f' ⟨t.same, fun p a b => t.new p a fun u => b (List.mem_cons_of_mem _ u), t.fresh⟩
        | none =>
          rw [ask_none e, ask_none ((t.same x m).symm.trans e), ← add]
          refine avg_le_avg fun v _ => ih v _ _ _ _ (c.2 v) f' ⟨fun p a => ?_, fun p a b => ?_, fun k u a => ?_⟩
          · by_cases q : p = x
            · subst q; rw [upd_self, upd_self]
            · rw [upd_ne q, upd_ne (by simpa using q)]; exact t.same p a
          · exact (upd_ne fun q => b (by simp [Record.ask, q])).trans (t.new p a fun u => b (List.mem_cons_of_mem _ u))
          · exact (upd_ne (by simp)).trans (t.fresh k u a)
      | true =>
        have m : x ∉ s.plain ∧ ∀ p ∈ s.due, S.key p ≠ S.key x := by simpa [Record.ask, f] using f'
        rw [right_due, ask_none (t.new x (fun a => m.2 x a rfl) m.1), ← add]
        refine (avg_const (unif Digest) _).ge.trans (avg_le_avg fun u _ => ?_)
        rw [ask_none (t.fresh _ u m.2), ← add]
        refine avg_le_avg fun v _ => ih v _ _ _ _ (c.2 v) f' ⟨fun p a => ?_, fun p a b => ?_, fun k u a => ?_⟩
        · rw [upd_ne fun q => a (by simp [Record.ask, q]), upd_ne (by simp)]; exact t.same p fun u => a (List.mem_cons_of_mem _ u)
        · exact (upd_ne fun q => a (by simp [Record.ask, q])).trans (t.new p (fun u => a (List.mem_cons_of_mem _ u)) b)
        · refine (upd_ne fun q => a x List.mem_cons_self ?_).trans (t.fresh k u fun p hp => a p (List.mem_cons_of_mem _ hp))
          exact (congrArg Prod.fst (Sum.inr.inj q)).symm
set_option exponentiation.threshold 600 in
theorem bound : Bound := fun S B n c => by
  have h := run_le (B ()) n (.start S) (fun _ => none) (fun _ => none) c (by simp [Record.start])
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have card : Fintype.card Digest = 2 ^ 512 := by simp [Fintype.card_pi]
  have two : ENNReal.ofReal (2 ^ 512) = 2 ^ 512 := by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have o : owed (.start S) n = .ofReal (S.cap * (128 * n) / 2 ^ 512) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), two, div_eq_mul_inv, ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul, ← Nat.cast_mul,
      ENNReal.ofReal_natCast]
    unfold owed
    rw [if_neg (by simp [Record.start]), card, Nat.cast_pow, Nat.cast_ofNat]
    simp only [Record.start, List.length_nil, Nat.sub_zero, zero_add]
  have join {a b : ℝ≥0∞} {e : ℝ} (e0 : 0 ≤ e) (fin : b ≠ ⊤) (l : a ≤ b + .ofReal e) : a.toReal ≤ b.toReal + e :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg e0)
      (l.trans_eq (by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg e0, ENNReal.ofReal_toReal fin]))
  have e0 : (0 : ℝ) ≤ S.cap * (128 * n) / 2 ^ 512 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (pow_nonneg zero_le_two _)
  rw [o] at h
  rw [real, ideal, chance_box, chance_box]
  exact join e0 (PMF.apply_ne_top _ _) h
end Graupel.Falls.Toss
