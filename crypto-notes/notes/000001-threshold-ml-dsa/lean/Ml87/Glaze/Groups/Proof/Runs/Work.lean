import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Centred.Game.Proof.Argument.Pens
import Ml87.Glaze.Groups.Proof.Runs.Complete
import Ml87.Glaze.Groups.Statement.Ahead
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Work` for keys on small groups.
/-! # The work rarely runs out of tries -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (calls_each calls_grow)
variable {Γ : Setting} {κ : Kind} {α β : Type}

/-- If each try is fresh and fails with a chance of at most `ε`, all tries fail with a chance of at most `ε ^ k`. -/
theorem grind_fails {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {W : ℕ} {ask : ℕ → Prog Q R (Fin (W + 1) × β)} {Fresh : ℕ → σ → Prop} {ε : ℝ≥0∞}
    (step : ∀ n s, Fresh n s → mean (lawWith h (ask n) s) (fun r => ind (r.1.1 ≠ 0)) ≤ ε ∧ ∀ r ∈ (lawWith h (ask n) s).support, Fresh (n + 1) r.2) :
    ∀ k n s, Fresh n s → mean (lawWith h (grind ask k n) s) (fun r => ind (n + k ≤ r.1.1)) ≤ ε ^ k
  | 0, _, _, _ => (mean_ind_le_one _ _).trans_eq (pow_zero _).symm
  | k + 1, n, s, hs => by
    rw [grind, lawWith_seq, mean_bind, pow_succ]
    refine (mean_mono _ (g' := fun r => ε ^ k * ind (r.1.1 ≠ 0)) fun r hr => ?_).trans ((mean_mul ..).trans_le (mul_le_mul_right (step n s hs).1 _))
    by_cases c : r.1.1 = 0
    · rw [if_pos c]
      exact le_of_eq_of_le ((mean_pure ..).trans (ind_neg (by simp))) zero_le
    · rw [if_neg c, ind_pos c, mul_one, show n + (k + 1) = n + 1 + k by omega]
      exact grind_fails h step k (n + 1) _ ((step n s hs).2 r hr)
/-- The bits of work are uniform. -/
theorem bits_fail {W : ℕ} [Fintype β] [Nonempty β] {P : β → Prop} (some : ∃ b, P b) :
    mean (given (Common.unif (Fin (W + 1) × β)) fun w => P w.2) (fun w => ind (w.1 ≠ 0)) ≤ W / (W + 1 : ℕ) := by
  have pos : 0 < #{b | P b} := card_pos.2 (some.imp fun _ h => mem_filter.2 ⟨mem_univ _, h⟩)
  have := Argument.given_mem (T := fun w : Fin (W + 1) × β => P w.2) (univ ×ˢ univ.filter P) (by simp) (n := (W + 1) * #{b | P b}) (by positivity) (by simp)
    (univ.erase 0 ×ˢ univ.filter P)
  refine (mean_ind_mono _ fun w hw c => mem_product.2 ⟨mem_erase.2 ⟨c, mem_univ _⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩).trans (this.trans_eq ?_)
  · exact Game.Argument.given_holds (P := fun w : Fin (W + 1) × β => P w.2) (some.elim fun b h => ⟨(0, b), h⟩) hw
  · rw [card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.2 pos.ne') (ENNReal.natCast_ne_top _)]
theorem tries_fail {W : ℕ} (h : W < 16384) : ((W : ℝ≥0∞) / (W + 1 : ℕ)) ^ 2 ^ 24 ≤ 2⁻¹ ^ 1401 := by
  have a : (W : ℝ) / (W + 1 : ℕ) ≤ Real.exp (-(1 / 16384)) := by
    have : (W : ℝ) + 1 ≤ 16384 := by exact_mod_cast h
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by positivity), Nat.cast_succ]; linarith
  have b : ((W : ℝ) / (W + 1 : ℕ)) ^ 2 ^ 24 ≤ 2⁻¹ ^ 1401 :=
    calc _ ≤ Real.exp (-(1 / 16384)) ^ 2 ^ 24 := pow_le_pow_left₀ (by positivity) a _
      _ = Real.exp (-1024) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (-(Real.log 2 * 1401)) := Real.exp_le_exp.2 (by have := Real.log_two_lt_d9; linarith)
      _ = _ := by rw [Real.exp_neg, mul_comm, show (1401 : ℝ) = (1401 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos, inv_pow]
  have := ENNReal.ofReal_le_ofReal b
  rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at this

/-! ## Fresh points -/
/-- The points that the work reads for proofs of the kind `κ` under the name `b`. -/
def Works (κ : Kind) (b : Name Γ) : Ora₃ Γ → Prop
  | .points κ' t .. | .finish κ' t .. => κ' = κ ∧ t.name = b
  | _ => False
/-- The table holds none of them. -/
def Unworked (κ : Kind) (b : Name Γ) (T : Table₃ Γ) : Prop := ∀ z, Works κ b z → T z = none
/-- A program leaves the points alone that it does not call. -/
theorem ro_quiet {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {o : Z → Bool} {p : Prog Z V α} (c : p.Calls o 0) {T : Tab V} {r}
    (hr : r ∈ (lawWith (ro ν) p T).support) {z} (hz : o z) : r.2 z = T z := by
  induction p generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | draw l k ih => obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (c b) h
  | ask x k ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have off : o x = false := by have := c.1; cases _ : o x <;> simp_all
    rw [ih a.1 (by simpa using c.2 a.1) h, (mem_ro ν ha).1, update_of_ne (by rintro rfl; simp [off] at hz)]
def isWork : Ora₃ Γ → Bool | .points .. | .finish .. => true | _ => false
theorem Works.isWork {b : Name Γ} {z} (h : Works κ b z) : isWork z := by cases z <;> first | rfl | exact h.elim
/-- From each table with fresh points, the event has a chance of at most `2⁻¹⁴⁰⁰`. -/
def Rarely (κ : Kind) (b : Name Γ) (p : Code₃ Γ α) (E : α → Prop) : Prop :=
  ∀ T, Unworked κ b T → mean (lawWith (ro Ora₃.law) p T) (fun r => ind (E r.1)) ≤ 2⁻¹ ^ 1400
variable {b : Name Γ} {E : β → Prop}
theorem Rarely.after {p : Code₃ Γ α} {f : α → Code₃ Γ β} (c : p.Calls isWork 0) (h : ∀ a, Rarely κ b (f a) E) : Rarely κ b (p >>= f) E := fun T hT => by
  rw [lawWith_seq, mean_bind]
  exact mean_le _ fun r hr => h _ _ fun z hz => (ro_quiet _ c hr hz.isWork).trans (hT z hz)
theorem Rarely.then {p : Code₃ Γ α} {f : α → β} (h : Rarely κ b p fun a => E (f a)) : Rarely κ b (p >>= fun a => pure (f a)) E := fun T hT =>
  ((congrArg (mean · _) (lawWith_map f p T)).trans (mean_map ..)).trans_le (h T hT)
theorem Rarely.mono {p : Code₃ Γ β} {E' : β → Prop} (h : Rarely κ b p E) (imp : ∀ a, E' a → E a) : Rarely κ b p E' := fun T hT =>
  (mean_ind_mono _ fun r _ => imp r.1).trans (h T hT)
theorem Rarely.never {a : β} (h : ¬ E a) : Rarely κ b (pure a) E := fun _ _ => le_of_eq_of_le ((mean_pure ..).trans (ind_neg h)) zero_le

theorem quiet {o : Ora₃ Γ → Bool} {z : Ora₃ Γ} (h : o z = false) : (ora₃ z).Calls o 0 := by simp [ora₃, call, Prog.Calls, h]
theorem quiet_grind {W : ℕ} {o : Ora₃ Γ → Bool} {ask : ℕ → Code₃ Γ (Fin (W + 1) × β)} (h : ∀ n, (ask n).Calls o 0) : ∀ k n, (grind ask k n).Calls o 0
  | 0, n => (h n).map
  | k + 1, n => (h n).bind (b := 0) fun _ => .ite trivial (quiet_grind h k _)
attribute [local irreducible] HashTree.grow each grind
theorem fresh_read {z : Ora₃ Γ} {T : Table₃ Γ} (h : T z = none) (φ : z.Ans → ℝ≥0∞) : mean (lawWith (ro Ora₃.law) (ora₃ z) T) (fun r => φ r.1) = mean z.law φ ∧
    ∀ r ∈ (lawWith (ro Ora₃.law) (ora₃ z) T).support, ∀ z' ≠ z, r.2 z' = T z' := by
  rw [ora₃, lawWith_call]
  exact ⟨by rw [ro_none _ h, mean_map], fun r hr z' ne => by rw [(mem_ro _ hr).1, update_of_ne ne]⟩
theorem points_fail (t : Start Γ κ) (q) {T : Table₃ Γ} (hT : ∀ n, T (.points κ t q n) = none) :
    mean (lawWith (ro Ora₃.law) (grind (fun n => ora₃ (.points κ t q n)) (2 ^ 24) 0) T) (fun r => ind (2 ^ 24 ≤ r.1.1)) ≤ 2⁻¹ ^ 1401 := by
  refine le_trans ?_ (tries_fail (W := 255) (by norm_num))
  simpa only [zero_add] using grind_fails (ro Ora₃.law) (Fresh := fun n T => ∀ m, n ≤ m → T (.points κ t q m) = none) (fun n T h =>
    have := fresh_read (h n le_rfl) fun e => ind (e.1 ≠ 0)
    ⟨this.1.trans_le (bits_fail (P := fun e : Fin 5 → Score => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val) ⟨fun i => ((2 ^ 20 + i.val : ℕ) : Score), by decide⟩),
      fun r hr m le => (this.2 r hr _ fun e => by injection e; omega).trans (h m (by omega))⟩) (2 ^ 24) 0 T fun m _ => hT m
theorem finish_fail (t : Start Γ κ) (q n v) {T : Table₃ Γ} (hT : ∀ n', T (.finish κ t q n v n') = none) :
    mean (lawWith (ro Ora₃.law) (grind (fun n' => ora₃ (.finish κ t q n v n')) (2 ^ 24) 0) T) (fun r => ind (2 ^ 24 ≤ r.1.1)) ≤ 2⁻¹ ^ 1401 := by
  refine le_trans ?_ (tries_fail (W := 16383) (by norm_num))
  simpa only [zero_add] using grind_fails (ro Ora₃.law) (Fresh := fun n' T => ∀ m, n' ≤ m → T (.finish κ t q n v m) = none) (fun n' T h =>
    have := fresh_read (h n' le_rfl) fun w => ind (w.1 ≠ 0)
    ⟨this.1.trans_le (bits_fail (P := fun S : Finset (Fin 16384) => #S = 21) ((exists_subset_card_eq (s := univ) (by simp)).imp fun _ h => h.2)),
      fun r hr m le => (this.2 r hr _ fun e => by injection e; omega).trans (h m (by omega))⟩) (2 ^ 24) 0 T fun m _ => hT m
theorem prove_rarely (x : Sealed κ) (f : Front κ) (s) : Rarely κ b (x.prove f b s) Proof.Capped := by
  unfold Sealed.prove
  refine .after (quiet rfl) fun γ T hT => ?_
  rw [lawWith_seq, mean_bind]
  refine (mean_mono _ (g' := fun r => ind (2 ^ 24 ≤ r.1.1) + 2⁻¹ ^ 1401) fun r hr => ?_).trans ((mean_add_const ..).trans_le
    ((add_le_add (points_fail _ _ fun n => hT _ ⟨rfl, rfl⟩) le_rfl).trans_eq ?_))
  · have kept {z} := ro_quiet _ (quiet_grind (o := fun | .finish .. => true | _ => false) (fun _ => quiet rfl) _ _) hr (z := z)
    obtain ⟨⟨n, e⟩, T'⟩ := r
    rw [lawWith_seq, mean_bind]
    refine (mean_mono _ (g' := fun r' : (ℕ × Finset (Fin 16384)) × Table₃ Γ => ind (2 ^ 24 ≤ r'.1.1) + ind (2 ^ 24 ≤ n)) fun r' _ => ?_).trans
      ((mean_add_const ..).trans_le ((add_le_add (finish_fail _ _ _ _ fun n' => (kept rfl).trans (hT _ ?_)) le_rfl).trans_eq (add_comm ..)))
    · exact (mean_pure (_, r'.2) _).trans_le ((ind_or_le ..).trans_eq (add_comm ..))
    · exact ⟨rfl, rfl⟩
  · rw [← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
theorem quiet_each {n : ℕ} {f : Fin n → Code₃ Γ α} (h : ∀ j, (f j).Calls isWork 0) : (each n f).Calls isWork 0 := by
  simpa using calls_each (a := fun _ => 0) h
theorem quiet_bind {p : Code₃ Γ α} {f : α → Code₃ Γ β} (h : p.Calls isWork 0) (h' : ∀ a, (f a).Calls isWork 0) : (p >>= f).Calls isWork 0 := h.bind (b := 0) h'
theorem quiet_sample (p : PMF α) : (sample p : Code₃ Γ α).Calls isWork 0 := fun _ => trivial
theorem quiet_seal (x : Sealed κ) : (x.commit b).Calls isWork 0 :=
  quiet_bind (quiet_each fun _ => quiet rfl) fun _ => quiet_bind (calls_grow (fun l r => quiet (z := .fork l r) rfl) _ _) fun _ => quiet_bind (quiet rfl) fun _ => trivial
/-- List reads no point of the work. -/
theorem quiet_commit (id i K B k e) : (commitPool (Γ := Γ) id i K B k e).Calls isWork 0 :=
  quiet_bind (quiet_each fun _ => quiet_bind (quiet_sample _) fun x => quiet_bind (quiet_seal x) fun _ => quiet_bind (quiet rfl) fun _ =>
    quiet_bind (quiet_each fun _ => quiet_bind (quiet_sample _) fun _ => (quiet rfl).map) fun _ =>
      quiet_bind (calls_grow (fun l r => quiet (z := .tree _ l r) rfl) _ _) fun _ => quiet_bind (quiet rfl) fun _ => trivial) fun _ =>
    quiet_bind (quiet_sample _) fun x => quiet_bind (quiet_seal x) fun _ => quiet_bind (quiet rfl) fun _ => trivial
theorem quiet_trials {one : Code₃ Γ (Option β)} (h : one.Calls isWork 0) : ∀ left count, (trials one left count).Calls isWork 0
  | 0, _ => trivial
  | left + 1, _ => quiet_bind h fun | none => quiet_trials h left _ | some _ => trivial
variable (m : Made) (id : Sid) (i : Party Γ.ρ)
/-- **The work for an opening rarely runs out.** -/
theorem opening_rarely (s : FullClaim Γ) (r) : Rarely .block (id, i, s.n / m.K) (m.prove id i s r) fun o => ∃ o' ∈ o, o'.2.proof.Capped := by
  unfold Made.prove
  dsimp only
  rcases m.page (s.n / m.K) with _ | p
  · exact .never (by simp)
  rcases anyOf (Able Γ m.sheet s r) with _ | x
  · exact .never (by simp)
  refine .after (quiet_trials ?_ _ _) ?_
  · unfold Page.trial
    exact quiet_bind (quiet_sample _) fun _ => quiet_bind (quiet rfl) fun _ => quiet_bind (quiet_sample _) fun _ => trivial
  rintro (_ | y)
  · exact .never (by simp)
  · exact .then ((prove_rarely _ _ _).mono fun _ ⟨_, e, h⟩ => by cases e; exact h)
/-- **The work on the key block rarely runs out.** -/
theorem key_rarely (s) : Rarely .key (id, i, 0) (m.proveKey id i s) fun π => ∃ π' ∈ π, π'.Capped := by
  unfold Made.proveKey
  split_ifs
  · exact .then ((prove_rarely _ _ _).mono fun _ ⟨_, e, h⟩ => by cases e; exact h)
  · exact .never (by simp)

end Glaze.Game.Joined
