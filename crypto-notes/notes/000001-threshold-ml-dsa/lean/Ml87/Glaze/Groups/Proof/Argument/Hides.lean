import Ml87.Glaze.Groups.Proof.Argument.HidesCommit
import Ml87.Glaze.Groups.Proof.Argument.HidesProve
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Hides` for keys on small groups.
/-! # Part A: closed leaves, salts and the inputs of trials stay hidden, and openings are simulated -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
open Glaze.Game.Argument (Tied Tied.run Tied.mono fixed_seq fixed_map fixed_sample fixed_pure fixed_serve calls_climb lazy_le_of_support)
open Glaze.Game.Argument.Salted (Costs tied_ro)
variable {Γ : Setting} {α : Type} {κ : Kind} {g : (z : Ora₃ Γ) → z.Ans}
attribute [local irreducible] each HashTree.climb leafValues solved

theorem calls_proof (π : Proof κ) (b : Name Γ) (s) : (π.check b s).Calls (fun z => (owner z).isSome) (1 + 16384 * 1) := by
  refine (Prog.Calls.call_one _).bind fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun w => ?_⟩⟩⟩⟩
  refine (Prog.Calls.each fun p => ?_).bind (b := 0) fun _ => .pure _ _
  split_ifs
  · cases π.shown p
    exacts [.pure _ _, (Prog.Calls.call_one _).bind (b := 0) fun _ => calls_climb (fun l r => .call_zero (x := Ora₃.fork l r) rfl _) ..]
  · exact .pure _ _
theorem calls_check (o : Opening) (r : Node Γ) (K s) : (o.check r K s).Calls (fun z => (owner z).isSome) (1 + (1 + 16384 * 1 + (1 + (0 + (1 + 0))))) := by
  refine (Prog.Calls.call_one _).bind fun _ => (calls_proof ..).bind fun d => (Prog.Calls.call_one _).bind fun _ =>
    (calls_climb (fun l r' => .call_zero (x := Ora₃.tree _ l r') rfl _) ..).bind fun root => Prog.Calls.bind ?_ fun _ => .pure _ _
  cases (d.bind fun d => root.map (d, ·))
  exacts [.pure _ _, (Prog.Calls.call_one _).map]
/-- The cost of one use. -/
def fee : ℝ≥0∞ := (2 ^ 15 : ℕ) * (5 * eps) + 2⁻¹ ^ 1000
theorem Goal.mono {μ s p q e e'} (h : Goal (α := α) g μ s p q e) (le : e ≤ e') : Goal g μ s p q e' := fun G₀ G₂ one l => (h G₀ G₂ one l).trans (add_le_add_right le _)
theorem goal_check {P : Code₃ Γ Prop} {a : ℕ} (hp : P.Calls (fun z => (owner z).isSome) a) (le : a ≤ 2 ^ 15) {n f T μ} (h : Spreads g (n, f) μ) :
    Goal g μ ((n, f), T) (fun t => (run g (reading ((fun ok => (decide ok, t.1.2)) <$> P)) t.2).map fun r => (r.1.1, (n, r.1.2), r.2))
      ((run g ((fun ok => (decide ok, f)) <$> reading P) T).map fun r => (r.1.1, (n, r.1.2), r.2)) (owed ((n, f), T) + fee) := by
  have := goal_reads (s := ((n, f), T)) (P := (fun ok => decide ok) <$> P) (hp.mono le).map h
  simp only [reading_map, run_map, PMF.map_comp] at this ⊢
  refine (this.mono (add_le_add_right le_self_add _)).congr fun τ t ht => ?_
  obtain ⟨⟨_, _⟩, _⟩ := t
  obtain rfl : _ = n := ht.noted
  rfl
theorem keeps_use (seals : Seals) (blind : Blind) (lifts : KeyLifts) (spread : MaskSpread) (hg : ∀ z, g z ∈ z.law.support) (C cap) (x : Use Γ) :
    (gauge g).Keeps (fun _ => True) fee (hosting g C cap (fun n x m => reading (arguing n x m)) (.inr x)) (hosting g C cap faking (.inr x)) := by
  refine keeps_of ?_
  rintro ⟨⟨n, f⟩, T⟩ μ h
  refine Goal.congr (p' := fun t => if n.Allows C cap x then (run g (reading (arguing n x t.1.2)) t.2).map
    fun r => (r.1.1, (n.after x, r.1.2), r.2) else .pure (x.refuse, (n, t.1.2), t.2)) ?_ ?_
  swap
  · rintro τ ⟨⟨_, m⟩, T₀⟩ ht
    obtain rfl : _ = n := ht.noted
    rfl
  rw [hosting]
  by_cases a : n.Allows C cap x
  swap
  · simp only [if_neg a]; exact goal_still h _ rfl ⟨le_rfl, fun _ _ => id⟩
  simp only [if_pos a]
  cases x with
  | commit => exact goal_commit seals a h
  | accept => simp only [arguing, faking, reading_pure, run_pure, PMF.pure_map]; exact goal_still h _ rfl ⟨le_rfl, fun _ _ => size_after a⟩
  | prove => exact (goal_prove seals blind spread hg a h).mono (by rw [add_zero]; exact add_le_add_right le_add_self _)
  | verify r c o => exact goal_check (calls_check o r _ _) (by norm_num) h
  | proveKey => exact (goal_key seals blind lifts hg a h).mono (add_le_add_right zero_le _)
  | verifyKey r c π => exact goal_check (a := 1 + 16384 * 1) (calls_proof π _ _).map (by norm_num) h

/-! ## The two worlds as hosts on one table -/
theorem booked (p : Code₃ Γ Prop) : mean (lazy Ora₃.law p fun _ => none) ind ≤ mean (lazy Ora₃.law (Prod.fst <$> book (reading p) fun _ => none) fun _ => none) ind := by
  have := Tied.run (h := oracle Γ) (h' := fun z => pen Γ (.inl z)) (Inv := fun T u => ∀ z, T z = if IsChallenge z then u.2 z else u.1 z) (fun z T u _ t => ?_)
    (Prog.Calls.none p 0) (s := fun _ => none) (t := (fun _ => none, fun _ => none)) fun _ => (ite_self _).symm
  · have e (p : Code₃ Γ Prop) : lazy Ora₃.law p (fun _ => none) = (lawWith (oracle Γ) p fun _ => none).map Prod.fst := lazy_eq_lawWith ..
    rw [e, e, mean_map, mean_map, mean_lawWith_map, lawWith_book, lawWith_reading, mean_map]
    simpa only [one_mul, add_zero] using this.mean_fst_le (fun _ _ => And.left) ind_le_one
  obtain ⟨k, U⟩ := u
  by_cases c : IsChallenge z
  all_goals
    first | rw [pen_challenge c] | rw [pen_digest c]
    refine .right ((tied_ro _ ((t z).trans (by first | exact if_pos c | exact if_neg c))).mono ?_)
    rintro _ _ ⟨v, rfl, rfl, -⟩
    refine ⟨rfl, fun y => ?_⟩
    by_cases a : y = z
    · subst a; simp [c]
    · simpa [update_of_ne a] using t y
theorem fixed_book (p : Pen Γ α) (T) : fixed g (book p T) = run g p T := rfl
theorem faking_eq (C) (n : Noted Γ) (x : Use Γ) (T u) :
    (fixed g (runTwo C n x (T, u))).map (fun r => ((r.1, r.2.2.faked), r.2.1)) = run g (faking n x u.faked) T := ext_mean fun φ => by
  cases x with
  | commit id i K B k e =>
    have listed (x) : fakePool id i K x = (fun m => { m with listed := x }) <$> fakePool id i K x := by simp only [fakePool, map_bind, map_pure]
    simp only [runTwo, faking, board, Option.elim_some, fixed_seq, fixed_sample, fixed_pure, fixed_book, run_draw, run_map, mean_map, mean_bind, mean_pure]
    refine mean_congr _ fun x _ => ?_
    rw [listed, run_map, mean_map, mean_map]
  | accept => simp only [runTwo, faking, fixed_seq, fixed_pure, run_pure, mean_map, mean_bind, mean_pure, mean_const]
  | prove id i c r =>
    simp only [runTwo, faking, run_map, mean_map]
    rcases u.faked (id, i) with _ | ⟨m, k, y⟩
    · simp only [Option.elim_none, fixed_pure, run_pure, mean_pure]
    simp only [elim_some]
    rcases able m y c r with _ | ⟨x, w⟩
    · simp only [Option.elim_none, fixed_pure, run_pure, mean_pure]
    simp only [elim_some, fixed_draw, run_draw, mean_bind]
    refine mean_congr _ fun τ _ => ?_
    rcases τ with _ | τ
    · simp only [Option.elim_none, fixed_pure, run_pure, mean_pure]
    · simp only [elim_some, fixed_map, fixed_book, run_map, mean_map]
  | proveKey id i c =>
    simp only [runTwo, faking, run_map, mean_map]
    rcases u.faked (id, i) with _ | ⟨m, k, y⟩
    · simp only [Option.elim_none, fixed_pure, run_pure, mean_pure]
    simp only [elim_some]
    split_ifs <;> simp only [fixed_seq, fixed_pure, fixed_book, run_pure, mean_bind, mean_pure, mean_const]
  | verify | verifyKey =>
    simp only [runTwo, faking, fixed_seq, fixed_book, run_map, mean_map, mean_bind]
    refine mean_congr _ fun y _ => ?_
    by_cases c : y.1 <;> simp only [c, if_true, if_false, decide_true, decide_false, fixed_seq, fixed_pure, mean_bind, mean_pure, mean_const]

variable (C : Finset (Party Γ.ρ)) (cap : ℕ)
theorem host_zero : under (fun z => run g (reading (ora₃ z))) (serving C cap (fun z s => (·, s) <$> ora₃ z) arguing) = hosting g C cap fun n x m => reading (arguing n x m) := by
  funext x ⟨⟨n, f⟩, T⟩
  cases x <;> simp only [under, serving, hosting, ← run_reading]
  · simp only [reading_map, run_map, PMF.map_comp]; rfl
  · split_ifs
    · simp only [reading_map, run_map, PMF.map_comp]; rfl
    · simp only [reading_pure, run_pure, PMF.pure_map]
theorem host_two (x) (s : Noted Γ × Two' Γ) : (fixed g (serving C cap readTwo (runTwo C) x s)).map (fun r => (r.1, (r.2.1, r.2.2.2.faked), r.2.2.1)) =
    hosting g C cap faking x ((s.1, s.2.2.faked), s.2.1) := by
  obtain ⟨n, T, u⟩ := s
  cases x <;> simp only [serving, hosting]
  · simp only [readTwo, fixed_map, fixed_book, PMF.map_comp]; rfl
  · split_ifs
    · simp only [← faking_eq C, fixed_map, PMF.map_comp]; rfl
    · simp only [fixed_pure, PMF.pure_map]
theorem hosts_le (seals : Seals) (blind : Blind) (lifts : KeyLifts) (spread : MaskSpread) (hg : ∀ z, g z ∈ z.law.support) {D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop} {q m : ℕ}
    (hq : Law.Calls Sum.isLeft D q) (hm : Law.Calls Sum.isRight D m) :
    mean (lawWith (hosting g C cap fun n x m => reading (arguing n x m)) D (({}, fun _ => none), fun _ => none)) (fun r => ind r.1) ≤
      mean (lawWith (hosting g C cap faking) D (({}, fun _ => none), fun _ => none)) (fun r => ind r.1) + (q * (5 * eps) + m * fee) := by
  have main := (gauge g).run (ok := fun _ _ => True) (h₀ := hosting g C cap fun n x m => reading (arguing n x m))
    (h₁ := hosting g C cap faking) (c := fun | .inl z => (owner z).isSome.toNat * (5 * eps) | .inr _ => fee)
    (fun | .inl z => keeps_read z | .inr x => keeps_use seals blind lifts spread hg C cap x)
    (Costs.of_calls (a := 5 * eps) (b := fee) (fun | .inl z => by dsimp only; cases (owner z).isSome <;> simp | .inr _ => by simp) hq hm)
    (({}, fun _ => none), fun _ => none) (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _)
    fun r _ => le_add_right (iSup₂_le fun μ _ => mean_le _ fun τ _ => most_le fun _ _ => le_rfl)
  have start : Hid (Γ := Γ) (fun _ => none) (({}, fun _ => none), fun _ => none) (({}, fun _ => none), fun _ => none) :=
    ⟨rfl, ⟨nofun, nofun, nofun, fun _ _ => rfl⟩, fun _ h => absurd rfl h, fun _ _ => .none⟩
  have free : (gauge g).paid (({}, fun _ => none), fun _ => none) = 0 := by simp [gauge, owed, count]
  rw [free, add_zero] at main
  exact ((le_most start _).trans (mean_pure (fun _ => none) fun τ => most τ _ _).ge).trans ((le_iSup₂ (f := fun μ (_ : Spreads g ({}, fun _ => none) μ) =>
    mean μ fun τ => most τ _ _) _ ⟨_, .none, nofun, nofun⟩).trans main)
theorem fees_le (q m cap : ℕ) : q * (5 * eps) + m * fee ≤ .ofReal (argumentCalls q m cap / 2 ^ 197) := by
  have scale : (2 : ℝ≥0∞) ^ 53 * eps = 2⁻¹ ^ 197 := by
    rw [eps, show 250 = 53 + 197 from rfl, pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  have one : (2 ^ 15 : ℕ) * (5 * eps) ≤ 2⁻¹ ^ 197 := by rw [← scale, ← mul_assoc]; gcongr; norm_num
  have use : fee ≤ 2 * 2⁻¹ ^ 197 := by rw [two_mul]; exact add_le_add one (pow_le_pow_right_of_le_one' (by simp) (by norm_num))
  calc _ ≤ q * (2⁻¹ : ℝ≥0∞) ^ 197 + m * (2 * 2⁻¹ ^ 197) := by gcongr; exact le_trans (le_mul_of_one_le_left' (by norm_num)) one
    _ = (q + m * 2 : ℕ) * 2⁻¹ ^ 197 := by push_cast; ring
    _ ≤ _ := by gcongr; unfold argumentCalls; omega
instance (z : Ora₃ Γ) : Countable z.Ans := by cases z <;> first | infer_instance | exact inferInstanceAs (Countable (Fin 70 → Fin 257 → ℤ))
theorem _root_.Glaze.Game.Joined.Argument.hides_of (seals : Seals) (blind : Blind) (lifts : KeyLifts) (spread : MaskSpread) : Hides := by
  intro Γ C cap q m D _ hq hm
  unfold zero two chance Env.Pr
  simp only [Env.law_random, ← mean_ind_true]
  rw [add_assoc]
  refine toReal_le_add_ofReal (mean_ne_top _ ind_le_one) (by positivity) ((booked _).trans (le_trans (lazy_le_of_support _ _
    ((fun r => r.1) <$> D.serve (serving C cap readTwo (runTwo C)) ({}, fun _ => none, {})) _ (fun a => ind a + (q * (5 * eps) + m * fee)) fun g hg => ?_) ?_))
  · rw [mean_add_const, fixed_map, fixed_map, fixed_book, fixed_serve, run_reading, mean_map, mean_map]
    simp only [mean_lawWith_map, mean_lawWith_serve, host_zero]
    refine (hosts_le C cap seals blind lifts spread hg hq hm).trans (le_of_eq ?_)
    rw [← lawWith_abs (fun s : Noted Γ × Two' Γ => ((s.1, s.2.2.faked), s.2.1)) (host_two C cap) D ({}, fun _ => none, {}), mean_map]
  · rw [mean_add_const]
    exact add_le_add le_rfl ((fees_le q m cap).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))))

end Glaze.Game.Joined.Argument.Hiding
