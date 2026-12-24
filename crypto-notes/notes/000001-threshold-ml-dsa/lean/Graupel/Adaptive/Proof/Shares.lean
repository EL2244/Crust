import Graupel.Adaptive.Proof.Points
import Graupel.Adaptive.Proof.Coins
/-! # From Shamir shares to the simulator with no share -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common
open scoped ENNReal
variable {α : Type} {T G : ℕ} [NeZero G] (E : Evaluator) (ok : Opening → Prop) (f : Party → RQ)

abbrev falling : Step 128 Opening Unit → Bool | .close _ => false | .corrupt .. => true
def Opening.ints (x : Opening) (j : Party) : ℤ := E.scaled x.d.bits x.m (x.part j (f j))
def Opening.centre (C : Finset Party) (x : Opening) : ℝ :=
  x.t - ∑ j ∈ x.S, if j ∈ C then (x.m : ℝ) * ((x.part j (f j)).val / Q) else 0
def Opening.sum (C : Finset Party) (x : Opening) : Sum 128 :=
  ⟨⟨x.d, x.m, x.S \ C, x.centre f C +
    x.m * round ((∑ j ∈ x.S \ C, (x.ints E f j : ℝ) / 2 ^ x.d.bits - x.centre f C) / x.m)⟩, x.ints E f⟩
def toSums : (z : Step 128 Opening Unit) → Finset Party → Prog (Step 128 (Sum 128) Unit) Step.Reply (Opened z × Finset Party)
  | .close x, C => if ok x then .ask (.close (x.sum E f C)) fun R => .ret (R, C) else .ret (0, C)
  | .corrupt i _, C => .ask (.corrupt i ()) fun u => .ret ((f i, u), insert i C)

theorem nearest (m : ℕ) (y : ℝ) (J : ℤ) : |y - m * round (y / m)| ≤ |y - m * J| := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  have p : (0 : ℝ) < m := by exact_mod_cast h
  have e (z : ℤ) : |y - m * z| = m * |y / m - z| := by
    rw [← abs_of_pos p, ← abs_mul, abs_of_pos p]; congr 1; field_simp
  rw [e, e]
  exact mul_le_mul_of_nonneg_left (round_le _ J) p.le

theorem excess_le {key : RQ} (C : Finset Party) (x : Opening) (h : ∑ j ∈ x.S, x.part j (f j) = x.phase key) :
    (x.sum E f C).excess ≤ x.error key := by
  choose J hJ using fun j => E.scaled_near x.d.bits x.m (x.part j (f j))
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((x.phase key).val : ℤ) (∑ j ∈ x.S, ((x.part j (f j)).val : ℤ)) Q).1
    (by push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, h])
  have hc' : ∑ j ∈ x.S, ((x.part j (f j)).val : ℝ) - (x.phase key).val = Q * c := by exact_mod_cast hc
  have Q0 : (Q : ℝ) ≠ 0 := NeZero.ne _
  have p : (0 : ℝ) < 2 ^ x.d.bits := by positivity
  have r : |∑ j ∈ x.S \ C, ((x.ints E f j : ℝ) / 2 ^ x.d.bits - x.m * ((x.part j (f j)).val / Q + J j))| ≤
      2 * 128 / 2 ^ x.d.bits := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => 2 / 2 ^ x.d.bits) fun j _ => ?_).trans ?_)
    · rw [le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, div_mul_cancel₀ _ p.ne', mul_comm _ (2 ^ _ : ℝ)]
      exact hJ j
    · have : (#(x.S \ C) : ℝ) ≤ 128 := by exact_mod_cast card_le (x.S \ C)
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) p.le
  have s : ∑ j ∈ x.S, (if j ∈ C then (x.m : ℝ) * ((x.part j (f j)).val / Q) else 0) +
      ∑ j ∈ x.S \ C, (x.m : ℝ) * ((x.part j (f j)).val / Q) = x.m * ((x.phase key).val / Q + c) := by
    rw [← sum_filter, filter_mem_eq_inter, sum_inter_add_sum_sdiff, ← mul_sum, ← sum_div, sub_eq_iff_eq_add.1 hc']
    field_simp; ring
  refine max_le (abs_nonneg _) (sub_le_iff_le_add.2 ?_)
  simp only [Opening.sum, Opening.error]
  rw [abs_sub_comm, ← sub_sub]
  refine (nearest x.m _ (c + ∑ j ∈ x.S \ C, J j - round ((x.t - x.m * ((x.phase key).val / Q)) / x.m))).trans ?_
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans ((add_comm ..).le.trans (add_le_add le_rfl r)))
  congr 1
  simp only [sum_sub_distrib, mul_add, sum_add_distrib, ← mul_sum, Opening.centre] at s ⊢
  push_cast
  linarith

theorem real_eq_table (hok : ∀ x, ok x → T ≤ #x.S) (g : α → ℝ≥0∞) (p : Prog (Step 128 Opening Unit) Opened α) :
    ∀ (n : ℕ) (C : Finset Party) (s : Stored 128), p.Calls falling n → #C + n < T → (∀ a ∈ s, n < #a.1) →
    mean (lawWith (shareBox E ok f) p (C, s)) (fun r => g r.1) =
      mean (lawWith (tableBox fun _ => True) (p.serve (toSums E ok f) C) s) fun r => g r.1.1 := by
  induction p with
  | ret a => intro n C s _ _ _; simp only [Prog.serve, lawWith_ret, mean_pure]
  | draw d k ih => intro n C s c h hs; simp only [Prog.serve, lawWith_draw, mean_bind, fun b => ih b n C s (c b) h hs]
  | ask z k ih =>
    intro n C s c h hs
    cases z with
    | close x =>
      by_cases o : ok x
      swap
      · simp only [Prog.serve, toSums, lawWith_ask, shareBox, if_neg o, Prog.bind, mean_bind, mean_pure]
        exact ih _ n C s (c.2 _) h hs
      have l : n < #(x.S \ C) := by have := le_card_sdiff C x.S; have := hok x o; omega
      have ne : True ∧ (x.sum E f C).H.Nonempty := ⟨trivial, card_pos.1 (Nat.zero_lt_of_lt l)⟩
      simp only [Prog.serve, toSums, lawWith_ask, shareBox, if_pos o, Prog.bind, mean_bind, mean_map, tableBox, if_pos ne]
      exact congrArg _ (funext fun u => ih _ n C _ (c.2 _) h (List.forall_mem_cons.2 ⟨l, hs⟩))
    | corrupt i u =>
      have n1 : 1 ≤ n := c.1
      have two (a) (ha : a ∈ s) : 2 ≤ #a.1 := by have := hs a ha; omega
      simp only [Prog.serve, toSums, lawWith_ask, shareBox, Prog.bind, mean_bind, mean_pure, tableBox]
      rw [List.map_congr_left (l := s) fun a ha => if_pos (two a ha),
        List.map_congr_left (l := s) fun a ha => if_congr (and_iff_left (two a ha)) rfl rfl]
      refine ih _ (n - 1) _ _ (c.2 _) (by have := card_insert_le i C; omega) fun a ha => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      have := hs b hb
      have := pred_card_le_card_erase (s := b.1) (a := i)
      simp only; omega

/-- The simulator's handling of shares, with a fresh share drawn from get. -/
def getShares (get : Party → PMF RQ) : (z : Step 128 Opening Unit) → (Party → Option RQ) × List Opening →
    Prog (Step 128 (Outline 128) (List ℤ)) Step.Reply (Opened z × (Party → Option RQ) × List Opening)
  | .close x, t => drawShares E ok (.close x) t
  | .corrupt i _, (f, s) => .draw ((f i).elim (get i) .pure) fun v =>
      .ask (.corrupt i (s.map fun x => E.scaled x.d.bits x.m (x.part i v))) fun u => .ret ((v, u), update f i (some v), s)
theorem getShares_unif : getShares E ok (fun _ => unif RQ) = drawShares E ok := by
  funext z t; cases z <;> rfl
def table (C : Finset Party) : Party → Option RQ := fun j => if j ∈ C then some (f j) else none

theorem explain_wrap {x : Outline 128} {t : ℝ} (h : ∀ y, wrap x.m (t + y) = wrap x.m (x.t + y)) (s) :
    explain G (.close { x with t := t }) s = explain G (.close x) s :=
  congrArg (fun F : (Fin 128 → ℤ) → ℝ → ℝ => Prog.draw _ fun e => Prog.draw _ fun V =>
    Prog.ask (R := Told.Reply) (.close _ _ x.m x.H (F e V)) fun R => .ret (R, (x.d, e) :: s))
    (funext fun e => funext fun V => by rw [add_assoc, add_assoc, h])

theorem outline_eq (hok : ∀ x, ok x → T ≤ #x.S) (g : α → ℝ≥0∞) (p : Prog (Step 128 Opening Unit) Opened α) :
    ∀ (n : ℕ) (C : Finset Party) (s : List Opening) (t), p.Calls falling n → #C + n < T →
    mean (lawWith (under simBox (explain G)) ((p.serve (toSums E ok f) C).serve (outline fun _ => True)
      (s.map fun x => x.ints E f)) t) (fun r => g r.1.1.1) =
    mean (lawWith (under simBox (explain G)) (p.serve (getShares E ok fun i => .pure (f i)) (table f C, s)) t)
      fun r => g r.1.1 := by
  induction p with
  | ret a => intro n C s t _ _; simp only [Prog.serve, lawWith_ret, mean_pure]
  | draw d k ih => intro n C s t c h; simp only [Prog.serve, lawWith_draw, mean_bind, fun b => ih b n C s t (c b) h]
  | ask z k ih =>
    intro n C s t c h
    cases z with
    | close x =>
      by_cases o : ok x
      swap
      · simp only [Prog.serve, toSums, getShares, drawShares, if_neg o]
        exact ih _ n C s t (c.2 _) h
      have l : n < #(x.S \ C) := by have := le_card_sdiff C x.S; have := hok x o; omega
      have ne : True ∧ (x.sum E f C).H.Nonempty := ⟨trivial, card_pos.1 (Nat.zero_lt_of_lt l)⟩
      have e1 : ({j ∈ x.S | table f C j = none} : Finset Party) = x.S \ C := by ext j; simp [table]
      have e2 : x.t - ∑ j ∈ x.S, ((table f C j).elim 0 fun v => (x.m : ℝ) * ((x.part j v).val / Q)) = x.centre f C := by
        refine congrArg _ (sum_congr rfl fun j _ => ?_)
        by_cases m : j ∈ C <;> simp [table, m]
      simp only [Prog.serve, toSums, getShares, drawShares, if_pos o, Prog.bind, outline, if_pos ne]
      show mean (PMF.bind (under _ _ (Step.close (Outline.mk x.d x.m (x.S \ C) _)) t) _) _ = mean (PMF.bind (under _ _ _ t) _) _
      have w : explain G (.close (Outline.mk x.d x.m (x.S \ C) (wrap (x.sum E f C).m (x.sum E f C).t))) t.1 = _ :=
        explain_wrap (x := ⟨x.d, x.m, x.S \ C, x.centre f C⟩)
          (fun y => (wrap_wrap ..).trans ((congrArg _ (add_right_comm ..)).trans (wrap_add ..))) t.1
      rw [mean_bind, mean_bind, e1, e2, under, under, w]
      exact congrArg _ (funext fun r => ih _ n C (x :: s) _ (c.2 _) h)
    | corrupt i u =>
      have n1 : 1 ≤ n := c.1
      have e1 : (table f C i).elim (PMF.pure (f i)) PMF.pure = .pure (f i) := by by_cases m : i ∈ C <;> simp [table, m]
      have e2 : update (table f C) i (some (f i)) = table f (insert i C) := by
        funext j; by_cases m : j = i <;> simp [table, m]
      simp only [Prog.serve, toSums, getShares, Prog.bind, outline, lawWith_draw, e1, PMF.pure_bind, e2]
      show mean (PMF.bind (under _ _ _ t) _) _ = mean (PMF.bind (under _ _ _ t) _) _
      rw [mean_bind, mean_bind, List.map_map]
      have l : #(insert i C) + (n - 1) < T := by have := card_insert_le i C; omega
      exact congrArg _ (funext fun r => ih (f i, r.1) (n - 1) _ s r.2 (c.2 _) l)

theorem lazily {σ : Type} (B : (z : Step 128 (Outline 128) (List ℤ)) → σ → PMF (z.Reply × σ)) (g : α → ℝ≥0∞)
    (p : Prog (Step 128 Opening Unit) Opened α) : ∀ (n n' : ℕ) (b : Party → RQ) (φ : Party → ZQ) (t : Party → Option RQ)
    (s : List Opening) (u : σ), p.Calls falling n → n ≤ n' → (∀ j, t j = none → IsUnit (φ j)) →
    mean (unif (Fin n' → RQ)) (fun a => mean (lawWith B (p.serve
      (getShares E ok fun j => .pure (line b φ (ev n' a) j)) (t, s)) u) fun r => g r.1.1) =
    mean (lawWith B (p.serve (getShares E ok fun _ => unif RQ) (t, s)) u) fun r => g r.1.1 := by
  induction p with
  | ret a => intros; simp only [Prog.serve, lawWith_ret, mean_pure, mean_const]
  | draw d k ih =>
    intro n n' b φ t s u c h hφ
    simp only [Prog.serve, lawWith_draw, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun x => ih x n n' b φ t s u (c x) h hφ)
  | ask z k ih =>
    intro n n' b φ t s u c h hφ
    cases z with
    | close x =>
      simp only [Prog.serve, getShares, drawShares]
      split_ifs
      · show mean _ (fun a => mean (PMF.bind (B _ u) _) _) = mean (PMF.bind (B _ u) _) _
        simp only [mean_bind]
        rw [mean_comm]
        exact congrArg _ (funext fun r => ih _ n n' b φ t _ _ (c.2 _) h hφ)
      · exact ih _ n n' b φ t s u (c.2 _) h hφ
    | corrupt i y =>
      have n1 : 1 ≤ n := c.1
      simp only [Prog.serve, getShares, Prog.bind, lawWith_draw, lawWith_ask, mean_bind]
      cases e : t i with
      | some v =>
        simp only [Option.elim, mean_pure]
        rw [mean_comm]
        exact congrArg _ (funext fun r => ih _ (n - 1) n' b φ _ _ _ (c.2 _) (by omega) fun j hj => hφ j (by
          by_cases m : j = i
          · simp [m] at hj
          · rwa [update_of_ne m] at hj))
      | none =>
        obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
        simp only [Option.elim, mean_pure]
        refine fresh i m b φ (hφ i e) (fun v F => mean (B (.corrupt i (s.map fun x => E.scaled x.d.bits x.m (x.part i v))) u)
          fun r => mean (lawWith B ((k (v, r.1)).serve (getShares E ok fun j => .pure (F j)) (update t i (some v), s)) r.2)
            fun r => g r.1.1) _ fun v b' => ?_
        rw [mean_comm]
        exact congrArg _ (funext fun r => ih _ (n - 1) m _ _ _ _ _ (c.2 _) (by omega) fun j hj => by
          have q : j ≠ i := fun q => by simp [q] at hj
          exact (hφ j (by rwa [update_of_ne q] at hj)).mul (gap_unit q))

theorem unshared_holds : Unshared := by
  intro E T G _ key α ok p fin a hT hG hok hn hc hf ha ha'
  let q : Prog (Step 128 (Sum 128) Unit) Step.Reply α :=
    .draw (unif (Fin (T - 1) → RQ)) fun c => Prod.fst <$> p.serve (toSums E ok (shares T key c)) ∅
  have cap : Capped (fun _ => True) (·.d) Sum.excess q := fun d => by
    have key' (w : Step 128 (Sum 128) Unit → ℝ) (v : Step 128 Opening Unit → ℝ) (W : ℝ) (v0 : ∀ z, 0 ≤ v z)
        (w0 : ∀ i, w (.corrupt i ()) = 0) (hv : ∀ c C x, ok x → w (.close (x.sum E (shares T key c) C)) ≤ v (.close x))
        (h : Adds v p W) : Adds w q W := fun c => by
      have := (Adds.serve (v := w) (h := toSums E ok (shares T key c)) (fun z C => by
        cases z with
        | corrupt i u => exact fun _ => by simpa [Adds, w0] using v0 _
        | close x =>
          simp only [toSums]
          split_ifs with o
          exacts [fun _ => sub_nonneg.2 (hv c C x o), v0 _]) ∅ h).bind (f := fun r => .ret r.1) (B := 0) fun _ => le_rfl
      rwa [add_zero] at this
    refine ⟨key' _ _ _ (fun z => ?_) (fun _ => rfl) (fun c C x o => ?_) (hc d).1,
      key' _ _ _ (fun z => ?_) (fun _ => rfl) (fun c C x o => ?_) (hc d).2⟩
    · cases z <;> simp only [] <;> [split_ifs; skip] <;> norm_num
    · simp only [o, true_and]; rfl
    · cases z <;> simp only [] <;> [split_ifs; skip] <;> positivity
    · simp only [o, true_and]
      show (if x.d = d then _ else _) ≤ _
      split_ifs
      exacts [pow_le_pow_left₀ (le_max_left ..) (excess_le E _ C x (parts_sum hT key c x (hok x o))) 2, le_rfl]
  have h := sampled_holds 128 G α _ q fin a le_rfl hG cap hf ha ha'
  have l := lazily E ok (under simBox (explain G)) fin p (T - 1) (T - 1) (fun _ => key) point (fun _ => none) [] ([], [])
    hn le_rfl fun j _ => point_unit j
  simp only [← shares_eq, getShares_unif] at l
  simp only [explained, mean_map, serve_map, mean_lawWith_map, mean_lawWith_serve simBox (explain G)] at h ⊢
  rw [← l]
  simp only [q, Prog.serve, lawWith_draw, mean_bind, serve_map, mean_lawWith_map] at h
  refine le_of_eq_of_le (congrArg _ (funext fun c => real_eq_table E ok _ hok fin p (T - 1) ∅ [] hn (by simp; omega)
    (by simp))) (h.trans (le_of_eq ?_))
  congr 3
  funext c
  exact outline_eq E ok _ hok fin p (T - 1) ∅ [] _ hn (by simp; omega)

end Graupel.Adaptive
