import LowerBounds.Generic.Dispersed.Witness.Wrap
/-! # Control on the threshold in the game: with `T > N` all tokens open the wrap, and no message counts as signed -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Witness
open Classical Finset Function Common LowerBounds.Exact Wrap
open scoped ENNReal

/-- One approver, threshold 2, and a stream that begins with its key. -/
abbrev tall : Wrap (toy (Key Byte) id) Byte :=
  ⟨1, 2, false, naming, Equiv.refl _, filled, fun _ => True, fun k _ => k, fun k _ => k,
    fun k x b => if h : x.2 = 0 ∧ b.val < 32 then k ⟨b, h.2⟩ else 0⟩
/-- The opener asks for the one token and for one output, and takes the token off. -/
def lifter : tall.Opener := ⟨∅, fun _ => .ask (.inr (0, [], ∅)) fun t => .ask (.inl ([], ∅)) fun o =>
  .ret ([], front (o.elim 0 Prod.fst) - t.getD 0)⟩

theorem tall_tests : tall.formed [] ∧ tall.Names ∅ := ⟨trivial, by simp [Names]⟩
theorem tall_gives : tall.Gives ∅ (0, [], ∅) := ⟨notMem_empty _, trivial, tall_tests.2, by simp⟩
theorem never (given msg) : ¬ tall.Signed ∅ given msg := fun ⟨A, hA, _⟩ => by
  have : 2 ≤ 1 := hA.trans ((card_le_univ A).trans (Fintype.card_fin 1).le)
  omega
theorem front_add (u wk : Key Byte) : front (filled (some u) + Wrap.pad fun s => tall.stream wk ([], s)) = u + wk := by
  funext b
  have h : b.val / 136 = 0 ∧ b.val % 136 = b.val := by omega
  have h0 : (⟨b.val / 136, by omega⟩ : Fin 25) = 0 := Fin.ext h.1
  show filled (some u) _ + (if h' : (⟨b.val / 136, _⟩ : Fin 25) = 0 ∧ b.val % 136 < 32 then wk ⟨b.val % 136, h'.2⟩ else 0) = u b + wk b
  rw [dif_pos ⟨h0, by omega⟩, show filled (some u) (b.castLE (by omega)) = u b from congrFun (front_filled u) b]
  congr 2
  exact Fin.ext h.2
/-- The book after the token. -/
abbrev asked : tall.Book := tall.start.give (0, [], ∅)

theorem run_lifter {τ : Type} (ks sg) (bl : Blocks Byte τ) (hide) (t : τ) (v) (ψ : (Bytes × Key Byte) × tall.St τ → ℝ≥0∞)
    (g : Key Byte → ℝ≥0∞) (h : ∀ tk, ∀ d ∈ (lawWith (tall.own ∅ ks (fresh _ _)) (tall.dataOf (hide = some (num asked [])) [] ∅)
      (update (fun _ => none) (.token 0 ([], ∅)) (some tk))).support, ∀ a ∈ (sg [] t).support,
      ∀ b ∈ (lawWith bl (tall.blocksOf (hide = some (num asked [])) d.1.1 []) a.2).support,
      ψ (([], front (filled a.1 + Wrap.pad b.1) - tk), asked.record [] [] a.1 (filled a.1 + Wrap.pad b.1), d.2, b.2) ≤ g tk) :
    mean (lawWith (tall.top ∅ ks sg bl (fresh _ _) hide ()) (lifter.run v) (tall.start, fun _ => none, t)) ψ ≤ mean (unif _) g := by
  show mean (PMF.bind _ _) ψ ≤ _
  rw [mean_bind, top_token _ _ _ _ _ _ _ _ tall_gives, mean_map, fresh_none rfl, mean_map]
  refine mean_mono _ fun tk _ => ?_
  show mean (PMF.bind _ _) ψ ≤ _
  rw [mean_bind, mean_top_out _ _ _ _ _ _ _ _ tall_tests]
  exact mean_le _ fun d hd => mean_le _ fun a ha => mean_le _ fun b hb => (mean_pure _ _).trans_le (h tk d hd a ha b hb)
theorem avg_lifter {τ : Type} (hide) (bl : Blocks Byte τ) (t : τ) (φ : tall.Test) (g : Key Byte → ℝ≥0∞)
    (h : ∀ k tk u wk, ∀ b ∈ (lawWith bl (tall.blocksOf (hide = some (num asked [])) wk []) t).support,
      φ k (([], front (filled (some u) + Wrap.pad b.1) - tk), asked.record [] [] (some u) (filled (some u) + Wrap.pad b.1)) ≤ g tk) :
    tall.avg lifter hide bl t φ ≤ mean (unif _) g := by
  refine mean_le _ fun k _ => mean_le _ fun eta _ => mean_le _ fun ks _ => run_lifter ks _ bl hide t _ _ g fun tk d _ a ha b hb => ?_
  obtain ⟨a', ha', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha'
  exact h k tk u _ b hb

theorem key_read (ks) (tk : Key Byte) {hidden : Prop} (hh : ¬ hidden) {d} (hd : d ∈ (lawWith (tall.own ∅ ks (fresh _ _))
    (tall.dataOf hidden [] ∅) (update (fun _ => none) (.token 0 ([], ∅)) (some tk))).support) : d.1.1 = tk := by
  rw [tall.dataOf_neg hh, mem_lawWith_seq] at hd
  obtain ⟨a, ha, hd⟩ := hd
  rw [lawWith_call] at ha
  have e : a.2 (.token 0 ([], ∅)) = some tk := (tall.own_other ∅ ks ha (by simp)).trans (update_self ..)
  rw [lawWith_seq, each_still (v := fun _ => tk) fun i => by
    rw [Subsingleton.elim i 0]; simp only [own, if_neg (notMem_empty _)]; exact fresh_some e, PMF.pure_bind,
    mem_lawWith_pure] at hd
  rw [hd]
  funext b
  have : ({i : Fin tall.N | i.val < tall.T} : Finset (Fin tall.N)) = {0} := by decide
  simp [wrapKey, phi, this]
theorem tall_suf : (only (toy (Key Byte) id) tall.formed).suf .closed (tall.toSigner lifter) = 0 := by
  let orc : (x : Empty ⊕ Bytes) → List (Bytes × Option (Key Byte)) →
      Game (Two (fun _ : Empty => Unit) (fun _ => Option (Key Byte)) x × List (Bytes × Option (Key Byte))) :=
    (only (toy (Key Byte) id) tall.formed).oracle ()
  show Env.closed.Pr ((tall.ideal (fun msg => call (R := Two (fun _ : Empty => Unit) fun _ => Option (Key Byte)) (.inr msg))
    (fun _ => pure 0) none lifter () >>= fun r => pure (forge () r)).serve orc [] >>= fun r =>
      pure ((True ∧ True) ∧ (r.1.1, some r.1.2) ∉ r.2)) = 0
  rw [pr_closed, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_seq, ideal_mean, ← ENNReal.toReal_zero]
  refine congrArg _ (le_antisymm (mean_le _ fun eta _ => mean_le _ fun ks _ => (run_lifter ks _ _ none _ _ _ (fun _ => 0)
    fun tk d hd a ha b hb => ?_).trans_eq (mean_const _ _)) zero_le)
  have e : orc (.inr []) [] = (fun s => (s, [([], s)])) <$> (toy (Key Byte) id).Γ.sign () [] :=
    congrArg (fun p : Game (Option (Key Byte)) => (fun s => (s, [(([] : Bytes), s)])) <$> p) (if_pos trivial)
  rw [lawWith_call, under, e, lawWith_map, lawWith_map, lawWith_sample] at ha
  simp only [PMF.map_comp, PMF.mem_support_map_iff] at ha
  obtain ⟨u, -, rfl⟩ := ha
  rw [blocks_off _ _ (by simp), PMF.mem_support_pure_iff, key_read ks tk (by simp) hd] at hb
  subst hb
  have := front_add u tk
  simp only [Function.comp, id, this, add_sub_cancel_right]
  simp [forge, Book.record, Book.give, start, ind, lawWith]
theorem tall_game : Env.closed.Pr (tall.game lifter) = 1 := by
  have : Leaves (fun r : Prop => r) (tall.game lifter) := fun key eta => ⟨⟨trivial, trivial⟩, fun h => never _ _ h.1⟩
  rw [pr_closed, mean_congr _ fun r hr => ind_pos (lawWith_leaves this () r hr), mean_const, ENNReal.toReal_one]
theorem tall_hops : tall.hops lifter = 0 := by
  have h := tall.hops_eq lifter (toy_hedged id)
  have l : Env.closed.Pr (tall.last lifter) = 1 := by
    rw [pr_closed, ← ENNReal.toReal_one]
    refine congrArg _ ((tall.closed_mean _ (toy_hedged id) (fun k r => (r.2.kept r.1.1).elim ((toy (Key Byte) id).Γ.sign k.2 r.1.1)
      (fun e => pure e.sig) >>= fun sg => tall.wins k.1 ∅ r.2.given r.1 sg) ind).trans
      ((congrArg _ (funext fun k => funext fun r => ?_)).trans (tall.avg_const _ _ _ _ 1)))
    rw [law_bind, mean_bind]
    refine (congrArg _ (funext fun a => ?_)).trans (mean_const _ 1)
    exact (congrArg (mean · ind) (law_pure _)).trans ((mean_pure _ _).trans (ind_pos ⟨⟨trivial, trivial⟩, fun h => never _ _ h.1⟩))
  rw [tall_game, l] at h; linarith
theorem tall_clash : collision .closed (fun x => pure ((bare id).hash x)) (tall.toClash (bare id) lifter) = 0 := by
  refine le_antisymm ?_ (Env.pr_nonneg _ _)
  rw [collision, pr_closed]
  refine (ENNReal.toReal_mono ENNReal.zero_ne_top (mean_le _ fun r hr => (ind_neg ?_).le)).trans_eq ENNReal.toReal_zero
  simp only [toClash, prog_bind_assoc, prog_pure_bind, mem_lawWith_seq, mem_lawWith_pure] at hr
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
  simp [clash]

theorem one_key (k : Key Byte) : (mean (unif (Key Byte)) fun c => ind (c = k)) ≤ .ofReal (1 / 16) := by
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, Fintype.card_congr naming, Fintype.card_fin, Fintype.card_fin, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  exact ENNReal.inv_le_inv.2 (by norm_num)
theorem tall_stream : (1 + 1 / 16 + factor (1 / 16)) * keyed tall.stream (tall.toStream (bare id) lifter (1 / 16) 1) ≤ 1 / 2 := by
  have hε : (0 : ℝ) < 1 / 16 := by norm_num
  have hc : factor (1 / 16) = 289 / 64 := by norm_num [factor]
  have k := tall.keyed_stream lifter (bare id) (ε := 1 / 16) (toy_hedged _) 1
  simp only [range_one, sum_singleton, Nat.cast_one, one_mul] at k
  have p0 : some 0 = some (num asked []) := rfl
  have real : ∀ wk, .ofReal (1 + 1 / 16 + factor (1 / 16)) * tall.avg lifter (some 0) (tall.keyBlocks wk) ()
      (tall.accept lifter (bare id) (1 / 16) 0) ≤ .ofReal (factor (1 / 16) + 1 / 8) := fun wk => by
    rw [← avg_mul]
    refine (avg_lifter _ _ _ _ (fun tk => .ofReal (factor (1 / 16)) + 2 * ind (tk = wk)) fun k tk u w b hb => ?_).trans ?_
    · rw [blocks_key _ p0, PMF.mem_support_pure_iff] at hb
      subst hb
      have e := tall.accept_eq lifter (bare id) hε 0 k (([], u + wk - tk), asked.record [] [] (some u)
        (filled (some u) + Wrap.pad fun s => tall.stream wk ([], s)))
      simp only [front_add]
      by_cases h : tk = wk
      · refine (le_self_add.trans e.le).trans ?_
        rw [ind_pos h, mul_one, ENNReal.ofReal_add hε.le (by rw [hc]; norm_num), ← add_assoc, add_comm]
        refine add_le_add le_rfl ((add_le_add (ind_le_one _) (ENNReal.ofReal_le_one.2 (by norm_num))).trans_eq one_add_one_eq_two)
      · have ev : Event (bare id) lifter.corrupt k.1 0 (([], u + wk - tk), asked.record [] [] (some u)
            (filled (some u) + Wrap.pad fun s => tall.stream wk ([], s))) :=
          ⟨trivial, ⟨some u, _, update_self (f := asked.kept) [] _⟩, fun m _ hm => hm, never _ _⟩
        have no : ¬ (asked.record [] [] (some u) (filled (some u) + Wrap.pad fun s => tall.stream wk ([], s))).Holds k.1 [] 0
            (some (u + wk - tk)) := fun ⟨x, hx⟩ => h (by
          have : u = u + wk - tk := by simpa [Book.record] using congrArg (Option.map Entry.sig) hx
          linear_combination this)
        rw [same, other, ind_pos (And.intro ev no), ind_neg fun e : _ ∧ _ => no e.2, zero_add, mul_one, ENNReal.ofReal_add hε.le (by rw [hc]; norm_num),
          add_left_comm, ENNReal.add_right_inj ENNReal.ofReal_ne_top] at e
        exact (le_self_add.trans e.le).trans le_self_add
    · rw [mean_add, mean_const, mean_mul, ENNReal.ofReal_add (by rw [hc]; norm_num) (by norm_num)]
      refine add_le_add le_rfl ((mul_le_mul_right (one_key wk) 2).trans_eq ?_)
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have tw : tall.avg lifter (some 0) (fresh _ _) (fun _ => none : BlockTable Byte)
      (fun k => twice lifter.corrupt k.1 (coinLaw k.2) (bare id) 0) ≤ .ofReal (1 / 16) :=
    (avg_lifter _ _ _ _ (fun _ => .ofReal (1 / 16)) fun k tk u w b _ => by
      refine (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
      rw [sq]
      refine (mul_le_of_le_one_left' (mean_ind_le_one _ _)).trans ?_
      simpa [coinLaw] using one_key _).trans_eq (mean_const _ _)
  have ideal := tall.avg_accept lifter (bare id) hε 0 (fresh _ _) (fun _ => none : BlockTable Byte)
  have ot : tall.avg lifter (some 0) (fresh _ _) (fun _ => none : BlockTable Byte) (fun k => other lifter.corrupt k.1 (bare id) 0) ≤ 1 :=
    tall.avg_le_one _ _ _ _ fun _ _ => ind_le_one _
  have low := (le_add_self.trans ideal.ge).trans (add_le_add le_rfl (add_le_add (mul_le_mul_right ot _) (mul_le_mul_right tw _)))
  have high : .ofReal (1 + 1 / 16 + factor (1 / 16)) * (mean (unif (Key Byte)) fun wk => tall.avg lifter (some 0) (tall.keyBlocks wk) ()
      (tall.accept lifter (bare id) (1 / 16) 0)) ≤ .ofReal (factor (1 / 16) + 1 / 8) := by
    rw [← mean_mul]; exact mean_le _ fun wk _ => real wk
  have t4 := tall.avg_ne_top lifter (some 0) (fresh _ _) (fun _ => none : BlockTable Byte) (tall.accept_le_one lifter (bare id) (ε := 1 / 16) 0)
  rw [hc] at low high
  rw [mul_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at low
  have low' := toReal_le_add_ofReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t4) (by norm_num) low
  have high' := ENNReal.toReal_mono ENNReal.ofReal_ne_top high
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at low' high'
  rw [k, hc]; linarith

/-- **Control.** For a scheme that fits (in the proof a toy at `N = 1` and `T = 2`), all other premises of `Opens` hold and its bound is false. -/
theorem above_opens : ∃ (S : Signer) (Λ : Stock S) (ω : Wrap S Byte) (A : ω.Opener), Λ.Fits ∧ ω.N ≤ 255 ∧ ω.byte 0 = 0 ∧
    ω.Values A 1 ∧ ω.core Λ A (1 / 16) 1 + ω.hops A < Env.closed.Pr (ω.game A) := by
  refine ⟨_, bare id, tall, lifter, ⟨toy_hedged _, fun _ _ _ => rfl, fun _ _ _ _ _ hc h h' =>
    absurd ((Option.some.inj h).trans (Option.some.inj h').symm) hc⟩, by show 1 ≤ 255; omega, naming_zero, fun v r r' => ?_, ?_⟩
  · show #(∅ ∪ _ ∪ _) ≤ 1
    simp only [valueOf, if_pos tall_tests]; simp
  · have := tall_stream
    rw [Wrap.core, tall_suf, tall_clash, tall_hops, tall_game, Nat.cast_one, mul_one]
    have : factor (1 / 16) * (0 + 1 / 2 ^ 256) < 1 / 2 := by norm_num [factor]
    linarith

end LowerBounds.Generic.Dispersed.Witness
