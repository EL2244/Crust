import WiderHalves.Gate.Statement.Tags
import WiderHalves.Gate.Proof.Tools
/-! # A tag that was never given passes only against F, or by a guess -/
noncomputable section
namespace WiderHalves
open Classical Finset Function Common
open scoped ENNReal
variable {ι O Q Q' Y α σ : Type} {RO : O → Type} {R : Q → Type} {R' : Q' → Type}

theorem keeping_via (ora : (z : O) → Prog Q R (RO z)) (f : ι → Input → Prog Q R Key) (k : ι → Key) (g : (x : Q) → Prog Q' R' (R x))
    (p : Tagged ι RO α) (b : Book ι) : (p.serve (keeping ora f k) b).via g =
      p.serve (keeping (fun z => (ora z).via g) (fun e u => (f e u).via g) k) b := by
  rw [via_serve]
  refine congrArg (p.serve · b) (funext fun x => funext fun b => ?_)
  rcases x with z | ⟨e, u⟩ | ⟨e, u, t⟩ | e <;> simp [keeping]
/-- The true answers, with a book. -/
abbrev trueHost (F : Prf) (k : ι → Key) := keeping (RO := RO) call (fun e u => pure (F (k e) u)) k
theorem keyed_book (F : Prf) (k : ι → Key) (p : Tagged ι RO α) (b : Book ι) :
    p.via (fun | .inl z => call z | .inr y => pure (y.real F k)) = Prod.fst <$> p.serve (trueHost F k) b := by
  induction p generalizing b with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun x => ih x b)
  | ask x f ih =>
    rcases x with z | ⟨e, u⟩ | ⟨e, u, t⟩ | e
    exacts [congrArg _ (funext fun v => ih v b), ih _ _, ih _ _, ih _ _]
theorem card_Key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem key_rare (t : Key) : mean (unif Key) (fun v => ind (v = t)) ≤ 1 / 2 ^ 256 := by
  rw [mean_ind_eq, unif_apply, card_Key, one_div]
theorem guess_real (n : ℕ) : (n : ℝ≥0∞) * (1 / 2 ^ 256) = .ofReal (n / 2 ^ 256) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, mul_one_div]

/-- Under random functions at the keys of U, n tests pass falsely with a chance of at most n / 2^256. -/
theorem guess_le (ν : (z : O) → PMF (RO z)) (pt : ι → Input → Y) (U : ι → Prop)
    (inj : ∀ e e' u u', U e → U e' → pt e u = pt e' u' → (e, u) = (e', u'))
    (f : ι → Input → Prog (O ⊕ Y) (Two RO fun _ => Key) Key) (hf : ∀ e u, U e → f e u = call (R := Two RO fun _ => Key) (Sum.inr (pt e u)))
    (hf' : ∀ e u, ¬ U e → ∃ v, f e u = pure v) (k : ι → Key) (p : Tagged ι RO α) {n : ℕ} (hp : Law.Calls isTest p n) (b : Book ι)
    (hb : ∀ e, U e → e ∉ b.forged) (T) (hT : ∀ e u, U e → (e, u) ∉ b.given → e ∉ b.shown → T (.inr (pt e u)) = none) :
    mean (lawWith (ro (both ν fun _ => unif Key)) (p.serve (keeping (fun z => call (Sum.inl z)) f k) b) T)
      (fun r => ind (∃ e, U e ∧ e ∈ r.1.2.forged)) ≤ n * (1 / 2 ^ 256) := by
  induction p generalizing n b T with
  | ret a => exact (mean_pure _ _).trans_le ((ind_neg fun ⟨e, u, m⟩ => hb e u m).le.trans zero_le)
  | draw q g ih => exact (mean_bind ..).trans_le (mean_le q fun x hx => ih x (hp x hx) b hb T hT)
  | ask x g ih =>
    have read (e u) {r} (hr : r ∈ (lawWith (ro (both ν fun _ => unif Key)) (f e u) T).support) (e' u') (h' : U e') (ne : (e', u') ≠ (e, u)) :
        r.2 (.inr (pt e' u')) = T (.inr (pt e' u')) := by
      by_cases h : U e
      · rw [hf e u h, lawWith_call] at hr
        exact ro_other _ hr fun c => ne (inj _ _ _ _ h' h (Sum.inr.inj c))
      · obtain ⟨v, hv⟩ := hf' e u h
        rw [hv, mem_lawWith_pure] at hr; rw [hr]
    refine (mean_lawWith_seq _ _ _ _ _).trans_le ?_
    rcases x with z | ⟨e, u⟩ | ⟨e, u, t⟩ | e
    · rw [keeping, mean_lawWith_map, lawWith_call]
      refine mean_le _ fun r hr => ih r.1 (hp.2 r.1) b hb _ fun e u a c d => ?_
      exact (ro_other _ hr (by simp)).trans (hT e u a c d)
    · rw [keeping, mean_lawWith_map]
      refine mean_le _ fun r hr => ih r.1 (hp.2 r.1) { b with given := (e, u) :: b.given } hb _ fun e' u' a c d => ?_
      rw [read e u hr e' u' a (List.ne_of_not_mem_cons c)]; exact hT e' u' a (List.not_mem_of_not_mem_cons c) d
    swap
    · rw [keeping, mean_lawWith_pure]
      exact ih _ (hp.2 _) { b with shown := e :: b.shown } hb _ fun e' u' a c d => hT e' u' a c (List.not_mem_of_not_mem_cons d)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hp.1).symm⟩
    have hk : ∀ r, Law.Calls isTest (g r) n := hp.2
    rw [keeping, mean_lawWith_map]
    by_cases c : U e ∧ (e, u) ∉ b.given ∧ e ∉ b.shown
    · rw [hf e u c.1, lawWith_call, ro_new _ (hT e u c.1 c.2.1 c.2.2), mean_map]
      refine (mean_le_add_bad (unif Key) (B := (· = t)) (g' := fun v => mean (lawWith (ro (both ν fun _ => unif Key))
        ((g false).serve (keeping (fun z => call (Sum.inl z)) f k) b) (put T (.inr (pt e u)) v))
          fun r => ind (∃ e, U e ∧ e ∈ r.1.2.forged)) (fun _ => mean_ind_le_one ..) fun v _ ne => le_of_eq ?_).trans ?_
      · simp only [ne, decide_false, false_and, if_false]
      · rw [Nat.cast_succ, add_mul, one_mul]
        refine add_le_add (le_trans (le_of_eq ?_) (ih _ (hk false) b hb T hT)) (key_rare t)
        exact early (both ν fun _ => unif Key) (.inr (pt e u)) ((g false).serve (keeping (fun z => call (Sum.inl z)) f k) b) T
          (hT e u c.1 c.2.1 c.2.2) fun r : α × Book ι => ind (∃ e, U e ∧ e ∈ r.2.forged)
    · refine mean_le _ fun r hr => (ih _ (hk _) _ (fun e' a m => ?_) _ fun e' u' a d d' => ?_).trans (by gcongr; simp)
      · split_ifs at m with h
        · rcases List.mem_cons.1 m with rfl | m
          exacts [c ⟨a, h.2⟩, hb e' a m]
        · exact hb e' a m
      · have d₁ : (e', u') ∉ b.given := by split_ifs at d <;> exact d
        have d₂ : e' ∉ b.shown := by split_ifs at d' <;> exact d'
        rw [read e u hr e' u' a fun h => c (by cases h; exact ⟨a, d₁, d₂⟩)]; exact hT e' u' a d₁ d₂

/-- Once the key of e is shown, the verdict on e no longer changes. -/
theorem stays (ora : (z : O) → Prog Q R (RO z)) (f : ι → Input → Prog Q R Key) (k : ι → Key) (g : (x : Q) → σ → PMF (R x × σ))
    (e : ι) (p : Tagged ι RO α) (b : Book ι) (hb : e ∈ b.shown) (s : σ) :
    mean (lawWith g (p.serve (keeping ora f k) b) s) (fun r => ind (e ∈ r.1.2.forged)) = ind (e ∈ b.forged) := by
  refine (mean_congr _ fun r hr => ind_congr ?_).trans (mean_const ..)
  refine (lawWith_serve_inv (Inv := fun b' _ => e ∈ b'.shown ∧ (e ∈ b'.forged ↔ e ∈ b.forged)) ?_ p ⟨hb, .rfl⟩ r hr).2
  rintro (z | ⟨e', u⟩ | ⟨e', u, t⟩ | e') b' t' h r hr
  · obtain ⟨x, _, rfl⟩ := mem_lawWith_map.1 hr; exact h
  · obtain ⟨x, _, rfl⟩ := mem_lawWith_map.1 hr; exact h
  · obtain ⟨x, _, rfl⟩ := mem_lawWith_map.1 hr
    dsimp only; split_ifs with c
    · exact ⟨h.1, (List.mem_cons.trans (or_iff_right fun d : e = e' => c.2.2 (d ▸ h.1))).trans h.2⟩
    · exact h
  · rw [mem_lawWith_pure.1 hr]; exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
theorem frozen (ora : (z : O) → Prog Q R (RO z)) (f : ι → Input → Prog Q R Key) {k k' : ι → Key} (g : (x : Q) → σ → PMF (R x × σ))
    (e : ι) (hk : ∀ e' ≠ e, k e' = k' e') (p : Tagged ι RO α) (b : Book ι) (s : σ) :
    mean (lawWith g (p.serve (keeping ora f k) b) s) (fun r => ind (e ∈ r.1.2.forged)) =
      mean (lawWith g (p.serve (keeping ora f k') b) s) fun r => ind (e ∈ r.1.2.forged) := by
  induction p generalizing b s with
  | ret a => rfl
  | draw q h ih => exact (mean_bind ..).trans ((congrArg _ (funext fun x => ih x b s)).trans (mean_bind ..).symm)
  | ask x h ih =>
    refine (mean_lawWith_seq _ _ _ _ _).trans (.trans ?_ (mean_lawWith_seq _ _ _ _ _).symm)
    by_cases c : x = .inr (.shown e)
    · subst c
      rw [keeping, keeping, mean_lawWith_pure, mean_lawWith_pure]
      exact (stays ora f k g e _ _ List.mem_cons_self s).trans (stays ora f k' g e _ _ List.mem_cons_self s).symm
    · have : keeping ora f k x b = keeping ora f k' x b := by
        rcases x with z | ⟨e', u⟩ | ⟨e', u, t⟩ | e'
        exacts [rfl, rfl, rfl, by rw [keeping, keeping, hk e' fun d => c (d ▸ rfl)]]
      rw [this]; exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)

variable [Fintype ι]
theorem mean_unif_update (e : ι) (g : (ι → Key) → ℝ≥0∞) :
    mean (unif (ι → Key)) g = mean (unif Key) fun κ => mean (unif (ι → Key)) fun k => g (update k e κ) := by
  let E := (Equiv.funSplitAt e Key).symm
  have u (κ κ' r) : update (E (κ', r)) e κ = E (κ, r) := funext fun j => by
    by_cases h : j = e
    · subst h; simp [E]
    · simp [E, h]
  rw [← mean_unif_congr E g, mean_unif_prod]
  refine congrArg _ (funext fun κ => ?_)
  rw [← mean_unif_congr E fun k => g (update k e κ), mean_unif_prod]
  simp only [u, mean_const]
variable (ν : (z : O) → PMF (RO z)) (F : Prf)
/-- The chance that the book meets E under true keys. -/
def forged (E : Book ι → Prop) (p : Tagged ι RO α) : ℝ≥0∞ :=
  mean (unif (ι → Key)) fun k => odds ν ((fun r => E r.2) <$> p.serve (trueHost F k) ⟨[], [], []⟩)
theorem forged_ne_top (E : Book ι → Prop) (p : Tagged ι RO α) : forged ν F E p ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one ..

theorem odds_keyed (p : Tagged ι RO Prop) : odds ν (keyed F p) =
    mean (unif (ι → Key)) fun k => odds ν (Prod.fst <$> p.serve (trueHost F k) ⟨[], [], []⟩) := by
  rw [keyed, odds_sample]
  exact congrArg _ (funext fun k => congrArg (odds ν) (.trans (congrArg (p.via ·) (funext fun x => by cases x <;> rfl)) (keyed_book F k p _)))
/-- F under the key κ, for a distinguisher. -/
def withKey (κ : Key) : (x : O ⊕ Input) → Prog O RO (Two RO (fun _ => Key) x) | .inl y => call y | .inr x => pure (F κ x)
theorem advantage_eq (D : Distinguisher RO) : advantage F (.random ν) D =
    (mean (unif Key) fun κ => odds ν (D.via (withKey F κ))).toReal - (odds (both ν fun _ => unif Key) D).toReal := by
  rw [advantage, prf, pr_random, pr_random, odds_aside, odds_sample]
  refine congrArg (fun x => ENNReal.toReal x - _) (congrArg _ (funext fun κ => congrArg (fun g => odds ν (D.via g)) (funext fun x => ?_)))
  cases x <;> rfl

/-! ## Adaptive corruption -/
theorem guess_one (p : Tagged ι RO α) {n : ℕ} (hp : Law.Calls isTest p n) (e : ι) :
    (forged ν F (e ∈ ·.forged) p).toReal ≤ advantage F (.random ν) (guess F p e) + n / 2 ^ 256 := by
  rw [advantage_eq]
  have a : mean (unif Key) (fun κ => odds ν ((guess F p e).via (withKey F κ))) = forged ν F (e ∈ ·.forged) p := by
    rw [forged, mean_unif_update e]
    refine congrArg _ (funext fun κ => ?_)
    rw [guess, via_bind, via_sample, odds_sample]
    refine congrArg _ (funext fun k => ?_)
    rw [via_map, keeping_via, odds, odds, mean_lawWith_map, mean_lawWith_map,
      frozen _ _ (k' := update k e κ) _ e fun _ h => (update_of_ne h _ _).symm]
    congr 4
    funext e' u
    by_cases h : e' = e
    · subst h; simp [withKey]
    · simp [h]
  have b : odds (both ν fun _ => unif Key) (guess F p e) ≤ .ofReal (n / 2 ^ 256) := by
    rw [guess, odds_sample, ← guess_real]
    refine mean_le _ fun k _ => le_trans (le_of_eq ?_) (guess_le ν (fun _ u => u) (· = e) (fun _ _ _ _ a b c => by rw [a, b, c])
      (fun e' u => if e' = e then call (Sum.inr u) else pure (F (k e') u)) (fun _ _ h => if_pos h) (fun _ _ h => ⟨_, if_neg h⟩) k p hp
      ⟨[], [], []⟩ (fun _ _ => nofun) (fun _ => none) fun _ _ _ _ _ => rfl)
    rw [odds, mean_lawWith_map]; simp only [exists_eq_left]
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) b
  rw [← a]; linarith
theorem adaptive_tags (C : Finset ι) (p : Tagged ι RO α) {n : ℕ} (hp : Law.Calls isTest p n) :
    (forged ν F (fun b => ∃ e ∉ C, e ∈ b.forged) p).toReal ≤ ∑ e ∈ Cᶜ, (advantage F (.random ν) (guess F p e) + n / 2 ^ 256) := by
  refine le_trans ?_ (sum_le_sum fun e _ => guess_one ν F p hp e)
  rw [← ENNReal.toReal_sum fun e _ => forged_ne_top ν F _ p]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun e _ => forged_ne_top ν F _ p) ?_
  simp only [forged, odds, mean_lawWith_map, ← mean_sum]
  exact mean_mono _ fun k _ => mean_mono _ fun r _ => (ind_mono fun ⟨e, a, b⟩ => ⟨e, mem_compl.2 a, b⟩).trans (ind_exists_mem_le ..)

/-! ## Static corruption -/
variable (C : Finset ι) (p : Tagged ι RO α)
/-- Marks a call that shows a key outside C. -/
def showsOutside : O ⊕ Tagging ι → Bool | .inr (.shown e) => e ∉ C | _ => false
/-- The keys outside C with a place under n have given way to random functions. -/
def mix (n : ℕ) (k : ι → Key) (e : ι) (u : Input) : Prog (O ⊕ ι × Input) (Two RO fun _ => Key) Key :=
  if e ∉ C ∧ rank e < n then call (Sum.inr (e, u)) else pure (F (k e) u)
def mixed (n : ℕ) : ℝ≥0∞ := mean (unif (ι → Key)) fun k => odds (both ν fun _ => unif Key)
  ((fun r => ∃ e ∉ C, e ∈ r.2.forged) <$> p.serve (keeping (fun z => call (Sum.inl z)) (mix F C n k) k) ⟨[], [], []⟩)
theorem rank_inj {e e' : ι} (h : rank e = rank e') : e = e' := (Fintype.equivFin ι).injective (Fin.ext h)
theorem mixed_zero : mixed ν F C p 0 = forged ν F (fun b => ∃ e ∉ C, e ∈ b.forged) p := by
  refine congrArg _ (funext fun k => ?_)
  rw [← odds_aside]
  refine congrArg _ ?_
  have := keeps_left (fun _ : ι × Input => unif Key) ((fun r => ∃ e ∉ C, e ∈ r.2.forged) <$> p.serve (trueHost F k) ⟨[], [], []⟩) fun _ => none
  rw [via_map, keeping_via] at this
  refine (congrArg (Prod.fst <$> ·) (.trans ?_ this)).trans (by simp)
  congr 4
  funext e u; simp [mix]
theorem mixed_last {n : ℕ} (hp : Law.Calls isTest p n) : mixed ν F C p (Fintype.card ι) ≤ .ofReal (n / 2 ^ 256) := by
  rw [← guess_real]
  refine mean_le _ fun k _ => le_trans (le_of_eq ?_) (guess_le ν Prod.mk (· ∉ C) (fun _ _ _ _ _ _ c => c) (mix F C _ k)
    (fun e _ h => if_pos ⟨h, (Fintype.equivFin ι e).2⟩) (fun _ _ h => ⟨_, if_neg fun c => h c.1⟩) k p hp
    ⟨[], [], []⟩ (fun _ _ => nofun) (fun _ => none) fun _ _ _ _ _ => rfl)
  rw [odds, mean_lawWith_map]
theorem mixed_known {e : ι} (h : e ∈ C) : mixed ν F C p (rank e) = mixed ν F C p (rank e + 1) := by
  unfold mixed
  congr 1; funext k; congr 4; funext e' u
  refine if_congr (and_congr_right fun c => ?_) rfl rfl
  have : rank e' ≠ rank e := fun d => c (rank_inj d ▸ h)
  omega
theorem aside_via {Z : Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) (g : (x : Q) → Prog Q' R' (R x)) (q : Prog (Q ⊕ Z) (Two R V) α) :
    (aside μ q).via g = aside μ (q.via fun
      | .inl y => (g y).via fun z => call (R := Two R' V) (Sum.inl z) | .inr z => call (R := Two R' V) (Sum.inr z)) := by
  rw [aside, aside, via_map, via_serve, serve_via]
  congr 2; funext x T
  rcases x with y | z
  · rw [keeps_left, keeps, via_map, via_call]
  · rw [serve_call, keeps, keeps]; split <;> simp
variable {C p} in
theorem hybrid_step (hs : Law.Calls (showsOutside C) p 0) {e : ι} (h : e ∉ C) :
    advantage F (.random ν) (hybrid F C p e) = (mixed ν F C p (rank e)).toReal - (mixed ν F C p (rank e + 1)).toReal := by
  rw [advantage_eq]
  refine congrArg₂ (fun x y => ENNReal.toReal x - ENNReal.toReal y) ?_ ?_
  · rw [mixed, mean_unif_update e]
    refine congrArg _ (funext fun κ => ?_)
    rw [hybrid, aside_via, odds_aside, via_bind, via_sample, odds_sample]
    refine congrArg _ (funext fun k => ?_)
    rw [via_map, keeping_via]
    refine odds_same _ (.map (.trans (.of_eq ?_) (serve_off (h := keeping (fun z => call (Sum.inl z)) (mix F C (rank e) (update k e κ)) k)
      (fun x b c => ?_) hs _)) _)
    · congr 2
      funext e' u
      by_cases d : e' = e
      · subst d; simp [mix, withKey]
      · simp only [mix, if_neg d, update_of_ne d]; split_ifs <;> simp
    · rcases x with z | ⟨e', u⟩ | ⟨e', u, t⟩ | e'
      exacts [rfl, rfl, rfl, by rw [keeping, keeping, update_of_ne fun d => h (by simpa [showsOutside, d] using c)]]
  · rw [hybrid, odds_aside, odds_sample]
    refine congrArg _ (funext fun k => ?_)
    let g : (x : O ⊕ ι × Input) → Prog ((O ⊕ Input) ⊕ ι × Input) (Two (Two RO fun _ => Key) fun _ => Key) (Two RO (fun _ => Key) x)
      | .inl z => call (Sum.inl (Sum.inl z))
      | .inr y => if y.1 = e then call (Sum.inl (Sum.inr y.2)) else call (Sum.inr y)
    let abs (T : Tab (Two (Two RO fun _ : Input => Key) fun _ : ι × Input => Key)) : Tab (Two RO fun _ : ι × Input => Key)
      | .inl z => T (.inl (.inl z))
      | .inr y => if y.1 = e then T (.inl (.inr y.2)) else T (.inr y)
    have := mean_via (both (both ν fun _ => unif Key) fun _ => unif Key) (both ν fun _ => unif Key) g abs ?_
      ((fun r => ∃ e ∉ C, e ∈ r.2.forged) <$> p.serve (keeping (fun z => call (Sum.inl z)) (mix F C (rank e + 1) k) k) ⟨[], [], []⟩)
      (fun _ => none) ind
    · rw [show abs (fun _ => none) = fun _ => none from funext fun | .inl _ => rfl | .inr _ => ite_self _] at this
      refine .trans (congrArg (odds _) ?_) this
      rw [via_map, keeping_via]
      congr 3
      funext e' u
      by_cases d : e' = e
      · subst d; simp [mix, h, g]
      · have : rank e' ≠ rank e := fun c => d (rank_inj c)
        simp only [mix, if_neg d, show rank e' < rank e + 1 ↔ rank e' < rank e by omega]
        split_ifs <;> simp [g, d]
    · rintro (z | ⟨e', u⟩) T
      · rw [show g (.inl z) = call (Sum.inl (Sum.inl z)) from rfl, lawWith_call, ro_elim, ro_elim]
        refine ro_abs abs T _ _ _ fun w => funext fun | .inl y => ?_ | .inr y => ?_
        · by_cases c : y = z
          · subst c; simp [abs]
          · simp [abs, c, put_ne]
        · simp [abs, put_ne]
      · by_cases d : e' = e
        · subst d
          rw [show g (.inr (e', u)) = call (Sum.inl (Sum.inr u)) from if_pos rfl, lawWith_call, ro_elim, ro_elim,
            show abs T (.inr (e', u)) = T (.inl (.inr u)) from if_pos rfl]
          refine ro_abs abs T _ _ _ fun w => funext fun | .inl y => ?_ | .inr y => ?_
          · simp [abs, put_ne]
          · by_cases c : y = (e', u)
            · subst c; simp [abs]
            · rw [put_ne _ _ (by simpa using c)]
              simp only [abs]; split_ifs with c'
              · exact put_ne _ _ fun c'' => c (Prod.ext c' (by simpa using c''))
              · exact put_ne _ _ (by simp)
        · rw [show g (.inr (e', u)) = call (Sum.inr (e', u)) from if_neg d, lawWith_call, ro_elim, ro_elim,
            show abs T (.inr (e', u)) = T (.inr (e', u)) from if_neg d]
          refine ro_abs abs T _ _ _ fun w => funext fun | .inl y => ?_ | .inr y => ?_
          · simp [abs, put_ne]
          · by_cases c : y = (e', u)
            · subst c; simp [abs, d]
            · rw [put_ne _ _ (by simpa using c)]
              simp only [abs]; split_ifs with c'
              · exact put_ne _ _ (by simp)
              · exact put_ne _ _ (by simpa using c)
variable {C p} in
theorem static_tags (hs : Law.Calls (showsOutside C) p 0) {n : ℕ} (hp : Law.Calls isTest p n) :
    (forged ν F (fun b => ∃ e ∉ C, e ∈ b.forged) p).toReal ≤ ∑ e ∈ Cᶜ, advantage F (.random ν) (hybrid F C p e) + n / 2 ^ 256 := by
  let H (n : ℕ) := (mixed ν F C p n).toReal
  have a : ∑ e ∈ Cᶜ, advantage F (.random ν) (hybrid F C p e) = ∑ e : ι, (H (rank e) - H (rank e + 1)) := by
    rw [← sum_add_sum_compl C, sum_eq_zero (s := C) (f := fun e => H (rank e) - H (rank e + 1)) fun e h => by
      simp only [H, ← mixed_known ν F C p h, sub_self], zero_add]
    exact sum_congr rfl fun e h => hybrid_step ν F hs (mem_compl.1 h)
  have b : ∑ e : ι, (H (rank e) - H (rank e + 1)) = H 0 - H (Fintype.card ι) := by
    rw [← sum_range_sub' H, ← Fin.sum_univ_eq_sum_range fun i => H i - H (i + 1)]
    exact (Fintype.equivFin ι).sum_comp fun i : Fin (Fintype.card ι) => H i - H (i + 1)
  have c := ENNReal.toReal_le_of_le_ofReal (by positivity) (mixed_last ν F C p hp)
  rw [a, b, ← mixed_zero]; simp only [H]; linarith
end WiderHalves
