import Common.Tools.OracleTable
/-! # Counts of calls, private oracles, growing tables and the birthday bound -/
noncomputable section
namespace WiderHalves
open Classical Finset Function Common
open scoped ENNReal
variable {Q Q' Z Z' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {o : Q → Bool} {o' : Q' → Bool}

/-! ## Counts along paths that can occur -/
theorem law_mono {p : Prog Q R α} {a b : ℕ} (h : Law.Calls o p a) (l : a ≤ b) : Law.Calls o p b := by
  induction p generalizing a b with
  | ret _ => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem law_bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : Law.Calls o p a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact law_mono (hf x) (Nat.le_add_left ..)
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right ..), fun r => law_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
theorem law_map {p : Prog Q R α} {f : α → β} {a : ℕ} : Law.Calls o (f <$> p) a ↔ Law.Calls o p a := by
  induction p generalizing a with
  | ret x => exact Iff.rfl
  | draw q k ih => exact forall₂_congr fun x _ => ih x
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem law_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k m : ℕ} (hh : ∀ x s, (h x s).Calls o' (k * (o x).toNat))
    {p : Prog Q R α} (hp : Law.Calls o p m) (s : σ) : Law.Calls o' (p.serve h s) (k * m) := by
  induction p generalizing m s with
  | ret x => trivial
  | draw q f ih => exact fun x hx => ih x (hp x hx) s
  | ask x f ih =>
    refine law_mono (law_bind (hh x s).law fun r => ih r.1 (hp.2 r.1) r.2) ?_
    rw [← mul_add, Nat.add_sub_cancel' hp.1]
/-- Hosts that differ only at calls that the program never makes. -/
theorem serve_off {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, o x = false → h x s = h' x s) {p : Prog Q R α}
    (hp : Law.Calls o p 0) (s : σ) : (p.serve h s).Same (p.serve h' s) := by
  induction p generalizing s with
  | ret x => rfl
  | draw q f ih => exact Prog.Same.sample_right q fun x hx => ih x (hp x hx) s
  | ask x f ih =>
    have ho : o x = false := by have := hp.1; cases h : o x <;> simp_all
    change (h x s >>= _).Same (h' x s >>= _)
    rw [e x s ho]
    exact .right _ fun r => ih r.1 (by simpa using hp.2 r.1) r.2
/-- The count of a family of programs is the sum of their counts. -/
theorem calls_each {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → ℕ} (hf : ∀ i, (f i).Calls o (a i)) :
    (each n f).Calls o (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [each_succ, Fin.sum_univ_succ]
    exact (hf 0).bind fun x => ((ih fun i => hf i.succ).bind fun v => .pure _ 0)

/-! ## Random oracles, and private ones beside them -/
/-- The chance of a true result under random oracles. -/
def odds (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) : ℝ≥0∞ := mean (lawWith (ro ν) p fun _ => none) fun r => ind r.1
theorem pr_random (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) : (Env.random ν).Pr p = (odds ν p).toReal := by
  rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure _ _)
theorem odds_ne_top (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) : odds ν p ≠ ⊤ := mean_ind_ne_top _ _
theorem odds_same (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Prop} (e : p.Same p') : odds ν p = odds ν p' := by
  rw [odds, e, odds]
theorem odds_sample (ν : (z : Z) → PMF (V z)) (l : PMF α) (f : α → Prog Z V Prop) :
    odds ν (sample l >>= f) = mean l fun a => odds ν (f a) := mean_lawWith_sample_seq _ _ _ _ _
/-- Both families as random oracles. -/
def both (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z) | .inl z => ν z | .inr z => ν' z
/-- Calls under other names, where the tables are related by abs. -/
theorem mean_via (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (g : (x : Z') → Prog Z V (V' x)) (abs : Tab V → Tab V')
    (e : ∀ x T, (lawWith (ro ν) (g x) T).map (fun r => (r.1, abs r.2)) = ro ν' x (abs T)) (p : Prog Z' V' α) (T : Tab V)
    (φ : α → ℝ≥0∞) : mean (lawWith (ro ν) (p.via g) T) (fun r => φ r.1) = mean (lawWith (ro ν') p (abs T)) fun r => φ r.1 := by
  rw [lawWith_via, ← lawWith_abs abs e, mean_map]
/-- One read of a table, seen through abs. -/
theorem ro_abs {W : Type} {μ : PMF W} {σ τ : Type} (abs : σ → τ) (s : σ) (v : Option W) (put : W → σ) (put' : W → τ)
    (h : ∀ w, abs (put w) = put' w) :
    (v.elim (μ.map fun w => (w, put w)) fun w => PMF.pure (w, s)).map (fun r => (r.1, abs r.2)) =
      v.elim (μ.map fun w => (w, put' w)) fun w => PMF.pure (w, abs s) := by
  cases v with
  | none => simp only [Option.elim, PMF.map_comp, ← h]; rfl
  | some w => exact PMF.pure_map _ _
/-- The table with one more value. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
@[simp] theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z y : Z} (v : V z) (h : y ≠ z) : put T z v y = T y := update_of_ne h ..
theorem ro_elim (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = (T z).elim ((ν z).map fun v => (v, put T z v)) fun v => PMF.pure (v, T) := by
  cases h : T z with
  | none => exact ro_none ν h
  | some v => exact ro_some ν h
theorem ro_new (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} (h : T z = none) : ro ν z T = (ν z).map fun v => (v, put T z v) := ro_none ν h
theorem ro_other (ν : (z : Z) → PMF (V z)) {z y : Z} {T : Tab V} {r} (h : r ∈ (ro ν z T).support) (ne : y ≠ z) : r.2 y = T y := by
  rw [(mem_ro ν h).1, update_of_ne ne]
/-- A value may be drawn before the run, for a test that does not read the table. -/
theorem early (ν : (z : Z) → PMF (V z)) (z : Z) (p : Prog Z V α) (T : Tab V) (h : T z = none) (φ : α → ℝ≥0∞) :
    mean (ν z) (fun v => mean (lawWith (ro ν) p (put T z v)) fun r => φ r.1) = mean (lawWith (ro ν) p T) fun r => φ r.1 :=
  (ro_early ν z p T h (φ := fun r => φ r.1) fun _ _ _ => rfl).symm
def beside (T : Tab V) (T' : Tab V') : Tab (Two V V') | .inl z => T z | .inr z => T' z
theorem odds_aside (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') Prop) :
    odds ν (aside ν' p) = odds (both ν ν') p := by
  suffices e : ∀ x u, (under (ro ν) (keeps ν') x u).map (fun r => (r.1, beside r.2.2 r.2.1)) = ro (both ν ν') x (beside u.2 u.1) by
    rw [odds, aside, mean_lawWith_map, mean_lawWith_serve, odds,
      show (fun _ => none : Tab (Two V V')) = beside (fun _ => none) fun _ => none from funext fun | .inl _ => rfl | .inr _ => rfl,
      ← lawWith_abs (fun u : Tab V' × Tab V => beside u.2 u.1) e p (fun _ => none, fun _ => none), mean_map]
  rintro (z | z) ⟨T', T⟩
  · rw [under, keeps, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp, ro_elim, ro_elim]
    cases h : T z with
    | some v => simp only [beside, h, Option.elim, PMF.pure_map]; rfl
    | none =>
      simp only [beside, h, Option.elim, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
      rcases y with y | y
      · by_cases e : y = z
        · subst e; simp [beside]
        · simp [beside, put_ne _ _ e, put_ne _ _ (show (Sum.inl y : Z ⊕ Z') ≠ .inl z from fun c => e (Sum.inl.inj c))]
      · simp [beside, put_ne]
  · rw [under, keeps, ro_elim]
    cases h : T' z with
    | some v => simp only [beside, h, Option.elim, lawWith_pure, PMF.pure_map]
    | none =>
      simp only [beside, h, Option.elim, lawWith_map, lawWith_sample, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
      rcases y with y | y
      · simp [beside, put_ne]
      · by_cases e : y = z
        · subst e; simp [beside]
        · simp [beside, update_of_ne e, put_ne _ _ (show (Sum.inr y : Z ⊕ Z') ≠ .inr z from fun c => e (Sum.inr.inj c))]
/-- Code that calls the first family alone leaves the private table as it is. -/
theorem keeps_left (ν' : (z : Z') → PMF (V' z)) (p : Prog Z V α) (T : Tab V') :
    (p.via fun z => call (R := Two V V') (Sum.inl z)).serve (keeps ν') T = (·, T) <$> p := by
  rw [serve_via]
  exact (serve_still call p T).trans (by rw [via_self])

/-! ## Tables grow -/
/-- Each value of T stands in T'. -/
def Grown (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grown.refl (T : Tab V) : Grown T T := fun _ _ h => h
theorem Grown.trans {T T' T'' : Tab V} (a : Grown T T') (b : Grown T' T'') : Grown T T'' := fun z v h => b z v (a z v h)
theorem ro_grown (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} {r} (h : r ∈ (ro ν z T).support) : Grown T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨a, b⟩ := mem_ro ν h
  refine ⟨fun y v e => ?_, by rw [a, update_self]⟩
  by_cases c : y = z
  · subst c; rw [a, update_self, b v e]
  · rw [a, update_of_ne c, e]
theorem run_grown (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) p T).support, Grown T r.2 :=
  lawWith_inv (h := ro ν) (Inv := Grown T) (fun _ _ h _ hr => h.trans (ro_grown ν hr).1) p (.refl T)

/-! ## The birthday bound -/
section
variable {Y : Type} (ν : (z : Z) → PMF (V z)) (mk : (z : Z) → V z → Option Y)
/-- No two points of the table have one mark. -/
def Sep (T : Tab V) : Prop := ∀ z z' v v', T z = some v → T z' = some v' → ∀ d ∈ mk z v, d ∈ mk z' v' → z = z'
theorem birthday {γ : ℝ≥0∞} (hγ : ∀ z d, mean (ν z) (fun v => ind (d ∈ mk z v)) ≤ γ)
    (p : Prog Z V α) {n : ℕ} (hp : Law.Calls (fun _ => true) p n) (T : Tab V) (L : Finset Z) (hL : ∀ z v, T z = some v → z ∈ L)
    (hT : Sep mk T) : mean (lawWith (ro ν) p T) (fun r => ind (¬ Sep mk r.2)) ≤ (∑ k ∈ range n, (#L + k) : ℕ) * γ := by
  induction p generalizing n T L with
  | ret a => rw [lawWith, mean_pure, ind_neg (not_not.2 hT)]; exact zero_le
  | draw q k ih => rw [lawWith, mean_bind]; exact mean_le _ fun b hb => ih b (hp b hb) T L hL hT
  | ask z k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hp.1).symm⟩
    have hk (v) : Law.Calls (fun _ => true) (k v) n := hp.2 v
    rw [lawWith, mean_bind]
    cases h : T z with
    | some v =>
      rw [ro_some ν h, mean_pure]
      refine (ih v (hk v) T L hL hT).trans ?_
      gcongr; omega
    | none =>
      rw [ro_none ν h, mean_map]
      have sep (v) (new : ∀ z' v' d, T z' = some v' → d ∈ mk z' v' → d ∉ mk z v) : Sep mk (update T z (some v)) := by
        intro x x' w w' a a' d m m'
        by_cases e : x = z <;> by_cases e' : x' = z
        · rw [e, e']
        · subst e; rw [update_self] at a; rw [update_of_ne e'] at a'; cases a; exact (new _ _ d a' m' m).elim
        · subst e'; rw [update_self] at a'; rw [update_of_ne e] at a; cases a'; exact (new _ _ d a m m').elim
        · rw [update_of_ne e] at a; rw [update_of_ne e'] at a'; exact hT _ _ _ _ a a' d m m'
      refine (mean_le_add_bad (ν z) (B := fun v => ∃ x ∈ L, ∃ w d, T x = some w ∧ d ∈ mk x w ∧ d ∈ mk z v)
        (g' := fun _ => (∑ k ∈ range n, (#L + 1 + k) : ℕ) * γ) (fun _ => mean_ind_le_one ..) fun v _ nb => ?_).trans ?_
      · refine (ih v (hk v) _ (insert z L) (fun x w a => ?_) (sep v fun x w d a m m' => nb ⟨x, hL _ _ a, w, d, a, m, m'⟩)).trans ?_
        · by_cases e : x = z
          · exact e ▸ mem_insert_self ..
          · rw [update_of_ne e] at a; exact mem_insert_of_mem (hL _ _ a)
        · gcongr; exact card_insert_le ..
      · have s : ∑ k ∈ range (n + 1), (#L + k) = #L + ∑ k ∈ range n, (#L + 1 + k) := by
          rw [sum_range_succ', add_comm]; exact congrArg₂ _ rfl (sum_congr rfl fun k _ => by omega)
        rw [mean_const, s, Nat.cast_add, add_mul, add_comm]
        refine add_le_add ((mean_ind_exists_le ..).trans ((sum_le_sum (g := fun _ => γ) fun x _ => ?_).trans (by simp))) le_rfl
        cases a : T x with
        | none => simp
        | some w =>
          cases m : mk x w with
          | none => simp [m]
          | some d => exact le_trans (mean_ind_mono _ fun v _ ⟨_, _, e, u, u'⟩ => by cases e; rw [m] at u; cases u; exact u') (hγ z d)
/-- With n calls, two points have one mark of 64 bytes with a chance of at most n² / 2^513. -/
theorem birthday_real (hγ : ∀ z d, mean (ν z) (fun v => ind (d ∈ mk z v)) ≤ 1 / 2 ^ 512) (p : Prog Z V α) {n : ℕ}
    (hp : Law.Calls (fun _ => true) p n) :
    mean (lawWith (ro ν) p fun _ => none) (fun r => ind (¬ Sep mk r.2)) ≤ .ofReal ((n : ℝ) ^ 2 / 2 ^ 513) := by
  refine (birthday ν mk hγ p hp (fun _ => none) ∅ nofun nofun).trans ?_
  have e : (∑ k ∈ range n, (#(∅ : Finset Z) + k)) * 2 ≤ n ^ 2 := by
    simp only [card_empty, zero_add, sum_range_id_mul_two, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  generalize ∑ k ∈ range n, (#(∅ : Finset Z) + k) = s at e
  have e' : (s : ℝ) * 2 ≤ n ^ 2 := by exact_mod_cast e
  rw [show (s : ℝ≥0∞) * (1 / 2 ^ 512) = .ofReal (s / 2 ^ 512) by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, mul_one_div]]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' _ _, ← div_div]
  gcongr; linarith
end

/-- Two hosts that give the same answers from related states, over one host below. -/
theorem simulates {υ : Type} {g : (y : Q') → υ → PMF (R' y × υ)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {Rel : σ → τ → Prop} (step : ∀ x s t u, Rel s t →
      Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ Rel r.1.2 r'.1.2) 1 0 (lawWith g (h x s) u) (lawWith g (h' x t) u))
    (p : Prog Q R α) {s : σ} {t : τ} (e : Rel s t) (u : υ) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ Rel r.1.2 r'.1.2) 1 0 (lawWith g (p.serve h s) u) (lawWith g (p.serve h' t) u) := by
  induction p generalizing s t u with
  | ret a => exact .pure ⟨rfl, rfl, e⟩
  | draw q k ih =>
    refine ((Coupled.refl q).bind fun a b c => ?_).mono (fun _ _ => id) (le_of_eq (one_mul 1)) (le_of_eq (zero_add 0))
    subst c; exact ih a e u
  | ask x k ih =>
    rw [Prog.serve, Prog.serve, lawWith_bind, lawWith_bind]
    refine ((step x s t u e).bind fun r r' ⟨a, b, c⟩ => ?_).mono (fun _ _ => id) (le_of_eq (one_mul 1)) (le_of_eq (zero_add 0))
    rw [← a, ← b]; exact ih _ c _

/-! ## What holds after a run -/
/-- Each result of p from the state s, with the last state, meets P. -/
def Post (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop :=
  ∀ r ∈ (lawWith h p s).support, P r.1 r.2
namespace Post
variable {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {s : σ} {P P' : α → σ → Prop}
theorem pure {a : α} (H : P a s) : Post h (Pure.pure a) s P := fun _ hr => by rw [mem_lawWith_pure.1 hr]; exact H
theorem mono (H : Post h p s P) (i : ∀ a t, P a t → P' a t) : Post h p s P' := fun r hr => i _ _ (H r hr)
theorem and (H : Post h p s P) (H' : Post h p s P') : Post h p s fun a t => P a t ∧ P' a t := fun r hr => ⟨H r hr, H' r hr⟩
theorem bind {f : α → Prog Q R β} {U : β → σ → Prop} (H : Post h p s P) (H' : ∀ a t, P a t → Post h (f a) t U) :
    Post h (p >>= f) s U := fun r hr => let ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr; H' _ _ (H x hx) r hr
theorem map {f : α → β} {U : β → σ → Prop} (H : Post h p s fun a t => U (f a) t) : Post h (f <$> p) s U := fun r hr => by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr; exact H x hx
theorem call {x : Q} {U : R x → σ → Prop} (H : ∀ r ∈ (h x s).support, U r.1 r.2) : Post h (Common.call x) s U := by
  rw [Post, lawWith_call]; exact H
/-- A family of programs that each keep an order and leave a fact that the order keeps. -/
theorem each {Le : σ → σ → Prop} (refl : ∀ s, Le s s) (trans : ∀ {s t u}, Le s t → Le t u → Le s u) {n : ℕ}
    {f : Fin n → Prog Q R α} {U : Fin n → α → σ → Prop} (stay : ∀ i a t t', U i a t → Le t t' → U i a t')
    (step : ∀ i t, Le s t → Post h (f i) t fun a t' => Le t t' ∧ U i a t') :
    Post h (Common.each n f) s fun v t => Le s t ∧ ∀ i, U i (v i) t := by
  induction n generalizing s with
  | zero => exact .pure ⟨refl s, fun i => i.elim0⟩
  | succ n ih =>
    rw [each_succ]
    refine (step 0 s (refl s)).bind fun a t ⟨l, u⟩ => (ih (U := fun i => U i.succ) (fun i => stay i.succ)
      fun i t' l' => step i.succ t' (trans l l')).bind fun v t' ⟨l', u'⟩ => .pure ⟨trans l l', fun i => ?_⟩
    cases i using Fin.cases
    exacts [stay 0 a t t' u l', u' _]
end Post
end WiderHalves
