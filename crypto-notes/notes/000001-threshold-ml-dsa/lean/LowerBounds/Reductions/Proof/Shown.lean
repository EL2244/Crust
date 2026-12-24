import Common.Tools.Law
import Common.Tools.Calls
import LowerBounds.Reductions.Statement.Shown
/-! # The meta-reduction -/
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Function
open scoped ENNReal
variable {PK SK Sig Msg Rep View Coins α β γ σ Q : Type} {R : Q → Type}

theorem chance_eq (p : PMF α) (E : α → Prop) : chance p E = mean p fun a => ind (E a) := (mean_ind p E).symm

theorem leaves_bind {P : β → Prop} {P' : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P' p)
    (hf : ∀ a, P' a → Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact ih
theorem noDraw_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp r)

/-- The coin as a distribution. -/
def draw (ν : PMF Coins) (c : ℕ) (v : View) (T : Table View Coins) : PMF (Coins × Table View Coins) :=
  match T (c, v) with
  | some g => .pure (g, T)
  | none => ν.map fun g => (g, update T (c, v) (some g))

theorem mean_coin (h : (m : Bytes) → σ → PMF (Option Sig × σ)) (ν : PMF Coins) (c : ℕ) (p : Prog View (fun _ => Coins) α)
    (T : Table View Coins) (s : σ) (φ : (α × Table View Coins) × σ → ℝ≥0∞) :
    mean (lawWith h (p.serve (coin ν c) T) s) φ = mean (lawWith (draw ν c) p T) fun r => φ (r, s) := by
  induction p generalizing T with
  | ret a => exact (mean_pure _ _).trans (mean_pure (a, T) fun r => φ (r, s)).symm
  | draw d k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b T).trans (mean_bind ..).symm)
  | ask v k ih =>
    show mean (lawWith h (coin ν c v T >>= fun r => (k r.1).serve (coin ν c) r.2) s) φ =
      mean ((draw ν c v T).bind fun r => lawWith (draw ν c) (k r.1) r.2) _
    rw [mean_lawWith_seq, mean_bind]
    unfold coin draw
    cases T (c, v) with
    | some g => simp only [lawWith_pure, mean_pure]; exact ih g T
    | none => simp only [mean_lawWith_sample_seq, lawWith_pure, mean_pure, mean_map]; exact mean_congr _ fun g _ => ih g _

section Steps
variable (S : Signer PK SK Sig) (ν : PMF Coins) (pk : PK) (sk : SK)
abbrev Code (Sig Msg Rep : Type) := Prog (Call (Transcript Msg Rep)) (Answer Sig Msg Rep) (Bytes × Sig)
/-- The rest of a run with the adversary `A`. -/
def runA (A : Adversary PK Sig Msg Rep Coins) (p : Code Sig Msg Rep) (T : Table (Transcript Msg Rep) Coins) (log : Log Sig) :=
  lawWith (S.oracle sk) (p.serve (A.host ν pk) T) log
/-- The rest of a run of the meta-reduction. -/
def runW (W : Watcher PK Sig Msg Rep Coins) (p : Code Sig Msg Rep) (u : Kept Sig Msg Rep Coins) (log : Log Sig) :=
  lawWith (S.oracle sk) (p.serve (W.host ν pk) u) log
variable (A : Adversary PK Sig Msg Rep Coins) (W : Watcher PK Sig Msg Rep Coins) (T : Table (Transcript Msg Rep) Coins)
  (log : Log Sig)

theorem runA_draw (d : PMF γ) (k : γ → Code Sig Msg Rep) (φ) :
    mean (runA S ν pk sk A (.draw d k) T log) φ = mean d fun b => mean (runA S ν pk sk A (k b) T log) φ := mean_bind ..
theorem runW_draw (d : PMF γ) (k : γ → Code Sig Msg Rep) (u φ) :
    mean (runW S ν pk sk W (.draw d k) u log) φ = mean d fun b => mean (runW S ν pk sk W (k b) u log) φ := mean_bind ..
theorem runA_sign (m : Bytes) (k : Option Sig → Code Sig Msg Rep) (φ) :
    mean (runA S ν pk sk A (.ask (.inl m) k) T log) φ =
      mean (S.sign sk m) fun s => mean (runA S ν pk sk A (k s) T ((m, s) :: log)) φ :=
  (mean_bind ..).trans (mean_map ..)
theorem runW_sign (m : Bytes) (k : Option Sig → Code Sig Msg Rep) (φ) :
    mean (runW S ν pk sk W (.ask (.inl m) k) (none, T) log) φ =
      mean (S.sign sk m) fun s => mean (runW S ν pk sk W (k s) (none, T) ((m, s) :: log)) φ :=
  (mean_bind ..).trans (mean_map ..)
theorem runA_move (c v) (k : Move Msg Sig → Code Sig Msg Rep) (φ) :
    mean (runA S ν pk sk A (.ask (.inr (c, v)) k) T log) φ =
      mean (lawWith (draw ν c) (A pk v) T) fun r => mean (runA S ν pk sk A (k r.1) r.2 log) φ :=
  (mean_lawWith_seq (S.oracle sk) φ ((A pk v).serve (coin ν c) T) _ log).trans (mean_coin ..)
theorem runW_move (c v) (k : Move Msg Sig → Code Sig Msg Rep) (φ) :
    mean (runW S ν pk sk W (.ask (.inr (c, v)) k) (none, T) log) φ =
      mean (lawWith (draw ν c) (W.look pk v) T) fun r => mean (runW S ν pk sk W (k r.1) (r.1.getRight?, r.2) log) φ := by
  refine (mean_lawWith_seq (S.oracle sk) φ (W.host ν pk (.inr (c, v)) (none, T)) _ log).trans ?_
  exact (mean_lawWith_seq _ _ _ _ _).trans ((mean_coin ..).trans (mean_congr _ fun r _ => mean_pure _ _))

/-- After a find the pair and the log stay as they are. -/
theorem stopped (p : Code Sig Msg Rep) (f : Bytes × Sig) :
    ∀ r ∈ (runW S ν pk sk W p (some f, T) log).support, r.1.2.1 = some f ∧ r.2 = log :=
  lawWith_serve_inv (Inv := fun (u : Kept Sig Msg Rep Coins) l => u.1 = some f ∧ l = log) (fun x ⟨_, T⟩ l ⟨h, h'⟩ r hr => by
    cases h; cases x <;> (rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, h'⟩)) p ⟨rfl, rfl⟩
end Steps

variable (W : Watcher PK Sig Msg Rep Coins)
theorem look_only {E : PK → Bytes → Sig → Prop} (h : W.Only E) (pk v) :
    Leaves (fun mv => ∀ f, mv = .inr f → E pk f.1 f.2) (W.look pk v) :=
  leaves_bind (h pk v) fun o ho => by
    cases o with
    | some f => exact fun f' e => ho f' (by cases e; rfl)
    | none => exact leaves_bind (leaves_true _) fun x _ f e => nomatch e

theorem forcing_fixed (forge) (h : W.test.Fixed) (h' : W.follow.Fixed) : (W.forcing forge).Fixed := fun pk v =>
  noDraw_bind (noDraw_bind (h pk v) fun o => by
    cases o with
    | some f => trivial
    | none => exact noDraw_bind (h' pk v) fun _ => trivial) fun mv => by cases mv <;> trivial

/-- Up to the first find the two runs agree. At a find the meta-reduction wins or holds an answer of the signer. -/
theorem simulate (S : Signer PK SK Sig) (V : PK → Bytes → Sig → Prop) (ν : PMF Coins) (pk : PK) (sk : SK) (rest)
    (hV : ∀ pk m s, S.valid pk m s → V pk m s) (hW : W.Only V) (p : Code Sig Msg Rep) (T log) :
    mean (runA S ν pk sk (W.andThen rest) p T log) (fun r => ind (S.valid pk r.1.1.1 r.1.1.2 ∧ (r.1.1.1, some r.1.1.2) ∉ r.2)) ≤
      mean (runW S ν pk sk W p (none, T) log) fun r =>
        ind (V pk (r.1.2.1.getD r.1.1).1 (r.1.2.1.getD r.1.1).2 ∧ ((r.1.2.1.getD r.1.1).1, some (r.1.2.1.getD r.1.1).2) ∉ r.2) +
          ind (∃ f, r.1.2.1 = some f ∧ (f.1, some f.2) ∈ r.2) := by
  induction p generalizing T log with
  | ret a =>
    refine (mean_pure _ _).trans_le (le_trans ?_ (Eq.ge (mean_pure _ _)))
    exact le_add_right (ind_mono fun h => ⟨hV _ _ _ h.1, h.2⟩)
  | draw d k ih => rw [runA_draw, runW_draw]; exact mean_mono _ fun b _ => ih b T log
  | ask x k ih =>
    rcases x with m | ⟨c, v⟩
    · rw [runA_sign, runW_sign]; exact mean_mono _ fun s _ => ih s T _
    · rw [runA_move, runW_move, Watcher.andThen, mean_lawWith_seq]
      refine mean_mono _ fun ⟨mv, T'⟩ hr => ?_
      cases mv with
      | inl x => exact (mean_pure _ _).trans_le (ih _ T' log)
      | inr f =>
        refine (mean_le_one _ fun _ => mean_ind_le_one _ _).trans (le_mean _ fun r hr' => ?_)
        obtain ⟨e, e'⟩ := stopped S ν pk sk W T' log _ f r hr'
        rw [e, e']
        by_cases hf : (f.1, some f.2) ∈ log
        · exact le_add_left (ind_pos ⟨f, rfl, hf⟩).ge
        · exact le_add_right (ind_pos ⟨lawWith_leaves (look_only W hW pk v) T _ hr f rfl, hf⟩).ge

omit W in
theorem simulation : Simulation := fun _ _ _ _ _ _ S V ν R W rest hV hW => by
  simp only [Signer.strong, Watcher.given, chance_eq, Signer.run, mean_bind, mean_map, Reduction.using, Watcher.forger,
    mean_lawWith_map, ← mean_add]
  exact mean_mono _ fun k _ => simulate W S V ν k.1 k.2 rest hV hW (R k.1) _ _

/-- If each message has a valid signature, a search finds one on a message that was not requested. -/
theorem exists_forge [Nonempty Sig] (P : Protocol PK Msg Rep) (S : Signer PK SK Sig)
    (h : ∀ k ∈ P.setup.support, ∀ m, ∃ s, S.valid k.1 m s) : ∃ forge, Forges P S forge := by
  refine ⟨fun pk v => epsilon fun g : Bytes × Sig => S.valid pk g.1 g.2 ∧ ∀ e ∈ v, P.request e.1 ≠ some g.1,
    fun k hk v => epsilon_spec (p := fun g : Bytes × Sig => S.valid k.1 g.1 g.2 ∧ ∀ e ∈ v, P.request e.1 ≠ some g.1) ?_⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (v.filterMap fun e => P.request e.1).toFinset
  obtain ⟨s, hs⟩ := h k hk m
  exact ⟨(m, s), hs, fun e he e' => hm (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨e, he, e'⟩))⟩

theorem play_le (P : Protocol PK Msg Rep) (S : Signer PK SK Sig) {pk : PK} {forge : PK → _ → Bytes × Sig}
    (h : ∀ v, S.valid pk (forge pk v).1 (forge pk v).2 ∧ ∀ e ∈ v, P.request e.1 ≠ some (forge pk v).1)
    (g : Transcript Msg Rep → σ → PMF (Coins × σ)) (n v st T) :
    mean (lawWith g (P.play (W.look pk) (fun _ _ => True) n v st) T) (fun a => ind a.1) ≤
      mean (lawWith g (P.play (W.forcing forge pk)
        (fun f v => S.valid pk f.1 f.2 ∧ ∀ e ∈ v, P.request e.1 ≠ some f.1) n v st) T) fun a => ind a.1 := by
  induction n generalizing v st T with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [Protocol.play, Watcher.forcing, Watcher.andThen, mean_lawWith_seq]
    refine mean_mono _ fun ⟨mv, T'⟩ _ => ?_
    cases mv with
    | inl x => simp only [lawWith_pure, mean_pure, mean_lawWith_sample_seq]; exact mean_mono _ fun r _ => ih _ _ _
    | inr f =>
      simp only [lawWith_pure, mean_pure]
      exact ind_mono fun _ => h v

theorem finds_le (P : Protocol PK Msg Rep) (S : Signer PK SK Sig) (ν : PMF Coins) (n : ℕ) {forge} (h : Forges P S forge) :
    W.finds P ν n ≤ P.forges S ν n (W.forcing forge) := by
  simp only [Watcher.finds, Protocol.forges, Protocol.chance, chance_eq, mean_bind, lazy_eq_lawWith, mean_map]
  exact mean_mono _ fun k hk => play_le W P S (h k hk) _ n _ _ _

theorem shownSignatures : ShownSignatures := fun _ _ _ _ _ _ P S V ν n φ _ R W _ hR hS h1 h2 hV hW =>
  (finds_le W P S ν n hS).trans ((hR _ (forcing_fixed W _ h1 h2)).trans
    (add_le_add_left (φ.mono (simulation _ _ _ _ _ _ S V ν R W _ hV hW)) _))

theorem rare_run (S : Signer PK SK Sig) (E : PK → Bytes → Sig → Prop) (ν : PMF Coins) (pk : PK) (sk : SK) {ε : ℝ≥0∞}
    (hW : W.Only E) (hε : ∀ m, mean (S.sign sk m) (fun o => ind (∃ s, o = some s ∧ E pk m s)) ≤ ε) (p : Code Sig Msg Rep)
    (Q : ℕ) (hp : p.Calls Sum.isLeft Q) (T log) :
    mean (runW S ν pk sk W p (none, T) log) (fun r => ind (∃ f, r.1.2.1 = some f ∧ (f.1, some f.2) ∈ r.2)) ≤
      ind (∃ m s, (m, some s) ∈ log ∧ E pk m s) + Q * ε := by
  induction p generalizing Q T log with
  | ret a => exact (mean_pure _ _).trans_le ((ind_neg (by simp)).trans_le zero_le)
  | draw d k ih => rw [runW_draw]; exact mean_le _ fun b _ => ih b Q (hp b) T log
  | ask x k ih =>
    rcases x with m | ⟨c, v⟩
    · obtain ⟨Q, rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by have : 1 ≤ Q := hp.1; omega⟩
      rw [runW_sign]
      refine (mean_mono _ fun s _ => ih s Q (hp.2 s) T _).trans ?_
      rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm (Q * ε), ← add_assoc]
      gcongr
      refine le_trans (mean_mono _ fun o _ => (ind_mono ?_).trans (ind_or_le _ (∃ s, o = some s ∧ E pk m s)))
        (by rw [mean_add, mean_const]; gcongr; exact hε m)
      rintro ⟨m', s, hm, hE⟩
      rcases List.mem_cons.1 hm with e | e
      · cases e; exact .inr ⟨s, rfl, hE⟩
      · exact .inl ⟨m', s, e, hE⟩
    · rw [runW_move]
      refine mean_le _ fun ⟨mv, T'⟩ hr => ?_
      cases mv with
      | inl x => exact ih _ Q (hp.2 _) T' log
      | inr f =>
        refine mean_le _ fun r hr' => le_add_right (ind_mono ?_)
        obtain ⟨e, e'⟩ := stopped S ν pk sk W T' log _ f r hr'
        rintro ⟨f', h1, h2⟩
        rw [e] at h1; cases h1
        exact ⟨_, _, e' ▸ h2, lawWith_leaves (look_only W hW pk v) T _ hr f rfl⟩

theorem never (S : Signer PK SK Sig) (E : PK → Bytes → Sig → Prop) (ν : PMF Coins) (pk : PK) (sk : SK) (hW : W.Only E)
    (hE : ∀ m, mean (S.sign sk m) (fun o => ind (∃ s, o = some s ∧ E pk m s)) = 0) (p : Code Sig Msg Rep) (T log) :
    mean (runW S ν pk sk W p (none, T) log) (fun r => ind (∃ f, r.1.2.1 = some f ∧ (f.1, some f.2) ∈ r.2)) ≤
      ind (∃ m s, (m, some s) ∈ log ∧ E pk m s) := by
  induction p generalizing T log with
  | ret a => exact (mean_pure _ _).trans_le ((ind_neg (by simp)).trans_le zero_le)
  | draw d k ih => rw [runW_draw]; exact mean_le _ fun b _ => ih b T log
  | ask x k ih =>
    rcases x with m | ⟨c, v⟩
    · rw [runW_sign]
      refine mean_le _ fun o ho => (ih o T _).trans (ind_mono ?_)
      rintro ⟨m', s, hm, h⟩
      rcases List.mem_cons.1 hm with e | e
      · cases e; exact absurd ⟨s, rfl, h⟩ ((mean_ind_eq_zero _ _).1 (hE m) _ ho)
      · exact ⟨m', s, e, h⟩
    · rw [runW_move]
      refine mean_le _ fun ⟨mv, T'⟩ hr => ?_
      cases mv with
      | inl x => exact ih _ T' log
      | inr f =>
        refine mean_le _ fun r hr' => ind_mono ?_
        obtain ⟨e, e'⟩ := stopped S ν pk sk W T' log _ f r hr'
        rintro ⟨f', h1, h2⟩
        rw [e] at h1; cases h1
        exact ⟨_, _, e' ▸ h2, lawWith_leaves (look_only W hW pk v) T _ hr f rfl⟩

theorem rareKind : RareKind := fun _ _ _ _ _ _ S E ν R W Q N ε hR hW hε => by
  simp only [Watcher.given, chance_eq, Signer.run, mean_bind, mean_map] at hε ⊢
  refine mean_le _ fun k hk => (rare_run W S E ν k.1 k.2 hW (hε k hk) (R k.1) Q (hR k.1).1 _ _).trans ?_
  simp

end LowerBounds.Reductions
