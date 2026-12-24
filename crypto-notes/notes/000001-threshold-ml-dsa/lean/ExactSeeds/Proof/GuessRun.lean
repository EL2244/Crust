import ExactSeeds.Proof.GuessRunBlind
/-! # From one message to whole runs: a guess of an answer that was not released -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Online
open Finset hiding image
open LowerBounds.Exact (law fixedHash Plain law_bind law_map law_pure law_ret law_draw)
open scoped BigOperators ENNReal

theorem tsum_mean_comm {α ι : Type} (p : PMF α) (g : ι → α → ℝ≥0∞) : ∑' i, mean p (g i) = mean p fun a => ∑' i, g i a := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem mean_mul_mean {α β : Type} (ν : PMF α) (l : PMF β) (c : α → ℝ≥0∞) (F : α → β → ℝ≥0∞) :
    mean ν (fun p => c p * mean l (F p)) = mean l fun b => mean ν fun p => c p * F p b := by
  simp only [← mean_mul]; exact mean_comm _ _ _
theorem le_sum_univ {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) (i : ι) : f i ≤ ∑ j, f j :=
  single_le_sum (fun _ _ => zero_le) (mem_univ i)

abbrev Last := Bytes × Sig → State Plan → ℝ≥0∞
/-- The run ends with the signature of attempt `τ`, which no release gave. -/
def hit (τ : ℕ) : Last := fun o st =>
  ind ((∃ r, st.attempts[τ]? = some r ∧ r.hidden.sig = some o.2 ∧ r.msg = o.1) ∧ (o.1, some o.2) ∉ st.log)
/-- A plan that holds the high bits alone. -/
def bare (w1 : Tops) : Plan := ⟨w1, 0, none, none, 0, none⟩

variable (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (signer : Bytes → Plain (Option Sig))
/-- The mean of `last` at the end of a simulated run from the state `st`. -/
def val (last : Last) (P : Driver (Bytes × Sig)) (st : State Plan) : ℝ≥0∞ :=
  mean (law (P.serve (simHost H S L a t signer) st)) fun r => last r.1 r.2
variable {last : Last} {τ : ℕ}
theorem val_ret (o : Bytes × Sig) (st : State Plan) : val H S L a t signer last (.ret o) st = last o st := by
  rw [val, Prog.serve, law_ret, mean_pure]
theorem val_draw {β : Type} (l : PMF β) (k : β → Driver (Bytes × Sig)) (st : State Plan) :
    val H S L a t signer last (.draw l k) st = mean l fun b => val H S L a t signer last (k b) st := by
  rw [val, Prog.serve, law_draw, mean_bind]; rfl
theorem val_ask (x : Ask) (k : Ask.Reply x → Driver (Bytes × Sig)) (st : State Plan) :
    val H S L a t signer last (.ask (.inr x) k) st =
      mean (law (simHost H S L a t signer (.inr x) st)) fun o => val H S L a t signer last (k o.1) o.2 := by
  rw [val, Prog.serve, ← bind_eq, law_bind, mean_bind]; rfl

/-- A run ends with one signature. -/
theorem tsum_val (P : Driver (Bytes × Sig)) (st : State Plan) :
    ∑' σ : Sig, val H S L a t signer (fun o _ => ind (σ = o.2)) P st ≤ 1 := by
  unfold val
  rw [tsum_mean_comm]
  refine mean_le_one _ fun r => ?_
  rw [tsum_eq_single r.1.2 fun σ h => ind_neg h]
  exact ind_le_one _

/-- No guess is left if the plan has no signature, or if its signature was released. -/
theorem dead (P : Driver (Bytes × Sig)) {st : State Plan} {p : Plan} {g : Stage} {m : Bytes}
    (e : st.attempts[τ]? = some ⟨p, g, m⟩) (hg : g ≠ .ready) (h : p.sig = none ∨ (m, p.sig) ∈ st.log) :
    val H S L a t signer (hit τ) P st = 0 := by
  induction P generalizing st g with
  | ret o =>
    rw [val_ret]
    refine ind_neg fun ⟨⟨r, hr, h1, h2⟩, h3⟩ => ?_
    cases Option.some.inj (hr.symm.trans e)
    rcases h with h | h
    · exact absurd (h.symm.trans h1) (by simp)
    · exact h3 (h1 ▸ h2 ▸ h)
  | draw l k ih => simp only [val_draw, ih _ e hg h, mean_const]
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    rw [val_ask]
    refine le_antisymm (mean_le _ fun o ho => ?_) zero_le
    have mv := moves H S L a t signer x st o ho
    obtain ⟨g', e', hg', -⟩ := mv.keep e hg
    exact (ih _ e' hg' (h.imp_right mv.log)).le

theorem released (k : Ask.Reply (.release τ) → Driver (Bytes × Sig)) {st : State Plan} {p : Plan} {m : Bytes}
    (e : st.attempts[τ]? = some ⟨p, .opened true, m⟩) :
    val H S L a t signer (hit τ) (.ask (.inr (.release τ)) k) st = 0 := by
  rw [val_ask]
  simp only [host, e, law_pure, mean_pure]
  refine dead H S L a t signer _ (put_at e _ _) (by simp) ?_
  cases h : p.sig with
  | none => exact .inl rfl
  | some σ => exact .inr (by simp [State.put, simulated, h])

/-- Once the low part has opened, the run reads nothing more of the plan until its release. -/
theorem late (P : Driver (Bytes × Sig)) {st : State Plan} {p p0 : Plan} {σ : Sig} {g : Stage} {m : Bytes}
    (e : st.attempts[τ]? = some ⟨p0, g, m⟩) (hg : GuessLate g) (ag : Agree p p0) (hσ : p.sig = some σ) :
    val H S L a t signer (hit τ) P (swap τ p st) ≤ val H S L a t signer (fun o _ => ind (σ = o.2)) P st := by
  induction P generalizing st g with
  | ret o =>
    rw [val_ret, val_ret]
    refine ind_mono fun ⟨⟨r, hr, h1, _⟩, _⟩ => ?_
    cases Option.some.inj (hr.symm.trans (swap_at e p))
    exact Option.some.inj (hσ.symm.trans h1)
  | draw l k ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b e hg
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    have nr : g ≠ .ready := fun h => by subst h; exact hg
    by_cases c : Reads S τ x g
    · rcases c with ⟨n, -, rfl, -⟩ | ⟨rfl, rfl⟩
      · exact hg.elim
      · exact (released H S L a t signer k (swap_at e p)).le.trans zero_le
    · rw [val_ask, val_ask, blind H S L a t signer e nr ag x c, law_map, mean_map]
      refine mean_mono _ fun o ho => ?_
      obtain ⟨g', e', -, hl⟩ := (moves H S L a t signer x st o ho).keep e nr
      exact ih _ e' (hl hg)

/-- After the message, over the plans with one value of the high bits. -/
theorem guessMid {ν : PMF Plan} {B : Tops → ℝ≥0∞} (hB : Hides S t ν B) (w1 : Tops) (P : Driver (Bytes × Sig))
    {st : State Plan} {g : Stage} {m : Bytes} (e : st.attempts[τ]? = some ⟨bare w1, g, m⟩) (hg : g ≠ .ready) :
    mean ν (fun p => ind (p.w1 = w1 ∧ p.sig ≠ none) * val H S L a t signer (hit τ) P (swap τ p st)) ≤ B w1 := by
  have on {F G : Plan → ℝ≥0∞} (h : ∀ p σ, Agree p (bare w1) → p.sig = some σ → F p ≤ G p) :
      mean ν (fun p => ind (p.w1 = w1 ∧ p.sig ≠ none) * F p) ≤ mean ν fun p => ind (p.w1 = w1 ∧ p.sig ≠ none) * G p := by
    refine mean_mono _ fun p hp => ?_
    by_cases c : p.w1 = w1 ∧ p.sig ≠ none
    · obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 c.2
      exact mul_le_mul_right (h p σ ⟨c.1, hB.1 p hp c.2⟩ hσ) _
    · rw [ind_neg c, zero_mul, zero_mul]
  have drop (G : Plan → ℝ≥0∞) :
      mean ν (fun p => ind (p.w1 = w1 ∧ p.sig ≠ none) * G p) ≤ mean ν fun p => ind (p.w1 = w1) * G p :=
    mean_mono _ fun p _ => mul_le_mul_left (ind_mono And.left) _
  induction P generalizing st g with
  | ret o =>
    refine (on fun p σ _ hσ => ?_).trans ((drop _).trans (hB.2 w1 0 (fun k => ⟨le_rfl, by positivity⟩)
      (fun _ σ => ind (σ = o.2)) fun _ => ?_))
    · rw [val_ret, hσ, Option.elim_some, mean_const]
      refine ind_mono fun ⟨⟨r, hr, h1, _⟩, _⟩ => ?_
      cases Option.some.inj (hr.symm.trans (swap_at e p))
      exact Option.some.inj (hσ.symm.trans h1)
    · rw [tsum_eq_single o.2 fun σ h => ind_neg h]
      exact ind_le_one _
  | draw l k ih =>
    simp only [val_draw]
    rw [mean_mul_mean]
    exact mean_le _ fun b _ => ih b e hg
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    by_cases c : Reads S τ x g
    · rcases c with ⟨n, rfl, rfl, hn⟩ | ⟨rfl, rfl⟩
      · refine (on fun p σ ag hσ => ?_).trans ((drop _).trans (hB.2 w1 n hn (fun v σ => val H S L a t signer
          (fun o _ => ind (σ = o.2)) (k (some v)) (st.put τ ⟨bare w1, .opened true, m⟩)) fun v => tsum_val ..))
        rw [val_ask, hσ, Option.elim_some]
        simp only [host, swap_at e p, if_pos hn, simulated, if_true, pure_bind, law_bind, law_pure, mean_bind, mean_pure,
          swap_put τ p (bare w1)]
        exact mean_mono _ fun v _ => late H S L a t signer _ (put_at e _ _) trivial ag hσ
      · refine le_trans (on (G := fun _ => 0) fun p _ _ _ => (released H S L a t signer k (swap_at e p)).le) ?_
        simp
    · refine (on (G := fun p => mean (law (simHost H S L a t signer (.inr x) st)) fun o =>
        val H S L a t signer (hit τ) (k o.1) (swap τ p o.2)) fun p _ ag _ => ?_).trans ?_
      · rw [val_ask, blind H S L a t signer e hg ag x c, law_map, mean_map]
      · rw [mean_mul_mean]
        refine mean_le _ fun o ho => ?_
        obtain ⟨g', e', hg', -⟩ := (moves H S L a t signer x st o ho).keep e hg
        exact ih _ e' hg'

theorem top_shows (h : Plan) (msg : Bytes) :
    ∀ r ∈ (law ((simulated (fixedHash H) S L a t signer).top h msg)).support, r.1 = r.2.w1 := by
  intro r hr
  simp only [simulated] at hr
  obtain ⟨mu, -, hr⟩ := mem_law_bind.1 hr
  obtain ⟨z, -, hr⟩ := mem_law_bind.1 hr
  split at hr
  all_goals
    obtain ⟨o, -, hr⟩ := mem_law_bind.1 hr
    obtain ⟨p, -, hr⟩ := mem_law_bind.1 hr
    rw [mem_law_pure.1 hr]

/-- Before the message of attempt `τ`. -/
theorem before {ε : ℝ≥0∞} (hB : ∀ msg, ∃ B, Hides S t (planLaw H S L a t signer msg) B ∧ ∑ w1, B w1 ≤ ε)
    (P : Driver (Bytes × Sig)) {st : State Plan} (e : ∀ r, st.attempts[τ]? = some r → r.hidden.sig = none) :
    val H S L a t signer (hit τ) P st ≤ ε := by
  induction P generalizing st with
  | ret o =>
    rw [val_ret, hit, ind_neg fun ⟨⟨r, hr, h1, _⟩, _⟩ => absurd ((e r hr).symm.trans h1) (by simp)]
    exact zero_le
  | draw l k ih => rw [val_draw]; exact mean_le _ fun b _ => ih b e
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    by_cases c : ∃ msg p m, x = .top τ msg ∧ st.attempts[τ]? = some ⟨p, .ready, m⟩
    · obtain ⟨msg, p0, m, rfl, e0⟩ := c
      obtain ⟨B, h1, h2⟩ := hB msg
      refine le_trans ?_ ((sum_le_sum fun w1 _ => guessMid H S L a t signer h1 w1 (k (some w1))
        (put_at e0 ⟨bare w1, .topped, msg⟩ [(msg, none)]) (by simp)).trans h2)
      rw [val_ask, ← mean_sum, planLaw, mean_map]
      simp only [host, e0, law_bind, law_pure, mean_bind, mean_pure]
      refine mean_mono _ fun r hr => ?_
      by_cases z : r.2.sig = none
      · exact (dead H S L a t signer _ (put_at e0 _ _) (by simp) (.inl z)).le.trans zero_le
      · refine le_trans ?_ (le_sum_univ _ r.2.w1)
        rw [ind_pos ⟨rfl, z⟩, one_mul, ← put_swap, top_shows H S L a t signer p0 msg r hr]
    · rw [val_ask]
      exact mean_le _ fun o ho => ih _ ((moves H S L a t signer x st o ho).unsigned e c)

theorem length_le {α : Type} (P : Driver α) {n : ℕ} (hP : P.Starts n) (st : State Plan) :
    ∀ r ∈ (law (P.serve (simHost H S L a t signer) st)).support, r.2.attempts.length ≤ st.attempts.length + n := by
  induction P generalizing st n with
  | ret o => intro r hr; rw [mem_law_pure.1 hr]; exact Nat.le_add_right _ _
  | draw l k ih =>
    intro r hr
    rw [Prog.serve, law_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr
    exact ih b (hP b) st r hb
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    intro r hr
    obtain ⟨o, ho, hr⟩ := mem_law_bind.1 hr
    have h1 := ih o.1 (hP.2 o.1) o.2 r hr
    have h2 := (moves H S L a t signer x st o ho).length
    have h3 : x.isAttempt.toNat ≤ n := hP.1
    simp only [Sum.elim_inr] at h1
    omega

theorem guessRun : GuessRun := by
  intro H S L a t signer ε N P hB hP
  rw [← mean_ind]
  calc _ ≤ mean (law (P.serve (simHost H S L a t signer) ⟨[], []⟩)) fun r => ∑ τ ∈ range N, hit τ r.1 r.2 := by
        refine mean_mono _ fun r hr => ?_
        have len := length_le H S L a t signer P hP _ r hr
        refine (ind_mono fun ⟨⟨x, hx, h1⟩, h2⟩ => ?_).trans (ind_exists_mem_le (range N) _)
        obtain ⟨τ, hτ, rfl⟩ := List.getElem_of_mem hx
        exact ⟨τ, mem_range.2 (by simpa using hτ.trans_le len), ⟨_, List.getElem?_eq_getElem hτ, h1⟩, h2⟩
    _ ≤ ∑ _τ ∈ range N, ε := (mean_sum _ _ _).le.trans (sum_le_sum fun τ _ =>
        before H S L a t signer hB P (st := ⟨[], []⟩) fun r hr => by simp at hr)
    _ = N * ε := by rw [sum_const, card_range, nsmul_eq_mul]
end ExactSeeds.Proof
