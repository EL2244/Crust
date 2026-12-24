import LargeFew.Proof.Guess.Ring
import Common.Tools.OracleTable

/-! # The game of guesses: a potential over the law of the keys that the view leaves open -/
noncomputable section
namespace LargeFew.Guess
open Common Finset Function Classical Guesses
open scoped ENNReal
variable {w s : ℕ} {R : Wide w s} {K ι O : Type} [Field K] [Fintype K] [Fintype O]

/-- The moves. If all holds, a guess is kept only at a step that is not answered or has a false number. -/
def moveBy (all : Prop) : (x : Move R K ι O) → State w s ι O → Prog ι (fun _ => O → Xi w s) (x.Reply × State w s ι O)
  | .guess v l ξ, S => pure ((), if all → v ∉ S.answered ∨ v ∈ S.false then { S with guesses := (v, l, ξ) :: S.guesses } else S)
  | x, S => move x S
/-- The test at the end. If all holds, each kept guess counts. -/
def final (all : Prop) (S : State w s ι O) : Prog ι (fun _ => O → Xi w s) Prop := do
  let hits ← S.guesses.mapM fun g => (fun ξ => (all ∨ g.1 ∈ S.false) ∧ ξ g.2.1 = g.2.2) <$> call g.1
  pure (True ∈ hits ∨ S.hit)
def chanceBy (all : Prop) (A : Prog (Move R K ι O) Move.Reply Unit) : ℝ :=
  (Env.random fun _ => unif (O → Xi w s)).Pr (do final all (← A.serve (moveBy all) {}).2)
theorem chanceBy_false (A : Prog (Move R K ι O) Move.Reply Unit) : chanceBy False A = chance A := by
  have e : moveBy (R := R) (K := K) (ι := ι) (O := O) False = move := by funext x S; cases x <;> simp [moveBy, move]
  simp only [chanceBy, chance, game, final, e, false_or]

abbrev Keys (w s : ℕ) (ι O : Type) := Tab fun _ : ι => O → Xi w s
abbrev keys (w s : ℕ) (ι O : Type) [Fintype O] := ro fun _ : ι => unif (O → Xi w s)
/-- The chance to guess a fresh key. -/
def luck (w s : ℕ) : ℝ≥0∞ := 1 / 2 ^ (w * (s + 1))
theorem mean_eval {β : Type} [Fintype β] [AddCommGroup β] (l : O) (g : β → ℝ≥0∞) : mean (unif (O → β)) (fun k => g (k l)) = mean (unif β) g :=
  mean_onto (Pi.evalAddMonoidHom (fun _ => β) l) (surjective_eval l) g
theorem mean_key (l : O) (a : O → Xi w s) (ξ : Xi w s) : mean (unif (O → Xi w s)) (fun k => ind ((k + a) l = ξ)) = luck w s := by
  rw [mean_shift a fun k => ind (k l = ξ), mean_eval l fun x => ind (x = ξ), mean_ind_eq, unif_apply, luck]
  simp [← pow_mul, mul_comm]
/-- The chance of a guess, given the keys that were drawn. -/
def post (T : Keys w s ι O) (g : ι × O × Xi w s) : ℝ≥0∞ := (T g.1).elim (luck w s) fun k => ind (k g.2.1 = g.2.2)
def score (all : Prop) (S : State w s ι O) (T : Keys w s ι O) : ℝ≥0∞ := (S.guesses.map fun g => ind (all ∨ g.1 ∈ S.false) * post T g).sum + ind S.hit

theorem post_ro (v : ι) (T : Keys w s ι O) (g) : mean (keys w s ι O v T) (fun r => post r.2 g) = post T g := by
  cases e : T v with
  | some k => rw [keys, ro_some _ e, mean_pure]
  | none =>
    rw [keys, ro_none _ e, mean_map]
    by_cases h : g.1 = v
    · subst h; simp only [post, update_self, e, Option.elim_some, Option.elim_none]; simpa using mean_key g.2.1 0 g.2.2
    · simp only [post, update_of_ne h, mean_const]
theorem mean_list {α β : Type} (p : PMF α) (l : List β) (f : β → α → ℝ≥0∞) : mean p (fun a => (l.map (f · a)).sum) = (l.map fun b => mean p (f b)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, mean_add, ih]
theorem hits_le (c : ι → Prop) (G : List (ι × O × Xi w s)) (T : Keys w s ι O) :
    mean (lawWith (keys w s ι O) (G.mapM fun g => (fun ξ => c g.1 ∧ ξ g.2.1 = g.2.2) <$> call g.1) T) (fun r => ind (True ∈ r.1)) ≤
      (G.map fun g => ind (c g.1) * post T g).sum := by
  induction G generalizing T with
  | nil => simp [mean_lawWith_pure]
  | cons g G ih =>
    simp only [List.mapM_cons, mean_lawWith_seq, mean_lawWith_map, lawWith_call, mean_lawWith_pure, List.map_cons, List.sum_cons]
    have e : ind (c g.1) * post T g + (G.map fun g => ind (c g.1) * post T g).sum =
        mean (keys w s ι O g.1 T) fun r => ind (c g.1) * post r.2 g + (G.map fun g => ind (c g.1) * post r.2 g).sum := by
      simp only [mean_add, mean_list, mean_mul, post_ro]
    rw [e]
    refine mean_mono _ fun r hr => le_trans ?_ (add_le_add_right (ih r.2) _)
    rw [← mean_const (lawWith _ _ r.2) (ind (c g.1) * post r.2 g), ← mean_add]
    refine mean_mono _ fun t _ => ?_
    rw [post, (mem_ro _ hr).1, update_self, Option.elim_some, ← ind_and]
    exact (ind_mono fun h => (List.mem_cons.1 h).imp_left fun h => h ▸ trivial).trans (ind_or_le _ _)
theorem final_le (all : Prop) (S : State w s ι O) (T : Keys w s ι O) : mean (lawWith (keys w s ι O) (final all S) T) (fun r => ind r.1) ≤ score all S T := by
  simp only [final, mean_lawWith_seq, mean_lawWith_pure]
  refine (mean_mono _ fun r _ => ind_or_le _ _).trans ?_
  rw [mean_add_const]
  exact add_le_add_left (hits_le (fun v => all ∨ v ∈ S.false) _ T) _

/-! ## One step -/
/-- The values ω under fresh keys. -/
def omegas : List (R.P × R.P) → PMF (List R.P)
  | [] => .pure []
  | y :: kits => (unif R.P).bind fun key => (omegas kits).map ((key * y.1 + y.2) :: ·)
section Draws
variable {Q σ : Type} {A : Q → Type} (h : (x : Q) → σ → PMF (A x × σ)) (T : σ)
theorem mean_omegas (kits : List (R.P × R.P)) (φ : List R.P × σ → ℝ≥0∞) :
    mean (lawWith h (kits.mapM fun y => (fun key : R.P => key * y.1 + y.2) <$> sample (unif R.P)) T) φ = mean (omegas kits) fun ω => φ (ω, T) := by
  induction kits generalizing φ with
  | nil => simp [omegas, mean_lawWith_pure]
  | cons y kits ih => simp only [List.mapM_cons, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure, ih, omegas, mean_bind, mean_map]
theorem mean_sums (ω : List R.P) (φ : (O → R.P) → σ → ℝ≥0∞) :
    mean (lawWith h (ω.mapM fun y => (fun (β : O → R.P) l => β l * y) <$> sample (unif (O → R.P))) T) (fun r => φ r.1.sum r.2) =
      mean (sums ω) fun B => φ B T := by
  induction ω generalizing φ with
  | nil => simp [sums, mean_lawWith_pure]
  | cons y ω ih =>
    simp only [List.mapM_cons, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure, sums, mean_bind, mean_map, List.sum_cons]
    exact congrArg _ (funext fun β => ih fun B => φ ((fun l => β l * y) + B))
end Draws
theorem weight_cons (y : R.P) (ω : List R.P) : weight R (y :: ω) ≤ weight R ω := by
  have : depth R (y :: ω) ≤ depth R ω :=
    Nat.find_min' _ (Ideal.span_mono (fun _ h => List.mem_cons_of_mem _ h) (Nat.find_spec (exists_depth R ω)))
  simp only [weight, one_div]
  exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
theorem omegas_weight {kits : List (R.P × R.P)} (h : ∃ y ∈ kits, R.number y.1 ≠ 0) : mean (omegas kits) (weight R) ≤ (s + 2) * luck w s := by
  induction kits with
  | nil => simp at h
  | cons y kits ih =>
    simp only [omegas, mean_bind, mean_map]
    by_cases f : R.number y.1 = 0
    · exact mean_le _ fun key _ => (mean_mono _ fun ω _ => weight_cons _ ω).trans (ih (by simpa [f] using h))
    · rw [mean_comm, luck, mul_one_div]
      exact mean_le _ fun ω _ => mean_weight (not_dvd_of_number f) y.2 _ fun _ => List.mem_cons_self
/-- The state after an answer. -/
def answered (S : State w s ι O) (v : ι) (kits : List (R.P × R.P)) : State w s ι O :=
  { S with answered := insert v S.answered, false := {u | u ∈ S.false ∨ u = v ∧ ∃ y ∈ kits, R.number y.1 ≠ 0} }
theorem under_answer (all : Prop) {S : State w s ι O} {T : Keys w s ι O} {v : ι} (kits) (new : v ∉ S.answered) (e : T v = none) (φ) :
    mean (under (keys w s ι O) (moveBy (R := R) (K := K) all) (.answer v kits) (S, T)) φ =
      mean (omegas kits) fun ω => mean (sums ω) fun B => mean (unif (O → Xi w s)) fun ξ => mean (unif (O → Xi w s)) fun η =>
        φ (some (ω, fun l => R.top (ξ l) + B l), answered S v kits, update T v (some (ξ + 2 ^ depth R ω • η))) := by
  simp only [under, moveBy, move, if_neg new, mean_map, mean_lawWith_seq, mean_omegas, lawWith_call, mean_lawWith_pure]
  refine congrArg _ (funext fun ω => ?_)
  rw [← keys_shift ω fun B ξ => φ (some (ω, B), answered S v kits, update T v (some ξ))]
  refine (mean_sums _ T ω fun B T => mean (keys w s ι O v T) fun r => φ (some (ω, fun l => R.top (r.1 l) + B l), answered S v kits, r.2)).trans ?_
  simp only [keys, ro_none _ e, mean_map]
omit [Fintype O] in
theorem score_answer (all : Prop) (S : State w s ι O) (T : Keys w s ι O) (v : ι) (kits : List (R.P × R.P)) (k : O → Xi w s) :
    score all (answered S v kits) (update T v (some k)) ≤ score all S T + (S.guesses.map fun g => ind (k g.2.1 = g.2.2)).sum := by
  rw [score, score, add_right_comm, ← List.sum_map_add]
  refine add_le_add_left (List.sum_le_sum fun g _ => ?_) _
  by_cases h : g.1 = v
  · rw [post, h, update_self, Option.elim_some]
    exact (mul_le_of_le_one_left' (ind_le_one _)).trans le_add_self
  · simp only [post, update_of_ne h, answered, Set.mem_setOf_eq, h, false_and, or_false]
    exact le_self_add
theorem field_le (ε : Option K) : mean (unif K) (fun key => mean (ε.elim (unif K) .pure) fun e => ind (key = 0 ∨ (ε ≠ some 0 ∧ (e = 0 ∨ e = key)))) ≤
    3 / Fintype.card K := by
  have one (a : K) : mean (unif K) (fun x => ind (x = a)) = 1 / Fintype.card K := by rw [mean_ind_eq, unif_apply, one_div]
  have three : (3 / Fintype.card K : ℝ≥0∞) = 1 / Fintype.card K + (1 / Fintype.card K + 1 / Fintype.card K) := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]; norm_num
  rw [three]
  cases ε with
  | none =>
    refine (mean_mono _ fun key _ => mean_mono _ fun e _ => (ind_or_le _ _).trans (add_le_add_right ((ind_mono (·.2)).trans (ind_or_le _ _)) _)).trans ?_
    simp only [Option.elim_none, mean_add, mean_const, one, le_refl]
  | some e =>
    simp only [Option.elim_some, mean_pure]
    refine (mean_mono _ fun key _ => (ind_mono (p' := key = 0 ∨ key = e) ?_).trans (ind_or_le _ _)).trans ?_
    · rintro (h | ⟨h, rfl | rfl⟩); exacts [.inl h, (h rfl).elim, .inr rfl]
    · rw [mean_add, one, one]; exact add_le_add_right le_self_add _

/-! ## The whole run -/
theorem run_le (all : Prop) (H : ℕ) (A : Prog (Move R K ι O) Move.Reply Unit) : ∀ (S : State w s ι O) (μ : PMF (Keys w s ι O)) (W : ℝ≥0∞) (h k k' : ℕ),
    Law.Calls (· matches .guess ..) A h → Law.Calls (· matches .answer ..) A k → Law.Calls (· matches .field _) A k' → S.guesses.length + h ≤ H →
    S.false ⊆ S.answered → (∀ T ∈ μ.support, ∀ v ∉ S.answered, T v = none) → (∀ g : ι × O × Xi w s, g.1 ∈ S.false → mean μ (post · g) ≤ W) →
    mean μ (fun T => mean (lawWith (under (keys w s ι O) (moveBy all)) A (S, T)) fun r => score all r.2.1 r.2.2) ≤
      mean μ (score all S) + h * (W + ind all * luck w s) + k * ((s + 2) * H * luck w s) + k' * (3 / Fintype.card K) := by
  induction A with
  | ret a => intro S μ W h k k' _ _ _ _ _ _ _; simp only [lawWith, mean_pure, add_assoc]; exact le_self_add
  | draw p f ih =>
    intro S μ W h k k' c₁ c₂ c₃ room sub fresh wide
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b hb => ih b S μ W h k k' (c₁ b hb) (c₂ b hb) (c₃ b hb) room sub fresh wide
  | ask x f ih =>
    intro S μ W h k k' c₁ c₂ c₃ room sub fresh wide
    simp only [lawWith, mean_bind]
    cases x with
    | guess v l ξ =>
      obtain ⟨h, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, (Nat.sub_add_cancel c₁.1).symm⟩
      simp only [under, moveBy, mean_map, mean_lawWith_pure]
      split_ifs with kept
      · refine (ih () { S with guesses := (v, l, ξ) :: S.guesses } μ W h k k' (c₁.2 _) (c₂.2 _) (c₃.2 _) (by simp only [List.length_cons]; omega) sub fresh wide).trans ?_
        have : mean μ (fun T => ind (all ∨ v ∈ S.false) * post T (v, l, ξ)) ≤ W + ind all * luck w s := by
          by_cases a : v ∈ S.false
          · rw [mean_mul, ind_pos (.inr a), one_mul]; exact (wide _ a).trans le_self_add
          · refine (mean_le _ fun T hT => ?_).trans le_add_self
            by_cases b : all
            · simp only [post, fresh T hT v ((kept b).resolve_right a), a, or_false, Option.elim_none, le_refl]
            · simp [a, b]
        have e : mean μ (score all { S with guesses := (v, l, ξ) :: S.guesses }) =
            mean μ (fun T => ind (all ∨ v ∈ S.false) * post T (v, l, ξ)) + mean μ (score all S) := by
          rw [← mean_add]; exact congrArg _ (funext fun T => by simp only [score, List.map_cons, List.sum_cons, add_assoc])
        rw [e]
        calc _ ≤ (W + ind all * luck w s) + mean μ (score all S) + _ + _ + _ := by gcongr
          _ = _ := by push_cast; ring
      · refine (ih () S μ W h k k' (c₁.2 _) (c₂.2 _) (c₃.2 _) (by omega) sub fresh wide).trans ?_
        gcongr; exact Nat.le_succ h
    | field ε =>
      obtain ⟨k', rfl⟩ : ∃ n, k' = n + 1 := ⟨k' - 1, (Nat.sub_add_cancel c₃.1).symm⟩
      have e (T : Keys w s ι O) (φ) : mean (under (keys w s ι O) (moveBy (R := R) all) (.field ε) (S, T)) φ = mean (unif K) fun key =>
          mean (ε.elim (unif K) .pure) fun e => φ (key, { S with hit := S.hit ∨ key = 0 ∨ (ε ≠ some 0 ∧ (e = 0 ∨ e = key)) }, T) := by
        cases ε <;> simp only [under, moveBy, move, mean_map, mean_lawWith_sample_seq, Option.elim, pure_bind, mean_lawWith_pure, mean_pure]
      simp only [e]
      rw [mean_comm]
      simp only [mean_comm μ]
      refine (mean_mono _ fun key _ => mean_mono _ fun e _ => (ih key { S with hit := S.hit ∨ key = 0 ∨ (ε ≠ some 0 ∧ (e = 0 ∨ e = key)) } μ W h k k'
        (c₁.2 _) (c₂.2 _) (c₃.2 _) room sub fresh wide).trans (c := mean μ (score all S) + h * (W + ind all * luck w s) + k * ((s + 2) * H * luck w s) + k' * (3 / Fintype.card K) +
          ind (key = 0 ∨ (ε ≠ some 0 ∧ (e = 0 ∨ e = key)))) ?_).trans ?_
      · have : mean μ (score all { S with hit := S.hit ∨ key = 0 ∨ (ε ≠ some 0 ∧ (e = 0 ∨ e = key)) }) ≤
            mean μ (score all S) + ind (key = 0 ∨ (ε ≠ some 0 ∧ (e = 0 ∨ e = key))) := by
          rw [← mean_add_const]
          exact mean_mono _ fun T _ => by rw [score, score, add_assoc]; exact add_le_add_right (ind_or_le _ _) _
        calc _ ≤ mean μ (score all S) + ind (key = 0 ∨ (ε ≠ some 0 ∧ (e = 0 ∨ e = key))) + _ + _ + _ := by gcongr
          _ = _ := by ring
      · simp only [mean_add, mean_const, Nat.cast_succ, add_mul (k' : ℝ≥0∞), one_mul, ← add_assoc]
        exact add_le_add_right (field_le ε) _
    | answer v kits =>
      obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel c₂.1).symm⟩
      by_cases old : v ∈ S.answered
      · simp only [under, moveBy, move, if_pos old, mean_map, mean_lawWith_pure]
        refine (ih none S μ W h k k' (c₁.2 _) (c₂.2 _) (c₃.2 _) room sub fresh wide).trans ?_
        gcongr; exact Nat.le_succ k
      rw [mean_congr μ fun T hT => under_answer all kits old (fresh T hT v old) _, mean_comm]
      simp only [mean_comm μ (sums _), mean_comm μ (unif (O → Xi w s))]
      let extra (ω : List R.P) : ℝ≥0∞ := if ∃ y ∈ kits, R.number y.1 ≠ 0 then weight R ω else 0
      let later (ω : List R.P) (ξ : O → Xi w s) : PMF (Keys w s ι O) :=
        (unif (O → Xi w s)).bind fun η => μ.map fun T => update T v (some (ξ + 2 ^ depth R ω • η))
      have step (ω : List R.P) (B : O → R.P) (ξ : O → Xi w s) := ih (some (ω, fun l => R.top (ξ l) + B l)) (answered S v kits) (later ω ξ) (W + extra ω) h k k'
        (c₁.2 _) (c₂.2 _) (c₃.2 _) room (fun u hu => hu.elim (fun a => .inr (sub a)) fun a => .inl a.1) (fun T hT u hu => by
          simp only [later, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hT
          obtain ⟨η, -, T, hT, rfl⟩ := hT
          rw [update_of_ne fun e => hu (.inl e)]
          exact fresh T hT u fun e => hu (.inr e)) (fun g hg => by
          simp only [later, mean_bind, mean_map]
          by_cases e : g.1 = v
          · have f : ∃ y ∈ kits, R.number y.1 ≠ 0 := (hg.resolve_left fun a => old (e ▸ sub a)).2
            simp only [post, e, update_self, Option.elim_some, mean_const, extra, if_pos f]
            refine le_trans ?_ le_add_self
            exact (mean_eval g.2.1 fun x => ind (ξ g.2.1 + 2 ^ depth R ω • x = g.2.2)).trans_le (mean_open R ω _ _)
          · simp only [post, update_of_ne e, mean_const]
            exact (wide g (hg.resolve_right fun h => e h.1)).trans le_self_add)
      simp only [later, mean_bind, mean_map] at step
      let base := mean μ (score all S) + h * (W + ind all * luck w s) + k * ((s + 2) * H * luck w s) + k' * (3 / Fintype.card K)
      have one (ω : List R.P) (B : O → R.P) : mean (unif (O → Xi w s)) (fun ξ => mean (unif (O → Xi w s)) fun η => mean μ fun T =>
          mean (lawWith (under (keys w s ι O) (moveBy all)) (f (some (ω, fun l => R.top (ξ l) + B l)))
            (answered S v kits, update T v (some (ξ + 2 ^ depth R ω • η)))) fun r => score all r.2.1 r.2.2) ≤
          base + S.guesses.length * luck w s + h * extra ω := by
        refine (mean_mono _ fun ξ _ => (step ω B ξ).trans (c := base + h * extra ω + mean (unif (O → Xi w s)) fun η =>
          (S.guesses.map fun g => ind ((ξ + 2 ^ depth R ω • η) g.2.1 = g.2.2)).sum) ?_).trans ?_
        · have := mean_mono (unif (O → Xi w s)) fun η _ => mean_mono μ fun T _ => score_answer all S T v kits (ξ + 2 ^ depth R ω • η)
          simp only [mean_add, mean_const] at this
          calc _ ≤ (mean μ (score all S) + mean (unif (O → Xi w s)) fun η =>
              (S.guesses.map fun g => ind ((ξ + 2 ^ depth R ω • η) g.2.1 = g.2.2)).sum) + _ + _ + _ := by gcongr
            _ = _ := by simp only [base]; ring
        · rw [mean_add, mean_const, mean_comm]
          simp only [mean_list, mean_key, mean_const, List.map_const', List.sum_replicate, nsmul_eq_mul]
          exact le_of_eq (by ring)
      refine (mean_mono _ fun ω _ => mean_le _ fun B _ => one ω B).trans ?_
      have ex : mean (omegas kits) extra ≤ (s + 2) * luck w s := by
        by_cases f : ∃ y ∈ kits, R.number y.1 ≠ 0
        · simpa only [extra, if_pos f] using omegas_weight f
        · simp only [extra, if_neg f, mean_const]; exact zero_le
      rw [mean_add, mean_const, mean_mul]
      have room' : (S.guesses.length : ℝ≥0∞) + h ≤ H := by exact_mod_cast room
      calc _ ≤ base + S.guesses.length * ((s + 2) * luck w s) + h * ((s + 2) * luck w s) := by
            gcongr; exact le_mul_of_one_le_left' (le_add_left one_le_two)
        _ = base + (S.guesses.length + h) * ((s + 2) * luck w s) := by ring
        _ ≤ base + H * ((s + 2) * luck w s) := by gcongr
        _ = _ := by simp only [base]; push_cast; ring

theorem chanceBy_le (all : Prop) (A : Prog (Move R K ι O) Move.Reply Unit) {h k : ℕ} (c : Calls A h k) :
    chanceBy all A ≤ ((if all then 1 else 0) + (s + 2) * k) * h / 2 ^ (w * (s + 1)) + 3 * k / Fintype.card K := by
  have := run_le all h A {} (.pure fun _ => none) 0 h k k c.1 c.2.1 c.2.2 (by simp) (by simp) (by simp) (by simp)
  have c0 : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  refine Env.pr_le_ofReal _ (by split_ifs <;> positivity) ?_
  rw [Env.law_true]
  simp only [Env.random, mean_pure, mean_lawWith_seq] at this ⊢
  refine (mean_mono _ fun r _ => final_le all r.1.2 r.2).trans ?_
  refine ((mean_lawWith_serve _ _ A _ _ fun r => score all r.1.2 r.2).trans_le this).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by split_ifs <;> positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos c0,
    ENNReal.ofReal_mul (by split_ifs <;> positivity), ENNReal.ofReal_add (by split_ifs <;> positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two]
  simp only [score, luck, ind, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv, apply_ite ENNReal.ofReal, ENNReal.ofReal_one,
    ENNReal.ofReal_zero, List.map_nil, List.sum_nil, if_false]
  ring

theorem rarelyGuessed : RarelyGuessed := fun w s R K ι O _ _ _ A h k c => by
  simpa only [chanceBy_false, if_false, zero_add] using chanceBy_le False A c
/-- Each guess counts that is made before its step is answered, or after an answer on a false number. -/
theorem rarelyGuessedEarly (A : Prog (Move R K ι O) Move.Reply Unit) {h k : ℕ} (c : Calls A h k) :
    chanceBy True A ≤ (1 + (s + 2) * k) * h / 2 ^ (w * (s + 1)) + 3 * k / Fintype.card K := by
  simpa only [if_true] using chanceBy_le True A c
theorem tail : Tail := fun w s R δ ε m f lo hi => by
  rw [← mean_ind]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_tail (not_dvd_of_number f) ε lo hi).trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

end LargeFew.Guess
