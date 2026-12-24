import ExactSeeds.Proof.FurtherJoint
import ExactSeeds.Witness.GameZero
import ExactSeeds.Witness.Guess2
/-! # Witnesses for drivers that tell no lie

The tie needs true replies, all steps and summands in range. A kept part does pass from one message to another, and the bound
on many releases needs its term for an overflow. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Online Further Proof Proof.Detach Proof.NoLie
open Common hiding law
open LowerBounds.Exact (law Plain fixedHash law_bind law_pure law_sample prog_pure_bind)
open scoped ENNReal
namespace OnTie

section Refusals
variable {δ : Type} (S : Setting) (c : Core Empty (fun _ => Unit) δ) {st : State δ} {j : ℕ} {h : δ} {g : Stage} {m : Bytes}
theorem release_refused (hr : st.attempts[j]? = some ⟨h, g, m⟩) (hg : g ≠ .opened true) :
    step S c (.inr (.release j)) st = .pure (none, st) := by
  rcases g with _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> first | exact absurd rfl hg | (simp only [step, host, hr]; exact law_pure _)
theorem window_refused {nm : Vec 6 ℤ} {b : Bool} (hr : st.attempts[j]? = some ⟨h, .nonce false b, m⟩) :
    step S c (.inr (.window j nm)) st = .pure (none, st) := by
  simp only [step, host, hr]; exact law_pure _
theorem window_range {nm : Vec 6 ℤ} {b : Bool} (hr : st.attempts[j]? = some ⟨h, .nonce true b, m⟩)
    (hn : ¬ ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023) : step S c (.inr (.window j nm)) st = .pure (none, st) := by
  simp only [step, host, hr, if_neg hn]; exact law_pure _
end Refusals

variable (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (msg : Bytes)
/-- A driver that starts the first attempt and gives it the message. -/
theorem mean_first {β : Type} (P : Asker β) (φ : β → ℝ≥0∞) :
    mean (played H S a s (ask (.attempt none) >>= fun _ => ask (.top 0 msg) >>= fun _ => P)) φ =
      mean (law ((real (fixedHash H) S a s).make 0 none)) fun h => mean (lawWith (step S (real (fixedHash H) S a s)) P
        ⟨[⟨taken H a s msg h.y, .topped, msg⟩], [(msg, none)]⟩) fun r => φ r.1 := by
  rw [mean_played, mean_asked, step_new, mean_map]
  refine congrArg _ (funext fun h => ?_)
  have e := top_true H S a s msg (real (fixedHash H) S a s).make h
  rw [← real_eq] at e
  rw [mean_asked, step_top S _ (h := h) (m := []) rfl e, mean_pure]
  rfl
theorem low_real (h : Truth) : (real (fixedHash H) S a s).low h none = pure (lowAnswer S a s h) := by
  have e := low_true H S a s (real (fixedHash H) S a s).make h
  rwa [← real_eq] at e
theorem nonce_real (h : Truth) : (real (fixedHash H) S a s).nonce h true none = pure (nonceAnswer S s h) := by
  have e := nonce_true H S a s (real (fixedHash H) S a s).make h
  rwa [← real_eq] at e
theorem nonce_pure (h : Truth) (b : Bool) : ∃ l, (real (fixedHash H) S a s).nonce h b none = pure l := ⟨_, rfl⟩

/-- The driver names the polynomial `c` in place of the challenge at the low part, and then takes all other steps. -/
def liar (c : Chal) (named : Vec 6 ℤ) : Asker (Option Sig) :=
  ask (.attempt none) >>= fun _ => ask (.top 0 msg) >>= fun _ => ask (.low 0 (some c)) >>= fun _ =>
    ask (.nonce 0 none) >>= fun _ => ask (.window 0 named) >>= fun _ => ask (.release 0) >>= fun r => pure r.join
/-- The driver tells no lie, but asks for the release without opening the low part under a gate. -/
def hasty : Asker (Option Sig) :=
  ask (.attempt none) >>= fun _ => ask (.top 0 msg) >>= fun _ => ask (.low 0 none) >>= fun _ =>
    ask (.nonce 0 none) >>= fun _ => ask (.release 0) >>= fun r => pure r.join
/-- A user that gives two messages, one attempt each. -/
def two (first second : Bytes) : User (Option Sig × Option Sig) := .ask first fun o => .ask second fun o' => .ret (o, o')
/-- The rule that picks the newest free part. -/
def newest : ℕ → List ℕ → Option ℕ := fun _ pool => pool.head?

/-- One attempt for a user, in the true game. -/
theorem mean_turn {β : Type} {named : ℕ → Vec 6 ℤ} (hn : ∀ j k, 0 ≤ named j k ∧ named j k ≤ S.f * 1023)
    (pick : ℕ → List ℕ → Option ℕ) {u : ℕ × List ℕ} {st : State Truth} {o : Option Truth} (hl : st.attempts.length = u.1)
    (hc : Carries S st (chosen S pick u) o) (f : Option Sig × ℕ × List ℕ → Asker β) (φ : β × State Truth → ℝ≥0∞) :
    mean (lawWith (step S (real (fixedHash H) S a s)) (pooled S named pick msg u >>= f) st) φ =
      mean ((o.map fun h => keptOf h.y).elim (nonce 3) .pure) fun k => mean (nonce 2) fun g =>
        mean (lawWith (step S (real (fixedHash H) S a s))
          (f ((result H S a s msg (join k g)).1, next S pick u (result H S a s msg (join k g)).2))
          (after H S a s msg st (chosen S pick u) (join k g))) φ := by
  refine (mean_lawWith_seq _ _ _ _ _).trans ?_
  rw [pooled_eq]
  refine (mean_lawWith_map _ _ _ _ _).trans ?_
  rw [← hl]
  exact mean_real H a msg (hn _) hc _
theorem result_zero (f : ℕ) (carry : Bool) {s : Pair} (k2 : size s.2 ≤ 4) :
    (result H ⟨design, f, carry⟩ a s msg 0).1 = some (zeroSig H a s msg) := by
  have e : taken H a s msg 0 = zeroData H a msg s := by
    simp only [taken, zeroData, zeroHash, muOf, app_modq_zero, tops_zero]
  rw [result_fst, e, if_pos, release_at_zero H a msg _ k2]
  simp only [LowClear, NonceClear, zeroData, app_modq_zero, leakW_zero, leakY_zero]
  exact ⟨clear_far .., clear_far .., clear_far ..⟩
end OnTie
open OnTie OnGuess
variable (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (msg : Bytes)

/-- Control: a driver that lies at the low part gets no release, also if it names the true challenge. -/
theorem lie_gets_nothing (c : Chal) (named : Vec 6 ℤ) : played H S a s (liar msg c named) = .pure none := by
  refine ext_mean fun φ => ?_
  rw [liar, mean_first, mean_pure]
  refine (congrArg _ (funext fun h => ?_)).trans (mean_const _ _)
  generalize taken H a s msg h.y = d
  have e : (real (fixedHash H) S a s).low d (some c) = pure (some (leakW (a.2.app (modq d.y)) (scale c s.2))) := by
    simp only [real, reduceCtorEq, false_and, if_false, Option.getD_some]
  obtain ⟨l, e'⟩ := nonce_pure H S a s d false
  rw [mean_asked, step_low S _ (m := msg) rfl e, mean_pure, mean_asked, step_nonce S _ (m := msg) rfl e', mean_pure, mean_asked,
    window_refused S _ (h := d) (b := l.isNone) (m := msg) rfl, mean_pure, mean_asked,
    release_refused S _ (h := d) (g := .nonce false l.isNone) (m := msg) rfl nofun, mean_pure]
  exact mean_lawWith_pure _ _ _ _

/-- Control: a driver that does not open the low part under a gate gets no release. -/
theorem hasty_gets_nothing : played H S a s (hasty msg) = .pure none := by
  refine ext_mean fun φ => ?_
  rw [hasty, mean_first, mean_pure]
  refine (congrArg _ (funext fun h => ?_)).trans (mean_const _ _)
  generalize taken H a s msg h.y = d
  obtain ⟨l, e'⟩ := nonce_pure H S a s d (lowAnswer S a s d).isNone
  rw [mean_asked, step_low S _ (m := msg) rfl (low_real H S a s d), mean_pure, mean_asked, step_nonce S _ (m := msg) rfl e',
    mean_pure, mean_asked,
    release_refused S _ (h := d) (g := .nonce (lowAnswer S a s d).isNone l.isNone) (m := msg) rfl nofun, mean_pure]
  exact mean_lawWith_pure _ _ _ _

/-- Control: the tie fails if the named summands of the gate are out of range. At the design's slots and the summand `-1` at each
place, the game releases nothing, and the steps on true values can sign. -/
theorem range_needed (f : ℕ) (carry : Bool) (k2 : size s.2 ≤ 4) :
    played H ⟨design, f, carry⟩ a s (Prod.fst <$> attemptOn (fun _ => -1) 0 none msg) = .pure none ∧
    law (digest (fixedHash H) (.of a (image a.2 s)) msg >>= fun mu => single H ⟨design, f, carry⟩ a.2 s mu fun _ => -1) ≠
      .pure none := by
  constructor
  · generalize (⟨design, f, carry⟩ : Setting) = S
    refine ext_mean fun φ => ?_
    refine (mean_first H S a s msg (Prod.fst <$> (do
      if (← ask (.low 0 none)) ≠ some none then pure (none, true)
      else if (← ask (.nonce 0 none)) ≠ some none then pure (none, false)
      else do
        let _ ← ask (.window 0 fun _ => -1)
        pure ((← ask (.release 0)).join, false) : Asker (Option Sig × Bool))) φ).trans ?_
    rw [mean_pure]
    refine (congrArg _ (funext fun h => ?_)).trans (mean_const _ _)
    generalize taken H a s msg h.y = d
    rw [mean_lawWith_map, mean_asked, step_low S _ (m := msg) rfl (low_real H S a s d), mean_pure]
    rcases lowAnswer S a s d with _ | l
    · rw [if_neg (not_not.2 rfl), mean_asked, step_nonce S _ (m := msg) rfl (nonce_real H S a s d), mean_pure]
      rcases nonceAnswer S s d with _ | n
      · rw [if_neg (not_not.2 rfl), mean_asked,
          window_range S _ (h := d) (b := true) (m := msg) rfl fun x => absurd (x 0).1 (by norm_num), mean_pure, mean_asked,
          release_refused S _ (h := d) (g := .nonce true true) (m := msg) rfl nofun, mean_pure]
        exact mean_lawWith_pure _ _ _ _
      · rw [if_pos (by simp)]; exact mean_lawWith_pure _ _ _ _
    · rw [if_pos (by simp)]; exact mean_lawWith_pure _ _ _ _
  · intro e
    have : some (zeroSig H a s msg) ∈ (PMF.pure none : PMF (Option Sig)).support := by
      rw [← e, digest_fixed, prog_pure_bind, single, law_bind, law_sample, PMF.mem_support_bind_iff]
      refine ⟨0, zero_mem_nonce 5, ?_⟩
      rw [law_bind, law_sample, PMF.mem_support_bind_iff]
      refine ⟨fun _ => 1, PMF.mem_support_uniformOfFintype _, ?_⟩
      rw [honest_result H a s msg k2 0 fun k => ⟨by norm_num, by norm_num⟩, result_zero H a msg f carry k2, law_pure]
      exact (PMF.mem_support_pure_iff _ _).2 rfl
    cases (PMF.mem_support_pure_iff _ _).1 this

/-- Witness: a kept part passes between messages. If the setting carries, and the attempt on the first message ends at the marks
of its low part, the attempt on the second message has the same three polynomials in its nonce. -/
theorem carries_across (named : ℕ → Vec 6 ℤ) (first second : Bytes) (hc : S.carry) (k2 : size s.2 ≤ 4)
    (hn : ∀ j k, 0 ≤ named j k ∧ named j k ≤ S.f * 1023) :
    played H S a s (Prod.fst <$> (two first second).serve (pooled S named newest) (0, [])) = law (do
      let mu ← digest (fixedHash H) (.of a (image a.2 s)) first
      let mu' ← digest (fixedHash H) (.of a (image a.2 s)) second
      let y ← sample (nonce 5)
      let w := a.2.app (modq y)
      let (_, c) ← challengeOf (fixedHash H) mu (tops w)
      let k ← sample (if S.σ.low.Clear (leakW w (scale c s.2)) then nonce 3 else .pure (keptOf y))
      let f ← sample (nonce 2)
      pure (← honest (fixedHash H) S.σ S.B a.2 s mu y 0, ← honest (fixedHash H) S.σ S.B a.2 s mu' (join k f) 0)) := by
  refine ext_mean fun φ => (mean_played H S a s _ φ).trans ((mean_lawWith_map _ _ _ _ _).trans ?_)
  have z (k : Fin (6 * 256)) : 0 ≤ (0 : Vec 6 ℤ) k ∧ (0 : Vec 6 ℤ) k ≤ S.B := ⟨le_rfl, Nat.cast_nonneg _⟩
  simp only [digest_fixed, prog_pure_bind, challengeOf_fixed, law_bind, law_sample, mean_bind, honest_result H a s _ k2 _ z,
    law_pure, mean_pure]
  refine Eq.trans ?_ (mean_nonce_join _).symm
  refine (mean_turn H S a s first hn newest (u := (0, [])) (o := none) rfl trivial _ _).trans ?_
  refine congrArg _ (funext fun k => congrArg _ (funext fun f => ?_))
  have len := after_length H a s first (S := S) ⟨[], []⟩ none (join k f)
  have fr := result_free H a s first (S := S) (join k f)
  simp only [LowClear, taken] at fr
  by_cases b : (result H S a s first (join k f)).2 = true
  · have x := after_last H a s first ⟨[], []⟩ none b
    have ch : chosen S newest (next S newest (0, []) (result H S a s first (join k f)).2) = some 0 := by
      simp [chosen, next, newest, b, hc]
    refine (mean_turn H S a s second hn newest (o := some (taken H a s first (join k f))) len (ch ▸ ⟨hc, x⟩) _ _).trans ?_
    rw [if_neg (fr.1 b)]
    simp only [Option.map_some, Option.elim_some, mean_pure]
    exact congrArg _ (funext fun f' => mean_lawWith_pure _ _ _ _)
  · have ch : chosen S newest (next S newest (0, []) (result H S a s first (join k f)).2) = none := by simp [chosen, next, newest, b]
    refine (mean_turn H S a s second hn newest (o := none) len (ch ▸ trivial) _ _).trans ?_
    rw [if_pos (not_not.1 (mt fr.2 b))]
    exact congrArg _ (funext fun k' => congrArg _ (funext fun f' => mean_lawWith_pure _ _ _ _))

/-- Control: the bound on many releases fails without its term for an overflow. At a sorting that always overflows and some
matrix, one attempt under the key 0 is further than `ε_w` from one stock pass. -/
theorem joint_needs_delta : ∃ (S : Setting) (A : Mat), S.carry = false ∧ ∀ H rho msg pick,
    wide S.B A < statDist (played H S (rho, A) 0 (Prod.fst <$> (call msg : User _).serve (pooled S 0 pick) (0, [])))
      (law ((call msg : User _).via (Stock.sign (fixedHash H) 55 1 (rho, A) 0))) := by
  obtain ⟨A, hA⟩ := exists_both (B := (1 + 1) * 1023) (by omega)
  refine ⟨⟨⟨jammed 6, jammed 3, jammed 2⟩, 1, false⟩, A, rfl, fun H rho msg pick => ?_⟩
  have ch : chosen ⟨⟨jammed 6, jammed 3, jammed 2⟩, 1, false⟩ pick (0, []) = none := by simp [chosen]
  have t := (tie H ⟨⟨jammed 6, jammed 3, jammed 2⟩, 1, false⟩ (rho, A) 0 msg 0 0 short_zero.2
    fun _ => ⟨le_rfl, by positivity⟩).1
  have e : played H ⟨⟨jammed 6, jammed 3, jammed 2⟩, 1, false⟩ (rho, A) 0 (Prod.fst <$> (call msg : User _).serve
      (pooled ⟨⟨jammed 6, jammed 3, jammed 2⟩, 1, false⟩ 0 pick) (0, [])) = .pure none := by
    rw [digest_fixed, prog_pure_bind] at t
    refine Eq.trans ?_ (t.trans (release_jammed H 1 A 0 _))
    refine ext_mean fun φ => ?_
    rw [serve_call, pooled_eq, ch, mean_played, mean_played, mean_lawWith_map, mean_lawWith_map, mean_lawWith_map]
    rfl
  have p := (pass_often H A (muOf H (rho, A) 0 msg)).2
  rw [e, via_call, law_one, ← law_stock H A 0 _ split]
  have d := event_le_add_statDist (law (Stock.attempt (fixedHash H) 55 A 0 (muOf H (rho, A) 0 msg))) (.pure none) {x | x ≠ none}
  rw [statDist_comm, PMF.toOuterMeasure_pure_apply, if_neg (by simp), ENNReal.toReal_zero] at d
  have f0 := Common.Regularity.Main.meanFine.1 A
  have w0 := Terms.wide_nonneg ((1 + 1) * 1023) A
  have small : (1 : ℝ) / 2 ^ 199 ≤ 0.01 := by norm_num
  change wide ((1 + 1) * 1023) A < _
  linarith
end ExactSeeds.Witness
