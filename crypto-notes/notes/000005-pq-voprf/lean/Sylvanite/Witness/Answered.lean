import Sylvanite.Solution.Code
import Sylvanite.Solution.Live
/-! The premises of `correct`, `ct` and `fault` on servers are met: in each suite, under some hash function, a server
that the code loads, with the fault check on, answers a request. -/
open Aeneas Aeneas.Std sylvanite_core Result ENNReal
namespace Sylvanite.Witness.Answered
open Final Impl Impl.Api Impl.Code
open Sylvanite.Comp hiding pure bind

theorem answers {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) {ok t xs} (o : ok t xs)
    (h : true ∈ ((S.honest ok fun _ _ => pure (t, xs)).eval H).support) :
    ∃ s l sk pk req l' resp, (l, some (sk, pk)) ∈ ((S.keyGen s).eval H).support ∧
      (l', some resp) ∈ ((S.blindEval sk t req).eval H).support := by
  simp only [Scheme.honest, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨s, -, ⟨l, k⟩, hk, h⟩ := h
  rcases k with _ | ⟨sk, pk⟩
  · simp at h
  simp only [pure_bind, o, if_true, Scheme.checked, Scheme.session, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨r, ⟨⟨l₁, q⟩, -, hr⟩, h⟩ := h
  rcases q with _ | ⟨req, st⟩
  · obtain rfl : r = _ := by simpa using hr
    simp at h
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨l₂, p⟩, hp, hr⟩ := hr
  cases p with
  | none =>
    obtain rfl : r = _ := by simpa using hr
    simp at h
  | some resp => exact ⟨s, l, sk, pk, req, l₂, resp, hk, hp⟩

theorem below {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {f : (∀ q, R q) → ℝ≥0∞} (h : mean f < 1) :
    ∃ H, f H < 1 := by
  by_contra n
  push Not at n
  let _ : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  refine absurd h (not_lt.2 (le_trans ?_ (MeasureTheory.lintegral_mono n)))
  simp

theorem small (s : SuiteId) : s.runFails 0 (2 ^ 42) < 1 := by
  have e (k : ℕ) (h : 3 ≤ k) : (1 : ℝ≥0∞) / 2 ^ k ≤ 1 / 8 :=
    ENNReal.div_le_div_left (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two h)) 1
  have t : ((0 + 128 : ℕ) : ℝ≥0∞) * (2 ^ s.row.tagBits)⁻¹ ≤ 1 / 8 := by
    rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp)]
    refine le_trans ?_ (mul_le_mul_right (pow_le_pow_right₀ one_le_two (show 10 ≤ s.row.tagBits by cases s <;> decide)) _)
    rw [one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num
  have u : ((2 ^ 42 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 442 ≤ 1 / 8 := by
    rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast (by decide +kernel : (2 ^ 42) ^ 2 * 8 ≤ 2 ^ 442)
  refine lt_of_le_of_lt (add_le_add (add_le_add (add_le_add (add_le_add (e _ (by cases s <;> decide)) (e _ (by cases s <;> decide))) t) u)
    (e _ (by decide))) ?_
  simp only [← ENNReal.add_div]
  exact ENNReal.div_lt_of_lt_mul (by norm_num)

theorem shown_some {α ε} {f} {x : Result (core.result.Result α ε)} {l a} (h : (l, some a) = shown f x) : x = ok (.Ok a) := by
  unfold shown value at h
  cases x with
  | ret r => cases r <;> simp at h; rw [h.2]
  | vis _ _ => simp at h
  | div => simp at h

theorem of_bind {α β} {x : Result α} {f : α → Result β} {y} (h : Std.bind x f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, (bind_ok a f).symm.trans h⟩
  | vis e k => exact (vis_not_ok ((bind_vis e k f).symm.trans h)).elim
  | div => exact (div_not_ok ((bind_div f).symm.trans h)).elim

theorem of_andThen {α β} {x : Code.Out α} {f : α → Code.Out β} {y} (h : andThen x f = ok (.Ok y)) :
    ∃ a, x = ok (.Ok a) ∧ f a = ok (.Ok y) := by
  obtain ⟨a, e, h⟩ := of_bind h
  cases a with
  | Ok a => exact ⟨a, e, h⟩
  | Err _ => cases ok_injective h

theorem answered (s : SuiteId) : ∃ O, letI := Hashing.oracle O
    ∃ cx srv req info r, params_ctx.Ctx.new s.row.rust = ok cx ∧ IsServer cx srv ∧ srv.check = true ∧
      srv.blind_evaluate req info = good r := by
  have al : s.row.Allowed [] (List.replicate s.row.P.nMain []) := ⟨by simp, fun _ => rfl, by simp, by simp⟩
  obtain ⟨O, h⟩ := below (lt_of_le_of_lt ((Claim.live s).2.1 false Hashing.oracle
    (fun _ _ => pure ([], List.replicate s.row.P.nMain [])) 0 (2 ^ 42) (fun _ _ => .pure ..) le_rfl) (small s))
  refine ⟨O, ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨seed, l, srv, pk, req, l', resp, hk, he⟩ := answers _ O al (by
    rw [PMF.mem_support_iff]
    intro z
    have := PMF.tsum_coe ((Scheme.honest (s.row.api false (Hashing.oracle O)) s.row.Allowed
      fun _ _ => pure ([], List.replicate s.row.P.nMain [])).eval O)
    rw [tsum_fintype, Fintype.sum_bool, z, zero_add] at this
    exact h.ne this)
  obtain ⟨-, -, -, ⟨⟨cx, e, hs, -, -, -, S, -⟩, -⟩, -⟩ := (Claim.correct s).1 O
  replace hk : (l, some (srv, pk)) = plain ((slice seed).map (apiCalls s.row.rust.id false).generate) :=
    (PMF.mem_support_pure_iff ..).1 hk
  replace he : (l', some resp) = plain (on₂ ((apiCalls s.row.rust.id false).blindEval srv) [] req) :=
    (PMF.mem_support_pure_iff ..).1 he
  obtain ⟨x, hx⟩ : ∃ x, (l, some (srv, pk)) = shown (fun _ => true) ((apiCalls s.row.rust.id false).generate x) := by
    cases h : slice seed <;> rw [h] at hk
    · cases hk
    · exact ⟨_, hk⟩
  obtain ⟨t, q, hq⟩ : ∃ t q, (l', some resp) = shown (fun _ => true) ((apiCalls s.row.rust.id false).blindEval srv t q) := by
    unfold on₂ at he
    cases h : slice [] <;> cases h' : slice req <;> rw [h, h'] at he
    iterate 3 cases he
    exact ⟨_, _, he⟩
  obtain ⟨r, er, -⟩ := of_andThen (shown_some hq)
  have g := shown_some hx
  dsimp only [withDigest] at g
  split at g; swap; · cases ok_injective g
  obtain ⟨k, -, g⟩ := of_andThen g
  obtain ⟨sk, -, g⟩ := of_bind g
  obtain ⟨srv', g', e'⟩ := of_andThen g
  cases ok_injective e'
  obtain ⟨o, eo, g⟩ := of_bind ((S.load sk.deref).symm.trans
    (show api.Server.load cx.s.id sk.deref = ok (.Ok srv) by rw [hs]; exact g'))
  cases o with
  | Err _ => cases ok_injective g
  | Ok key =>
    cases ok_injective g
    exact ⟨cx, _, q, t, r, e, ⟨_, key, true, eo, rfl⟩, rfl, er⟩

end Sylvanite.Witness.Answered
