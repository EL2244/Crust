import Ogive.Proof.Plan.ThreeHideInv
import Ogive.Proof.Shared.EvalBase
/-! # Three signers on the box of terms: tools for the join -/
noncomputable section
namespace Ogive.Three.Proof.Hide.Join
open Classical Finset Function Common Common.Hop Three.Front
open scoped ENNReal
variable {Γ : Setting} {α : Type} (G : Tb Γ) (A : Mat)

/-! ## Code on Sec, in the plain mode and on the box -/
theorem not_bad {c : Sec Γ} {k : c.Ans → C Γ α} (h : Law.Calls isBad (Prog.ask c k) 0) : ¬ isBad c ∧ ∀ r, Law.Calls isBad (k r) 0 :=
  ⟨fun m => by simpa [m] using h.1, fun r => by simpa using h.2 r⟩
theorem couple (ans : Answers) {p : C Γ α} (h : Law.Calls isBad p 0) (s : St Γ) : fixed G.pub (p.serve (serveSec .plain A) fun _ => none) =
    (lawWith (Terms.steps false G) (p.via tr) s).map fun r => (r.1, fun _ => none) := by
  induction p generalizing s with
  | ret b => exact Eq.symm (PMF.pure_map (fun r : α × St Γ => (r.1, (fun _ => none : Written Γ))) (b, s))
  | draw q k ih =>
    show q.bind _ = (q.bind _).map _
    rw [PMF.map_bind]
    exact bind_congr_on fun b hb => ih b (h b hb) s
  | ask c k ih =>
    obtain ⟨m, h⟩ := not_bad h
    obtain ⟨n, n', e⟩ := ans Γ G A c s m
    refine (fixed_bind G.pub (serveSec .plain A c fun _ => none) _).trans ?_
    rw [fixed_eval _ n', PMF.pure_bind, e]
    refine (ih _ (h _) (Terms.runs false G (tr c) s).2).trans (congrArg _ ?_)
    refine Eq.symm ((lawWith_seq _ (tr c) _ s).trans ?_)
    rw [Terms.lawWith_steps false G n, PMF.pure_bind]
theorem fixed_plain (ans : Answers) {p : C Γ α} (n : NoDraw p) (h : Law.Calls isBad p 0) : fixed G.pub (p.serve (serveSec .plain A) fun _ => none) =
    .pure (Hop.eval G.pub (p.serve (serveSec .plain A) fun _ => none)) := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact n.elim
  | ask c k ih =>
    obtain ⟨m, h⟩ := not_bad h
    obtain ⟨-, n', e⟩ := ans Γ G A c .start m
    refine (fixed_bind G.pub (serveSec .plain A c fun _ => none) _).trans ?_
    rw [fixed_eval _ n', PMF.pure_bind]
    refine Eq.trans ?_ (congrArg PMF.pure (eval_bind G.pub (serveSec .plain A c fun _ => none) _).symm)
    rw [e]; exact ih _ (n _) (h _)
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via r) := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask c k ih => exact leaves_bind (leaves_true _) fun y _ => ih y (h y)
theorem calls_open (p : Three.Code Γ α) : Law.Calls isBad (open' p) 0 := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask c k ih => exact ⟨le_rfl, ih⟩
theorem verdict_plain (a x₀ o β e) : NoDraw (verdict (Γ := Γ) (plain 2) a x₀ o β e) ∧ Law.Calls isBad (verdict (Γ := Γ) (plain 2) a x₀ o β e) 0 := by
  unfold verdict
  by_cases c : e.odd
  · rw [if_pos c]; exact ⟨trivial, trivial⟩
  rw [if_neg c]
  by_cases c' : e.lost
  · rw [if_pos c']; exact ⟨trivial, trivial⟩
  · rw [if_neg c']
    cases β.key with
    | none => exact ⟨trivial, trivial⟩
    | some k => exact ⟨noDraw_via (noDraw_bind (noDraw_accepts noDraw_fips _ _ _ _) fun _ => noDraw_bind (noDraw_digest noDraw_fips _ _) fun _ => trivial)
        fun _ => noDraw_call _, calls_open _⟩

/-! ## After a hit, and at the start -/
variable {G}
theorem cap_next (s : St Γ) (v x y) : cap s ≤ cap (s.next v x y) := by
  have h₁ := s.asked_next v x y; have h₂ := s.tried_next v x y; have h₃ := s.noted_next v x y; have h₄ := (s.made_suffix v x y).length_le
  unfold cap
  gcongr
  · omega
  · omega
  · exact Terms.tri_mono (by unfold Terms.State.count; omega)
theorem after_hit {s : St Γ} (b : Base G s) (h : s.hit) (p : X Γ α) : ∀ r ∈ (lawWith (Terms.steps false G) p s).support, Base G r.2 ∧ r.2.hit :=
  Terms.steps_inv G (Inv := fun s => Base G s ∧ s.hit) (fun x s k => ⟨⟨k.1.paid.next _ (fun n => (n k.2).elim) _,
    ((if_pos k.2 : (Terms.step false G x s).2.charge = s.charge).trans_le k.1.le).trans (cap_next s _ _ _), k.1.calm.next x,
    Terms.State.facts_hold _ _ _ k.1.facts⟩, .inl k.2⟩) p ⟨b, h⟩
theorem base_start : Base G .start := ⟨Terms.State.paid_start, zero_le, Terms.State.calm_start, nofun⟩
theorem inv_start (a) : Inv G .start .start .start a :=
  ⟨⟨nofun, nofun, nofun, nofun, nofun, fun _ _ _ _ => ⟨nofun, nofun⟩⟩, nofun, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩,
    ⟨nofun, nofun, fun _ _ _ h => by simp [Books.start] at h, nofun, nofun, nofun⟩⟩

/-! ## The charge -/
/-- A verdict that follows from another on all runs. -/
theorem game_le {𝒯 : Terms} {late : Bool} {f f' : Bool → 𝒯.State → Prop} (p : Prog 𝒯.Call Terms.Call.Reply Bool)
    (h : ∀ G, ∀ r ∈ (lawWith (Terms.steps late G) p .start).support, f r.1 r.2 → f' r.1 r.2) :
    (𝒯.game late f).chance (fun _ => p) ≤ (𝒯.game late f').chance fun _ => p := by
  unfold Terms.game
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e (f : Bool → 𝒯.State → Prop) (G : 𝒯.Table) : fixed G (play (pure ((), .start)) (Terms.host late) (fun b s => pure (decide (f b s))) fun _ => p) true =
      avg (lawWith (Terms.steps late G) p .start) fun r => indB (decide (f r.1 r.2)) := by
    rw [← map_true, ← Terms.fixed_serve_steps, ← fixed_map]; rfl
  have := lazy_le (Common.laws 𝒯.ν 𝒯.μ) (play (pure ((), .start)) (Terms.host late) (fun b s => pure (decide (f b s))) fun _ => p)
    (play (pure ((), .start)) (Terms.host late) (fun b s => pure (decide (f' b s))) fun _ => p) (pure false) 1 0 fun G => by
      rw [e, e, one_mul, add_zero]
      refine le_trans (avg_le_avg fun r m => ?_) le_self_add
      by_cases k : f r.1 r.2 <;> simp [indB, k, h G r m]
  simpa [lazy_pure] using this
theorem sizes (G : Tb Γ) {p : X Γ α} {n : ℕ} (c : Law.Calls isPaid p n) : ∀ r ∈ (lawWith (Terms.steps false G) p .start).support,
    r.2.asked.length + r.2.tried.length ≤ n ∧ r.2.count ≤ n := fun r m => by
  have h₁ := Terms.size_along Terms.books_steps (fun s : St Γ => s.asked.length + s.tried.length) isPaid (fun s x y => by
    rw [s.asked_next, s.tried_next]; cases x <;> simp [Terms.Call.isAsk, Terms.Call.isTest, isPaid] <;> omega) c r m
  have h₂ := Terms.size_along Terms.books_steps (fun s : St Γ => s.count) isPaid (fun s x y => by
    have := s.count_next (Terms.val false G) x y
    cases x <;> simp [Terms.Call.isCounted, isPaid] at this ⊢ <;> omega) c r m
  exact ⟨by simpa [Terms.State.start] using h₁, by simpa [Terms.State.start, Terms.State.count] using h₂⟩
theorem real_le {Q x y : ℝ} (Q0 : 0 ≤ Q) (x0 : 0 < x) (y0 : 0 ≤ y) (m : 4 * Q ≤ x) :
    1 / x * (4 * Q) + 1 / (x * x) * ((4 * Q) ^ 2 / 2) ≤ 7 * Q ^ 2 / (2 * (x * x)) + y + 7 * Q / x := by
  have : 1 / x * (4 * Q) + 1 / (x * x) * ((4 * Q) ^ 2 / 2) ≤ 7 * Q ^ 2 / (2 * (x * x)) + 7 * Q / x := by
    rw [← sub_nonneg]
    have e : 7 * Q ^ 2 / (2 * (x * x)) + 7 * Q / x - (1 / x * (4 * Q) + 1 / (x * x) * ((4 * Q) ^ 2 / 2)) = Q * (6 * x - 9 * Q) / (2 * (x * x)) := by
      field_simp; ring
    rw [e]
    exact div_nonneg (mul_nonneg Q0 (by linarith)) (by positivity)
  linarith
set_option exponentiation.threshold 600 in
theorem cap_le {s : St Γ} {Q : ℕ} (m : Q ≤ 2 ^ 254) (h : s.asked.length + s.tried.length ≤ 4 * Q) (h' : s.count ≤ 4 * Q) : cap s ≤ .ofReal (frontTerm Q) := by
  have k : cap s ≤ κ * (4 * Q : ℕ) + 1 / 2 ^ 512 * ((4 * Q : ℕ) ^ 2 / 2) := by
    unfold cap
    gcongr
    exact le_trans (by exact_mod_cast Terms.tri_mono h') (Terms.tri_le _)
  refine k.trans ?_
  have m' : 4 * (Q : ℝ) ≤ 2 ^ 256 := by
    have : (Q : ℝ) ≤ 2 ^ 254 := by exact_mod_cast m
    linarith [show (2 : ℝ) ^ 256 = 4 * 2 ^ 254 by norm_num]
  have r := real_le (y := Q / 2 ^ 384) (Nat.cast_nonneg Q) (by positivity) (by positivity) m'
  rw [show (2 : ℝ) ^ 256 * 2 ^ 256 = 2 ^ 512 by rw [← pow_add], show (2 : ℝ) * 2 ^ 512 = 2 ^ 513 by rw [← pow_succ']] at r
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal r)
  have e (n : ℕ) : ENNReal.ofReal (1 / 2 ^ n) = 1 / 2 ^ n := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have e' : ENNReal.ofReal (4 * (Q : ℝ)) = (4 * Q : ℕ) := by rw [← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 1 / 2 ^ 256) (by positivity), ENNReal.ofReal_mul (p := 1 / 2 ^ 512) (by positivity),
    e, e, ENNReal.ofReal_div_of_pos (x := _ ^ 2) two_pos, ENNReal.ofReal_pow (by positivity), e', ENNReal.ofReal_ofNat, κ]
end Ogive.Three.Proof.Hide.Join
