import Seed.Proof.LockAdaptiveSim
import Seed.Proof.LockAdaptiveTree
import Seed.Proof.LockBound
import Seed.Proof.Timelock
/-! # A row picked late costs the number of keyed rows, exactly -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Late
open Classical Common Finset Seed.Keys
open scoped ENNReal
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)

theorem chance_mean {Ω Q α St : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → R x × St)
    (init : St) (𝒜 : Prog Q R α) (E : α → Ω → St → Prop) : chance h init 𝒜 E = (Common.mean (unif Ω) fun ω =>
      Common.mean (lawWith (fun x s => .pure (h ω x s)) 𝒜 init) fun r => ind (E r.1 ω r.2)).toReal := by
  unfold chance
  rw [← mean_ind_true, mean_bind]
  simp only [mean_map]

/-- The reduction's host for the guess g. -/
def guessHost (g : S × V) (x : p.LockCall K Lb C) (σ : p.LockState K Lb) :
    Prog (p.LockCall K Lb C) (LockCall.Reply Y) (x.Reply Y × p.LockState K Lb) :=
  (·, lateStep keyed x σ) <$> guessReply keyed g σ x

variable (d : p.LockDraws K Y Lb C) (𝒜 : Prog (p.LockCall K Lb C) (LockCall.Reply Y) Bool)
/-- A run of the game with a late row, and a run of the reduction with the guess g in the lock. -/
def lateRun : PMF (Bool × p.LockState K Lb) := lawWith (lateHost k keyed d) 𝒜 {}
def guessRun (g : S × V) : PMF ((Bool × p.LockState K Lb) × p.LockState K Lb) :=
  lawWith (lockHost k keyed d) (𝒜.serve (guessHost keyed g) {}) {}

theorem under_state (g : S × V) (x : p.LockCall K Lb C) (u : p.LockState K Lb × p.LockState K Lb) :
    ∀ r ∈ (under (lockHost k keyed d) (guessHost keyed g) x u).support, r.2.1 = lateStep keyed x u.1 := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨y, -, e⟩ := mem_lawWith_map.1 hr'
  rw [← e]
theorem late_state (x : p.LockCall K Lb C) (σ : p.LockState K Lb) :
    ∀ r ∈ (lateHost k keyed d x σ).support, r.2 = lateStep keyed x σ := by
  intro r hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]

/-- The runs that name g have one law in both games. -/
theorem guess_eq {g : S × V} (hk : keyed g.2) (F : Bool → Prop) :
    Common.mean (guessRun k keyed d 𝒜 g) (fun r => ind (r.1.2.named = some g ∧ F r.1.1)) =
      Common.mean (lateRun k keyed d 𝒜) fun r => ind (r.2.named = some g ∧ F r.1) := by
  rw [guessRun, mean_lawWith_serve]
  refine Tree.mean_until (Rel := fun u σ => u.1 = σ ∧ Rel g σ u.2) (D₁ := fun u => Dead g u.1) (D₂ := Dead g)
    (fun x u hu r hr => ?_) (fun x σ hσ r hr => ?_) (fun r hr => ind_neg fun e => hr.1 e.1)
    (fun r hr => ind_neg fun e => hr.1 e.1) (fun y u σ h => by rw [← h.1]) (fun x u σ h => ?_) 𝒜 _ _ ?_
  · show Dead g r.2.1
    rw [under_state k keyed d g x u r hr]; exact dead_step x hu
  · rw [late_state k keyed d x σ r hr]; exact dead_step x hσ
  · obtain ⟨σ', t⟩ := u
    obtain ⟨rfl, h⟩ := h
    rcases sim_step k d hk h x with hd | ⟨t', e, hr⟩
    · refine .inl ⟨fun r hr => ?_, fun r hr => ?_⟩
      · show Dead g r.2.1
        rw [under_state k keyed d g x _ r hr]; exact hd
      · rw [late_state k keyed d x _ r hr]; exact hd
    · refine .inr ⟨_, (lateStep keyed x σ', t'), _, ?_, rfl, rfl, hr⟩
      rw [under, guessHost, lawWith_map, e, PMF.pure_map, PMF.pure_map]
  · by_cases hs : Safe ({} : p.State K) g.1 g.2 true
    · exact .inl ⟨rfl, ∅, ∅, none, rfl, subset_rfl, notMem_empty _, hs, rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · have : Dead g ({} : p.LockState K Lb) := ⟨by simp, .inr ⟨rfl, .inr hs⟩⟩
      exact .inr ⟨this, this⟩

/-- No keyed row is named. -/
def Free (σ : p.LockState K Lb) : Prop := ∀ g : KeyedRow S keyed, σ.named ≠ some g.1
/-- The draws with the other bit. -/
def flip : p.LockDraws K Y Lb C ≃ p.LockDraws K Y Lb C :=
  Function.Involutive.toPerm (fun d => (d.1, d.2.1, d.2.2.1, !d.2.2.2.1, d.2.2.2.2)) fun d => by simp

theorem flip_reply (σ : p.LockState K Lb) (hn : σ.named = none) {h : Timelock.Held Lb} {x : p.LockCall K Lb C} :
    lateReply k keyed (flip d) { σ with held := h } x = lateReply k keyed d { σ with held := h } x := by
  cases x with
  | game y => cases y <;> rfl
  | keys s v => rfl
  | name s v => rfl
  | «seal» u => simp only [lateReply, lockReply, hn]; cases u <;> rfl

/-- The runs that name no row do not read the bit. -/
theorem flip_eq (F : Bool → Prop) :
    Common.mean (lateRun k keyed d 𝒜) (fun r => ind (Free keyed r.2 ∧ F r.1)) =
      Common.mean (lateRun k keyed (flip d) 𝒜) fun r => ind (Free keyed r.2 ∧ F r.1) := by
  have keep : ∀ (d : p.LockDraws K Y Lb C) x σ, ¬ Free keyed σ → ∀ r ∈ (lateHost k keyed d x σ).support,
      ¬ Free keyed r.2 := fun d x σ hσ r hr hf => hσ fun g e => by
    rw [late_state k keyed d x σ r hr] at hf
    exact hf g (late_keeps x σ e)
  refine Tree.mean_until (Rel := fun σ σ' => σ = σ' ∧ σ.named = none) (D₁ := fun σ => ¬ Free keyed σ)
    (D₂ := fun σ => ¬ Free keyed σ) (keep _) (keep _) (fun r hr => ind_neg fun e => hr e.1)
    (fun r hr => ind_neg fun e => hr e.1) (fun y σ σ' h => by rw [h.1]) (fun x σ σ' h => ?_) 𝒜 _ _ (.inl ⟨rfl, rfl⟩)
  obtain ⟨rfl, hn⟩ := h
  by_cases hn' : (lateStep keyed x σ).named = none
  · refine .inr ⟨_, _, _, rfl, ?_, rfl, hn'⟩
    unfold lateHost
    rw [flip_reply k keyed d _ hn']
  · have : ¬ Free keyed (lateStep keyed x σ) := by
      cases x with
      | keys s v => exact absurd hn hn'
      | _ =>
        rcases Lk.lock_named (keyed := keyed) _ σ with e | ⟨s, v, -, -, hk, e, -⟩
        · exact absurd (e.trans hn) hn'
        · exact fun hf => hf ⟨(s, v), hk⟩ e
    exact .inl ⟨fun r hr => by rw [late_state k keyed _ x σ r hr]; exact this,
      fun r hr => by rw [late_state k keyed _ x σ r hr]; exact this⟩

/-- A safe keyed row whose keys were shown can still be named here, and cannot in the lock. -/
theorem named_after_keys (σ : p.LockState K Lb) (s : S) (v : V) (hn : σ.named = none) (hk : keyed v)
    (hd : σ.game.deal s ≠ none) (ht : (s, v) ∉ σ.game.tails) (h1 : σ.game.seedTests = ∅) (h2 : σ.game.tailTests = ∅)
    (hs : Safe σ.game s v true) :
    (lateStep keyed (.name s v : p.LockCall K Lb C) (lateStep keyed (.keys s v : p.LockCall K Lb C) σ)).named =
      some (s, v) ∧
    (lockStep keyed (.name s v : p.LockCall K Lb C) (lockStep keyed (.keys s v : p.LockCall K Lb C) σ)).named = none := by
  refine ⟨name_taken (C := C) keyed σ s v hn hk hd ht h1 h2 hs, ?_⟩
  have e : step σ.game Safe (.tail s v) = retail σ.game (insert (s, v) σ.game.tails) σ.game.tailTests :=
    tail_take (a := σ.game.tails) hd (by simp [h2]) h1 (by simp [h2])
  have hdead : Dead (s, v) (lockStep keyed (.keys s v : p.LockCall K Lb C) σ) := by
    simp only [lockStep, hk, hn, not_true, reduceCtorEq, or_self, if_false, e]
    exact ⟨by simp, .inr ⟨h2, .inl (mem_insert_self _ _)⟩⟩
  have hnone : (lockStep keyed (.keys s v : p.LockCall K Lb C) σ).named = none := by
    simp only [lockStep]; split_ifs <;> exact hn
  rcases Lk.lock_named (keyed := keyed) (.name s v : p.LockCall K Lb C) (lockStep keyed (.keys s v) σ) with
    e | ⟨s', v', e, -, -, e', -⟩
  · exact e.trans hnone
  · cases e
    exact absurd e' (dead_step (keyed := keyed) (.name s v : p.LockCall K Lb C) hdead).1

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]

theorem ind_split (σ : p.LockState K Lb) (F : Prop) :
    ind F = ind (Free keyed σ ∧ F) + ∑ g : KeyedRow S keyed, ind (σ.named = some g.1 ∧ F) := by
  by_cases hf : Free keyed σ
  · rw [Finset.sum_eq_zero fun g _ => ind_neg fun e => hf g e.1, add_zero]
    exact ind_congr (by simp [hf])
  · obtain ⟨g, hg⟩ : ∃ g : KeyedRow S keyed, σ.named = some g.1 := by simpa [Free] using hf
    rw [ind_neg (p := Free keyed σ ∧ F) fun e => hf e.1, zero_add, Finset.sum_eq_single g]
    · exact ind_congr (by simp [hg])
    · exact fun g' _ hne => ind_neg fun e => hne (Subtype.ext (Option.some.inj (e.1.symm.trans hg)))
    · simp
theorem mean_split (F : Bool → Prop) : Common.mean (lateRun k keyed d 𝒜) (fun r => ind (F r.1)) =
    Common.mean (lateRun k keyed d 𝒜) (fun r => ind (Free keyed r.2 ∧ F r.1)) +
      ∑ g : KeyedRow S keyed, Common.mean (lateRun k keyed d 𝒜) fun r => ind (r.2.named = some g.1 ∧ F r.1) := by
  rw [← mean_sum, ← mean_add]
  exact mean_congr _ fun r _ => ind_split keyed r.2 _

/-- The chance that the reduction with the guess and coin e wins on the draws d. -/
def wins (e : KeyedRow S keyed × Bool) : ℝ≥0∞ := Common.mean (guessRun k keyed d 𝒜 e.1.1) fun r =>
  ind ((if r.1.2.named = some e.1.1 then r.1.1 else e.2) = d.2.2.2.1)

theorem wins_pair (g : KeyedRow S keyed) : wins k keyed d 𝒜 (g, true) + wins k keyed d 𝒜 (g, false) +
    Common.mean (lateRun k keyed d 𝒜) (fun r => ind (r.2.named = some g.1 ∧ True)) =
      2 * Common.mean (lateRun k keyed d 𝒜) (fun r => ind (r.2.named = some g.1 ∧ r.1 = d.2.2.2.1)) + 1 := by
  rw [← guess_eq k keyed d 𝒜 g.2 fun _ => True, ← guess_eq k keyed d 𝒜 g.2 (· = d.2.2.2.1), wins, wins, ← mean_add,
    ← mean_add, ← mean_mul, ← mean_add_const]
  refine mean_congr _ fun r _ => ?_
  by_cases hn : r.1.2.named = some g.1
  · simp only [hn, if_true, true_and, ind_pos trivial, two_mul]
  · cases d.2.2.2.1 <;> simp [hn, ind]

theorem wins_sum : ∑ e, wins k keyed d 𝒜 e + 1 +
    Common.mean (lateRun k keyed d 𝒜) (fun r => ind (Free keyed r.2 ∧ r.1 = d.2.2.2.1)) =
      2 * Common.mean (lateRun k keyed d 𝒜) (fun r => ind (r.1 = d.2.2.2.1)) + Fintype.card (KeyedRow S keyed) +
        Common.mean (lateRun k keyed d 𝒜) fun r => ind (Free keyed r.2 ∧ r.1 = !d.2.2.2.1) := by
  have h1 := mean_split k keyed d 𝒜 (· = d.2.2.2.1)
  have h2 := mean_split k keyed d 𝒜 fun _ => True
  rw [ind_pos trivial, mean_const] at h2
  have h3 : Common.mean (lateRun k keyed d 𝒜) (fun r => ind (Free keyed r.2 ∧ True)) =
      Common.mean (lateRun k keyed d 𝒜) (fun r => ind (Free keyed r.2 ∧ r.1 = d.2.2.2.1)) +
        Common.mean (lateRun k keyed d 𝒜) fun r => ind (Free keyed r.2 ∧ r.1 = !d.2.2.2.1) := by
    rw [← mean_add]
    refine mean_congr _ fun r _ => ?_
    by_cases hf : Free keyed r.2 <;> cases r.1 <;> cases d.2.2.2.1 <;> simp [hf, ind]
  have h4 := Finset.sum_congr rfl fun g (_ : g ∈ univ) => wins_pair k keyed d 𝒜 g
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one] at h4
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sum_add_distrib]
  rw [h1]
  nth_rw 1 [h2]
  rw [h3]
  generalize Common.mean (lateRun k keyed d 𝒜) (fun r => ind (Free keyed r.2 ∧ r.1 = d.2.2.2.1)) = a₀
  generalize Common.mean (lateRun k keyed d 𝒜) (fun r => ind (Free keyed r.2 ∧ r.1 = !d.2.2.2.1)) = a₁
  rw [mul_add, add_assoc (2 * a₀), ← h4]
  ring

theorem lateWin_eq : lateWin k keyed 𝒜 = (Common.mean (unif (p.LockDraws K Y Lb C)) fun d =>
    Common.mean (lateRun k keyed d 𝒜) fun r => ind (r.1 = d.2.2.2.1)).toReal := chance_mean _ _ _ _

variable [Nonempty (KeyedRow S keyed)]
theorem lockWin_eq : lockWin k keyed (toLock keyed 𝒜) = (Common.mean (unif (p.LockDraws K Y Lb C)) fun d =>
    Common.mean (unif (KeyedRow S keyed × Bool)) (wins k keyed d 𝒜)).toReal := by
  rw [lockWin, chance_mean]
  congr 2
  funext d
  unfold toLock
  rw [mean_lawWith_sample_seq]
  congr 1
  funext e
  rw [mean_lawWith_seq]
  simp only [mean_lawWith_pure]
  rfl

theorem claim : p.LateClaim K Y Lb k keyed := fun 𝒜 => by
  have hR : (Fintype.card (KeyedRow S keyed × Bool) : ℝ≥0∞) = 2 * Fintype.card (KeyedRow S keyed) := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, mul_comm]; rfl
  have h1 : ∀ d, ∑ e, wins k keyed d 𝒜 e =
      2 * Fintype.card (KeyedRow S keyed) * Common.mean (unif (KeyedRow S keyed × Bool)) (wins k keyed d 𝒜) := fun d => by
    rw [mean_unif, ← hR, ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  have h2 := congrArg (Common.mean (unif (p.LockDraws K Y Lb C))) (funext fun d => wins_sum k keyed d 𝒜)
  have h3 : (Common.mean (unif (p.LockDraws K Y Lb C)) fun d =>
      Common.mean (lateRun k keyed d 𝒜) fun r => ind (Free keyed r.2 ∧ r.1 = !d.2.2.2.1)) =
      Common.mean (unif (p.LockDraws K Y Lb C)) fun d =>
        Common.mean (lateRun k keyed d 𝒜) fun r => ind (Free keyed r.2 ∧ r.1 = d.2.2.2.1) := by
    rw [← mean_unif_equiv flip fun d => Common.mean (lateRun k keyed d 𝒜) fun r => ind (Free keyed r.2 ∧ r.1 = d.2.2.2.1)]
    exact mean_congr _ fun d _ => flip_eq k keyed d 𝒜 (· = !d.2.2.2.1)
  simp only [h1, mean_add, mean_mul, mean_const, h3] at h2
  have f1 := mean_ne_top (unif (p.LockDraws K Y Lb C)) fun d =>
    mean_ind_le_one (lateRun k keyed d 𝒜) fun r => Free keyed r.2 ∧ r.1 = d.2.2.2.1
  have f2 := mean_ne_top (unif (p.LockDraws K Y Lb C)) fun d =>
    mean_ind_le_one (lateRun k keyed d 𝒜) fun r => r.1 = d.2.2.2.1
  have f3 := mean_ne_top (unif (p.LockDraws K Y Lb C)) fun d =>
    mean_le_one (unif (KeyedRow S keyed × Bool)) (g := wins k keyed d 𝒜) fun e => mean_ind_le_one _ _
  have h4 := congrArg ENNReal.toReal ((ENNReal.add_left_inj f1).1 h2)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)) f3)
      ENNReal.one_ne_top, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top f2) (ENNReal.natCast_ne_top _)] at h4
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one] at h4
  rw [lateWin_eq, lockWin_eq]
  linarith

omit [Nonempty (KeyedRow S keyed)] in
theorem guess_calls {o : p.LockCall K Lb C → Bool} (h2 : ∀ s v, o (.name s v) = false)
    (g : S × V) (x : p.LockCall K Lb C) (σ : p.LockState K Lb) :
    (guessReply (Y := Y) keyed g σ x).Calls o (o x).toNat := by
  cases x with
  | game y => exact Prog.Calls.call _
  | keys s v =>
    exact Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.call_zero (h2 s v) 0) (fun _ => Prog.Calls.call _) (by omega))
      (Prog.Calls.call _)
  | name s v => exact Prog.Calls.ite (Prog.Calls.call _).map (Prog.Calls.pure _ _)
  | «seal» u =>
    refine Prog.Calls.ite (Prog.Calls.call _) ?_
    cases u <;> first | exact Prog.Calls.call _ | exact Prog.Calls.pure _ _
theorem toLock_calls {o : p.LockCall K Lb C → Bool} (h2 : ∀ s v, o (.name s v) = false)
    {𝒜 : p.LockAdversary K Y Lb C} {n : ℕ} (hn : 𝒜.Calls o n) :
    (toLock keyed 𝒜).Calls o n := by
  unfold toLock
  refine Prog.Calls.sample_bind fun e => Prog.Calls.bind_le (Prog.Calls.serve (k := 1) (fun x σ => ?_) hn _)
    (fun _ => Prog.Calls.pure _ 0) (by omega)
  rw [one_mul]
  exact (guess_calls keyed h2 _ x σ).map

theorem endToEnd (N R : ℕ) (ε : ℝ) : p.LateEndToEnd K Y Lb k keyed N R ε := fun hp ht hR 𝒜 n m h r hn hm hh hr => by
  have hb := lock_bound k keyed hp ht (Timelock.hidden k) (toLock keyed 𝒜) n m h r
    (toLock_calls keyed (fun _ _ => rfl) hn) (toLock_calls keyed (fun _ _ => rfl) hm)
    (toLock_calls keyed (fun _ _ => rfl) hh) (toLock_calls keyed (fun _ _ => rfl) hr)
  intro ℬ
  rw [claim k keyed 𝒜, abs_mul, Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.2 hR) hb (abs_nonneg _) (Nat.cast_nonneg _)
end Seed.Setup.Late
