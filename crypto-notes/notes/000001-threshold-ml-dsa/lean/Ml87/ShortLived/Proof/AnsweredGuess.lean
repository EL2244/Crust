import Ml87.ShortLived.Proof.AnsweredGuessHosts
import Ml87.Common.Threshold.Proof.AverageFrom
-- A copy of `ShortLived.Proof.AnsweredGuess` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The guess of the session that was left

Two sessions have one high part with chance at most `cap² μ`. Otherwise a win leaves a point of no session that counts, at
most one slot has that high part, and that slot is the guess. -/
noncomputable section
namespace ShortLived.Answered.Guessing
open Common Common.KeyOnly ShortLived ShortLived.Sets Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α : Type} (g : Bytes → Out) (a : Rho × Mat)

/-! ## Two sessions with one high part -/
def Twice (N : Notes) : Prop := ∃ k k' w, k ≠ k' ∧ N k = some w ∧ N k' = some w
/-- Sessions, notes and the slots that count lie under the cap. -/
def Under (u : Ghost S) : Prop :=
  (∀ k, u.st.sessions k ≠ none → k < S.cap) ∧ (∀ k, u.N k ≠ none → k < S.cap) ∧ ∀ k ∈ u.D, k < S.cap
/-- A move opens a free slot under the cap, or leaves the sessions and the notes. -/
theorem hostL_cases (x : Move S.X S.Off) (u : Ghost S) :
    (∃ k msg r o t, ∃ e : x = .open k msg r o, k < S.cap ∧ u.st.sessions k = none ∧ hostL g a x u = S.nonce.map fun y =>
      (e ▸ (some (shown a r y) : (Move.open k msg r o : Move S.X S.Off).Reply),
        ⟨{ u.st with sessions := update u.st.sessions k (some (session g a t msg r o y)) }, u.D,
          update u.N k (some (S.point o (shown a r y)))⟩)) ∨
    ∀ w ∈ (hostL g a x u).support, w.2.st.sessions = u.st.sessions ∧ w.2.N = u.N := by
  cases x with
  | hash x => exact .inr fun w hw => by simp only [hostL, stepP, PMF.pure_map, PMF.mem_support_pure_iff] at hw; subst hw; exact ⟨rfl, rfl⟩
  | key r o =>
    refine .inr fun w hw => ?_
    simp only [hostL, stepP, PMF.pure_map, PMF.mem_support_pure_iff] at hw; subst hw
    refine ⟨?_, rfl⟩
    dsimp only; split <;> rfl
  | answer k =>
    refine .inr fun w hw => ?_
    simp only [hostL, stepP, PMF.pure_map, PMF.mem_support_pure_iff] at hw; subst hw
    refine ⟨?_, rfl⟩
    dsimp only; split <;> [split_ifs; skip] <;> rfl
  | «open» k msg r o =>
    have stay (h : stepP g a (.open k msg r o) u.st = .pure (none, u.st)) : ∀ w ∈ (hostL g a (.open k msg r o) u).support,
        w.2.st.sessions = u.st.sessions ∧ w.2.N = u.N := fun w hw => by
      rw [hostL, h, PMF.pure_map, PMF.mem_support_pure_iff] at hw; subst hw; exact ⟨rfl, rfl⟩
    rcases ht : u.st.t with _ | t
    · exact .inr (stay (by simp only [stepP, ht]))
    rcases hs : u.st.sessions k with _ | e
    · by_cases hk : k < S.cap
      · refine .inl ⟨k, msg, r, o, t, rfl, hk, hs, ?_⟩
        simp only [hostL, stepP, ht, hs, hk, if_true, PMF.map_comp]
        rw [← ht]; rfl
      · exact .inr (stay (by simp only [stepP, ht, hs, hk, if_false]))
    · exact .inr (stay (by simp only [stepP, ht, hs]))
theorem under_step (x : Move S.X S.Off) (u : Ghost S) (h : Under u) : ∀ w ∈ (hostL g a x u).support, Under w.2 := fun w hw => by
  have d : ∀ k ∈ w.2.D, k < S.cap := by
    rw [hostL_D g a hw]
    cases x <;> try exact h.2.2
    rw [counted]; split_ifs with c
    · exact h.2.2
    · intro k hk
      have l := h.1 _ c
      rcases mem_insert.1 hk with rfl | hk
      · exact l
      · exact (mem_union.1 hk).elim (h.2.2 k) fun m => (mem_range.1 (mem_filter.1 m).1).trans l
  rcases hostL_cases g a x u with ⟨k, msg, r, o, t, rfl, hk, -, e⟩ | e
  · rw [e] at hw
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    refine ⟨fun j hj => ?_, fun j hj => ?_, d⟩ <;> by_cases c : j = k
    · exact c ▸ hk
    · exact h.1 j (by simpa only [update_of_ne c] using hj)
    · exact c ▸ hk
    · exact h.2.1 j (by simpa only [update_of_ne c] using hj)
  · exact ⟨(e w hw).1 ▸ h.1, (e w hw).2 ▸ h.2.1, d⟩
/-- The flag, and `cap` times the largest mass of a point for each free slot. -/
def Φ (u : Ghost S) : ℝ≥0∞ := ind (Twice u.N) + (free S u.st : ℝ≥0∞) * (S.cap * top S a.2)
theorem twice_update {N : Notes} {k w} (hN : ∀ j, N j ≠ none → j < S.cap) (h : Twice (update N k (some w))) :
    Twice N ∨ ∃ j ∈ range S.cap, w1Encode w = w1Encode ((N j).getD 0) := by
  obtain ⟨j, j', v, ne, e, e'⟩ := h
  by_cases c : j = k
  · subst c
    rw [update_self] at e; rw [update_of_ne ne.symm] at e'
    exact .inr ⟨j', mem_range.2 (hN j' (by simp [e'])), by rw [e', Option.some.inj e]; rfl⟩
  by_cases c' : j' = k
  · subst c'
    rw [update_self] at e'; rw [update_of_ne ne] at e
    exact .inr ⟨j, mem_range.2 (hN j (by simp [e])), by rw [e, Option.some.inj e']; rfl⟩
  · rw [update_of_ne c] at e; rw [update_of_ne c'] at e'
    exact .inl ⟨j, j', v, ne, e, e'⟩
theorem Φ_step (x : Move S.X S.Off) (u : Ghost S) (h : Under u) : mean (hostL g a x u) (fun w => Φ a w.2) ≤ Φ a u := by
  rcases hostL_cases g a x u with ⟨k, msg, r, o, t, rfl, hk, hs, e⟩ | e
  · obtain ⟨f, hf⟩ : ∃ f, free S u.st = f + 1 := ⟨_, (free_open S hk hs ⟨[], 0, 0, 0⟩).symm⟩
    have hf' (e) : free S { u.st with sessions := update u.st.sessions k (some e) } = f :=
      Nat.add_right_cancel ((free_open S hk hs e).trans hf)
    rw [e, mean_map]
    calc _ ≤ mean S.nonce fun y => ind (Twice u.N) +
          (∑ j ∈ range S.cap, ind (w1Encode (S.point o (shown a r y)) = w1Encode ((u.N j).getD 0))) + f * (S.cap * top S a.2) := by
          refine mean_mono _ fun y _ => ?_
          simp only [Φ, hf']
          gcongr
          exact ((ind_mono (twice_update h.2.1)).trans (ind_or_le _ _)).trans (add_le_add le_rfl (ind_exists_mem_le _ _))
      _ ≤ ind (Twice u.N) + S.cap * top S a.2 + f * (S.cap * top S a.2) := by
          rw [mean_add_const, mean_add, mean_const, mean_sum]
          gcongr
          exact (sum_le_sum fun j _ => Env.ClearsE.mean_point_le S a.2 r o _).trans (by simp)
      _ = Φ a u := by rw [Φ, hf]; push_cast; ring
  · refine mean_le _ fun w hw => le_of_eq ?_
    simp only [Φ, free, (e w hw).1, (e w hw).2]
theorem twice_le (A : Prog (Move S.X S.Off) Move.Reply α) (u : Ghost S) (h : Under u) :
    mean (lawWith (hostL g a) A u) (fun r => ind (Twice r.2.N)) ≤ Φ a u := by
  induction A generalizing u with
  | ret x => exact (mean_pure ..).trans_le le_self_add
  | draw p k ih => exact (mean_bind ..).trans_le (mean_le _ fun b _ => ih b u h)
  | ask x k ih =>
    rw [lawWith, mean_bind]
    exact (mean_mono _ fun w hw => ih w.1 w.2 (under_step g a x u h w hw)).trans (Φ_step g a x u h)

/-! ## The last tests -/
/-- The high parts of the signatures. -/
def highs (pk : PK) (out : Bytes × List Sig) : List (Vec 8 (ZMod 16)) := out.2.map fun s => Ladder.w1At pk s (g s.ct)
theorem fx_points (pk : PK) (out : Bytes × List Sig) : fx g (points call pk out.1 out.2) = .pure (highs g pk out) :=
  Plan.fixed_mapM g (fun s => by
    rw [fixed_map, Ladder.recompute_eq, fixed_bind, fixed_digest (f := g) fun _ => rfl, PMF.pure_bind]
    exact PMF.pure_map ..) _
theorem fx_oks (pk : PK) (out : Bytes × List Sig) :
    fx g (out.2.mapM (accepts call 75 pk out.1)) = .pure (out.2.map (acc g pk out.1)) :=
  Plan.fixed_mapM g (fixed_accepts (f := g) (fun _ => rfl) pk out.1) _
/-- The value of `apartTest` on the signer below. -/
def apartAt (out : Bytes × List Sig) (v : Notes × State S) : ℝ≥0∞ :=
  fx g (apartTest (a, out, v.1) v.2.t (Env.digests v.2.sessions)) True
theorem covered (out : Bytes × List Sig) (u : Ghost S) (h : Under u) :
    fx g (winsWith S call a out u.st.t (within u.D u.st.sessions)) True ≤
      ind (Twice u.N) + ∑ i ∈ range (S.cap + 1), ind (i ∉ u.D) * apartAt g a out (vw i u) := by
  rcases ht : u.st.t with _ | t
  · simp [winsWith, fx, fixed_pure]
  by_cases tw : Twice u.N
  · rw [ind_pos tw]; exact (PMF.coe_le_one ..).trans le_self_add
  have p1 := fx_oks g (PK.of a t) out
  have p2 := fx_points g (PK.of a t) out
  have p3 := fixed_digest (g := g) (h := call) (f := g) (fun _ => rfl) (PK.of a t) out.1
  rw [fx] at p1 p2
  rw [fx, winsWith, fixed_bind, p1, PMF.pure_bind, fixed_bind, p2, PMF.pure_bind, fixed_bind, p3, PMF.pure_bind, fixed_pure,
    PMF.pure_apply]
  split_ifs with win
  swap
  · exact zero_le
  obtain ⟨ok, nd, more⟩ := of_eq_true win.symm
  set mu := muOf g (PK.of a t) out.1
  set C := (range S.cap).filter fun k => ∃ e ∈ within u.D u.st.sessions k, e.mu = mu
  obtain ⟨w, hw, out'⟩ : ∃ w ∈ highs g (PK.of a t) out, ∀ k ∈ C, u.N k ≠ some w := by
    by_contra c
    push Not at c
    have sub : (highs g (PK.of a t) out).toFinset ⊆ C.image fun k => (u.N k).getD 0 := fun w hw => by
      obtain ⟨k, hk, e⟩ := c w (List.mem_toFinset.1 hw)
      exact mem_image.2 ⟨k, hk, by rw [e]; rfl⟩
    have := (card_le_card sub).trans card_image_le
    rw [List.toFinset_card_of_nodup nd, highs, List.length_map] at this
    omega
  obtain ⟨i, hi, hD, far⟩ : ∃ i < S.cap + 1, i ∉ u.D ∧ ∀ k ≠ i, ∀ e ∈ u.st.sessions k, e.mu = mu → u.N k ≠ some w := by
    by_cases c : ∃ k, ∃ e ∈ u.st.sessions k, e.mu = mu ∧ u.N k = some w
    · obtain ⟨k, e, he, hm, hn⟩ := c
      have lt : k < S.cap := h.2.1 k (by simp [hn])
      refine ⟨k, by omega, fun d => out' k (mem_filter.2 ⟨mem_range.2 lt, e, ?_, hm⟩) hn,
        fun j ne _ _ _ c => tw ⟨j, k, w, ne, c, hn⟩⟩
      rw [within, if_pos d]; exact he
    · exact ⟨S.cap, by omega, fun d => lt_irrefl _ (h.2.2 _ d), fun k _ e he hm hn => c ⟨k, e, he, hm, hn⟩⟩
  refine le_trans ?_ (le_add_left (single_le_sum (f := fun i => ind (i ∉ u.D) * apartAt g a out (vw i u))
    (fun _ _ => zero_le) (mem_range.2 hi)))
  rw [ind_pos hD, one_mul, apartAt, show (vw i u).2.t = some t from ht, fx, apartTest, fixed_bind, p1, PMF.pure_bind, fixed_bind,
    p2, PMF.pure_bind, fixed_bind, p3, PMF.pure_bind, fixed_pure, PMF.pure_apply, if_pos]
  refine (eq_true ⟨ok, w, hw, fun k hk => ?_⟩).symm
  by_cases c : k = i
  · subst c; simp [vw]
  · simp only [vw, Env.digests, update_of_ne c, Option.map_eq_some_iff] at hk ⊢
    obtain ⟨e, he, hm⟩ := hk
    exact far k c e he hm

/-! ## The step -/
def start (s : Pair) : Ghost S := ⟨⟨s, none, 0, fun _ => none⟩, ∅, fun _ => none⟩
theorem right_value (i : ℕ) (𝒜 : Adversary S) : fx g (Env.game S apartTest (noting (skip i 𝒜))) True =
    mean (unif (Rho × Mat)) fun a => mean S.share fun s => mean (lawWith (below g a)
      ((𝒜 a).serve (skipStep i a) (sk i (start s : Ghost S))) (vw i (start s))) fun r => apartAt g a r.1.1 r.2 := by
  rw [← mean_ind_true, fx, Env.game, fixed_bind, fixed_sample, mean_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [fixed_bind, fixed_sample, mean_bind]
  refine congrArg _ (funext fun s => ?_)
  have v : vw i (start s : Ghost S) = (fun _ => none, ⟨s, none, 0, fun _ => none⟩) := by simp [vw, start]
  have e := right_eq g a (skip i 𝒜 a) ((fun _ => none, ⟨s, none, 0, fun _ => none⟩) : Notes × State S)
  rw [fx] at e
  rw [fixed_bind, noting, serve_map, fixed_map, e, v, skip, lawWith_map, mean_bind, mean_map, mean_map, mean_map]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_ind_true]
  exact congrArg (· True) (fixed_via (V := fun _ => Out) (V' := fun _ => Out) g (look fun _ => none) g (fun _ => rfl) _)
theorem fixed_guess {W : Widths} {eS μ : ℝ} (fit : S.Fit W eS μ) (𝒜 : Adversary S) : fx g (game S 𝒜) True ≤
    ∑ i ∈ range (S.cap + 1), fx g (Env.game S apartTest (noting (skip i 𝒜))) True + S.cap ^ 2 * .ofReal μ := by
  simp only [right_value]
  rw [← mean_sum, ← mean_ind_true, fx, game, fixed_bind, fixed_sample, mean_bind]
  have tops : mean (unif (Rho × Mat)) (fun a => (S.cap : ℝ≥0∞) ^ 2 * top S a.2) ≤ S.cap ^ 2 * .ofReal μ := by
    rw [mean_mul, mean_unif_prod]
    exact mul_le_mul_right (mean_le _ fun _ _ => fit.mass) _
  refine le_trans ?_ (add_le_add le_rfl tops)
  rw [← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [fixed_bind, fixed_sample, mean_bind, ← mean_sum, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  have e := left_eq g a (𝒜 a) (start s : Ghost S)
  have h0 : Under (start s : Ghost S) := ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => nomatch h⟩
  rw [fx] at e
  rw [fixed_bind, show fixed (V := fun _ => Out) g ((𝒜 a).serve (step S a) (⟨s, none, 0, fun _ => none⟩, ∅)) = _ from e,
    mean_bind, mean_map]
  simp only [mean_ind_true]
  refine (mean_mono _ fun r hr => covered g a r.1 r.2 (lawWith_inv (under_step g a) (𝒜 a) h0 r hr)).trans ?_
  rw [mean_add, mean_sum, add_comm]
  refine add_le_add (sum_le_sum fun i _ => follows g a i (apartAt g a) (𝒜 a) _) ((twice_le g a (𝒜 a) _ h0).trans_eq ?_)
  have n0 : ¬ Twice (start s : Ghost S).N := fun ⟨_, _, _, _, c, _⟩ => by cases c
  rw [Φ, ind_neg n0, zero_add, show free S (start s : Ghost S).st = S.cap from Env.ClearsE.free_start S s,
    sq, mul_assoc]
end ShortLived.Answered.Guessing

namespace ShortLived.Answered
open Common Finset
theorem guess : Guess := fun S W eS μ fit 𝒜 => by
  have h := Threshold.Witness.lazy_le_sum (fun _ : Bytes => unif Out) (range (S.cap + 1)) (game S 𝒜)
    (fun i => Env.game S apartTest (noting (skip i 𝒜))) _ (fun _ => none) fun g => Guessing.fixed_guess g fit 𝒜
  have top (p : Prg Prop) : lazy (fun _ : Bytes => unif Out) p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
  have c : (S.cap : ENNReal) ^ 2 * .ofReal μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
  have s := ENNReal.sum_ne_top.2 fun i (_ : i ∈ range (S.cap + 1)) => top (Env.game S apartTest (noting (skip i 𝒜)))
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨s, c⟩) h
  rw [ENNReal.toReal_add s c, ENNReal.toReal_sum fun i _ => top _, ENNReal.toReal_mul, ENNReal.toReal_ofReal fit.mass_nonneg,
    ENNReal.toReal_pow, ENNReal.toReal_natCast] at this
  simp only [chance, Env.chance, Pr, Ladder.law_eq_lazy]
  linarith
end ShortLived.Answered
