import Ml87.Nilas.Proof.CountPlan
import Ml87.Nilas.Proof.LateTop
-- A copy of `Nilas.Proof.CountSplits` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The split for approvals counted at Answer, and the whole verifier -/
noncomputable section
namespace Nilas.LateSteps
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.Late
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {a : Rho × Mat} {out : Output I}
theorem fixed_cwins (g : Leak.Seen P I) : fixed γ (Count.wins P I a out g) True = mean (vouchTests γ g.1 a out) fun vs =>
    ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧ Passed out k.1 vs ∧
      Count.Few a g p (vouchOf γ a out) (muF γ a out) out.sigs.length) := by
  rw [← mean_ind_true]
  have hd : fixed γ (digest (hashH (IK := I.PK) (b := P.b)) (out.c.pk a) (formatted out.ctx out.M)) = .pure (muF γ a out) :=
    Hop.fixed_eval γ (noDraw_digest _ _)
  simp only [Count.wins, G, fixed_seq, fixed_tests, fixed_call, hd, PMF.pure_bind, fixed_pure, mean_bind, mean_pure]
  rfl
theorem fixed_passes_few (g : State P I) : fixed γ (Steps.passesIf P I (Count.honestFew P I) (a, out, g)) True =
    ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ (pointsOf γ a out).Nodup ∧
      ∃ ℓ, Count.Alive a g (vouchOf γ a out) (Count.tried · (muF γ a out) < out.sigs.length) ℓ) := by
  rw [← mean_ind_true]
  have e (s) : fixed γ ((·.2.1) <$> recompute hashH (out.c.pk a) (formatted out.ctx out.M) s) =
    .pure (pointOf γ (out.c.pk a) s) := rfl
  have hd : fixed γ (Count.muOf P I a out) = .pure (muF γ a out) := Hop.fixed_eval γ (noDraw_digest _ _)
  simp only [Steps.passesIf, certVouch, Count.honestFew, G, fixed_seq, fixed_tests, fixed_call, PMF.pure_bind, fixed_pure, mean_pure,
    fixed_mapM_pure γ e, hd]
  rfl
theorem fixed_cvwins (g : Leak.Seen P I) : fixed γ (Count.verifiedWins P I a out g) True = passes γ a out *
    ind (out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
      out.L.key j = some k.1 ∧ Count.Few a g p (vouchOf γ a out) (muF γ a out) out.sigs.length) := by
  have hd : fixed γ (digest (hashH (IK := I.PK) (b := P.b)) (out.c.pk a) (formatted out.ctx out.M)) = .pure (muF γ a out) :=
    Hop.fixed_eval γ (noDraw_digest _ _)
  rw [Split.passes, ← mean_ind_true, ← mean_ind_true]
  simp only [Count.verifiedWins, G, Split.fixed_seq, Split.fixed_call, hd, PMF.pure_bind, Split.fixed_pure, mean_bind, mean_pure]
  by_cases c : out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
      out.L.key j = some k.1 ∧ Count.Few a g p (vouchOf γ a out) (muF γ a out) out.sigs.length
  · rw [ind_pos c, mul_one]
    exact congrArg _ (funext fun ok => congrArg ind (propext ⟨fun h => h.1, fun h => ⟨h, c⟩⟩))
  · rw [ind_neg c, mul_zero]
    exact le_antisymm (mean_le _ fun ok _ => (ind_neg fun h => c h.2).le) zero_le
theorem cvwins_le (g : Leak.Seen P I) : fixed γ (Count.verifiedWins P I a out g) True ≤ fixed γ (Count.wins P I a out g) True := by
  rw [fixed_cvwins, fixed_cwins]
  by_cases h0 : Split.passes γ a out = 0
  · simp [h0]
  by_cases win : out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
      out.L.key j = some k.1 ∧ Count.Few a g p (vouchOf γ a out) (muF γ a out) out.sigs.length
  swap
  · rw [ind_neg win, mul_zero]; exact zero_le
  have T := tests_of γ h0
  rw [ind_pos win, mul_one]
  obtain ⟨nd, ne, j, hj, p, k, hk, hc, hL, ha⟩ := win
  obtain ⟨x, hx⟩ := first_place γ T hj hL
  refine (passes_le γ (j := x.1) (σ := x.2) (List.mem_of_find?_eq_some hx) (by simpa using List.find?_some hx)).trans ?_
  rw [← mean_passed γ T hk hx]
  exact mean_ind_mono _ fun vs _ h => ⟨T, nd, ne, p, k, hk, hc, h, ha⟩
theorem lwins_le (g : Leak.Seen P I) : fixed γ (Late.wins P I a out g) True ≤ fixed γ (Count.wins P I a out g) True := by
  rw [fixed_lwins, fixed_cwins]
  refine mean_ind_mono _ fun vs _ ⟨T, nd, ne, p, k, hk, hc, hp, un⟩ => ⟨T, nd, ne, p, k, hk, hc, hp, fun f => ?_⟩
  obtain ⟨ℓ, nl, r, hr, rp, rv, ns⟩ := un f
  refine ⟨ℓ, nl, r, hr, rp, rv, lt_of_eq_of_lt (List.countP_eq_zero.2 fun e he c => ns ?_) (List.length_pos_iff.2 ne)⟩
  obtain ⟨β, hβ, hm⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true c)
  exact ⟨e, he, β, hβ, hm⟩
variable [Inhabited I.Sig]
/-- Run `ℓ` never leaked, finished on `v` and used up fewer nonces bound to `mu` than there are signatures, and its party is named and was never corrupted. -/
def FewRun (a : Rho × Mat) (out : Output I) (g : Leak.Seen P I) (v : Vouch) (mu : Bytes) (ℓ : ℕ) : Prop :=
  ℓ ∉ g.2 ∧ ∃ r k, g.1.runs ℓ = some r ∧ g.1.keys[r.p]? = some k ∧ r.p ∉ g.1.corrupt ∧ (∃ j ∈ out.c.S, out.L.key j = some k.1) ∧
    out.sigs ≠ [] ∧ r.vouch a = some v ∧ Count.tried r mu < out.sigs.length
/-- The split at one end of the game. -/
theorem split_endN {n w : ℕ} {g : Leak.Seen P I} (hn : g.1.keys.length = n) (hs : out.sigs.length ≤ w) :
    fixed γ (Count.wins P I a out g) True ≤ ∑ p ∈ Finset.range n, lforged γ p (a, out, g.1) +
      (if 1 < w then fixed γ (msisEnd P I (a, out, g.1)) True else 0) +
      ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ (pointsOf γ a out).Nodup ∧ ∃ ℓ, FewRun a out g (vouchOf γ a out) (muF γ a out) ℓ) := by
  rw [fixed_cwins]
  by_cases T : TestsOK γ a out ∧ out.sigs.Nodup
  swap
  · exact (mean_le _ fun vs _ => (ind_neg fun h => T ⟨h.1, h.2.1⟩).le).trans zero_le
  obtain ⟨T, nd⟩ := T
  by_cases run : ∃ ℓ, FewRun a out g (vouchOf γ a out) (muF γ a out) ℓ
  · refine (mean_ind_le_one _ _).trans ?_
    by_cases np : (pointsOf γ a out).Nodup
    · rw [ind_pos ⟨T, nd, np, run⟩]; exact le_add_self
    · have : 1 < w := by
        by_contra c
        refine np ?_
        have l : (pointsOf γ a out).length ≤ 1 := by rw [pointsOf, List.length_map]; omega
        match pointsOf γ a out, l with
        | [], _ => exact List.nodup_nil
        | [_], _ => exact List.nodup_singleton _
      obtain ⟨ℓ, -, r, k, -, -, -, -, -, hv, -⟩ := run
      rw [if_pos this, twice_solves γ g.1 (formed_of_tests γ T) nd np (Run.vouch_pk hv).2]
      exact le_add_self.trans le_self_add
  · refine le_trans ?_ (le_self_add.trans le_self_add)
    refine le_trans (b := mean (vouchTests γ g.1 a out) fun vs => ind (∃ p ∈ Finset.range n, ∃ k, g.1.keys[p]? = some k ∧
      Named out g.1 p ∧ (¬ ∃ ℓ, Plan.FinishedOn a g.1 p (vouchOf γ a out) ℓ) ∧ Passed out k.1 vs)) (mean_ind_mono _ fun vs hv h => ?_)
      ((mean_ind_exists_le _ _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    · obtain ⟨_, _, ne, p, k, hk, hc, hp, un⟩ := h
      obtain ⟨j, hj, hL⟩ := Passed.place γ hv hp
      refine ⟨p, Finset.mem_range.2 (hn ▸ (List.getElem?_eq_some_iff.1 hk).1), k, hk, ⟨j, hj, k, hk, hc, hL, trivial⟩,
        fun f => ?_, hp⟩
      obtain ⟨ℓ, nl, r, hr, rfl, hv, ns⟩ := un f
      exact run ⟨ℓ, nl, r, k, hr, hk, hc, ⟨j, hj, hL⟩, ne, hv, ns⟩
    · unfold lforged
      dsimp only
      cases hk : g.1.keys[p]? with
      | none => exact (mean_le _ fun vs _ => (ind_neg fun ⟨_, h, _⟩ => nomatch h).le)
      | some k =>
        dsimp only
        by_cases W : Named out g.1 p ∧ ¬ ∃ ℓ, Plan.FinishedOn a g.1 p (vouchOf γ a out) ℓ
        swap
        · exact (mean_le _ fun vs _ => (ind_neg fun ⟨_, _, h, h', _⟩ => W ⟨h, h'⟩).le).trans zero_le
        rw [ind_pos ⟨T, W.1, W.2⟩, one_mul]
        obtain ⟨⟨j, hj, k', hk', -, hL, -⟩, -⟩ := W
        obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
        obtain ⟨x, hx⟩ := first_place γ T hj hL
        refine (mean_ind_mono _ fun vs _ ⟨_, e, _, _, h⟩ => Option.some.inj e ▸ h).trans (mean_passed γ T hk hx).le |>.trans_eq ?_
        simp only [firstVouch, hx, Option.elim]
end Nilas.LateSteps

namespace Nilas.Leak
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans)
/-- The tests pass, at most `U` runs were made, and one run is free. -/
def SoundN (U : ℕ) (a : Rho × Mat) (out : Output I) (g : Seen P I) : Prop :=
  TestsOK γ a out ∧ out.sigs.Nodup ∧ (pointsOf γ a out).Nodup ∧ g.1.next ≤ U ∧
    ∃ ℓ, FewRun a out g (vouchOf γ a out) (muF γ a out) ℓ
section Sound
variable (a : Rho × Mat) {K : List (I.PK × I.SK)} {U : ℕ}
theorem sound_lastN {out : Output I} {g : Seen P I} {s : Kept P I} {t : State P I} (h : Rel K U g s t) :
    ind (SoundN γ U a out g) ≤ fixed γ (Steps.passesIf P I (Count.honestFew P I) (a, out, t)) True := by
  rw [fixed_passes_few]
  refine ind_mono fun ⟨T, nd, np, _, ℓ, nl, r, k, er, hk, hc, pl, ne, hv, few⟩ => ⟨T, nd, np, ℓ, ?_⟩
  have e : s.1.runs ℓ = none := by
    cases e : s.1.runs ℓ with
    | none => rfl
    | some y =>
      obtain ⟨e1, e2⟩ := h.taken ℓ y e
      rw [er] at e1; cases e1
      exact (e2.elim nl hc).elim
  obtain ⟨-, -, f3, f4⟩ := h.free ℓ r e er
  exact ⟨_, f3, f4, hv, few⟩
theorem sound_fromN (𝒜 : Adversary P I) :
    (mean (fixed γ (((𝒜 (a, K.map (·.1))).serve (host P I a) (⟨K, [], fun _ => none, 0, []⟩, [])).via (signing P I K)))
      fun r => ind (SoundN γ U a r.1 r.2)) ≤
    mean (fixed γ (((spread P I K.length U 𝒜 (a, (copies U K).map (·.1))).serve (Nilas.host P I a)
      ⟨copies U K, [], fun _ => none, 0, []⟩).via (signing P I (copies U K))))
      fun r => fixed γ (Steps.passesIf P I (Count.honestFew P I) (a, r.1, r.2)) True := by
  rw [Common.via_serve, Common.via_serve, Split.fixed_serve, Split.fixed_serve]
  have f := law_fetch γ a (K := K) (U := U) ⟨copies U K, [], fun _ => none, 0, []⟩ rfl rfl (List.range K.length) []
    fun p hp => List.mem_range.1 hp
  have e : lawWith (answers γ a (copies U K)) (spread P I K.length U 𝒜 (a, (copies U K).map (·.1)))
      ⟨copies U K, [], fun _ => none, 0, []⟩ = (lawWith (within γ a K U) (𝒜 (a, K.map (·.1)))
        ((⟨K, [], fun _ => none, 0, []⟩, []), ⟨copies U K, (List.range K.length).reverse ++ [], fun _ => none, 0, []⟩)).map
        fun r => (r.1, r.2.2) := by
    rw [spread, lawWith_seq, fetch, lawWith_map, f, PMF.pure_map, PMF.pure_bind, all_keys, lawWith_map, lawWith_serve,
      PMF.map_comp]
    rfl
  refine le_trans ?_ ((congrArg (mean · _) e).trans (mean_map ..)).ge
  refine related (h₁ := above γ a K) (h₂ := within γ a K U) (fun g u => Rel K U g u.1 u.2) (fun g => U < g.1.next)
    (step_le γ a) (fun x g b r hr => b.trans_le (Split.fixed_leaves γ (Nilas.leaves_via (next_grows a x g) _) r hr))
    (fun out g u r => sound_lastN γ a r) (fun out g b => ind_neg fun s => absurd s.2.2.2.1 (not_le.2 b)) _ ?_
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ => rfl,
    fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun j hj => ?_, fun _ _ _ _ _ => le_rfl⟩
  simpa using hj
theorem sound_leN (n : ℕ) (𝒜 : Adversary P I) : (mean (fixed γ (run P I n 𝒜)) fun x => ind (SoundN γ U x.1 x.2.1 x.2.2)) ≤
    fixed γ (runC P I n U (spread P I n U 𝒜) >>= Steps.passesIf P I (Count.honestFew P I)) True := by
  rw [← mean_ind_true]
  simp only [run, runC, Split.fixed_seq, Split.fixed_sample, Split.fixed_pure, mean_bind, mean_pure, mean_ind_true]
  refine mean_mono _ fun a _ => mean_mono _ fun made _ => ?_
  have := sound_fromN γ a (K := List.ofFn made) (U := U) 𝒜
  rwa [List.length_ofFn] at this
end Sound
variable [Inhabited I.Sig]
theorem split_fixedN {n qS U w : ℕ} {𝒜 : Adversary P I} (h : Moves P I 𝒜 qS U w) :
    fixed γ (Late.gameOf P I (Count.wins P I) n 𝒜) True ≤ ∑ p ∈ Finset.range n, fixed γ (eufGame P I n p 𝒜) True +
      fixed γ (if 1 < w then run P I n 𝒜 >>= fun x => msisEnd P I (bare x) else pure False) True +
      mean (fixed γ (run P I n 𝒜)) fun x => ind (SoundN γ U x.1 x.2.1 x.2.2) := by
  have hm : mean (fixed γ (run P I n 𝒜)) (fun x => if 1 < w then fixed γ (msisEnd P I (bare x)) True else 0) ≤
      fixed γ (if 1 < w then run P I n 𝒜 >>= fun x => msisEnd P I (bare x) else pure False) True := by
    split_ifs
    · rw [← mean_ind_true, fixed_seq, mean_bind]; simp only [mean_ind_true]; exact le_rfl
    · simp
  rw [fixed_gameOfL]
  refine le_trans ?_ (add_le_add (add_le_add (Finset.sum_le_sum fun p hp => lforged_leL γ (Finset.mem_range.1 hp) 𝒜) hm) le_rfl)
  rw [← mean_sum, ← mean_add, ← mean_add]
  refine mean_mono _ fun x hx => ?_
  obtain ⟨hn, hs, hU⟩ := fixed_leaves γ (leaves_run (n := n) h) _ hx
  obtain ⟨a, out, g⟩ := x
  exact (split_endN γ hn hs).trans (add_le_add le_rfl (ind_mono fun ⟨T, nd, np, run⟩ => ⟨T, nd, np, hU, run⟩))
theorem to_honestN {n qS U w : ℕ} {𝒜 : Adversary P I} (h : Moves P I 𝒜 qS U w) : Count.chance P I n 𝒜 ≤
    outside P I n w 𝒜 + (real P I).prob (runC P I n U (spread P I n U 𝒜) >>= Steps.passesIf P I (Count.honestFew P I)) := by
  let q : Option (Option ℕ) → Code I.PK P.b Prop := fun
    | none => runC P I n U (spread P I n U 𝒜) >>= Steps.passesIf P I (Count.honestFew P I)
    | some none => if 1 < w then run P I n 𝒜 >>= fun x => msisEnd P I (bare x) else pure False
    | some (some p) => eufGame P I n p 𝒜
  have := le_sum_of_fixed Point.law (Finset.insertNone (Finset.insertNone (Finset.range n))) (Late.gameOf P I (Count.wins P I) n 𝒜) q
    fun γ => by
      simp only [Finset.sum_insertNone, q]
      refine ((split_fixedN γ h).trans (add_le_add le_rfl (sound_leN γ n 𝒜))).trans_eq ?_
      ac_rfl
  simp only [Finset.sum_insertNone, q] at this
  have top (p : Code I.PK P.b Prop) : lazy Point.law p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
  have sum := ENNReal.sum_ne_top.2 fun p (_ : p ∈ Finset.range n) => top (eufGame P I n p 𝒜)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, ENNReal.add_ne_top.2 ⟨top _, sum⟩⟩) this
  rw [ENNReal.toReal_add (top _) (ENNReal.add_ne_top.2 ⟨top _, sum⟩), ENNReal.toReal_add (top _) sum,
    ENNReal.toReal_sum fun p _ => top _] at this
  have hm : (lazy Point.law (if 1 < w then run P I n 𝒜 >>= fun x => msisEnd P I (bare x) else pure False)
      (fun _ => none) True).toReal = if 1 < w then World.rom.msis87 (toMsis P I n 𝒜) else 0 := by
    split_ifs
    · exact (msis_eq n 𝒜).symm
    · show (PMF.pure False True).toReal = 0
      simp
  simp only [outside, euf_eq, Count.chance, World.prob, real, via_self, ← hm]
  linarith
end Nilas.Leak

namespace Nilas.Count
open Common
theorem splits : Splits := fun _ _ _ _ _ _ _ _ h => Leak.to_honestN h
theorem covers_all : Covers := fun P I n 𝒜 => by
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_, ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_⟩
  · simpa using Split.le_sum_of_fixed Point.law {()} (Late.gameOf P I (verifiedWins P I) n 𝒜)
      (fun _ => Late.gameOf P I (wins P I) n 𝒜) fun γ => by
        rw [Finset.sum_singleton, Leak.fixed_gameOfL, Leak.fixed_gameOfL]
        exact mean_mono _ fun x _ => LateSteps.cvwins_le γ _
  · simpa using Split.le_sum_of_fixed Point.law {()} (Late.gameOf P I (Late.wins P I) n 𝒜)
      (fun _ => Late.gameOf P I (wins P I) n 𝒜) fun γ => by
        rw [Finset.sum_singleton, Leak.fixed_gameOfL, Leak.fixed_gameOfL]
        exact mean_mono _ fun x _ => LateSteps.lwins_le γ _
end Nilas.Count
