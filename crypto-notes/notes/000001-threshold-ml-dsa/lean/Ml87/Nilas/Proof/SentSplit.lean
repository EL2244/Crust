import Ml87.Nilas.Proof.SentNotes
import Ml87.Nilas.Proof.SentEarly
-- A copy of `Nilas.Proof.SentSplit` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The split for the responses that left, and `spread` with marks -/
noncomputable section
namespace Nilas.Sent
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps Nilas.Count
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {a : Rho × Mat} {out : Output I}

/-! ## The game's run, and the tests at its end -/
variable (P I) in
def run (n : ℕ) (𝒜 : Leak.Adversary P I) : Code I.PK P.b ((Rho × Mat) × Output I × Noted P I) := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ((⟨keys, [], fun _ => none, 0, []⟩, []), ⟨fun _ => [], []⟩)).via
    (signing P I keys)
  pure (a, r.1, r.2)
theorem fixed_gameOf (wins : Rho × Mat → Output I → Noted P I → Code I.PK P.b Prop) (n : ℕ) (𝒜 : Leak.Adversary P I) :
    fixed γ (gameOf P I wins n 𝒜) True = mean (fixed γ (run P I n 𝒜)) fun x => fixed γ (wins x.1 x.2.1 x.2.2) True := by
  have e : gameOf P I wins n 𝒜 = run P I n 𝒜 >>= fun x => wins x.1 x.2.1 x.2.2 := by
    simp only [gameOf, run, LawfulMonad.bind_assoc, pure_bind]
  rw [e, ← mean_ind_true, fixed_seq, mean_bind]
  simp only [mean_ind_true]
theorem serve_drop {α : Type} (a : Rho × Mat) (A : Prog (Leak.Call P I) (Leak.Reply P I) α) (t : Noted P I) :
    A.serve (Leak.host P I a) t.1 = (fun r => (r.1, r.2.1)) <$> A.serve (host P I a) t := by
  induction A generalizing t with
  | ret x => rfl
  | draw d f ih => exact congrArg (Prog.draw d) (funext fun b => ih b t)
  | ask x f ih =>
    simp only [Prog.serve, host, ← Ladder.bind_def, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 (r.2, note x r.1 t.2))
theorem serve_quiet {α : Type} (a : Rho × Mat) (A : Prog (Move P I) Move.Reply α) (t : State P I × Notes) :
    (A.via fun x => call (R := Leak.Reply P I) (.inl x)).serve (host P I a) ((t.1, []), t.2) =
      (fun r => (r.1, (r.2.1, []), r.2.2)) <$> A.serve (fun x (t : State P I × Notes) =>
        (fun r => (r.1, r.2, note (.inl x) r.1 t.2)) <$> Nilas.host P I a x t.1) t := by
  induction A generalizing t with
  | ret x => rfl
  | draw d f ih => exact congrArg (Prog.draw d) (funext fun b => ih b t)
  | ask x f ih =>
    show (host P I a (.inl x) ((t.1, []), t.2) >>= fun r => ((f r.1).via _).serve (host P I a) r.2) = _
    simp only [Prog.serve, host, Leak.host, ← Ladder.bind_def, _root_.map_bind, bind_map_left, Functor.map_map]
    exact congrArg _ (funext fun r => ih r.1 (r.2, note (.inl x) r.1 t.2))
theorem noLeak_all : NoLeak := fun P I n 𝒜 => by
  refine congrArg (fun p => (lazy Point.law p (fun _ => none) True).toReal) ?_
  simp only [quietGame, gameOf, Leak.quiet]
  refine congrArg _ (funext fun a => congrArg _ (funext fun ks => ?_))
  rw [serve_quiet a _ (⟨List.ofFn ks, [], fun _ => none, 0, []⟩, ⟨fun _ => [], []⟩), Common.via_map, bind_map_left]
/-- The notes change nothing in the run. -/
theorem mean_drop (n : ℕ) (𝒜 : Leak.Adversary P I) (F : (Rho × Mat) × Output I × Leak.Seen P I → ℝ≥0∞) :
    mean (fixed γ (Leak.run P I n 𝒜)) F = mean (fixed γ (run P I n 𝒜)) fun x => F (x.1, x.2.1, x.2.2.1) := by
  simp only [Leak.run, run, fixed_seq, fixed_pure, mean_bind, mean_pure]
  refine congrArg _ (funext fun a => congrArg _ (funext fun ks => ?_))
  rw [serve_drop a _ ((⟨List.ofFn ks, [], fun _ => none, 0, []⟩, []), ⟨fun _ => [], []⟩), Common.via_map, fixed_map, mean_map]
theorem law_host (a : Rho × Mat) (K) : (fun x t => fixed γ ((host P I a x t).via (signing P I K))) = aboveN γ a K := by
  funext x t; rw [host, Common.via_map, fixed_map]; rfl
theorem true_run (n : ℕ) (𝒜 : Leak.Adversary P I) : ∀ x ∈ (fixed γ (run P I n 𝒜)).support, True' γ x.1 x.2.2 := by
  intro x hx
  simp only [run, fixed_seq, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, ks, -, r, hr, rfl⟩ := hx
  rw [Common.via_serve, Split.fixed_serve, law_host] at hr
  refine lawWith_inv (Inv := True' γ a) (fun x t h y hy => ?_) _ (true_start _) r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact (h.step x z hz).1
theorem fixed_swins (g : Noted P I) : fixed γ (Sent.wins P I a out g) True = mean (vouchTests γ g.1.1 a out) fun vs =>
    ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ p k, g.1.1.keys[p]? = some k ∧ p ∉ g.1.1.corrupt ∧ Passed out k.1 vs ∧
      Few a g p (vouchOf γ a out) (formatted out.ctx out.M) out.sigs.length) := by
  rw [← mean_ind_true]
  simp only [Sent.wins, G, fixed_seq, fixed_tests, fixed_call, PMF.pure_bind, fixed_pure, mean_bind, mean_pure]
  rfl
theorem fixed_svwins (g : Noted P I) : fixed γ (Sent.verifiedWins P I a out g) True = passes γ a out *
    ind (out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.1.keys[p]? = some k ∧ p ∉ g.1.1.corrupt ∧
      out.L.key j = some k.1 ∧ Few a g p (vouchOf γ a out) (formatted out.ctx out.M) out.sigs.length) := by
  rw [Split.passes, ← mean_ind_true, ← mean_ind_true]
  simp only [Sent.verifiedWins, G, Split.fixed_seq, Split.fixed_call, PMF.pure_bind, Split.fixed_pure, mean_bind, mean_pure]
  by_cases c : out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.1.keys[p]? = some k ∧ p ∉ g.1.1.corrupt ∧
      out.L.key j = some k.1 ∧ Few a g p (vouchOf γ a out) (formatted out.ctx out.M) out.sigs.length
  · rw [ind_pos c, mul_one]
    exact congrArg _ (funext fun ok => congrArg ind (propext ⟨fun h => h.1, fun h => ⟨h, c⟩⟩))
  · rw [ind_neg c, mul_zero]
    exact le_antisymm (mean_le _ fun ok _ => (ind_neg fun h => c h.2).le) zero_le
theorem svwins_le (g : Noted P I) : fixed γ (Sent.verifiedWins P I a out g) True ≤ fixed γ (Sent.wins P I a out g) True := by
  rw [fixed_svwins, fixed_swins]
  by_cases h0 : Split.passes γ a out = 0
  · simp [h0]
  by_cases win : out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.1.keys[p]? = some k ∧ p ∉ g.1.1.corrupt ∧
      out.L.key j = some k.1 ∧ Few a g p (vouchOf γ a out) (formatted out.ctx out.M) out.sigs.length
  swap
  · rw [ind_neg win, mul_zero]; exact zero_le
  have T := tests_of γ h0
  rw [ind_pos win, mul_one]
  obtain ⟨nd, ne, j, hj, p, k, hk, hc, hL, ha⟩ := win
  obtain ⟨x, hx⟩ := first_place γ T hj hL
  refine (passes_le γ (j := x.1) (σ := x.2) (List.mem_of_find?_eq_some hx) (by simpa using List.find?_some hx)).trans ?_
  rw [← mean_passed γ T hk hx]
  exact mean_ind_mono _ fun vs _ h => ⟨T, nd, ne, p, k, hk, hc, h, ha⟩
theorem cwins_le {t : Noted P I} (h : True' γ a t) : fixed γ (Count.wins P I a out t.1) True ≤ fixed γ (wins P I a out t) True := by
  rw [fixed_cwins, fixed_swins]
  refine mean_ind_mono _ fun vs _ ⟨T, nd, ne, p, k, hk, hc, hp, un⟩ => ⟨T, nd, ne, p, k, hk, hc, hp, fun f => ?_⟩
  obtain ⟨ℓ, nl, r, hr, rp, rv, few⟩ := un f
  refine ⟨ℓ, nl, ⟨r, hr, rp, rv⟩, ?_⟩
  rcases h.sent ℓ (formatted out.ctx out.M) with e | ⟨q, v, hq, hv, le⟩
  · exact e.trans_lt (List.length_pos_iff.2 ne)
  · cases hr.symm.trans hq
    cases rv.symm.trans hv
    exact le.trans_lt few
theorem covers_all : Covers := fun P I n 𝒜 => by
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_, ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_⟩
  · simpa using le_sum_of_fixed Point.law {()} (gameOf P I (verifiedWins P I) n 𝒜) (fun _ => gameOf P I (wins P I) n 𝒜) fun γ => by
      rw [Finset.sum_singleton, fixed_gameOf, fixed_gameOf]
      exact mean_mono _ fun x _ => svwins_le γ _
  · simpa using le_sum_of_fixed Point.law {()} (Late.gameOf P I (Count.wins P I) n 𝒜) (fun _ => gameOf P I (wins P I) n 𝒜) fun γ => by
      rw [Finset.sum_singleton, Leak.fixed_gameOfL, fixed_gameOf, mean_drop]
      exact mean_mono _ fun x hx => cwins_le γ (true_run γ n 𝒜 x hx)
/-- Run `ℓ` never leaked, finished on `v` and sent fewer responses on the message than there are signatures, and its party was never
corrupted. -/
def SentRun (a : Rho × Mat) (out : Output I) (g : Noted P I) (v : Vouch) (ℓ : ℕ) : Prop :=
  ℓ ∉ g.1.2 ∧ ∃ r, g.1.1.runs ℓ = some r ∧ r.p ∉ g.1.1.corrupt ∧ r.vouch a = some v ∧
    g.2.sent.count (ℓ, formatted out.ctx out.M) < out.sigs.length
section
variable [Inhabited I.Sig]
/-- The split at one end of the game. -/
theorem split_endS {n w : ℕ} {g : Noted P I} (hn : g.1.1.keys.length = n) (hs : out.sigs.length ≤ w) :
    fixed γ (Sent.wins P I a out g) True ≤ ∑ p ∈ Finset.range n, lforged γ p (a, out, g.1.1) +
      (if 1 < w then fixed γ (msisEnd P I (a, out, g.1.1)) True else 0) +
      ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ (pointsOf γ a out).Nodup ∧ ∃ ℓ, SentRun a out g (vouchOf γ a out) ℓ) := by
  rw [fixed_swins]
  by_cases T : TestsOK γ a out ∧ out.sigs.Nodup
  swap
  · exact (mean_le _ fun vs _ => (ind_neg fun h => T ⟨h.1, h.2.1⟩).le).trans zero_le
  obtain ⟨T, nd⟩ := T
  by_cases run : ∃ ℓ, SentRun a out g (vouchOf γ a out) ℓ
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
      obtain ⟨ℓ, -, r, -, -, hv, -⟩ := run
      rw [if_pos this, twice_solves γ g.1.1 (formed_of_tests γ T) nd np (Run.vouch_pk hv).2]
      exact le_add_self.trans le_self_add
  · refine le_trans ?_ (le_self_add.trans le_self_add)
    refine le_trans (b := mean (vouchTests γ g.1.1 a out) fun vs => ind (∃ p ∈ Finset.range n, ∃ k, g.1.1.keys[p]? = some k ∧
      Named out g.1.1 p ∧ (¬ ∃ ℓ, Plan.FinishedOn a g.1.1 p (vouchOf γ a out) ℓ) ∧ Passed out k.1 vs)) (mean_ind_mono _ fun vs hv h => ?_)
      ((mean_ind_exists_le _ _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    · obtain ⟨_, _, ne, p, k, hk, hc, hp, un⟩ := h
      obtain ⟨j, hj, hL⟩ := Passed.place γ hv hp
      refine ⟨p, Finset.mem_range.2 (hn ▸ (List.getElem?_eq_some_iff.1 hk).1), k, hk, ⟨j, hj, k, hk, hc, hL, trivial⟩,
        fun f => ?_, hp⟩
      obtain ⟨ℓ, nl, ⟨r, hr, rfl, hv⟩, ns⟩ := un f
      exact run ⟨ℓ, nl, r, hr, hc, hv, ns⟩
    · unfold lforged
      dsimp only
      cases hk : g.1.1.keys[p]? with
      | none => exact (mean_le _ fun vs _ => (ind_neg fun ⟨_, h, _⟩ => nomatch h).le)
      | some k =>
        dsimp only
        by_cases W : Named out g.1.1 p ∧ ¬ ∃ ℓ, Plan.FinishedOn a g.1.1 p (vouchOf γ a out) ℓ
        swap
        · exact (mean_le _ fun vs _ => (ind_neg fun ⟨_, _, h, h', _⟩ => W ⟨h, h'⟩).le).trans zero_le
        rw [ind_pos ⟨T, W.1, W.2⟩, one_mul]
        obtain ⟨⟨j, hj, k', hk', -, hL, -⟩, -⟩ := W
        obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
        obtain ⟨x, hx⟩ := first_place γ T hj hL
        refine (mean_ind_mono _ fun vs _ ⟨_, e, _, _, h⟩ => Option.some.inj e ▸ h).trans (mean_passed γ T hk hx).le |>.trans_eq ?_
        simp only [firstVouch, hx, Option.elim]
end

/-! ## `spread` with marks below -/
section Spread
open Nilas.Leak
variable (a) {K : List (I.PK × I.SK)} {U : ℕ}
def answersD (K : List (I.PK × I.SK)) (x : Move P I) (t : State P I × Marks) : PMF (x.Reply × State P I × Marks) :=
  (answers γ a K x t.1).map fun r => (r.1, r.2, mark x r.1 t.1 t.2)
def isAnswer : Move P I → Bool | .answer .. => true | _ => false
theorem law_quiet {α : Type} {p : Below P I α} (h : p.Calls isAnswer 0) (t : State P I) (D : Marks) :
    lawWith (answersD γ a K) p (t, D) = (lawWith (answers γ a K) p t).map fun r => (r.1, r.2, D) := by
  induction p generalizing t with
  | ret x => exact (PMF.pure_map (fun r : α × State P I => (r.1, r.2, D)) (x, t)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (h b) t)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    have e (r) : mark x r t D = D := by cases x <;> first | rfl | exact absurd h.1 (by simp [isAnswer])
    simp only [lawWith, answersD, PMF.bind_map, PMF.map_bind, e]
    exact congrArg _ (funext fun y => ih y.1 (Prog.Calls.mono (h.2 y.1) (Nat.sub_le ..)) y.2)
def markL : (x : Call P I) → Reply P I x → Kept P I → State P I → Marks → Marks
  | .inl (.answer ℓ n ops), r, s, t, D => if (s.1.runs ℓ).isSome then D else mark (.answer ℓ n ops) r t D
  | _, _, _, _, D => D
def withinD (K : List (I.PK × I.SK)) (U : ℕ) (x : Call P I) (u : Leak.Kept P I × State P I × Marks) :
    PMF (Reply P I x × Leak.Kept P I × State P I × Marks) :=
  (lawWith (answersD γ a (copies U K)) (relay P I K.length U a x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem withinD_eq (x : Call P I) (s : Leak.Kept P I) (t : State P I) (D : Marks) : withinD γ a K U x (s, t, D) =
    (within γ a K U x (s, t)).map fun y => (y.1, y.2.1, y.2.2, markL x y.1 s t D) := by
  have q (x s') := quiet_onKept (a := a) (o := isAnswer (P := P) (I := I)) (fun _ => rfl) x s'
  have tk (pick) : (takeOver P I K.length pick s).Calls isAnswer 0 :=
    (calls_takeOver (k := 0) (fun _ => le_rfl) pick s).mono (by simp)
  have quiet (h : (relay P I K.length U a x s).Calls isAnswer 0) (e : ∀ r, markL x r s t D = D) : withinD γ a K U x (s, t, D) =
      (within γ a K U x (s, t)).map fun y => (y.1, y.2.1, y.2.2, markL x y.1 s t D) := by
    simp only [withinD, within, law_quiet γ a h, PMF.map_comp, e]; rfl
  rcases x with x | ℓ
  swap
  · exact quiet (tk _).map fun _ => rfl
  cases x with
  | point x => exact quiet (Prog.Calls.call _).map fun _ => rfl
  | offer p L i => exact quiet (calls_relayOffer fun _ => le_rfl) fun _ => rfl
  | other p ctx M => exact quiet (q ..) fun _ => rfl
  | corrupt p => exact quiet (Prog.Calls.bind_le (tk _) (fun _ => q ..) le_rfl) fun _ => rfl
  | answer ℓ n ops =>
    by_cases c : (s.1.runs ℓ).isSome
    · exact quiet (by simp only [relay, toRun, if_pos c]; exact q ..) fun _ => if_pos c
    · simp only [withinD, within, relay, toRun, if_neg c, lawWith_map, lawWith_call, answersD, PMF.map_comp, markL]; rfl
  | _ => exact quiet (calls_toRun (q ..) le_rfl) fun _ => rfl
/-- Each mark below has a note of its own above. -/
def Backed (t : Noted P I) (D : Marks) : Prop :=
  ∀ ℓ mu, D.count (ℓ, mu) ≤ t.2.sent.countP fun e => e.1 = ℓ ∧ Logged γ a t.1.1 ℓ mu e.2
theorem backed_step {g : Noted P I} {s t D} (R : Rel K U g.1 s t) (h : True' γ a g) (b : Backed γ a g D) (x : Call P I) :
    ∀ y ∈ (above γ a K x g.1).support, Backed γ a (y.2, note x y.1 g.2) (markL x y.1 s t D) := by
  intro y hy
  obtain ⟨-, l, more⟩ := h.step x y hy
  have base (ℓ mu) : D.count (ℓ, mu) ≤ g.2.sent.countP fun e => e.1 = ℓ ∧ Logged γ a y.2.1 ℓ mu e.2 :=
    (b ℓ mu).trans (List.countP_mono_left fun e _ c =>
      decide_eq_true ⟨(of_decide_eq_true c).1, (of_decide_eq_true c).2.later l more⟩)
  rcases x with x | ℓ
  swap
  · exact base
  cases x with
  | reveal => intro k mu; simp only [note, markL]; split_ifs <;> exact base k mu
  | answer ℓ n ops =>
    intro k mu
    simp only [note, markL, mark]
    by_cases ok : y.1.isOk = true
    swap
    · simp only [if_neg ok, ite_self]; exact base k mu
    simp only [if_pos ok, List.countP_cons]
    split_ifs with c c' c'
    · exact (base k mu).trans (Nat.le_succ _)
    · exact base k mu
    · exact List.count_cons.le.trans (add_le_add (base k mu) (by split_ifs <;> simp))
    · rw [List.count_cons, if_neg]
      · exact base k mu
      intro e
      rw [above_inl, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨r, r', e', β, hr, -, hn, hb, -⟩ := fixed_leaves γ (Nilas.leaves_via (answer_effect g.1.1 ℓ n ops) _) z hz ok
      have f3 := (R.free ℓ r (by simpa using c) hr).2.2.1
      have dg : digestOf t ℓ n = β.mu := by simp [digestOf, f3, hn, hb]
      rw [dg] at e
      cases beq_iff_eq.1 e
      exact c' (decide_eq_true ⟨rfl, (h.took ℓ r β.mu n hr ⟨e', β, hn, hb, rfl⟩).later l more⟩)
  | _ => exact base
/-- The tests pass, at most `U` runs were made, no two messages on the vouch have the digest, and one run wins. -/
def Sound (U : ℕ) (out : Output I) (g : Noted P I) : Prop :=
  TestsOK γ a out ∧ out.sigs.Nodup ∧ (pointsOf γ a out).Nodup ∧ g.1.1.next ≤ U ∧
    (¬ ∃ e ∈ g.1.1.log, e.2.1 = vouchOf γ a out ∧ e.2.2 ≠ formatted out.ctx out.M ∧ muAt γ (out.c.pk a) e.2.2 = muF γ a out) ∧
    ∃ ℓ, SentRun a out g (vouchOf γ a out) ℓ
theorem fixed_passesD (D : Marks) (g : State P I) :
    fixed γ (Steps.passesIf P I (amongD P I U (Finset.range U) D) (a, out, g)) True =
    ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ (pointsOf γ a out).Nodup ∧ g.next ≤ U ∧ ∃ ℓ ∈ Finset.range U,
      Alive a g (vouchOf γ a out) (fun _ => True) ℓ ∧ D.count (ℓ, muF γ a out) < out.sigs.length) := by
  rw [← mean_ind_true]
  have e (s) : fixed γ ((·.2.1) <$> recompute hashH (out.c.pk a) (formatted out.ctx out.M) s) =
    .pure (pointOf γ (out.c.pk a) s) := rfl
  have hd : fixed γ (Count.muOf P I a out) = .pure (muF γ a out) := Hop.fixed_eval γ (noDraw_digest _ _)
  simp only [Steps.passesIf, certVouch, amongD, G, fixed_seq, fixed_tests, fixed_call, PMF.pure_bind, fixed_pure, mean_pure,
    fixed_mapM_pure γ e, hd]
  rfl
theorem sound_last {g : Noted P I} {s t D} (h : Rel K U g.1 s t) (b : Backed γ a g D) :
    ind (Sound γ a U out g) ≤ fixed γ (Steps.passesIf P I (amongD P I U (Finset.range U) D) (a, out, t)) True := by
  rw [fixed_passesD]
  refine ind_mono fun ⟨T, nd, np, hU, far, ℓ, nl, r, er, hc, hv, few⟩ => ⟨T, nd, np, h.next' ▸ hU, ℓ,
    Finset.mem_range.2 ((h.numbered ℓ r er).1.trans_le hU), ?_, ((b ℓ _).trans ?_).trans_lt few⟩
  · have e : s.1.runs ℓ = none := by
      cases e : s.1.runs ℓ with
      | none => rfl
      | some y =>
        obtain ⟨e1, e2⟩ := h.taken ℓ y e
        rw [er] at e1; cases e1
        exact (e2.elim nl hc).elim
    obtain ⟨-, -, f3, f4⟩ := h.free ℓ r e er
    exact ⟨_, f3, f4, hv, trivial⟩
  · refine List.countP_mono_left fun e _ c => ?_
    obtain ⟨h1, q, v, hq, qv, lg, mu⟩ := of_decide_eq_true c
    cases er.symm.trans hq
    cases hv.symm.trans qv
    exact beq_iff_eq.2 (Prod.ext h1 (not_not.1 fun ne => far ⟨_, lg, rfl, ne, mu⟩))
theorem sound_from (𝒜 : Leak.Adversary P I) :
    (mean (lawWith (aboveN γ a K) (𝒜 (a, K.map (·.1))) ((⟨K, [], fun _ => none, 0, []⟩, []), ⟨fun _ => [], []⟩))
      fun r => ind (Sound γ a U r.1 r.2)) ≤
    mean (lawWith (answersD γ a (copies U K)) (spread P I K.length U 𝒜 (a, (copies U K).map (·.1)))
      (⟨copies U K, [], fun _ => none, 0, []⟩, []))
      fun r => fixed γ (Steps.passesIf P I (amongD P I U (Finset.range U) r.2.2) (a, r.1, r.2.1)) True := by
  have f := law_fetch γ a (K := K) (U := U) ⟨copies U K, [], fun _ => none, 0, []⟩ rfl rfl (List.range K.length) []
    fun p hp => List.mem_range.1 hp
  have e : lawWith (answersD γ a (copies U K)) (spread P I K.length U 𝒜 (a, (copies U K).map (·.1)))
      (⟨copies U K, [], fun _ => none, 0, []⟩, []) = (lawWith (withinD γ a K U) (𝒜 (a, K.map (·.1)))
        ((⟨K, [], fun _ => none, 0, []⟩, []), ⟨copies U K, (List.range K.length).reverse ++ [], fun _ => none, 0, []⟩, [])).map
        fun r => (r.1, r.2.2) := by
    rw [Leak.spread, lawWith_seq, law_quiet γ a ((calls_fetch (k := 0) (fun _ => le_rfl) _).mono (by simp)), fetch, lawWith_map, f,
      PMF.pure_map, PMF.pure_map, PMF.pure_bind, all_keys, lawWith_map, lawWith_serve, PMF.map_comp]
    rfl
  refine le_trans ?_ ((congrArg (mean · _) e).trans (mean_map ..)).ge
  refine related (h₁ := aboveN γ a K) (h₂ := withinD γ a K U)
    (fun g u => Rel K U g.1 u.1 u.2.1 ∧ True' γ a g ∧ Backed γ a g u.2.2) (fun g => U < g.1.1.next)
    (fun x g ⟨s, t, D⟩ F F' ⟨R, h, b⟩ Z H => ?_) (fun x g b r hr => ?_)
    (fun out g u r => sound_last γ a r.1 r.2.2) (fun out g b => ind_neg fun s => absurd s.2.2.2.1 (not_le.2 b)) _ ⟨?_, true_start K, fun _ _ => Nat.zero_le _⟩
  · rw [aboveN, withinD_eq, mean_map, mean_map]
    refine le_trans (b := mean (above γ a K x g.1) fun y => if y ∈ (above γ a K x g.1).support then F (y.1, y.2, note x y.1 g.2) else 0)
      (mean_mono _ fun y hy => (if_pos hy).ge) (step_le γ a x g.1 (s, t) _ _ R (fun r g' c => ?_) fun r g' u R' => ?_)
    · split_ifs
      · exact Z _ _ c
      · rfl
    · split_ifs with c
      · exact H _ _ (u.1, u.2, markL x r s t D) ⟨R', (h.step x _ c).1, backed_step γ a R h b x _ c⟩
      · exact zero_le
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact b.trans_le (Split.fixed_leaves γ (Nilas.leaves_via (next_grows a x g.1) _) y hy)
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ => rfl,
      fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun j hj => ?_, fun _ _ _ _ _ => le_rfl⟩
    simpa using hj
end Spread
end Nilas.Sent
