import Ml87.Nilas.Statement.Leak
import Ml87.Nilas.Proof.Steps.Chance
import Ml87.Nilas.Proof.Numbered
-- A copy of `Nilas.Proof.LeakSplit` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The split in the game with Leak: a forged vouch, two signatures at one point, or a win of a run that never leaked -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {a : Rho × Mat} {p : ℕ}

variable (P I) in
/-- The game's run, up to its output and last state. -/
def run (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b ((Rho × Mat) × Output I × Seen P I) := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) (⟨keys, [], fun _ => none, 0, []⟩, [])).via (signing P I keys)
  pure (a, r.1, r.2)
/-- The run's end without the list of leaked runs. -/
abbrev bare (x : (Rho × Mat) × Output I × Seen P I) : (Rho × Mat) × Output I × State P I := (x.1, x.2.1, x.2.2.1)
theorem fixed_gameOf (wins : Rho × Mat → Output I → State P I → Code I.PK P.b Prop) (n : ℕ) (𝒜 : Adversary P I) :
    fixed γ (gameOf P I wins n 𝒜) True = mean (fixed γ (run P I n 𝒜)) fun x =>
      fixed γ (wins x.1 x.2.1 (exposed x.1 x.2.2 (vouchOf γ x.1 x.2.1))) True := by
  have e : gameOf P I wins n 𝒜 = run P I n 𝒜 >>= fun x => tested P I x.1 x.2.1 x.2.2 >>= wins x.1 x.2.1 := by
    simp only [gameOf, run, LawfulMonad.bind_assoc, pure_bind]
  rw [e, ← mean_ind_true, fixed_seq, mean_bind]
  simp only [mean_ind_true, tested, G, fixed_seq, fixed_call, PMF.pure_bind, fixed_pure]
  rfl

/-! ## What the moves keep -/
theorem onward (x : Call P I) (g : Seen P I) : Leaves (fun y => Onward g.1 y.2.1) (host P I a x g) := by
  rcases x with x | ℓ
  · exact Leaves.map _ (onward_host x g.1)
  · exact onward_same g.1
theorem serve_numbered {α : Type} (A : Prog (Call P I) (Reply P I) α) (m : ℕ) (g : Seen P I) (hp : A.Calls Call.isOffer m)
    (hg : Numbered g.1) : Leaves (fun r => r.2.1.next ≤ g.1.next + m) (A.serve (host P I a) g) := by
  induction A generalizing m g with
  | ret x => exact Nat.le_add_right _ _
  | draw d k ih => exact fun b => ih b m g (hp b) hg
  | ask x k ih =>
    have h : Leaves (fun r => Numbered r.2.1 ∧ r.2.1.next ≤ g.1.next + (Call.isOffer x).toNat) (host P I a x g) := by
      rcases x with x | ℓ
      · exact Leaves.map _ (host_leaves a x g.1 hg)
      · exact ⟨hg, Nat.le_add_right _ _⟩
    exact Hop.leaves_bind h fun r hr =>
      lmono (ih r.1 (m - (Call.isOffer x).toNat) r.2 (hp.2 r.1) hr.1) fun s hs => by have := hp.1; omega
theorem leaves_run {n qS U w : ℕ} {𝒜 : Adversary P I} (h : Moves P I 𝒜 qS U w) :
    Leaves (fun x => x.2.2.1.keys.length = n ∧ x.2.1.sigs.length ≤ w ∧ x.2.2.1.next ≤ U) (run P I n 𝒜) := by
  refine leaves_seq _ fun a => leaves_seq _ fun made => Leaves.bind (Nilas.leaves_via (((leaves_served (h _).2.2 _ _).and
    (serve_numbered _ U _ (h _).2.1 fun ℓ e => by simp at e)).and
    (Leaves.serve (B := fun g : Seen P I => g.1.Good ∧ g.1.keys.length = n) _ (fun x g hg => (onward x g).mono fun r h =>
      ⟨(h hg.1).2, (h hg.1).1.keys ▸ hg.2⟩) _ _ ⟨good_start _, List.length_ofFn⟩)) _) fun r hr =>
      ⟨hr.2.2, hr.1.1, by simpa using hr.1.2⟩

/-! ## MSIS -/
theorem msis_eq (n : ℕ) (𝒜 : Adversary P I) : World.rom.msis87 (toMsis P I n 𝒜) =
    (lazy Point.law (run P I n 𝒜 >>= fun x => msisEnd P I (bare x)) (fun _ => none) True).toReal := by
  rw [← pr_apart]
  refine congrArg (Env.random fun _ => unif Out).Pr ?_
  have := aside_around (Point.law (IK := I.PK) (b := P.b)) (Z := Bytes) (V := fun _ => Out)
    (do let a ← sample (unif (Rho × Mat)); let keys ← each n fun _ => I.keygen; pure (a, List.ofFn keys))
    (fun y => ((𝒜 (y.1, y.2.map (·.1))).serve (host P I y.1) (⟨y.2, [], fun _ => none, 0, []⟩, [])).via (plainly P I y.2))
    fun y r => do
      let pts ← r.1.sigs.mapM fun s => (fun x => (x.2.1, s)) <$> recompute call (r.1.c.pk y.1) (formatted r.1.ctx r.1.M) s
      pure (Solves y.1 (difference y.1 pts))
  simp only [LawfulMonad.bind_assoc, pure_bind] at this
  refine Eq.trans ?_ (this.trans (congrArg _ ?_))
  · refine congrArg (Prog.draw _) (funext fun a => ?_)
    refine (LawfulMonad.bind_assoc (m := Prog Bytes fun _ => Out) ..).trans (congrArg _ (funext fun keys => ?_))
    refine (LawfulMonad.bind_assoc (m := Prog Bytes fun _ => Out) ..).trans (congrArg _ (funext fun r => ?_))
    exact LawfulMonad.bind_assoc (m := Prog Bytes fun _ => Out) ..
  · simp only [left_eq, run, msisEnd, onH, via_bind, via_pure, via_sample, via_each, via_via, Split.via_mapM, via_map,
      via_recompute', via_call, LawfulMonad.bind_assoc, pure_bind, funext (plainly_eq P I _)]

/-! ## The forger -/
variable [Inhabited I.Sig]
variable (P I) in
def eufGame (n p : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let k ← onH P I I.keygen
  let a ← sample (unif (Rho × Mat))
  let made ← each n fun _ => onH P I I.keygen
  let keys := forgerKeys I p k.1 made
  let r ← ((𝒜 (a, keys.map (·.1))).serve (refusing P I p a) (⟨keys, [], fun _ => none, 0, []⟩, [])).serve
    (logging P I p k.2 keys) []
  eufEnd P I k.1 a r.1.1 r.2
theorem euf_eq (n p : ℕ) (𝒜 : Adversary P I) : I.euf (Env.random fun _ => unif Out) (toEuf P I n p 𝒜) =
    (lazy Point.law (eufGame P I n p 𝒜) (fun _ => none) True).toReal := by
  rw [← pr_apart]
  refine congrArg (Env.random fun _ => unif Out).Pr ?_
  simp only [toEuf, serve_aside]
  refine (aside_around Point.law I.keygen _ _).trans (congrArg _ ?_)
  simp only [eufGame, via_bind, ← left_eq]
  refine congrArg _ (funext fun k => ?_)
  simp only [serve_seq, serve_sample, bind_map_left, via_sample, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun a => ?_)
  rw [← via_each, serve_hash, bind_map_left, onH, via_each]
  refine congrArg _ (funext fun made => ?_)
  rw [serve_via, via_serve]
  simp only [byOracle_eq]
  refine congrArg₂ _ rfl (funext fun r => ?_)
  simp only [eufEnd, Plan.certVouch, G, via_bind, via_call, via_pure, LawfulMonad.bind_assoc, pure_bind, apart_list, serve_call, Split.beside,
    bind_map_left, serve_pure, left_eq P I, onH]
  rfl
theorem forged_run (a : Rho × Mat) (A : Prog (Call P I) (Reply P I) (Output I)) {K K' : List (I.PK × I.SK)} {k}
    (hk : K[p]? = some k) (pub : ∀ q : ℕ, K[q]?.map (·.1) = K'[q]?.map (·.1)) (same : ∀ q ≠ p, K[q]? = K'[q]?) :
    mean (fixed γ ((A.serve (host P I a) (⟨K, [], fun _ => none, 0, []⟩, [])).via (signing P I K)))
      (fun r => jforged γ p (a, r.1, r.2.1)) ≤
    mean (fixed γ ((A.serve (refusing P I p a) (⟨K', [], fun _ => none, 0, []⟩, [])).serve (logging P I p k.2 K') []))
      fun r => fixed γ (eufEnd P I k.1 a r.1.1 r.2) True := by
  rw [via_serve, Split.fixed_serve, serve_serve_pair, fixed_map, mean_map, Split.fixed_serve]
  refine until_bad (fun t : Seen P I × List (Bytes × Option I.Sig) => (withKeys K t.1.1, t.1.2))
    (fun t => t.1.1.keys = K' ∧ t.1.1.Good ∧ ∀ m ∈ t.2.map Prod.fst, Asked a p t.1.1 m) (fun g => g.1.Good ∧ p ∈ g.1.corrupt)
    (fun x t ⟨hK, G, hl⟩ => ?_) (fun x g ⟨G, hp⟩ r hr => ?_) (fun out t ⟨_, G, hl⟩ => jforged_end γ hk G hl)
    (fun out g hg => ?_) A ((⟨K', [], fun _ => none, 0, []⟩, []), []) ⟨rfl, good_start K', fun _ h => nomatch h⟩
  · rcases x with x | ℓ
    swap
    · have e : refusing P I p a (.inr ℓ) t.1 = host P I a (.inr ℓ) t.1 := rfl
      simp only [e, host, via_pure, serve_pure, map_pure, fixed_pure, PMF.pure_map, PMF.mem_support_pure_iff]
      exact .inl ⟨by first | trivial | rfl, fun r hr => hr ▸ ⟨hK, G, hl⟩⟩
    by_cases hx : x = .corrupt p
    · subst hx
      refine .inr fun r hr => ?_
      simp only [host, Nilas.host, hk, map_pure, via_pure, fixed_pure, PMF.mem_support_pure_iff] at hr
      exact hr ▸ ⟨G, List.mem_cons_self⟩
    · have e : refusing P I p a (.inl x) t.1 = host P I a (.inl x) t.1 := by
        cases x <;> try rfl
        rename_i q
        exact if_neg fun c : q = p => hx (c ▸ rfl)
      refine .inl ⟨?_, ?_⟩
      · rw [← fixed_map, e]
        simp only [host]
        rw [host_keys (hK ▸ pub) (hK ▸ same) x hx, via_map, via_map, via_eq_serve (signing_eq hk same) _ t.2]
        simp only [Functor.map_map, serve_map]
      · refine fixed_leaves γ (Leaves.map _ ?_)
        rw [e]
        simp only [host, serve_map]
        refine Leaves.map _ (((leaves_served (onward_host x t.1.1) _ t.2).and (host_log x t.1.1 t.2)).mono fun r ⟨h1, h2⟩ => ?_)
        exact ⟨(h1 G).1.keys.trans hK, (h1 G).2, fun m hm => (h2 m hm).elim (fun h => (hl m h).later (h1 G).1) id⟩
  · have := fixed_leaves γ (Nilas.leaves_via (onward (a := a) x g) (signing P I K)) r hr G
    exact ⟨this.2, this.1.corrupt p hp⟩
  · unfold jforged
    split
    · exact mul_eq_zero_of_left (ind_neg fun ⟨_, ⟨_, _, _, _, h, _⟩, _⟩ => h hg.2) _
    · rfl
theorem forged_le {n : ℕ} (hp : p < n) (𝒜 : Adversary P I) :
    mean (fixed γ (run P I n 𝒜)) (fun x => jforged γ p (bare x)) ≤ fixed γ (eufGame P I n p 𝒜) True := by
  rw [← mean_ind_true]
  simp only [run, eufGame, fixed_seq, fixed_sample, fixed_each, fixed_pure, mean_bind, mean_pure, mean_ind_true]
  rw [mean_comm (fixed γ _)]
  refine mean_mono _ fun a _ => ?_
  rw [mean_each_update _ ⟨p, hp⟩]
  refine mean_mono _ fun k _ => mean_mono _ fun made _ => ?_
  have same (q : ℕ) (h : q ≠ p) : (List.ofFn (update made ⟨p, hp⟩ k))[q]? = (forgerKeys I p k.1 made)[q]? := by
    simp only [forgerKeys, List.getElem?_ofFn]
    split_ifs with c
    · rw [update_of_ne fun e => h (congrArg Fin.val e)]
    · rfl
  have hk : (List.ofFn (update made ⟨p, hp⟩ k))[p]? = some k := by simp [hp]
  have pub (q : ℕ) : (List.ofFn (update made ⟨p, hp⟩ k))[q]?.map (·.1) = (forgerKeys I p k.1 made)[q]?.map (·.1) := by
    by_cases h : q = p
    · rw [h, hk]; simp [forgerKeys, hp]
    · rw [same q h]
  have keys : (List.ofFn (update made ⟨p, hp⟩ k)).map (·.1) = (forgerKeys I p k.1 made).map (·.1) :=
    List.ext_getElem? fun q => by rw [List.getElem?_map, List.getElem?_map, pub]
  rw [keys]
  exact forged_run γ a _ hk pub same

/-! ## The split -/
/-- The split at one end of the game. -/
theorem split_end {n w : ℕ} {out : Output I} {g : State P I} (hn : g.keys.length = n) (hs : out.sigs.length ≤ w) :
    fixed γ (wins P I a out g) True ≤ ∑ p ∈ Finset.range n, jforged γ p (a, out, g) +
      (if 1 < w then fixed γ (msisEnd P I (a, out, g)) True else 0) +
      fixed γ (Steps.passesIf P I (honest P I) (a, out, g)) True := by
  rw [fixed_jwins, fixed_passes_honest]
  by_cases T : TestsOK γ a out ∧ out.sigs.Nodup
  swap
  · exact (mean_le _ fun vs _ => (ind_neg fun h => T ⟨h.1, h.2.1⟩).le).trans zero_le
  obtain ⟨T, nd⟩ := T
  have one : mean (vouchTests γ g a out) _ ≤ 1 := mean_ind_le_one _ fun vs => TestsOK γ a out ∧ out.sigs.Nodup ∧
    ∃ p k, g.keys[p]? = some k ∧ p ∉ g.corrupt ∧ Passed out k.1 vs ∧
      g.approvals p (vouchOf γ a out) (formatted out.ctx out.M) < out.sigs.length
  by_cases run : ∃ ℓ, WinningRun a out g (vouchOf γ a out) ℓ
  · refine one.trans ?_
    by_cases np : (pointsOf γ a out).Nodup
    · rw [ind_pos ⟨T, nd, np, run⟩]; exact le_add_self
    · have : 1 < w := by
        by_contra c
        refine np ?_
        have l : (pointsOf γ a out).length ≤ 1 := by rw [pointsOf, List.length_map]; omega
        match pointsOf γ a out, l with
        | [], _ => exact List.nodup_nil
        | [_], _ => exact List.nodup_singleton _
      obtain ⟨ℓ, p, -, r, -, -, hv⟩ := run
      rw [if_pos this, twice_solves γ g (formed_of_tests γ T) nd np (Run.vouch_pk hv).2]
      exact le_add_self.trans le_self_add
  · refine le_trans ?_ (le_self_add.trans le_self_add)
    refine le_trans (b := mean (vouchTests γ g a out) fun vs => ind (∃ p ∈ Finset.range n, ∃ k, g.keys[p]? = some k ∧
      Winner out g (vouchOf γ a out) p ∧ Passed out k.1 vs)) (mean_ind_mono _ fun vs hv h => ?_)
      ((mean_ind_exists_le _ _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    · obtain ⟨_, _, p, k, hk, hc, hp, ha⟩ := h
      obtain ⟨j, hj, hL⟩ := Passed.place γ hv hp
      exact ⟨p, Finset.mem_range.2 (hn ▸ (List.getElem?_eq_some_iff.1 hk).1), k, hk, ⟨j, hj, k, hk, hc, hL, ha⟩, hp⟩
    · unfold jforged
      dsimp only
      cases hk : g.keys[p]? with
      | none => exact (mean_le _ fun vs _ => (ind_neg fun ⟨_, h, _⟩ => nomatch h).le)
      | some k =>
        dsimp only
        by_cases W : Winner out g (vouchOf γ a out) p
        swap
        · exact (mean_le _ fun vs _ => (ind_neg fun ⟨_, _, h, _⟩ => W h).le).trans zero_le
        rw [ind_pos ⟨T, W, fun ⟨ℓ, h⟩ => run ⟨ℓ, p, W, h⟩⟩, one_mul]
        obtain ⟨j, hj, k', hk', -, hL, -⟩ := W
        obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
        obtain ⟨x, hx⟩ := first_place γ T hj hL
        refine (mean_ind_mono _ fun vs _ ⟨_, e, _, h⟩ => Option.some.inj e ▸ h).trans (mean_passed γ T hk hx).le |>.trans_eq ?_
        simp only [firstVouch, hx, Option.elim]
omit [Inhabited I.Sig] in
theorem winner_of_exposed {out : Output I} {g : Seen P I} {v : Vouch} (h : Winner out (exposed a g v) v p) : Winner out g.1 v p := by
  obtain ⟨j, hj, k, hk, hc, r⟩ := h
  exact ⟨j, hj, k, hk, fun c => hc (List.mem_append_right _ c), r⟩
theorem forged_exposed {out : Output I} {g : Seen P I} :
    jforged γ p (a, out, exposed a g (vouchOf γ a out)) ≤ jforged γ p (a, out, g.1) := by
  unfold jforged
  show (match g.1.keys[p]? with | some k => _ | none => _ : ℝ≥0∞) ≤ match g.1.keys[p]? with | some k => _ | none => _
  cases g.1.keys[p]? with
  | none => exact le_rfl
  | some k => exact mul_le_mul_left (ind_mono fun ⟨T, W, no⟩ => ⟨T, winner_of_exposed W, no⟩) _
/-- The tests pass, at most `U` runs were made, and a run that never leaked wins. -/
def Sound (U : ℕ) (a : Rho × Mat) (out : Output I) (g : Seen P I) : Prop :=
  TestsOK γ a out ∧ out.sigs.Nodup ∧ (pointsOf γ a out).Nodup ∧ g.1.next ≤ U ∧
    ∃ ℓ ∉ g.2, WinningRun a out g.1 (vouchOf γ a out) ℓ
theorem split_fixed {n qS U w : ℕ} {𝒜 : Adversary P I} (h : Moves P I 𝒜 qS U w) :
    fixed γ (gameOf P I (wins P I) n 𝒜) True ≤ ∑ p ∈ Finset.range n, fixed γ (eufGame P I n p 𝒜) True +
      fixed γ (if 1 < w then run P I n 𝒜 >>= fun x => msisEnd P I (bare x) else pure False) True +
      mean (fixed γ (run P I n 𝒜)) fun x => ind (Sound γ U x.1 x.2.1 x.2.2) := by
  have hm : mean (fixed γ (run P I n 𝒜)) (fun x => if 1 < w then fixed γ (msisEnd P I (bare x)) True else 0) ≤
      fixed γ (if 1 < w then run P I n 𝒜 >>= fun x => msisEnd P I (bare x) else pure False) True := by
    split_ifs
    · rw [← mean_ind_true, fixed_seq, mean_bind]; simp only [mean_ind_true]; exact le_rfl
    · simp
  rw [fixed_gameOf]
  refine le_trans ?_ (add_le_add (add_le_add (Finset.sum_le_sum fun p hp => forged_le γ (Finset.mem_range.1 hp) 𝒜) hm) le_rfl)
  rw [← mean_sum, ← mean_add, ← mean_add]
  refine mean_mono _ fun x hx => ?_
  obtain ⟨hn, hs, hU⟩ := fixed_leaves γ (leaves_run (n := n) h) _ hx
  obtain ⟨a, out, g⟩ := x
  refine (split_end γ (g := exposed a g _) hn hs).trans (add_le_add (add_le_add
    (Finset.sum_le_sum fun p _ => forged_exposed γ) le_rfl) ?_)
  rw [fixed_passes_honest]
  refine ind_mono fun ⟨T, nd, np, ℓ, p, W, r, hr, hp, hv⟩ => ⟨T, nd, np, hU, not_not.1 fun no => ?_⟩
  have hr' : g.1.runs ℓ = some r := hr
  have all (k r') (e : g.1.runs k = some r') (ep : r'.p = p) (ev : r'.vouch a = some (vouchOf γ a out)) : k ∈ g.2 :=
    not_not.1 fun c => no ⟨k, c, p, winner_of_exposed W, r', e, ep, ev⟩
  obtain ⟨-, -, -, -, hc, -⟩ := W
  refine hc (List.mem_append_left _ (List.mem_filterMap.2 ⟨ℓ, all ℓ r hr' hp hv, ?_⟩))
  rw [hr', Option.filter_some, if_pos (decide_eq_true ⟨hv, fun k r' e ep => all k r' e (ep.trans hp)⟩), Option.map_some, hp]
end Nilas.Leak
