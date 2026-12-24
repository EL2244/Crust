import SeedEngine.Specified.Witness.Deal
import SeedEngine.Setup.Proof.PromiseUnread
/-! # Controls for the dealer: weak bytes, names that repeat, and keys taken twice -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Classical Common
open Function hiding eval
open Setup Setup.Setting Setup.Proof Dealing Specified.Proof.Deals Setup.Witness
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
namespace Deal

variable {P : Setup.Setting} (D : Dealing P) {α σ : Type}
  (g : (c : (ℕ × P.Terms) ⊕ D.Hash) → σ → PMF (Two (fun _ => Lot P) (Hash.Ans D) c × σ)) {s : St P} {t : σ}

theorem one_value {X K : Type} [Fintype X] [Nonempty X] {f : X → K} (inj : Injective f) (k : K) :
    mean (unif X) (fun x => ind (f x = k)) ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
  simpa using mean_ind_mem_le (unif X) (fun a => (unif_apply a).le) {x | f x = k} 1
    (Set.encard_le_one_iff.2 fun a b ha hb => inj (ha.trans hb.symm))
theorem toReal_le {x : ℝ≥0∞} {K : Type} [Fintype K] [Nonempty K] (h : x ≤ (Fintype.card K : ℝ≥0∞)⁻¹) : x.toReal ≤ 1 / Fintype.card K := by
  simpa using ENNReal.toReal_mono (by simp) h

/-! ## Fresh bytes with one value -/

/-- After an honest deal, the environment hashes the bytes `b` and derives the key of the set `U`. -/
def guess (τ : P.Terms) (runs : P.H → P.Id) (U : P.S) (b : D.Fresh) : D.Network P.K := do
  let x ← whole D τ runs
  let k : P.K ← post D (.hash (.inr b))
  pure (D.derive k ((x.1.map Prod.fst).getD (Classical.arbitrary _), .inr U))
/-- The value that `p` names is the hidden key of `U` at the run `m`. -/
def finds (p : D.Network P.K) (m : P.Id) (U : P.S) : D.Network Prop := do
  let k ← p
  let r ← result m
  pure (∃ a ∈ r, Hidden a.terms U ∧ a.keys U = some k)

variable {τ : P.Terms} {runs : P.H → P.Id} {U : P.S} {j : P.H}

theorem on_guess (inj : Injective runs) (hj : j ∈ honestOf τ) (b : D.Fresh) : chance g (opened D (finds D (guess D τ runs U b) (runs j) U)) t =
    (mean (g (.inl (0, τ)) t) fun r => mean (g (.inr (.inr b)) r.2) fun k => ind (Hidden τ U ∧
      (kept τ r.1.1 (fun U => r.1.2 (.inr U)) j).keys U = some (D.derive k.1 (r.1.1, .inr U)))).toReal := by
  obtain ⟨after, a, e⟩ := on_whole D g (t := t) (τ := τ) inj
  rw [chance_opened, chance, finds, guess, LawfulMonad.bind_assoc, e, mean_bind]
  refine congrArg _ (mean_congr _ fun r _ => ?_)
  rw [LawfulMonad.bind_assoc, on_hash, mean_bind]
  refine mean_congr _ fun k _ => ?_
  rw [pure_bind, on_look, mean_lawWith_pure, a _ j hj]
  simp [kept, shownOf]

theorem guess_calls (b : D.Fresh) {o : D.Post ⊕ P.Look → Bool} {n n' : ℕ} (a : (whole D τ runs).Calls o n)
    (c : (o (.inl (.hash (.inr b)))).toNat ≤ n') : (guess D τ runs U b).Calls o (n + n') := a.bind fun _ => calls_ask _ c
theorem finds_calls {p : D.Network P.K} {m} {o : D.Post ⊕ P.Look → Bool} {n : ℕ} (a : p.Calls o n) (c : o (.inr (.result m)) = false) :
    (finds D p m U).Calls o n := a.bind (b := 0) fun _ => calls_ask _ (by simp [c])

/-- The call reads a result. -/
def isResult : P.Both → Bool
  | .inl (.look (.result _)) => true
  | _ => false
theorem serve_logged {p : P.Uses α} (h : p.Calls isResult 0) (w) : p.serve logged w = (·, w) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b (h b))
  | ask x k ih =>
    rcases x with (_ | _ | _) | _
    case inl.look.result => exact absurd h.1 (by simp [isResult])
    all_goals exact congrArg (Prog.ask _) (funext fun b => ih b (h.2 b))

/-- Under any simulator a value that is named before the first result is a hidden key with chance one over the number of keys at most. -/
theorem finds_ideal (S : P.Simulator D.Post Post.Ans) {p : D.Network P.K} (h : p.Calls Sum.isRight 0) (m U) :
    (idealWith Post.opens S).Pr (finds D p m U) ≤ 1 / Fintype.card P.K := by
  have c (s) : (p.serve (front Post.opens S) s).Calls isResult (1 * 0) := Prog.Calls.serve (k := 1) (fun x s => by
    rcases x with c | c
    · have v := Prog.Calls.via (o' := isResult) (g := fun a : P.Adv => (.ask (.inr a) .ret : P.Uses Unit)) (k := 0)
        (fun x => calls_ask _ le_rfl) (Prog.Calls.none (S.act c s) 0)
      simp only [front]
      split
      exacts [⟨le_rfl, fun _ => v⟩, v]
    · exact calls_ask _ (Bool.toNat_le _)) h s
  have k := Promise.unguessed P (sample S.first >>= fun s => (fun r => (m, U, r.1)) <$> p.serve (front Post.opens S) s)
  rw [serve_logged (Prog.Calls.sample_bind fun s => (c s).map)] at k
  refine le_trans (le_of_eq ?_) k
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  simp only [idealWith, func, Env.served, Env.random, mean_bind, mean_map, mean_pure, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ ((mean_congr _ fun s _ => ?_).trans (mean_lawWith_sample_seq Promise.host _ _ _ _).symm)
  refine (mean_lawWith_serve Promise.host (front Post.opens S) _ s (Promise.first P) fun r => ind r.1.1).symm.trans ?_
  rw [finds, serve_seq, mean_lawWith_seq, mean_lawWith_seq]
  refine mean_congr _ fun r _ => ?_
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true, mean_lawWith_seq, serve_seq, serve_pure, mean_lawWith_pure]
  show mean (lawWith Promise.host ((·, r.1.2) <$> look (.result m)) r.2) _ = _
  rw [mean_lawWith_map]

/-! ## Two deals -/

/-- Two deals on the same terms, to other runs. -/
def both (τ : P.Terms) (runs runs' : P.H → P.Id) : D.Network Unit := do
  let _ ← offer D τ runs
  let _ ← offer D τ runs'
  pure ()

theorem on_both {runs' : P.H → P.Id} (inj : Injective runs) (inj' : Injective runs') (apart : ∀ i j, runs i ≠ runs' j) :
    ∃ after : Lot P → Lot P → St P, (∀ a a', (∀ j ∈ honestOf τ, (after a a').2 (runs j) = .sent ⟨j, τ, a.1⟩ a.2 ∧
      (after a a').2 (runs' j) = .sent ⟨j, τ, a'.1⟩ a'.2) ∧ ∀ m h k, (after a a').2 m ≠ .stored h k) ∧
      ∀ (β : Type) (f : _ → D.Network β), lawWith (under g (asking D)) (both D τ runs runs' >>= f) ((0, fun _ => .unused), t) =
        (g (.inl (0, τ)) t).bind fun r => (g (.inl (1, τ)) r.2).bind fun r' => lawWith (under g (asking D)) (f ()) (after r.1 r'.1, r'.2) := by
  have free : ∀ j ∈ honestOf τ, ((0, fun _ => .unused) : St P).2 (runs j) = .unused := fun _ _ => rfl
  have free' (a : Lot P) : ∀ j ∈ honestOf τ, (offered τ runs a (0, fun _ => .unused)).2 (runs' j) = .unused :=
    fun j _ => offered_other inj free a fun i _ => apart i j
  refine ⟨fun a a' => offered τ runs' a' (offered τ runs a (0, fun _ => .unused)), fun a a' => ⟨fun j hj =>
    ⟨(offered_other inj' (free' a) a' fun i _ => (apart j i).symm).trans (offered_sent inj free a hj), offered_sent inj' (free' a) a' hj⟩,
    fun m h k e => ?_⟩, fun β f => ?_⟩
  · by_cases c : ∃ j ∈ honestOf τ, runs' j = m
    · obtain ⟨j, hj, rfl⟩ := c; rw [offered_sent inj' (free' a) a' hj] at e; cases e
    rw [offered_other inj' (free' a) a' fun j hj z => c ⟨j, hj, z⟩] at e
    by_cases c : ∃ j ∈ honestOf τ, runs j = m
    · obtain ⟨j, hj, rfl⟩ := c; rw [offered_sent inj free a hj] at e; cases e
    · rw [offered_other inj free a fun j hj z => c ⟨j, hj, z⟩] at e; cases e
  · rw [both, LawfulMonad.bind_assoc, on_offer D g inj free]
    refine congrArg _ (funext fun r => ?_)
    have n : (offered τ runs r.1 (0, fun _ => .unused)).1 = 1 := congrArg (· + 1)
      (waitedAll_facts inj (nodup_toList (honestOf τ)) fun j hj => ⟨mem_toList.1 hj, free j (mem_toList.1 hj)⟩).1
    rw [LawfulMonad.bind_assoc, on_offer D g inj' (free' _), n]
    rfl

theorem both_calls (runs' : P.H → P.Id) {o : D.Post ⊕ P.Look → Bool} {n : ℕ} (a : ∀ m i τ, o (.inl (.wait m i τ)) = false)
    (c : ∀ runs, (o (.inl (.deal τ runs))).toNat ≤ n) : (both D τ runs runs').Calls o (2 * n) := by
  have k (runs) : (offer D τ runs).Calls o (0 + n) := (waits_calls D τ runs _ a).bind fun _ => calls_ask _ (c _)
  exact Prog.Calls.bind_le (k _) (fun _ => (k _).map (f := fun _ => ())) (by omega)

/-- After both deals the runs `m` and `m'` take their keys. -/
def split (τ : P.Terms) (runs runs' : P.H → P.Id) (m m' : P.Id) : D.Network Unit := do
  both D τ runs runs'
  let _ ← post D (.take m)
  let _ ← post D (.take m')
  pure ()

/-- No value of the key `y` has a chance over that of a uniform key. -/
def Spread (μ : PMF (Lot P)) (y : Dealt P) : Prop := ∀ k, mean μ (fun a => ind (a.2 y = k)) ≤ (Fintype.card P.K : ℝ≥0∞)⁻¹
theorem spread_unif (y : Dealt P) : Spread (unif (Lot P)) y := fun k => by
  rw [mean_unif_prod]
  refine mean_le _ fun n _ => ?_
  rw [mean_update (V := fun _ : Dealt P => P.K) y, mean_comm]
  refine mean_le _ fun u _ => ?_
  simpa using one_value (f := id) injective_id k
theorem spread_derived (h : ∀ x, Injective (D.derive · x)) (y : Dealt P) : Spread (derived D) y := fun k => by
  rw [Proof.Deals.derived, mean_bind]
  exact mean_le _ fun n _ => (mean_map ..).trans_le (one_value (h _) k)

/-- With one name only, holders that take keys from two deals store other keys under this name. -/
theorem split_differs [Subsingleton P.Dg] {runs' : P.H → P.Id} (inj : Injective runs) (inj' : Injective runs') (apart : ∀ i j, runs i ≠ runs' j)
    {i : P.H} (hi : i ∈ honestOf τ) (hj : j ∈ honestOf τ) (ne : i ≠ j) (a : i ∈ P.members τ U) (b : j ∈ P.members τ U) {μ : PMF (Lot P)}
    (h : Spread μ (.inr U)) : 1 - 1 / (Fintype.card P.K : ℝ) ≤ beside D μ (compare (split D τ runs runs' (runs i) (runs' j)) (runs i) (runs' j)) := by
  obtain ⟨after, k, e⟩ := on_both D (drawn μ (Hash.law D)) (t := fun _ => none) (τ := τ) inj inj' apart
  rw [sub_le_comm, beside, ← chance_not, ← opened_map, chance_opened, chance]
  refine toReal_le ?_
  rw [Setup.Witness.compare, split, LawfulMonad.bind_assoc, _root_.map_bind, e, mean_bind]
  refine mean_le _ fun r _ => ?_
  rw [mean_bind, drawn, mean_map]
  refine (mean_mono _ fun x _ => ?_).trans (h (r.1.2 (.inr U)))
  obtain ⟨u, v⟩ := k r.1 x
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure]
  have w : ¬ Taken ((after r.1 x).1, update (after r.1 x).2 (runs i) (.stored ⟨i, τ, r.1.1⟩ r.1.2)) ⟨j, τ, x.1⟩ := by
    rintro ⟨m, h, k, e, z, -⟩
    by_cases c : m = runs i
    · subst c; dsimp only at e; rw [update_self] at e; cases e; exact ne z
    · exact v m h k ((update_of_ne c ..).symm.trans e)
  rw [on_take D _ (u i hi).1 fun ⟨m, h, k, e, _⟩ => v m h k e,
    on_take D _ ((update_of_ne (apart i j).symm ..).trans (u j hj).2) w, on_look, on_look, mean_lawWith_pure]
  refine ind_mono fun n => by_contra fun c => n ?_
  simp only [shows, update_self, update_of_ne (apart i j)]
  exact ⟨_, rfl, _, rfl, Subsingleton.elim _ _, U, _, if_pos a, _, if_pos b, Ne.symm c⟩

end Deal
end SeedEngine.Specified.Witness
