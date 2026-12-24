import Graupel.Proof.Top.LiveTop
import Graupel.Witness.Delivery.OnLuck
import Graupel.Witness.Release.Claims
/-! # Graupel: a lucky honest run is noted as a release -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Live Graupel.Proof
open Graupel.Release (Entry entries padInputs Sound nearest)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {D : Dealt}
  {t : Task} {I : Finset Attempt} {msg : Bytes} {rid : Digest}

theorem round_once {view vs a v} {live : Party → ByAttempt (Kept E × Pick)} {k : Party → Kept E × Pick} (value : vs a = some v)
    (L : List Party) (nd : L.Nodup) : ∀ {w : Conf F T N} {l}, Kept' D w → (∀ j ∈ L, ¬ w.log.Corrupt j) →
    w.log.events.length + L.length ≤ 2 ^ 40 → (∀ j ∈ L, State.run (w.state j) 1 = .told t rid view (live j) ∧
      State.Alive (w.state j) rid ∧ On (fun a => (live j a).isSome) vs ∧ live j a = some (k j)) →
    (∀ w' : Conf F T N, Kept' D w' → ∀ j ∈ L, Release.Opens w'.state t.signers (D.state E T N j).secrets a (k j) v) →
    Noted g (round F T N 1 (.inr (.values vs)) L) w l fun r => l ⊆ r.2.2 ∧ ∀ j ∈ L,
      (j, 1, padInputs F (D.state E T N j).secrets (F.hash (.values view vs)) a (k j) v) ∈ r.2.2 := by
  induction L with
  | nil => exact fun _ _ _ _ _ => ⟨List.Subset.refl _, nofun⟩
  | cons j L ih =>
    intro w l kept clean small told opens
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨now, alive, full, mk⟩ := told j (.head _)
    have other {i} (m : i ∈ L) : i ≠ j := fun e => out (e ▸ m)
    refine sure_bind.2 (sure_map.2 (((answer_step (x := .inr (.values vs)) ⟨clean j (.head _), allows_short (by simp at small; omega) ..,
      nofun⟩ rfl (step_told now alive full)).and (kept.move _)).mono ?_))
    rintro ⟨y, w'⟩ ⟨⟨_, ⟨u, rfl, -⟩, rfl, log, same⟩, kept'⟩
    dsimp only at log same kept'
    refine Noted.map (Sure.mono (ih nd kept' (fun i m => log ▸ corrupt_add.not.2 (clean i (.tail _ m)))
      (by simp [log, Log.add] at small ⊢; omega) (fun i m => same i (other m) ▸ told i (.tail _ m)) fun w' k' i m => opens w' k' i (.tail _ m))
      fun r ⟨sub, b⟩ => ⟨List.Subset.trans (List.subset_append_right ..) sub, fun i m => ?_⟩)
    rcases List.mem_cons.1 m with rfl | m
    swap; · exact b i m
    refine sub (List.mem_append_left _ ?_)
    simp only [entries, now]
    refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
    rw [mk, value, Option.bind_some, Option.bind_some, (kept i).secrets, if_pos (opens w kept i (.head _))]
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Record} {w : Conf F T N} {view kept l}
theorem noted_at (h : Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (held : Kept' (dealtBy F T N κ a₀ K) w)
    (few : #C < T) (most : N ≤ 128) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
    (exact : Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike) {a} (luck : Lucky F g κ t r w a) :
    Noted g (round F T N 1 (.inr (.values r.values)) t.signers.toList) w l fun r =>
      ∃ z : Context × Context, z.1.attempt = a ∧ ∀ j ∈ t.signers, (j, 1, z) ∈ r.2.2 := by
  obtain ⟨y, pick, v', value, k, α, view', live, acc, quiet, -⟩ := luck
  replace pick : r.picks a = some y := pick
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have told j (m : j ∈ t.signers) : view' = view ∧ kept j a = some (k j) := by
    obtain ⟨l, run, e⟩ := (live j m).2
    obtain ⟨-, -, ev, el⟩ := Run.told.inj (run.symm.trans (h.run j m))
    rw [el] at e
    dsimp only at e
    rw [pick] at e
    refine ⟨ev, ?_⟩
    cases u : kept j a with
    | none => rw [u] at e; cases e
    | some v => rw [u] at e; exact congrArg some (congrArg Prod.fst (Option.some.inj e))
  obtain rfl := (told j₀ m₀).1
  obtain ⟨formed, -, found, values⟩ := h.scene (v' := v') (α := α) many good pick fun j m => ⟨(told j m).2, (live j m).1⟩
  have passes : E.passes (E.eval κ.table α) := by
    obtain ⟨b, u, ok, -, made, -⟩ := h.made a (by_contra fun n => by rw [h.out a n] at pick; cases pick)
    have : b = E.eval κ.table α := (congrArg Kept.block (Option.some.inj ((made j₀ m₀).symm.trans (told j₀ m₀).2))).trans (live j₀ m₀).1
    exact this ▸ ok
  have right : v' = (sceneOf F g κ t r w a y v' k α view').value := (Option.some.inj (value.symm.trans (values alike.value))).trans
    (value_decodes formed ⟨few, most, exact, passes, (offsetOf_spec found).1, alike⟩ quiet)
  have block j (m : j ∈ t.signers) : (k j).block = E.eval κ.table α := (live j m).1
  obtain ⟨cmd, sh⟩ := h.shape
  have room : T ≤ N := many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m).1))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
  refine Sure.mono (round_once (D := dealtBy F T N κ a₀ K) (k := fun j => (k j, y.2.2)) value _ t.signers.nodup_toList held
    (fun j m u => (good j (mem_toList.1 m)).2 ((sh.corrupt j).1 u))
    (by have := sh.short; have : t.signers.toList.length ≤ 128 := by simpa using card_le_univ t.signers
        omega) (fun j m => ⟨h.run j (mem_toList.1 m), h.alive j (mem_toList.1 m), fun b => ?_,
      by simp [(told j (mem_toList.1 m)).2, pick]⟩) fun w' held' j m => ?_) fun _ ⟨_, got⟩ =>
    ⟨padInputs F ((dealtBy F T N κ a₀ K).state E T N j₀).secrets (F.hash (.values view' r.values)) a (k j₀, y.2.2) v', rfl,
      fun j m => ?_⟩
  · rw [h.values b]
    by_cases n : b ∈ I
    · obtain ⟨_, _, -, -, made, -⟩ := h.made b n
      dsimp only
      rw [made j (mem_toList.1 m)]; cases r.picks b <;> simp
    · simp [h.out b n]
  · have sum := Release.phase_sum (state := w'.state) (c := a₀) (ok := κ.ok) (by omega) many fun i _ => (held' i).secrets ▸ ⟨rfl, rfl⟩
    obtain ⟨one, two⟩ := exact.const α a.position y.2.2.2 j passes (offsetOf_spec found).1
    unfold Release.Opens Release.plaintext
    rw [sum, sum, block j (mem_toList.1 m)]
    refine (Release.reads_both (S := setup E T N C) (κ := κ.below) (Two.Actual.fits _ _ _ E.host T N C room most few).unit one (two _)).2
      ⟨right, ?_⟩
    rw [right]; exact acc
  · have := got j (mem_toList.2 m)
    simpa only [padInputs, Evaluator.lockInput, alike.value, alike.reject, alike.switch, Dealt.state, block j m, block j₀ m₀] using this
theorem each_map {Q β γ : Type} {R : Q → Type} (n) (f : Fin n → β → γ) (p : Fin n → Prog Q R β) :
    each n (fun i => f i <$> p i) = (fun v i => f i (v i)) <$> each n p := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim ..)
  | succ n ih =>
    simp only [each, ih, bind_map_left, _root_.map_bind]
    exact bind_congr fun _ => bind_congr fun _ => congrArg pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)
/-- The run of the control, with true reports, is the run of the honest coordinator. -/
theorem stopped_lie (lie pk) (S : Finset Party) : stopped F T N lie pk t I msg S = firstRounds F T N pk t I msg >>= fun r =>
    (fun _ a => (r.picks a).map (·.2.2)) <$> round F T N 1 (.inr (.values fun a => (r.values a).map lie)) S.toList := by
  have pick (A μ w) : pickChallenge (E := E) A μ w = Option.map (·.2) <$> pickOffset A μ w := by
    simp only [pickChallenge, pickOffset, _root_.map_bind, map_pure, Option.map_map]; rfl
  have one (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) (μ) (a : Attempt) : (if a ∈ I then
      openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
        | none => pure none
        | some streams => pickChallenge pk.A μ ((x a).1 - ∑ j ∈ t.signers, (streams j).getD 0)
      else pure none : Code E _) = Option.map (·.2.2) <$> (if a ∈ I then
      openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
        | none => pure none
        | some streams => let w := (x a).1 - ∑ j ∈ t.signers, (streams j).getD 0
          Option.map (w, ·) <$> pickOffset pk.A μ w
      else pure none) := by
    split_ifs
    swap; · rfl
    rw [_root_.map_bind]
    refine bind_congr fun | none => rfl | some _ => ?_
    simp only [pick, Functor.map_map, Option.map_map]; rfl
  simp only [stopped, firstRounds, LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun ⟨⟨rid, x⟩, r⟩ => bind_congr fun o => bind_congr fun μ => ?_
  have step {β γ δ : Type} {p : Fin 56 → Code E β} {p' : Fin 56 → Code E γ} {f : γ → β} (e : ∀ a, p a = f <$> p' a)
      {k : (Fin 56 → β) → Player F T N δ} {k'} (h : ∀ c, k (fun a => f (c a)) = k' c) :
      asks F T N ((each 56 p).via (primitives F fun _ => 0)) >>= k = asks F T N ((each 56 p').via (primitives F fun _ => 0)) >>= k' := by
    rw [funext e, each_map 56 fun _ => f, via_map, asks, via_map, bind_map_left]
    exact bind_congr h
  refine step (one rid x o μ) fun c => bind_congr fun r' => ?_
  simp only [Option.map_map]
  rfl
theorem stopped_eq (pk) (S : Finset Party) : stopped F T N id pk t I msg S = firstRounds F T N pk t I msg >>= fun r =>
    (fun _ a => (r.picks a).map (·.2.2)) <$> round F T N 1 (.inr (.values r.values)) S.toList := by
  simp only [stopped_lie, Option.map_id_fun, id]
variable (F T N C t I msg) in
/-- The dealer and the first rounds, with the record. -/
def openingNoted : Prog Oracle Oracle.Ans (Keys × Record × Conf F T N × List Entry) := do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  (κ, ·) <$> (firstRounds F T N κ.table.pk t I msg).serve (Release.answer F T N) ((dealtBy F T N κ a K).start F C, [])
theorem drop {β : Type} (p : Player F T N β) (w l) :
    (fun r => (r.1, r.2.1)) <$> p.serve (Release.answer F T N) (w, l) = p.serve (model F T N).answer w := by
  induction p generalizing w l with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b w l)
  | ask x k ih =>
    refine (_root_.map_bind (m := Prog _ _) ..).trans ((bind_map_left (m := Prog _ _) ..).trans ?_)
    exact congrArg _ (funext fun r => ih r.1 r.2 _)
theorem pr_not (p : Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).Pr (Not <$> p) = 1 - (Env.random Oracle.dist).Pr p := by
  simp only [Env.Pr, Out.law_random, lazy_map]
  generalize lazy Oracle.dist p _ = q
  have all := q.tsum_coe
  rw [tsum_fintype, Fintype.univ_Prop, sum_pair (by simp)] at all
  have e : q.map Not True = q False := (PMF.map_apply ..).trans ((tsum_eq_single False fun b ne => if_neg fun e =>
    ne (eq_false (of_eq_true e.symm))).trans (if_pos (by simp)))
  have := congrArg ENNReal.toReal all
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
  rw [e]; linarith
/-- The last round and the forger, with the verdict. -/
def rest (y : Keys × Record × Conf F T N × List Entry) : Prog Oracle Oracle.Ans Prop :=
  (((fun _ a => (y.2.1.picks a).map (·.2.2)) <$> round F T N 1 (.inr (.values y.2.1.values)) t.signers.toList) >>= fun _ =>
    breaker F T N y.1.table.pk msg).serve (Release.answer F T N) y.2.2 >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1
theorem excuses : Excuses := fun E F T N C t I msg few many good any has ε most pos right alike passes => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have room : T ≤ N := many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m).1))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
  let bad (κ : Keys) : Prop := ¬ Two.Up.Setup.Exact (setup E T N C) κ.below
  have serve {α β : Type} (p : Player F T N α) (f : α → Player F T N β) (w) : (p >>= f).serve (Release.answer F T N) w =
      p.serve (Release.answer F T N) w >>= fun r => (f r.1).serve (Release.answer F T N) r.2 := Law.serve_bind ..
  have a : luck F T N C t I msg = (Env.random Oracle.dist).Pr (openingNoted F T N C t I msg >>= fun y =>
      (fun ok => ∃ a, ok a) <$> each 56 (lucky F T N y.1 t y.2.1 y.2.2.1)) := by
    rw [luck_eq]
    simp only [Live.opening, openingNoted, ← drop (l := []), LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  have b : Release.forge F T N C (afterTrue F T N t I msg) =
      (Env.random Oracle.dist).Pr (openingNoted F T N C t I msg >>= rest (t := t) (msg := msg)) := by
    simp only [Release.forge, afterTrue, stopped_eq, Release.play, show (scheme F T N).setup = (fun d => (d.1, d.2, ())) <$> deal F T N from rfl,
      deal, openingNoted, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
    exact congrArg _ ((LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans
      (bind_congr fun a => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => (pure_bind ..).trans
        ((congrArg (· >>= _) (serve ..)).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => by
          simp only [rest, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]))))))))
  have key g : Sure g (openingNoted F T N C t I msg) fun y => (∃ a, Lucky F g y.1 t y.2.1 y.2.2.1 a) → ¬ bad y.1 →
      Sure g (rest (t := t) (msg := msg) y) Not := by
    refine (sure_all _ fun _ => trivial).bind (P := fun _ => True) fun κ _ a _ K _ => sure_map.2 ?_
    let D := dealtBy F T N κ a K
    have logs := Plays.lift (l := []) ((plays_stopped (F := F) (g := g) (lie := id) (msg := msg) D (fun _ => passes _) few many good any has _ (Subset.refl _)).and
      (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)) .start
    rw [Noted, stopped_eq, serve] at logs
    refine Sure.mono ((sure_bind.1 logs).and ((plays_first (msg := msg) D few many good any has).lift (l := []) .start)) ?_
    rintro ⟨r, w, l⟩ ⟨logs, h, held, -⟩ ⟨b, luck⟩ exact
    rcases h with failed | ⟨view, kept, told⟩
    · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
      obtain ⟨_, run, -⟩ := (live j₀ m₀).2
      cases run.symm.trans (failed.2 j₀ m₀).2.1
    have pick : (r.picks b).isSome := let ⟨_, e, _⟩ := luck; Option.isSome_of_mem e
    refine sure_bind.2 (Noted.bind (Sure.and logs (Noted.map (P := fun x => (x.1 b).isSome ∧ ∃ z, ∀ j ∈ t.signers, (j, 1, z) ∈ x.2.2)
      (Sure.mono (noted_at (l := l) told held few most many good (not_not.1 exact) alike luck) fun _ u =>
        ⟨by simpa using pick, u.imp fun _ v => v.2⟩))) ?_)
    rintro ⟨c, w, l⟩ ⟨⟨⟨⟨rid, view, o, vs, sh, picks, h⟩, placed⟩, kept, -⟩, pick, z, got⟩
    refine Sure.mono ((plays_breaker _).lift kept) ?_
    rintro ⟨_, w, l'⟩ ⟨⟨rfl, rfl⟩, -, sub⟩
    refine sure_map.2 (sure_all _ fun _ u => ?_)
    have did (i) (n : i ∈ t.signers) : Release.Released F T N l' w.log (view, o, vs) z i (request T N D.table.pk t rid I msg) := by
      obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
      obtain rfl : run = 1 := placed _ s
      exact ⟨⟨⟨b, picks b pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩, 1, ⟨_, _, s⟩, sub (got _ n)⟩
    refine u.2 (view, o, vs) z _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
      fun i n _ => did i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
    rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
    · cases u
    · exact e ▸ m
  have one : luck F T N C t I msg ≤ (Env.random Oracle.dist).Pr (openingNoted F T N C t I msg >>= fun y => Not <$> rest (t := t) (msg := msg) y) +
      (Env.random Oracle.dist).Pr (openingNoted F T N C t I msg >>= fun y => pure (bad y.1)) := by
    rw [a]
    refine random_le _ fun g => fixed_le ((key g).mono fun ⟨κ, r, w, l⟩ h => ?_)
    by_cases luck : ∃ a, Lucky F g κ t r w a
    swap
    · rw [fixed_zero ((sure_some κ r w).mono fun _ u v => luck (u.1 v))]; exact zero_le
    refine (PMF.coe_le_one ..).trans ?_
    by_cases exact : bad κ
    · rw [fixed_one (p := pure (bad κ)) exact]; exact le_add_self
    · rw [fixed_one (sure_map.2 (h luck exact))]; exact le_self_add
  have two : (Env.random Oracle.dist).Pr (openingNoted F T N C t I msg >>= fun y => pure (bad y.1)) ≤
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) + (Env.random Oracle.dist).Pr (keyGen >>= fun _ => pure False) := by
    refine random_le _ fun g => ?_
    rw [openingNoted, LawfulMonad.bind_assoc]
    refine fixed_le (sure_all _ fun κ => ?_)
    by_cases e : bad κ
    · rw [fixed_one (p := pure (bad κ)) e]; exact (PMF.coe_le_one ..).trans le_self_add
    · refine (fixed_zero ?_).trans_le zero_le
      exact sure_bind.2 fun _ _ _ _ => sure_map.2 (sure_all _ fun _ => e)
  rw [chance_zero (p := keyGen >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero] at two
  have three : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) ≤ ε + 2 ^ (-193 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _)) (inexact_le room most few pos right)
  rw [← _root_.map_bind, pr_not, ← b] at one
  linarith
theorem excusesOften : ExcusesOften := by
  obtain ⟨E, all, right, alike⟩ := Luck.Every.everyBlock
  refine ⟨E, right, alike, all, fun hash T N C t I msg few many most good any has => (Luck.some_luck all right hash T N C t I msg few many most good any
    has).imp fun prf h => ?_⟩
  have := excuses E ⟨hash, prf⟩ T N C t I msg few many good any has _ most (by positivity) right alike all
  have small {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have a := small (e := -990) (by norm_num); have b := small (e := -193) (by norm_num)
  norm_num at a b h this ⊢
  linarith
end Graupel.Control
