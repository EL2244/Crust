import MoulinMajority.Live.Thief.Proof.Sign
/-! # The chances add up -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Live.Thief
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {α : Type}

theorem of_chance (last : α → State G → X Bool) (A : Adversary G α) :
    ENNReal.ofReal ((game last).chance A) = lazy Ora.law ((game last).play A) (fun _ => none) true := by
  have := chance_on Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => last a z.2) A
  rw [← play_on] at this
  exact (congrArg ENNReal.ofReal this).trans (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))
theorem split (A : Adversary G α) {l l' l'' : α → State G → X Bool} (h : ∀ g a s, fixed g (l a s) true ≤ fixed g (l' a s) true + fixed g (l'' a s) true) :
    (game l).chance A ≤ (game l').chance A + (game l'').chance A := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  exact Shared.Gauss.Four.last_le Ora.law (f := pure ((), GameState.init)) (h := Threshold.core) (l := fun a z => l a z.2) (l' := fun a z => l' a z.2)
    (l'' := fun a z => l'' a z.2) (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun g a z _ => h g a z.2) A
theorem sure (A : Adversary G α) : (game fun (_ : α) (_ : State G) => pure true).chance A = 1 := by
  rw [game, Hop.chance_on, Hop.play, pure_bind]
  dsimp only
  rw [bind_pure_comp, ← Threshold.law_lazy, PMF.map_comp, show ((fun _ => true) ∘ Prod.fst) = Function.const _ true from rfl, PMF.map_const,
    PMF.pure_apply_self]; rfl
theorem not_true (p : PMF Bool) : p true + p.map not true = 1 := by
  have := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at this
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simpa using this
theorem broken_le (hG : G.Ok) (A : Adversary G α) : (game fun _ s => inconsistent () s).chance A ≤ checkError G + G.maxKeys / 2 ^ 146 := by
  refine le_trans (le_of_eq ?_) (keyConsistent G (fun u => (fun _ => ()) <$> A u) hG)
  rw [game, game, Hop.chance_on, Hop.chance_on, Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [Common.serve_map, bind_map_left]

/-- The thief loses if key generation fails, the shares are broken, the check errs, the key is bad, or its own last steps fail. -/
theorem robbed (hG : G.Ok) (D : Driver G) (n : ℕ) (ne : (G.members D.committee).Nonempty) {W rest : Output G → State G → X Bool} (outer : Outer W)
    {Bad : Mat → Pair → Prop} {εk : ℝ} {x : ℝ} (x0 : 0 ≤ x) (ends : KeyEnds D n εk)
    (h : ∀ g o s k, Single s → o.1.1.committee = D.committee → s.Consistent (g (.a o.1.1.rho)) o.1.1 k → ¬ Bad (g (.a o.1.1.rho)) k →
      (fixed g (W o s)).map not true ≤ fixed g (rest o s) true)
    (hx : lazy Ora.law (middleGame (network D n) fun _ => badKey Bad) (fun _ => none) true +
      lazy Ora.law (middleGame (network D n) fun o z => rest o z.2.1) (fun _ => none) true ≤ .ofReal x) :
    1 - (εk + 2 * checkError G + G.maxKeys / 2 ^ 146 + samplerFactor G * x) ≤ (game W).chance (network D n) := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  let A := network D n
  let E (o : Output G) (s : State G) : X Bool := inconsistent () s >>= fun b => if b = true ∨ o.1.1.committee ≠ D.committee then pure false else not <$> W o s
  have fE (g o s) : fixed g (E o s) true = if s.BrokenAt g ∨ o.1.1.committee ≠ D.committee then 0 else (fixed g (W o s)).map not true := by
    have b := fixed_broken g () s
    have sum := (fixed g (inconsistent () s)).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at sum
    simp only [E]
    rw [fixed_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    by_cases u : s.BrokenAt g
    · rw [b, if_pos u] at sum
      have z : fixed g (inconsistent () s) false = 0 := (ENNReal.add_right_inj ENNReal.one_ne_top).1 (sum.trans (add_zero 1).symm)
      simp [u, z]
    · rw [b, if_neg u, zero_add] at sum
      by_cases v : o.1.1.committee = D.committee <;> simp [u, v, b, sum]
  have a := split A (l := fun _ _ => pure true) (l' := W) (l'' := fun o s => not <$> W o s) fun g o s => by
    rw [fixed_map, not_true]; exact PMF.coe_le_one ..
  have b := split A (l := fun o s => not <$> W o s) (l' := fun o _ => pure (decide (o.1.1.committee ≠ D.committee)))
    (l'' := fun o s => if o.1.1.committee ≠ D.committee then pure false else not <$> W o s) fun g o s => by
      by_cases v : o.1.1.committee = D.committee
      · simp [v]
      · exact le_add_right ((PMF.coe_le_one ..).trans_eq (by simp [v]))
  have c := split A (l := fun o s => if o.1.1.committee ≠ D.committee then pure false else not <$> W o s) (l' := fun _ s => inconsistent () s)
    (l'' := E) fun g o s => by
      rw [fE, fixed_broken]
      by_cases u : s.BrokenAt g
      · rw [if_pos u]; exact le_add_right (PMF.coe_le_one ..)
      · by_cases v : o.1.1.committee = D.committee <;> simp [u, v]
  have zero : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by rw [lazy_pure, PMF.pure_apply, if_neg nofun]
  have d := lazy_le Ora.law _ _ (pure false) _ _ fun g => (chain_last hG (last := E) (fun o s runs => by simp only [E, outer o s runs]; rfl) g A).trans
    (add_le_add le_self_add le_rfl)
  have e := lazy_le Ora.law (middleGame A (cutOf E)) (middleGame A fun _ => badKey Bad) (middleGame A fun o z => rest o z.2.1) 1 0 fun g => by
    simp only [middleGame, fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add, one_mul, add_zero]
    refine mean_mono _ fun r hr => ?_
    have reached := serve_reached g (A ()) _ Relation.ReflTransGen.refl r hr
    have rep := reported hG D n g r hr
    obtain ⟨o, w, s, l⟩ := r
    rw [cutOf]
    split_ifs with cut
    · rw [fixed_pure, PMF.pure_apply, if_neg nofun]; exact zero_le
    obtain ⟨un, whole⟩ := not_or.1 cut
    obtain rfl : l = false := by simpa using un
    rw [fE]
    split_ifs with u
    · exact zero_le
    obtain ⟨fine, home⟩ := not_or.1 u
    obtain ⟨j, hj⟩ := rep rfl (not_not.1 home)
    obtain ⟨k, hk⟩ := not_not.1 (not_exists.1 fine o.1.1.keyNo)
    have ck := hk _ hj rfl
    by_cases bad : Bad (g (.a o.1.1.rho)) k
    · refine le_add_right ((PMF.coe_le_one ..).trans_eq ?_)
      rw [badKey, fixed_bind, fixed_reports, PMF.pure_bind, fixed_pure, PMF.pure_apply,
        if_pos (decide_eq_true ⟨rfl, whole, _, List.mem_map_of_mem hj, (not_not.1 home).symm ▸ ne, k, ck, bad⟩).symm]
    · exact le_add_left (h g o s k (mid_single hG reached) (not_not.1 home) ck bad)
  rw [zero, add_zero] at d
  rw [one_mul, add_zero] at e
  have f0 : 0 ≤ checkError G := by unfold checkError; positivity
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have t : (G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) ≤ .ofReal (checkError G) :=
    (ENNReal.ofReal_toReal (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top])).symm.trans_le (ENNReal.ofReal_le_ofReal (terms_le G.maxRuns))
  have f : (game E).chance A ≤ samplerFactor G * x + checkError G := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), of_chance, ENNReal.ofReal_add (by positivity) f0, ENNReal.ofReal_mul r0]
    exact d.trans (add_le_add (mul_le_mul_right (e.trans hx) _) t)
  have k := broken_le hG A
  rw [sure] at a
  have ends : (game fun (o : Output G) _ => pure (decide (o.1.1.committee ≠ D.committee))).chance A ≤ εk := ends
  linarith

theorem members_of {c R} (more : OneMore G c R) : (G.members c).Nonempty :=
  let ⟨j, hj⟩ := card_pos.1 (more.2 ▸ Nat.succ_pos _ : 0 < #R); ⟨j, (mem_sdiff.1 (more.1 hj)).1⟩
theorem mid_false (A : Adversary G α) : lazy Ora.law (middleGame A fun _ _ => pure false) (fun _ => none) true = 0 := by
  rw [middleGame, lazy_bind, PMF.bind_apply]; simp [lazy_pure]
theorem findsKey : Finds := fun G D n R hG room runs more => by
  have ne := members_of more
  have := robbed hG D n ne (W := finds R) (rest := fun _ _ => pure false) (fun _ _ _ => rfl) (Bad := fun _ _ => False) (x := 0) le_rfl
    (keygen_figure G D n hG room ne runs) (fun g o s k one home ck _ => ?_) ?_
  · linarith
  · rw [← home] at more
    obtain ⟨j, y, e⟩ := at_place more ck
    simp only [finds, key_read hG one more ck, KeyOnly.stock, adversaryWins, e, Option.elim, fixed_map]
    rw [show fixed g (call (Ora.a o.1.1.rho) : X Mat) = .pure (g (.a o.1.1.rho)) from rfl, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    have : Box.Finds (g (.a o.1.1.rho)) o.1.1.t k := ⟨ck.1, ck.2.2.1⟩
    simp [this, KeyOnly.Counts]
  · rw [mid_false, add_zero]
    refine (keys_cut (Bad := fun _ _ => False) (δ := 0) hG 0 (by simp [ind]) _ (few_moves D n) _ fun g o z h e => ?_).trans (by simp)
    obtain ⟨-, _, -, f⟩ := badKey_spec hG h e
    exact f.elim

/-- The thief's last steps, for each way ex to read the key. -/
def forgesWith (ex : Mat → KeyInfo → State G → Pair) (N : ℕ) (o : Output G) (s : State G) : X Bool := let key := o.1.1; do
  let A ← call (Ora.a key.rho); let σ ← sign (G := G) (.keygen key.committee) key.rho A (ex A key s) (newMessage s) N
  σ.elim (pure false) fun σ => KeyOnly.stock false false (.forged (place key s) (newMessage s) σ) s
/-- The thief's signer gives nothing, on a key that fits. -/
def silent (δ : ℝ≥0∞) (ex : Mat → KeyInfo → State G → Pair) (c N : ℕ) (o : Output G) (s : State G) : X Bool := call (Ora.a o.1.1.rho) >>= fun A =>
  let k := ex A o.1.1 s
  if InRange k ∧ Passes Class.c32.row k ∧ Fit δ A k then Option.isNone <$> sign (G := G) (.keygen c) o.1.1.rho A k (newMessage s) N else pure false
theorem silent_rare (hG : G.Ok) {c : ℕ} (ne : (G.members c).Nonempty) (δ R N) (A : Adversary G (Output G)) {M : ℕ} (moves : Law.Calls (fun _ => true) (A ()) M) :
    lazy Ora.law (middleGame A fun o z => silent δ R c N o z.2.1) (fun _ => none) true ≤ (δ + oldPoints (1059 * (M + N) + 3)) ^ N := by
  have tk : (Task.keygen c : Task G).Ok := ⟨subset_rfl, ne, ((hG.2 c).2.2.resolve_left ne.ne_empty).2.1, trivial⟩
  have pm := past_met G (.keygen c) hG tk rfl
  let Inv (k : ℕ) (z : World G × State G × Bool) (T : Tab Ora.Ans) : Prop := (z.1.Oks ∧ z.2.1.Tame) ∧ T.size + (1024 * k : ℕ) ≤ (1024 * M : ℕ)
  have start : Inv M (World.empty, GameState.init.2, false) fun _ => none := ⟨calm_init, by rw [size_empty, zero_add]⟩
  refine (lazy_serve_moves Ora.law middleHost (fun o z => silent δ R c N o z.2.1)
    (fun k z T => if Inv k z T then (δ + oldPoints (1059 * (M + N) + 3)) ^ N else ⊤) (fun k o z T => ?_) (fun k x z T => ?_) (A ()) M _ _ moves).trans_eq (if_pos start)
  · split_ifs with h
    swap; · exact le_top
    rw [silent, lazy_bind, PMF.bind_apply]
    refine mean_le _ fun u hu => ?_
    dsimp only
    split_ifs with good
    · exact sign_fails pm good.1 good.2.1 good.2.2 _ N u.2 (1024 * M + 1) (size_add (le_self_add.trans h.2)
        (size_calls Ora.law (p := (call (Ora.a o.1.1.rho) : X Mat)) (n := 1) ⟨le_rfl, fun _ => trivial⟩ T u hu)) (by omega)
    · rw [lazy_pure, PMF.pure_apply, if_neg nofun]; exact zero_le
  · split_ifs with h
    swap; · exact le_top
    refine mean_le _ fun r hr => le_of_eq (if_pos ?_)
    obtain ⟨tame, sz⟩ := size_spends Ora.law _ _ (spends_midHost x z h.1) T r hr
    refine ⟨tame, le_trans ?_ h.2⟩
    calc _ ≤ T.size + (1024 : ℕ) + (1024 * k : ℕ) := by gcongr
      _ = _ := by push_cast; ring
attribute [local irreducible] verify digest in
theorem wins_with {g : Oracles} {s : State G} {key : KeyInfo} {j y σ} (e : s.stored[place key s]? = some (j, key, y))
    (acc : Correct.Accepted g (key.pk (g (.a key.rho))) (newMessage s) σ) :
    fixed g (KeyOnly.stock false false (.forged (place key s) (newMessage s) σ) s) = .pure true := by
  obtain ⟨v, hv⟩ := (fixed g (verify hash (key.pk (g (.a key.rho))) (newMessage s) σ : X Prop)).support_nonempty
  obtain ⟨mu, hm⟩ := (fixed g (digest hash (key.pk (g (.a key.rho))) (newMessage s) : X Bytes)).support_nonempty
  replace hv := Opens.pure_of (Opens.still_verify _ _ _) hv
  replace hm := Opens.pure_of (Opens.still_digest _ _) hm
  rw [Correct.Accepted, KeyOnly.accepts, fixed_bind, hv, PMF.pure_bind, fixed_pure] at acc
  have yes : v ∧ KeyOnly.weight σ.h ≤ 55 := of_eq_true ((PMF.mem_support_pure_iff ..).1 (acc ▸ (PMF.mem_support_pure_iff ..).2 rfl))
  simp only [KeyOnly.stock, adversaryWins, e, Option.elim, fixed_map, fixed_bind]
  rw [show fixed g (call (Ora.a key.rho) : X Mat) = .pure (g (.a key.rho)) from rfl, PMF.pure_bind, hv, PMF.pure_bind, hm, PMF.pure_bind, fixed_pure,
    PMF.pure_map, decide_eq_true ⟨yes.1, fun y hy _ _ => new_message y hy⟩, decide_eq_true (show KeyOnly.Counts false (.forged _ _ σ) from yes.2)]
  rfl
theorem forgery_with (D : Driver G) (n N : ℕ) {R} (hG : G.Ok) (room : Room G D.committee D.runs n) (runs : D.runs = 256) (more : OneMore G D.committee R)
    {ex : Mat → KeyInfo → State G → Pair} (outer : ∀ A key s runs, ex A key { s with runs := runs } = ex A key s)
    (hex : ∀ A key s k, Single s → OneMore G key.committee R → s.Consistent A key k → ex A key s = k) :
    let M : ℝ := 2 ^ 24 * (G.n + 1) ^ 2 * (256 + n ^ 2) + N
    1 - (3 * checkError G + G.maxKeys / 2 ^ 146 + 1 / 2 ^ 13 + samplerFactor G * (1 / 2 ^ 14 + 256 * (1.001 / 2 ^ 20 + 1 / 2 ^ 198 + M / 2 ^ 241) +
      (1 - 1 / 2 ^ 16 + (M + 1) / 2 ^ 368) ^ N)) ≤ (game (forgesWith ex N)).chance (network D n) := by
  intro M
  have ne := members_of more
  have hM : ((moves G D n + N : ℕ) : ℝ) = M := by rw [moves, runs]; simp only [M]; push_cast; ring
  have M0 : (moves G D n : ℝ) ≤ M := by rw [← hM]; exact_mod_cast Nat.le_add_right ..
  have M1 : (0 : ℝ) ≤ moves G D n := Nat.cast_nonneg _
  clear_value M
  have M2 := M1.trans M0
  have w : 0 ≤ (M + 1) / 2 ^ 368 := by positivity
  have hx : 0 ≤ (1 - 1 / 2 ^ 16 + (M + 1) / 2 ^ 368) ^ N := pow_nonneg (add_nonneg (by norm_num) w) _
  have hz : 0 ≤ 256 * (1.001 / 2 ^ 20 + 1 / 2 ^ 198 + M / 2 ^ 241) := by positivity
  have := robbed hG D n ne (W := forgesWith ex N) (rest := silent (.ofReal (1 - 1 / 2 ^ 16)) ex D.committee N)
    (fun _ _ _ => by simp only [forgesWith, outer]; rfl)
    (Bad := Unfit (.ofReal (1 - 1 / 2 ^ 16))) (add_nonneg hz hx) (Hints.key_ends D n hG room ne runs) (fun g o s k one home ck fit => ?_) ?_
  · rw [mul_add] at this; rw [mul_add, mul_add]; linarith
  · rw [← home] at more ⊢
    obtain ⟨j, y, e⟩ := at_place more ck
    have pass : Passes Class.c32.row k := by
      have := ck.2.1; rwa [((hG.2 _).2.2.resolve_left (members_of more).ne_empty).2.2] at this
    simp only [forgesWith, silent, fixed_bind]
    rw [show fixed g (call (Ora.a o.1.1.rho) : X Mat) = .pure (g (.a o.1.1.rho)) from rfl, PMF.pure_bind, PMF.pure_bind, hex _ _ _ _ one more ck,
      if_pos ⟨ck.1, pass, by_contra fun n => fit ⟨pass, n⟩⟩, PMF.map_bind, fixed_map, ← PMF.bind_pure_comp, PMF.bind_apply, PMF.bind_apply]
    refine mean_mono _ fun σ hσ => ?_
    cases σ with
    | none => exact (PMF.coe_le_one ..).trans_eq (by simp)
    | some σ =>
      have acc := sign_valid g N hσ
      rw [ck.2.2.1] at acc
      rw [Option.elim, wins_with e acc]; simp [PMF.pure_map]
  · rw [ENNReal.ofReal_add hz hx]
    refine add_le_add ((records_opens hG (unfit_rare Hints.Main.one_chance) _ (few_moves D n) (network_opens D n)).trans ?_)
      ((silent_rare hG ne _ ex N _ (few_moves D n)).trans ?_)
    · have mat : Chain.eMatrix ≤ 1 / 2 ^ 198 := by
        have : (1 : ℝ) / 2 ^ 4400 ≤ 1 / 2 ^ 199 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        refine (add_le_add le_rfl this).trans (le_of_eq ?_)
        norm_num
      rw [runs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        add_comm (ENNReal.ofReal (1.001 / 2 ^ 20)), ← ENNReal.ofReal_natCast (1024 * _), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
      gcongr
      · exact le_rfl
      push_cast
      calc _ = (moves G D n : ℝ) / 2 ^ 241 := by ring
        _ ≤ _ := by gcongr
    · rw [ENNReal.ofReal_pow (add_nonneg (by norm_num) w), ENNReal.ofReal_add (by norm_num) w]
      gcongr
      exact hM ▸ stale_le _
theorem forgery : Forges := fun _ D n N R hG room runs more =>
  forgery_with D n N hG room runs more (ex := fun _ key s => keyFrom R (read R key s)) (fun _ _ _ _ => rfl) fun _ _ _ _ => key_read hG
/-- The bound of a forgery at 25 parties, in 2^22 attempts. -/
theorem figure (sz : Clean.Sizes G G.maxRuns) (hG : G.n = 25) {n : ℕ} (hn : n ≤ 2 ^ 20) : let M : ℝ := 2 ^ 24 * (G.n + 1) ^ 2 * (256 + n ^ 2) + (2 ^ 22 : ℕ)
    3 * checkError G + G.maxKeys / 2 ^ 146 + 1 / 2 ^ 13 + samplerFactor G * (1 / 2 ^ 14 + 256 * (1.001 / 2 ^ 20 + 1 / 2 ^ 198 + M / 2 ^ 241) +
      (1 - 1 / 2 ^ 16 + (M + 1) / 2 ^ 368) ^ (2 ^ 22 : ℕ)) ≤ 1 / 2 ^ 11 := by
  have r := ratio_le sz.1 sz.2.1
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have mk : (G.maxKeys : ℝ) / 2 ^ 146 ≤ 2 ^ 23 / 2 ^ 146 := div_le_div_of_nonneg_right (by exact_mod_cast sz.1) (by positivity)
  have c : checkError G ≤ 2 ^ 90 / 2 ^ 329 := div_le_div_of_nonneg_right (by exact_mod_cast sz.2.2.2) (by positivity)
  have n' : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
  rw [show (G.n : ℝ) = 25 by rw [hG]; norm_num]
  dsimp only
  generalize hM : (2 ^ 24 * ((25 : ℝ) + 1) ^ 2 * (256 + (n : ℝ) ^ 2) + ((2 ^ 22 : ℕ) : ℝ)) = M
  have M0 : 0 ≤ M := by rw [← hM]; positivity
  have M1 : M ≤ 2 ^ 80 := by
    rw [← hM]
    calc _ ≤ 2 ^ 24 * ((25 : ℝ) + 1) ^ 2 * (256 + (2 ^ 20) ^ 2) + ((2 ^ 22 : ℕ) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have t : (M + 1) / 2 ^ 368 ≤ 1 / 2 ^ 17 := by rw [div_le_iff₀ (by positivity)]; norm_num at M1 ⊢; linarith
  have t0 : 0 ≤ (M + 1) / 2 ^ 368 := by positivity
  have pw : (1 - 1 / 2 ^ 16 + (M + 1) / 2 ^ 368) ^ (2 ^ 22 : ℕ) ≤ 1 / 2 ^ 22 := by
    calc _ ≤ Real.exp (-(1 / 2 ^ 17)) ^ (2 ^ 22 : ℕ) := pow_le_pow_left₀ (add_nonneg (by norm_num) t0)
          (le_trans (by norm_num at t ⊢; linarith) (Real.add_one_le_exp _)) _
      _ = Real.exp (-32) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ _ := (Real.exp_le_exp.2 (by norm_num)).trans Hints.exp_fig
  have m : M / 2 ^ 241 ≤ 2 ^ 80 / 2 ^ 241 := by gcongr
  generalize (1 - 1 / 2 ^ 16 + (M + 1) / 2 ^ 368) ^ (2 ^ 22 : ℕ) = x at pw ⊢
  have top : samplerFactor G * (1 / 2 ^ 14 + 256 * (1.001 / 2 ^ 20 + 1 / 2 ^ 198 + M / 2 ^ 241) + x) ≤
      1.001 * (1 / 2 ^ 14 + 256 * (1.001 / 2 ^ 20 + 1 / 2 ^ 198 + 2 ^ 80 / 2 ^ 241) + 1 / 2 ^ 22) :=
    (mul_le_mul_of_nonneg_left (by linarith) r0).trans (mul_le_mul_of_nonneg_right r (by positivity))
  norm_num at top c mk ⊢
  linarith
theorem atCaps : AtCaps := by
  let G : Setup := ⟨25, 1180591620717411303424, 8388608, 18446744073709551616, 0, 18446744073709551616, ∅, fun _ => 0,
    fun j => j + 1, fun _ => 17, fun _ => .c32⟩
  have on (ρ) : G.members ρ = if ρ = 0 then univ else ∅ := by
    ext j; by_cases h : ρ = 0 <;> simp [Setup.members, G, h, eq_comm]
  have all : #(G.members 0) = 25 := by rw [on, if_pos rfl]; rfl
  have ok : G.Ok := ⟨fun j => ⟨Nat.le_add_left .., by have := j.2; simp only [G] at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h,
    by simp [G], by by_cases h : ρ = 0 <;> simp [on, h, G]⟩⟩
  have sz : Clean.Sizes G G.maxRuns := by simp [Clean.Sizes, G]
  have f8 : G.f 0 = 8 := by simp [G, Setup.f]
  refine ⟨G, ok, sz, rfl, rfl, all, rfl, f8, fun R sub nine D n hn home => ?_⟩
  have more : OneMore G D.committee R := home ▸ ⟨by simpa [G] using sub, nine.trans (by rw [f8])⟩
  have room (h : D.runs ≤ 2048) : Room G D.committee D.runs n :=
    ⟨by rw [home, all]; simp only [G]; omega, by simp only [G]; omega, by simp only [G]; omega, by simp only [G]; omega⟩
  have r := ratio_le sz.1 sz.2.1
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have c : checkError G = 2 ^ 70 / 2 ^ 329 := by simp only [checkError, G]; norm_num
  have mk : (G.maxKeys : ℝ) = 2 ^ 23 := by simp only [G]; norm_num
  refine ⟨fun e => le_trans ?_ (findsKey G D n R ok (room e.le) e more), fun e => le_trans ?_ (forgery G D n _ R ok (room (by omega)) e more)⟩
  · rw [c, mk]; norm_num at r ⊢; linarith
  · exact sub_le_sub_left (figure sz rfl hn) 1
theorem counted : Counted := fun _ => ⟨fun _ _ _ _ _ => calls_sign, fun D n => few_moves D n⟩
end MoulinMajority.Live.Thief
