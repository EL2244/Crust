import Glaze.Game.Proof.Lifted.Codes
import Glaze.Game.Proof.Lifted.Moves
import Glaze.Game.Proof.Untested.Join
import Glaze.Game.Proof.Untested.StrictJoin
import Glaze.Game.Proof.Whole
import Glaze.Game.Proof.Untested.Often
import Glaze.Game.Proof.Untested.ForgeJoin
/-! # The controls over the argument: the parts joined -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Lift
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {κ : Duties} {P : Probe Γ} {G : Table₄ Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {id : B32} {Qa Qs Qr : ℕ} {r : ℝ}
open Join

/-! ## Over the check -/
variable (P) in
/-- The draws over the check, where the estimate is the first part of a key that signs. -/
def plainWin (f : PoolDraw Γ) : (world Γ).Prog Prop := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let k : Public := (a, image a.2 d.secret)
  let mu ← digest (world Γ).hash k.pk P.M
  (fun l => leastSquares l = d.secret.1 ∧ Forge.Signs d.secret) <$> P.ids.filterMapM (m := Prog (Bytes ⊕ Ora Γ) (Hashes Γ)) fun _ => f k d mu
theorem fixed_plainWin (g : Table Γ) (f : PoolDraw Γ) : fixed g (plainWin P f) = (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d =>
    (lists g P f (a, image a.2 d.secret) d).map fun l => leastSquares l = d.secret.1 ∧ Forge.Signs d.secret := by
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => ?_))
  refine (fixed_bind g (digest ..) _).trans ?_
  erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, fixed_map, fixed_list]
theorem secrecy_le (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound r) {pool f} (pl : Played κ P Qa Qs pool f) :
    (world Γ).env.law (secrecy κ P Qa Qs pool) True ≤ (world Γ).env.law (plainWin P f) True + .ofReal (r / 2 ^ 700) := by
  have := (tables_le (secrecy κ P Qa Qs pool) (plainWin P f) (a := 1) (b := 1) (c := .ofReal (r / 2 ^ 700)) fun (g : Table Γ) => ?_).1
  · exact (one_mul _).ge.trans (this.trans (add_le_add (one_mul _).le le_rfl))
  rw [one_mul, one_mul, fixed_secrecy, ← mean_ind_true, mean_map]
  refine (pl g _ (fun x => ind (Right x)) (fun _ => ind_le_one _) fun a x e => ind_mono fun w => by rw [e.1]; exact w.2).trans ?_
  rw [one_mul, add_zero, mean_plainWith, fixed_plainWin, ← mean_ind_true, mean_bind, overKeys, ← mean_const (Common.unif (Rho × Mat)) (ENNReal.ofReal _), ← mean_add]
  refine mean_mono _ fun a _ => le_trans ?_ (add_le_add le_rfl (Forge.given_signs row sound))
  rw [mean_bind]
  refine mean_le_add_bad _ (fun _ => mean_le_one _ fun _ => ind_le_one _) fun d _ short => ?_
  rw [mean_map]
  refine mean_mono _ fun l _ => ind_mono ?_
  rintro ⟨d', held, e⟩
  exact ⟨e.trans (congrArg (·.1) (StrictJoin.secret_eq row held).symm), not_not.1 short⟩
theorem fixed_pools {p : B32 → Run.Code₄ Γ (Option α)} {q} (h : ∀ id, fixed G (p id) = q) (l : List B32) : fixed G (l.filterMapM p) = listLaw q l.length := by
  induction l with
  | nil => exact (PMF.pure_map (fun o : Fin 0 → Option α => (List.ofFn o).filterMap _root_.id) Fin.elim0).symm
  | cons a l ih =>
    rw [List.filterMapM_cons, List.length_cons, listLaw_succ, fixed_bind, h]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => exact ih.trans (PMF.map_id _).symm
    | some b => exact (fixed_bind ..).trans (by rw [ih]; rfl)
variable (κ P) in
abbrev pools (toss : Dig → Run.Code₄ Γ (Tossed Γ)) (tail : B32 → Tail Γ) : Draw₄ Γ := fun k d tr _ id => poolCode κ P k d id toss (tail id) tr
/-- From key secrecy over the check to forgery over the argument. -/
theorem lift (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound r) {pool f} (pl : Played κ P Qa Qs pool f) {tail tail' : B32 → Tail Γ}
    (drawn : ∀ (G : Table₄ Γ) k d tr id, fixed G (poolCode κ P k d id twistDraws (tail id) tr) = fixed G.two.low (f k d (muAt G.two.low.H k.pk P.M)))
    (near : ∀ k d tr (W : List Heard → Prop) T, (∀ l, W l ↔ leastSquares l = d.secret.1 ∧ Forge.Signs d.secret) → Clear P P.ids (Named P.ids) ∅ T → Near laws₃ (2⁻¹ ^ 100)
      (W <$> P.ids.filterMapM fun id => poolCode κ P k d id twistDraws (tail id) tr) (W <$> P.ids.filterMapM fun id => poolCode κ P k d id (twistCalls P) (tail' id) tr) T)
    {p : Run.Code₄ Γ Prop} (called : ∀ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) → fixed G (winCode P (pools κ P (twistCalls P) tail')) True ≤ fixed G p True) :
    (world Γ).env.Pr (secrecy κ P Qa Qs pool) - r / 2 ^ 700 - 2⁻¹ ^ 100 ≤ (world₃ Γ).env.Pr p := by
  have e : (world Γ).env = .random laws := congrArg Env.random (funext fun | .inl _ => rfl | .inr _ => rfl)
  have e₃ : (world₃ Γ).env = .random laws₃ :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  have a := secrecy_le row sound pl
  have b : (world Γ).env.law (plainWin P f) = lazy laws₃ (winCode P (pools κ P twistDraws tail)) fun _ => none := by
    rw [e]
    refine (Env.law_random laws _).trans (((lazy_raised ..).trans (lazy_lifted _)).symm.trans (lazy_congr_fixed laws₃ fun (G : Table₄ Γ) => ?_))
    refine (fixed_lowered G _).trans ?_
    rw [fixed_plainWin, fixed_winCode]
    exact bind_same fun a => bind_same fun d => congrArg _ (fixed_pools (drawn G _ d _) _).symm
  have c : Near laws₃ (2⁻¹ ^ 100) (winCode P (pools κ P twistDraws tail)) (winCode P (pools κ P (twistCalls P) tail')) fun _ => none := by
    have hash (y) : Only (¬ Saved P P.ids (Named P.ids) ∅ ·) (call (R := Hashes₃ Γ) (.inl y)) := only_call _root_.id
    exact near_draw fun a => near_draw fun d => Clear.after (fun _ _ => rfl) (hash _) fun _ _ h =>
      h.after (only_bind (hash _) fun _ => only_bind (hash _) fun _ => trivial) fun _ _ h => near _ _ _ _ _ (fun _ => .rfl) h
  have c' := Coupled.event_le c _root_.id
  have d := cpl_lazy laws₃ (Rel := fun a b : Prop => a → b) (fun G sup => Witness.prop_cpl (called G sup)) ind ind ind_le_one fun _ _ => ind_mono
  simp only [_root_.id, one_mul, add_zero, mean_ind_true] at c' d
  have all := a.trans (add_le_add (b ▸ c'.trans (add_le_add d le_rfl)) le_rfl)
  have r0 := rate_nonneg sound
  rw [half_pow] at all
  replace all := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩) all
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at all
  have f : (world₃ Γ).env.Pr p = (lazy laws₃ p (fun _ => none) True).toReal := by
    rw [e₃]; exact congrArg (fun l : PMF Prop => (l True).toReal) (Env.law_random _ _)
  rw [f, show (world Γ).env.Pr (secrecy κ P Qa Qs pool) = ((world Γ).env.law (secrecy κ P Qa Qs pool) True).toReal from rfl]
  linarith

/-! ## Pools in turn -/
theorem map_cons (f : List α → β) (p : B32 → Run.Code₄ Γ (Option α)) (a l) :
    f <$> (a :: l).filterMapM p = p a >>= fun o => (fun t => f (o.toList ++ t)) <$> l.filterMapM p := by
  rw [List.filterMapM_cons, _root_.map_bind]
  refine congrArg _ (funext fun o => ?_)
  cases o
  exacts [rfl, by rw [_root_.map_bind, ← bind_pure_comp]; rfl]
theorem list_near {n : ℕ} {tr} {l : List B32} (nodup : l.Nodup) {D : Finset Dig} (size : #D + l.length ≤ n) {T} (h : Clear P l (Named l) D T)
    (f : List Heard → β) : Near laws₃ (l.length * (n / 2 ^ 512 + Γ.ρ.N * tiny))
      (f <$> l.filterMapM fun id => poolCode κ P k d id twistDraws (turnCode κ P id False 0) tr)
      (f <$> l.filterMapM fun id => poolCode κ P k d id (twistCalls P) (turnCode κ P id True 0) tr) T := by
  induction l generalizing D T f with
  | nil => exact Near.of_eq (by rw [List.filterMapM_nil, List.filterMapM_nil])
  | cons a l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    have rest : Only (¬ Twisting P ·) (l.filterMapM fun id => poolCode κ P k d id twistDraws (turnCode κ P id False 0) tr) :=
      only_pools' fun _ _ => only_pool (only_turn _ _) _
    rw [map_cons, map_cons]
    have c (s o T) (h : Clear P l (Named l) (insert s D) T) := ih nodup ((Nat.add_le_add_right (card_insert_le ..) _).trans
      (by simpa [add_assoc, add_comm 1] using size)) h fun t => f (Option.toList o ++ t)
    refine (pool_near (ε := l.length * (n / 2 ^ 512 + Γ.ρ.N * tiny)) new h (only_turn _ _) (fun o => only_map rest) c fun s made Q y T h =>
      turn_near h (fun o T _ h => c s o T (h.mono (fun _ => _root_.id) (fun t m => ⟨List.mem_cons_of_mem _ m, fun e => new (by rw [← e.1]; exact m)⟩) subset_rfl))
        fun _ => .inl fun _ e _ => List.mem_cons.2 (.inl e)).mono ?_
    · rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_comm]
      gcongr
      exact_mod_cast le_self_add.trans size
set_option exponentiation.threshold 600 in
theorem loss_le (row : Γ.ρ ∈ rows) {n : ℕ} (h : n ≤ 2 ^ 64) : (n * (n / 2 ^ 512 + Γ.ρ.N * tiny) + Γ.ρ.N * tiny : ℝ≥0∞) ≤ 2⁻¹ ^ 100 := by
  have sizes : ∀ ρ ∈ rows, ρ.N ≤ 20 := by decide +kernel
  have a : (n : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast h
  have b : (Γ.ρ.N : ℝ≥0∞) ≤ 20 := by exact_mod_cast sizes _ row
  have c : tiny ≤ 2⁻¹ ^ 369 := by
    rw [half_pow]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal Argument.tries_fail)
    rw [tiny, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  refine le_trans (b := 2 ^ 64 * (2 ^ 64 / 2 ^ 512 + 20 * 2⁻¹ ^ 369) + 20 * 2⁻¹ ^ 369) (by gcongr) ?_
  refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num
theorem squares_zero : leastSquares [(0, 0)] = leastSquares [] := by
  have : times (fun _ => (0 : ℝ)) = 0 := by ext k e; simp [times]
  funext i
  simp [leastSquares, this]
theorem twice_near (row : Γ.ρ ∈ rows) {δ tr T} {W : List Heard → Prop} (same : W [(0, 0)] = W []) (h : Clear P [id] (Named [id]) ∅ T) : Near laws₃ (2⁻¹ ^ 100)
    (W <$> [id].filterMapM fun id => poolCode κ P k d id twistDraws (twiceCode κ P id False δ) tr)
    (W <$> [id].filterMapM fun id => poolCode κ P k d id (twistCalls P) (twiceCode κ P id True δ) tr) T := by
  have one (p : B32 → Run.Code₄ Γ (Option Heard)) : W <$> [id].filterMapM p = p id >>= fun o => pure (W o.toList) := by
    rw [map_cons]
    exact congrArg _ (funext fun o => by rw [List.filterMapM_nil, map_pure, List.append_nil])
  rw [one, one]
  refine (pool_near (ε := 0) (η := Γ.ρ.N * tiny + (Γ.ρ.N * tiny + 0)) List.not_mem_nil h (only_twice _ _) (fun _ => only_pure)
    (fun _ _ _ _ => Near.of_eq rfl) fun s made Q y T h => ?_).mono ?_
  · simp only [twiceCode, LawfulMonad.bind_assoc]
    rw [add_zero]
    refine turn_near h (fun o T shape h => ?_) fun _ => .inl fun _ e _ => List.mem_cons.2 (.inl e)
    rcases o with _ | ⟨c, z⟩
    · exact Near.of_eq (by rw [Option.elim_none, Option.elim_none])
    obtain rfl : z = modq (y.2 P.n).2.1 + scale c (modq Q.d.secret.1) := shape _ rfl
    simp only [Option.elim_some, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine turn_near h (fun _ _ _ _ => Near.of_eq rfl) fun c' => (Classical.em (c' = c)).symm.imp (fun ne t e e' => ⟨List.mem_cons.2 (.inl e), ?_⟩) ?_
    · rintro ⟨-, _, ⟨⟩, m⟩
      exact ne (e'.symm.trans m)
    · rintro rfl T h' -
      refine Near.of_eq (congrArg pure ?_)
      simpa [h', ← Prod.zero_eq_mk] using same
  · refine le_trans ?_ (loss_le row (n := 1) (by norm_num))
    simp only [card_empty, Nat.cast_zero, ENNReal.zero_div, zero_add, add_zero, Nat.cast_one, one_mul]
    gcongr
    exact le_add_self

/-! ## The claims -/
theorem check_law {pool : PoolCode κ Γ} {f} (gives : Gives κ P pool f) (g : Table Γ) (k d) {q} (law : ∀ st w, (∀ l ∈ P.C, st l = some (dealt k d 0 l)) → Fresh P k d 0 0 w →
    (lawWith (solo κ P g) (pool (k, d.estimate ∅) st (muAt g.H k.pk P.M) 0).run w).map (·.1) = q) : q = fixed g (f k d (muAt g.H k.pk P.M)) :=
  have fresh : Fresh P k d 0 0 ((k, { approved := fun _ => some P.M }, (dealt k d 0 P.i).2.2), fun _ => none) := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  (law _ _ (fun _ _ => rfl) fresh).symm.trans (gives g k d 0 (fun l => some (dealt k d 0 l)) 0 _ (fun _ _ => rfl) fresh)
theorem ask_law {g : Table Γ} (row : Γ.ρ ∈ rows) (size : #P.S = Γ.ρ.T) (ls : Γ.Δ.listed P.S) (mem : P.i ∈ P.S) (other : P.j ∈ P.C) {st w}
    (hst : ∀ l ∈ P.C, st l = some (dealt k d K l)) (fresh : Fresh P k d K id w) :
    (lawWith (solo _ P g) (P.ask κ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id).run w).map (·.1) =
      (each Γ.ρ.K fun _ => listed (Γ.Δ.shape (Γ.Δ.rest d P.S P.i))).bind fun e => Γ.R.twist.bind fun t => Γ.ρ.coin.bind fun E =>
        (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (e P.n) t).bind fun y => if ∀ m, (e m).1.Fits then
          (scoreFor P g k d 0 (e P.n) y).map (result κ P g k d 0 (e P.n) t E.1 y) else .pure none :=
  prepare_law (G := fun e t E y => (scoreFor P g k d 0 e y).map (result κ P g k d 0 e t E y)) size ls mem (rows_few _ row)
    (fun _ pl _ _ _ a dr t => Cpl.map_eq ((hear_cpl row size mem other hst pl 0 (.inl a) dr t).imp fun _ _ e => e.1)) fresh
theorem twice_law {g : Table Γ} {δ} (row : Γ.ρ ∈ rows) (size : #P.S = Γ.ρ.T) (ls : Γ.Δ.listed P.S) (mem : P.i ∈ P.S) (other : P.j ∈ P.C) {st w}
    (hst : ∀ l ∈ P.C, st l = some (dealt k d K l)) (fresh : Fresh P k d K id w) : let res := result ⟨True, True, False⟩ P g k d
    (lawWith (solo _ P g) (P.askTwice ⟨True, True, False⟩ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id δ).run w).map (·.1) =
      (each Γ.ρ.K fun _ => listed (Γ.Δ.shape (Γ.Δ.rest d P.S P.i))).bind fun e => Γ.R.twist.bind fun t => Γ.ρ.coin.bind fun E =>
        (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (e P.n) t).bind fun y => if ∀ m, (e m).1.Fits then (scoreFor P g k d 0 (e P.n) y).bind fun θ =>
          (scoreFor P g k d δ (e P.n) y).map fun θ' => (res 0 (e P.n) t E.1 y θ).bind fun h => (res δ (e P.n) t E.1 y θ').map (h - ·) else .pure none := by
  intro res
  refine prepare_law (rest := fun cm => do pure ((← P.hear _ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id 0 cm) -
      (← P.hear _ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id δ cm)))
    (G := fun e t E y => (scoreFor P g k d 0 e y).bind fun θ => (scoreFor P g k d δ e y).map fun θ' =>
      (res 0 e t E y θ).bind fun h => (res δ e t E y θ').map (h - ·)) size ls mem (rows_few _ row) (fun Q pl sd y w a dr t => ?_) fresh
  rw [run_seq, PMF.map_bind]
  refine Cpl.eq ((hear_cpl row size mem other hst pl 0 (.inl a) dr t).bind ?_)
  rintro ⟨o, w⟩ θ ⟨e, next⟩
  refine Coupled.of_eq ?_
  simp only [res, ← e]
  cases o with
  | none => exact (PMF.pure_map _ _).trans (PMF.map_const _ _).symm
  | some h =>
    obtain ⟨a, dr, t⟩ := next (by simp)
    rw [Option.elim_some, run_seq, PMF.map_bind]
    refine Cpl.eq ((hear_cpl row size mem other hst pl δ (.inr ⟨not_false, a⟩) dr t).bind ?_)
    rintro ⟨o', w'⟩ θ' ⟨e', -⟩
    refine Coupled.of_eq ?_
    simp only [Function.comp, ← e']
    cases o' <;> exact PMF.pure_map _ _
theorem forged₃_of (complete : Complete) (relays : Relays) (shown : KeyShown) (finds : ReuseFinds) (often : SteersOften) : Forged₃ := by
  intro κ Γ n Qr P M' r ne row fits cap haar sound wins
  have ⟨size, ls, mem, other, nodup, _⟩ := fits
  have tame := nearHaarTame _ haar
  have few := rows_few _ row
  refine ⟨fun drop caps many => ?_, ?_⟩
  · have gives := askGives κ Γ _ _ P drop row fits
    have len : P.ids.length ≤ 2 ^ 64 := fits.2.2.2.2.2.2.trans caps
    have := lift row sound ((relays κ Γ _ _ P row fits).1 _ gives) (tail := fun id => turnCode κ P id False 0) (tail' := fun id => turnCode κ P id True 0)
      (fun G k d tr id => (fixed_drawn (F := fun e t E y => (scoreFor P G.two.low k d 0 e y).map (result κ P G.two.low k d 0 e t E y)) tr
        fun _ Q _ a b => by rw [fixed_free, fixed_result, a, b]).trans (check_law gives _ k d fun st w hst fresh => ask_law row size ls mem other hst fresh))
      (fun k d tr W T _ h => (list_near nodup (by simp) h W).mono (le_self_add.trans (loss_le row len)))
      fun G sup => played₃ (κ := κ) (Qr := Qr) (pool := P.ask₃ κ) row fits cap ne (fun _ _ _ _ _ => n_ask _ _ _ _) (fun _ _ _ _ _ => (c_pools weighs_opens row _ _ _ _ _ 0).1.mono (by norm_num)) fun k d K st id w hst fresh => by
        rw [pools, fixed_called (K := K) (tail := turnCode κ P id True 0) fun _ _ _ _ h => turn_alike h _ _ _ _]
        refine prepare_cpl size ls mem other few hst (fun made hm Q y s R kp z a b c com dr pooled => ?_) fresh
        subst a b c
        rw [fixed_guarded]
        exact (hear_cpl₃ complete row tame sup size mem other hst hm 0 (.inl com) dr pooled).imp fun _ _ e => e.1
    have a := shown κ Γ _ _ P drop row fits r haar sound caps (often.2.2 40 _ many)
    refine le_trans ?_ this
    change _ ≤ (world Γ).env.Pr (secrecy κ P n.Qa n.Qs (P.ask κ)) at a
    rw [Forge.halves]
    linarith [show (2⁻¹ : ℝ) ^ 60 + 2⁻¹ ^ 100 ≤ 2⁻¹ ^ 59 by norm_num]
  rintro rfl one
  obtain ⟨id₀, ids⟩ := List.length_eq_one_iff.1 one
  have gives := twiceGives Γ _ _ P (fun _ => 512) row fits
  have := lift row sound ((relays _ Γ _ _ P row fits).2 _ _ gives) (tail := fun id => twiceCode _ P id False fun _ => 512) (tail' := fun id => twiceCode _ P id True fun _ => 512)
    (fun G k d tr id => (fixed_drawn (F := fun e t E y => (scoreFor P G.two.low k d 0 e y).bind fun θ => (scoreFor P G.two.low k d (fun _ => 512) e y).map fun θ' =>
        (result ⟨True, True, False⟩ P G.two.low k d 0 e t E y θ).bind fun h => (result ⟨True, True, False⟩ P G.two.low k d (fun _ => 512) e t E y θ').map (h - ·)) tr
      fun _ Q _ a b => ?free).trans (check_law gives _ k d fun st w hst fresh => twice_law row size ls mem other hst fresh))
    (fun k d tr W T hW h => by
      rw [ids] at h ⊢
      exact twice_near row (by rw [hW, hW, squares_zero]) h)
    fun G sup => played₃ (κ := ⟨True, True, False⟩) (Qr := Qr) (pool := (P.askTwice₃ _ · · · · · fun _ => 512)) row fits cap ne
      (fun _ _ _ _ _ => n_askTwice _ _ _ _ _) (fun _ _ _ _ _ => (c_pools weighs_opens row _ _ _ _ _ _).2.mono (by norm_num))
      fun k d K st id w hst fresh => ?called
  case free =>
    rw [twiceCode, fixed_bind, fixed_free, fixed_result, a, b, PMF.bind_map]
    refine bind_same fun θ => ?_
    rw [Function.comp]
    cases result _ P G.two.low k d 0 _ _ _ _ θ with
    | none => exact (PMF.map_const ..).symm
    | some h => rw [Option.elim_some, fixed_bind, fixed_free, fixed_result, a, b, PMF.bind_map]; simp only [Option.bind_some]; exact bind_same fun _ => rfl
  case called =>
    rw [pools, fixed_called (K := K) (tail := twiceCode _ P id True fun _ => 512) fun _ _ _ _ h => by simp only [twiceCode, turn_alike h]]
    refine prepare_cpl size ls mem other few hst (fun made hm Q y s R kp z a b c com dr pooled => ?_) fresh
    subst a b c
    rw [twiceCode, fixed_bind, fixed_guarded, run_seq₃]
    refine (hear_cpl₃ complete row tame sup size mem other hst hm 0 (.inl com) dr pooled).bind ?_
    rintro ⟨o, ⟨⟨s, _⟩, _⟩, z⟩ _ ⟨rfl, next⟩
    cases o with
    | none => exact Coupled.pure rfl
    | some h =>
      obtain ⟨used, dr, rfl, rfl⟩ := next nofun
      rw [Option.elim_some, Option.elim_some, fixed_bind, fixed_guarded, run_seq₃]
      refine (hear_cpl₃ complete row tame sup size mem other hst hm _ (.inr ⟨not_false, used⟩) dr pooled).bind ?_
      rintro ⟨o, w⟩ _ ⟨rfl, -⟩
      cases o <;> exact Coupled.pure rfl
  have a := finds Γ _ _ P r row fits one haar sound
  refine le_trans ?_ this
  change _ ≤ (world Γ).env.Pr (secrecy _ P n.Qa n.Qs (P.askTwice _ · · · · fun _ => 512)) at a
  have l : (Γ.ρ.level : ℝ) ≤ 552 := by exact_mod_cast rows_level _ row
  have e : (0.0039 : ℝ) ≤ Real.exp (-(Γ.ρ.level / 100)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show -5.52 ≤ _ by linarith))
    have a : Real.exp (-5.52 : ℝ) = Real.exp (-1) ^ 6 * Real.exp 0.48 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have b := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.48 by norm_num)
    have c := pow_le_pow_left₀ (by norm_num) Real.exp_neg_one_gt_d9.le 6
    rw [a]
    exact le_trans (by norm_num) (mul_le_mul c b (by norm_num) (by positivity))
  have q := mul_le_mul e (pow_le_pow_left₀ (by norm_num) often.2.1 2) (by norm_num) (Real.exp_pos _).le
  rw [Forge.halves]
  rw [mul_assoc] at a
  linarith [show (2⁻¹ : ℝ) ^ 25 + 2⁻¹ ^ 99 + 2⁻¹ ^ 100 ≤ 0.18 * (0.0039 * (1 / 85) ^ 2) by norm_num]

end Glaze.Game.Untested.Proof.Lift
