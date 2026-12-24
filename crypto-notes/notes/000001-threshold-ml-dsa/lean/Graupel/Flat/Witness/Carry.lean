import Common.Tools.Law
import Common.Tools.Prog
import Graupel.Flat.Witness.Padded
/-! # Flat Graupel: the game with pads from a table is the real game under the PRF with these pads -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold
open scoped ENNReal
variable {E : Evaluator} {F G : Primitives E} {T N : ℕ} {C : Finset Party} {α β : Type}
  {st st' : State E → ℕ → Input → Code E (Output × State E)}

theorem deal_tabled {m} (u : PadTable m) : deal (withPads F m u) T N = deal F T N := rfl
attribute [local irreducible] deal

/-! ## Moves, logs and runs under other primitives -/
variable (G) in
/-- The same move, in the game with the primitives G. -/
def carry : (x : Move (scheme F T N)) → Player G T N x.Reply
  | .oracle z => call (Move.oracle (S := scheme G T N) z)
  | .step i r x => call (Move.step (S := scheme G T N) i r x)
  | .corrupt i => call (Move.corrupt (S := scheme G T N) i)
  | .ideal _ x => x.elim
variable (G) in
def carryEvent : Event (scheme F T N) → Event (scheme G T N)
  | .step i r x o n => .step i r x o n
  | .corrupt i => .corrupt i
variable (G) in
def carryLog (w : Log (scheme F T N)) : Log (scheme G T N) := ⟨w.pub, w.events.map (carryEvent G)⟩
variable (G) in
def carryConf (w : Conf F T N) : Conf G T N := ⟨carryLog G w.log, w.state, w.shared⟩
variable {w : Log (scheme F T N)}
theorem carry_step {i r x o n} : .step i r x o n ∈ (carryLog G w).events ↔ .step i r x o n ∈ w.events :=
  ⟨fun m => by
    obtain ⟨_ | _, m, e⟩ := List.mem_map.1 m <;> cases e
    exact m, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩
theorem carry_corrupt {i} : (carryLog G w).Corrupt i ↔ w.Corrupt i :=
  ⟨fun m => by
    obtain ⟨_ | _, m, e⟩ := List.mem_map.1 m <;> cases e
    exact m, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩
theorem carry_started {i r c} : (carryLog G w).Started i r c ↔ w.Started i r c :=
  exists_congr fun _ => exists_congr fun _ => carry_step
theorem carry_blocks : blocks G T N _ (carryLog G w) = blocks F T N _ w := by
  rw [blocks, blocks, carryLog, List.map_map]
  refine congrArg _ (List.map_congr_left ?_)
  rintro (⟨_, _, (_ | _ | _ | _ | _ | _) | _, _, _⟩ | _) - <;> rfl
theorem carry_allows {i r x} : (model G T N).allows (carryLog G w) i r x ↔ (model F T N).allows w i r x := by
  have : prepared G T N _ (carryLog G w) = prepared F T N _ w := Set.ext fun _ =>
    exists₂_congr fun _ _ => exists₃_congr fun _ _ _ => and_congr_left' carry_step
  refine and_congr (Iff.of_eq (congrArg (· ≤ _) (carry_blocks (w := w.add (.step i r x Output.refused []))))) ?_
  rw [this]
  rfl
variable (same : ∀ s r x, (st' s r x).via (primitives G s.secrets.keys) = (st s r x).via (primitives F s.secrets.keys))
include same
theorem answer_carry (x : Move (scheme F T N)) (w : Conf F T N) : (carry G x).serve (answerWith G T N st') (carryConf G w) =
    (fun r => (r.1, carryConf G r.2)) <$> answerWith F T N st x w := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · refine (serve_call ..).trans ?_
    simp only [answerWith]
    rw [apply_ite (Functor.map _)]
    refine if_congr (and_congr carry_corrupt.not (and_congr carry_allows (imp_congr_right fun _ => forall_congr' fun _ => carry_started.not))) ?_ rfl
    rw [Functor.map_map]
    dsimp only [carryConf]
    cases input (w.state i : State E).secrets x with
    | none => rfl
    | some y => exact congrArg (Functor.map _) (same ..)
  · refine (serve_call ..).trans ?_
    simp only [answerWith, Model.answer]
    rw [if_neg fun h => h.1, if_neg fun h => h.1]
    rfl
  · exact x.elim
theorem serve_carry (p : Player F T N α) (w : Conf F T N) : (p.via (carry G)).serve (answerWith G T N st') (carryConf G w) =
    (fun r => (r.1, carryConf G r.2)) <$> p.serve (answerWith F T N st) w := by
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b w)
  | ask x k ih =>
    refine (serve_seq _ (carry G x) _ _).trans ?_
    rw [answer_carry same, bind_map_left]
    exact Eq.trans (bind_congr fun r : x.Reply × Conf F T N => ih r.1 r.2) (_root_.map_bind ..).symm
theorem game_carry (dealer : deal G T N = deal F T N) {win : Goal (scheme F T N) α} {win' : Goal (scheme G T N) α}
    (goal : ∀ a w, win' a (carryConf G w) = win a w) {A : Threshold.Adversary (scheme F T N) α}
    {A' : Threshold.Adversary (scheme G T N) α} (play : ∀ y, (A y).via (carry G) = A' y) :
    gameWith st' win' C A' = gameWith st win C A := by
  rw [gameWith, gameWith, dealer]
  refine bind_congr fun d => ?_
  have := serve_carry same (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)) ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
  rw [play, carryConf, carryLog, List.map_map] at this
  refine (congrArg (· >>= _) this).trans ?_
  rw [bind_map_left]
  exact bind_congr fun r => goal r.1 r.2
omit same

/-! ## The coordinator's rounds -/
theorem carry_asks (p : Prog Oracle Oracle.Ans α) : (asks F T N p).via (carry G) = asks G T N p :=
  (via_via ..).trans (congrArg (p.via ·) (funext fun _ => via_call ..))
theorem carry_shake (y) : (shake F T N y).via (carry G) = shake G T N y := via_call ..
theorem carry_rounds (r x l) : (rounds F T N r x l).via (carry G) = rounds G T N r x l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [rounds, via_bind, via_call, via_pure, ih]; rfl
theorem carry_tossing (t) : (tossing F T N t).via (carry G) = tossing G T N t := by
  simp only [tossing, via_bind, via_map, carry_rounds]
theorem carry_fixing (t o) : (fixing F T N t o).via (carry G) = fixing G T N t o := by
  simp only [fixing, via_map, carry_rounds]
theorem carry_gather (t) : (gather F T N t).via (carry G) = gather G T N t := by
  simp only [gather, via_bind, carry_tossing, carry_fixing]
theorem carry_opening (pk t rid I msg) : (opening F T N pk t rid I msg).via (carry G) = opening G T N pk t rid I msg := by
  simp only [opening, via_map, carry_rounds]
theorem carry_offset (A μ x) : (pickOffset F T N A μ x).via (carry G) = pickOffset G T N A μ x := by
  delta pickOffset
  simp only [via_bind, via_each, via_map, via_pure, carry_shake]
theorem carry_telling (table t rid W k msg) :
    (telling F T N table t rid W k msg).via (carry G) = telling G T N table t rid W k msg := by
  have listed {γ : Type} (f : ∀ F : Primitives E, Attempt → Report → Player F T N γ) (h : ∀ a r, (f F a r).via (carry G) = f G a r) :
      (forEach k (f F)).via (carry G) = forEach k (f G) := (via_each ..).trans (congrArg _ (funext fun a => by
    cases k a
    exacts [rfl, (via_map ..).trans (congrArg _ (h ..))]))
  delta telling digest
  simp only [via_bind, via_pure, carry_shake, carry_rounds]
  refine bind_congr fun μ => congrArg (· >>= _) (listed (fun F a r => let w := unmasked table.wMatrix (W a) r.key
    Option.map (w, ·) <$> pickOffset F T N table.A μ w) fun a r => ?_)
  exact (via_map ..).trans (congrArg _ (carry_offset ..))
theorem carry_first (table t I msg lie) :
    (firstRounds F T N table t I msg lie).via (carry G) = firstRounds G T N table t I msg lie := by
  simp only [firstRounds, prepare, via_bind, via_map, carry_gather, carry_rounds, carry_opening, carry_telling]
theorem carry_closing (r l lie) : (closing F T N r l lie).via (carry G) = closing G T N r l lie := carry_rounds ..

/-! ## Pads from a table -/
variable {m : Masked}
theorem padded_via (u : PadTable m) (s : State E) (r x) : (ownStep s r x).via (primitives (withPads F m u) s.secrets.keys) =
    (paddedStep m u s r x).via (primitives F s.secrets.keys) := by
  refine Eq.trans (congrArg ((ownStep s r x).via ·) (funext ?_)) (via_via ..).symm
  rintro (_ | _ | ⟨j, ⟨i, k, m', c⟩ | _⟩) <;> try rfl
  by_cases e : m = m'
  · subst e
    rw [padding, dif_pos rfl]
    exact congrArg pure (dif_pos rfl)
  · rw [padding, dif_neg e]
    exact congrArg pure (dif_neg e)
/-- The real game under the PRF with the pads of u. -/
theorem chance_tabled (u : PadTable m) {win : Goal (scheme F T N) α} {win' : Goal (scheme (withPads F m u) T N) α}
    (goal : ∀ a w, win' a (carryConf _ w) = win a w) {A : Threshold.Adversary (scheme F T N) α}
    {A' : Threshold.Adversary (scheme (withPads F m u) T N) α} (play : ∀ y, (A y).via (carry _) = A' y) :
    chance (withPads F m u) T N win' C A' = (Env.random Oracle.dist).Pr (gameWith (paddedStep m u) win C A) :=
  (chance_eq ..).trans (congrArg _ (game_carry (padded_via u) (deal_tabled u) goal play))
/-- A bound on means holds at some point. -/
theorem some_table {X : Type} [Fintype X] [Nonempty X] {f f' : X → Prog Oracle Oracle.Ans Prop} {b : ℝ}
    (h : (Env.random Oracle.dist).Pr (sample (unif X) >>= f) ≤ b + (Env.random Oracle.dist).Pr (sample (unif X) >>= f')) :
    ∃ x, (Env.random Oracle.dist).Pr (f x) ≤ b + (Env.random Oracle.dist).Pr (f' x) := by
  have sum (f : X → Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).Pr (sample (unif X) >>= f) =
      ∑ x, (Fintype.card X : ℝ)⁻¹ * (Env.random Oracle.dist).Pr (f x) := by
    rw [Env.Pr, Env.law_sample_seq, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rfl
  have pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  rw [sum, sum, show b = ∑ _ : X, (Fintype.card X : ℝ)⁻¹ * b by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ pos.ne'], ← sum_add_distrib] at h
  obtain ⟨x, -, le⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨x, le_of_mul_le_mul_left (le.trans_eq (mul_add ..).symm) (inv_pos.2 pos)⟩
end Graupel.Flat.Witness
