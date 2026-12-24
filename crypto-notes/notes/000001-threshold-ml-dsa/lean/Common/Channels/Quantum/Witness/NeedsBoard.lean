import Common.Channels.Witness.Game
/-! # A check on a secret share, over the board

Party 0 is honest and holds a uniform share. Party 1 is corrupt. Over the board the adversary fixes its part before the
share counts, and nothing shows the share until then. So the check passes with chance `1/|D|` at most, whatever the
adversary does. -/
noncomputable section
namespace Common.Channels.Quantum.Witness
open Classical Finset Function Common.Threshold Common.Channels.Witness
open scoped ENNReal
variable {ρ : Rounds ℕ} (a : ρ.At)

/-- The share of party 0. The other parties hold nothing. -/
def share (δ : ρ.D) (i : ℕ) : ρ.D := if i = 0 then δ else 0
/-- One check on a share that the set-up draws: a command starts it, and each reply moves it on. -/
def secret : Protocol plainTypes Empty (fun _ => Unit) ρ where
  In := Bool
  Out := Prop
  State := ρ.D
  setup := (fun δ => ((), share δ, ())) <$> sample (unif ρ.D)
  card _ i := i
  coins := .pure ()
  step i _ x _ s := .ask (.inr (actOf a (fun _ => s) i x)) fun r => .ret ((verdictOf _ r, []), s)
  ideal _ _ x := x.elim
  verify _ _ _ _ := pure False
/-- Static corruption, and party 0 alone takes steps. -/
def solo : Model (secret a).onBoard := { Model.static fun _ => 0 with allows := fun _ i _ _ => i = 0 }
/-- Party 0 passed the check. -/
def Passed (w : Log (secret a).onBoard) : Prop := ∃ n notes, Event.step (τ := plainTypes) 0 n (.inr true) True notes ∈ w.events
def passed : LogGoal (secret a) Unit := fun _ w => pure (Passed a w)
/-- **Over the board no adversary makes the check pass with a chance above `1/|D|`.** -/
def BoardHolds : Prop := ∀ (ρ : Rounds ℕ) (a : ρ.At), a.2 = {0, 1} → ∀ (E : Env Empty fun _ => Unit)
  (A : Adversary (secret a).onBoard Unit), (solo a).adv E {1} (passed a).onBoard A ≤ 1 / Fintype.card ρ.D

variable {a}
/-- The board with `δ` in each place of a committed share. -/
def fill (δ : ρ.D) (b : Board ρ) : Board ρ := { b with vowed := fun p j => (b.vowed p j).map fun _ => δ }
def cfg (δ : ρ.D) (w : Log (secret a).onBoard) (b : Board ρ) : Config (secret a).onBoard := ⟨w, share δ, (), fill δ b⟩
def isOne (j : ℕ) : Prop := j = 1
/-- Party 1 alone is corrupt. -/
def One (w : Log (secret a).onBoard) : Prop := w.Corrupt = isOne
theorem One.add {w : Log (secret a).onBoard} (h : One w) (i n x o t) : One (w.add (.step i n x o t)) :=
  (funext fun _ => propext ⟨fun c => (List.mem_cons.1 c).resolve_left (fun e => by cases e), .tail _⟩).trans h
theorem passed_add {w : Log (secret a).onBoard} {n x o t} (h : Passed a (w.add (.step 0 n x o t))) : Passed a w ∨ x = .inr true ∧ o := by
  obtain ⟨m, u, h⟩ := h
  refine (List.mem_cons.1 h).elim (fun e => ?_) fun h => .inl ⟨m, u, h⟩
  obtain ⟨-, -, rfl, rfl, -⟩ := Event.step.inj e
  exact .inr ⟨rfl, trivial⟩
theorem honest_one (hS : a.2 = {0, 1}) : honest isOne a.2 = {0} := by
  ext j; simp only [honest, isOne, hS, mem_filter, mem_insert, mem_singleton]; omega
/-- A step of party 0 over the board is one act. -/
theorem step_board (n x) (g : Config (secret a).onBoard) (h : One g.log) (hx : x.isLeft → ∀ t, ¬ g.log.Started 0 n t) :
    let r := g.shared.2.act isOne 0 (actOf a (fun _ => g.state 0) 0 x)
    (solo a).answer (.step 0 n x) g = sample (.pure ()) >>= fun _ =>
      pure (some (verdictOf _ r.1, []), ⟨g.log.add (.step 0 n x (verdictOf _ r.1) []), g.state, g.shared.1, r.2⟩) := by
  intro r
  erw [Model.answer, if_pos ⟨by rw [h]; exact zero_ne_one, rfl, hx⟩, h]
  refine congrArg (Prog.draw _) (funext fun c => ?_)
  show ((Prog.ret (ite _ _ _)).bind _).bind _ = _
  rw [if_neg (show ¬ isOne 0 from zero_ne_one)]
  show Prog.ret (_, Config.mk _ (@update _ _ (_) g.state 0 (g.state 0)) _) = _
  rw [@update_eq_self _ (_)]; rfl
variable {σ : Type} (h : (x : Empty) → σ → PMF (Unit × σ))
/-- The chance that party 0 passes, from the state `g`. -/
def wins (p : Prog (Move (secret a).onBoard) Move.Reply Unit) (g : Config (secret a).onBoard) (s : σ) : ℝ≥0∞ :=
  mean (lawWith h (p.serve (solo a).answer g) s) fun r => ind (Passed a r.1.2.log)
/-- Once the share counts with the part `u`, the check can pass only if `u + δ = 0`. -/
def Counts (u δ : ρ.D) (g : Config (secret a).onBoard) : Prop := One g.log ∧ g.state 0 = δ ∧ g.shared.2.counted a 0 = some u ∧
  g.shared.2.vowed a 0 = some δ ∧ (Passed a g.log → u + δ = 0)
theorem counts_keep (hS : a.2 = {0, 1}) {u δ} (x g) (s : σ) (hg : Counts u δ g) :
    ∀ r ∈ (lawWith h ((solo a).answer x g) s).support, Counts u δ r.1.2 := by
  intro r hr
  obtain ⟨one, st, cn, vw, ps⟩ := hg
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y⟩
  · exact x.elim
  · by_cases ok : ¬ g.log.Corrupt i ∧ (solo a).allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t)
    swap
    · erw [Model.answer, if_neg ok] at hr
      obtain rfl := mem_lawWith_pure.1 hr; exact ⟨one, st, cn, vw, ps⟩
    obtain rfl : i = 0 := ok.2.1
    rw [step_board n x g one ok.2.2] at hr
    obtain ⟨c, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨one.add .., st, ?_, ?_, fun p => (passed_add p).elim ps fun ⟨e, o⟩ => ?_⟩
    · rcases x with _ | _ | _ <;> simp only [actOf, Board.act]
      · exact cn
      · split
        · rw [if_neg fun c => by simp [cn] at c]; exact cn
        · exact cn
      · split_ifs <;> exact cn
    · rcases x with _ | _ | _ <;> simp only [actOf, Board.act]
      · split_ifs
        exacts [by simp [put, st], vw]
      · split
        · split_ifs <;> exact vw
        · exact vw
      · split_ifs <;> exact vw
    · subst e
      simp only [actOf, Board.act] at o
      split_ifs at o with c
      · obtain ⟨δ', k, c⟩ := c.2
        obtain ⟨v, hv, e⟩ := c 0 (by rw [honest_one hS]; exact mem_singleton_self _)
        simp only [Board.check, total, honest_one hS, mem_singleton, forall_eq, cn, Option.isSome_some, if_true, sum_singleton, vw,
          Option.getD_some, Option.mem_def, Option.some.injEq] at k
        cases cn.symm.trans hv
        rw [k]; exact e
      · exact o.elim
  · obtain rfl := mem_lawWith_pure.1 hr
    rw [if_neg fun h => h.1]; exact ⟨one, st, cn, vw, ps⟩
  · rw [Model.answer] at hr
    split_ifs at hr with c1
    swap
    · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨one, st, cn, vw, ps⟩
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
    rcases y with y | y | y
    · exact y.elim
    · obtain rfl := mem_lawWith_pure.1 hv
      cases c with
      | none => exact ⟨one, st, cn, vw, ps⟩
      | some i => simp only [c1 i rfl, if_true]; exact ⟨one, st, cn, vw, ps⟩
    · obtain rfl := mem_lawWith_pure.1 hv
      cases y <;> exact ⟨one, st, cn, vw, ps⟩
theorem wins_counts (hS : a.2 = {0, 1}) {u δ} {g : Config (secret a).onBoard} (p) (s : σ) (hg : Counts u δ g) : wins h p g s ≤ ind (u + δ = 0) :=
  mean_le _ fun r hr => by
    have k := lawWith_serve_inv (Inv := fun g _ => Counts u δ g) (fun x g s => counts_keep h hS x g s) p hg r hr
    by_cases e : Passed a r.1.2.log
    · rw [ind_pos e, ind_pos (k.2.2.2.2 e)]
    · rw [ind_neg e]; exact zero_le
/-- Until the share counts, nothing passed, and party 1 alone is corrupt. -/
def Before (w : Log (secret a).onBoard) (b : Board ρ) : Prop := One w ∧ (∀ p j, b.counted p j = none) ∧ ¬ Passed a w
theorem check_fill {b : Board ρ} (hb : ∀ p j, b.counted p j = none) (bad) (δ p) : (fill δ b).check bad p = b.check bad p := by
  unfold Board.check total
  by_cases c : ∀ j ∈ honest bad p.2, (b.counted p j).isSome
  · rw [show honest bad p.2 = ∅ from eq_empty_of_forall_notMem fun j m => by simpa [hb] using c j m, sum_empty, sum_empty]; rfl
  · exact (if_neg c).trans (if_neg c).symm
/-- Each move has one reply for all shares, until the release that lets the share count. -/
theorem next (hS : a.2 = {0, 1}) (x) {w b} (hb : Before (a := a) w b) : ∃ y w' b',
    (∀ δ s, lawWith h ((solo a).answer x (cfg δ w b)) s = .pure ((y, cfg δ w' b'), s)) ∧
    (Before w' b' ∨ ∃ u, ∀ δ, Counts u δ (cfg δ w' b')) := by
  obtain ⟨one, cn, ps⟩ := hb
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y⟩
  · exact x.elim
  · by_cases ok : ¬ w.Corrupt i ∧ (solo a).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)
    swap
    · exact ⟨none, w, b, fun δ s => by erw [Model.answer, if_neg ok]; rfl, .inl ⟨one, cn, ps⟩⟩
    obtain rfl : i = 0 := ok.2.1
    have run (δ s) := (congrArg (lawWith h · s) (step_board n x (cfg δ w b) one ok.2.2)).trans (PMF.pure_bind ..)
    have quiet {o : Prop} (e : x ≠ .inr true ∨ ¬ o) : ¬ Passed a (w.add (.step 0 n x o [])) :=
      fun p => (passed_add p).elim ps fun k => e.elim (· k.1) (· k.2)
    rcases x with t | _ | _
    · refine ⟨some (False, []), w.add (.step 0 n (.inl t) False []), (b.act isOne 0 (.commit a 0)).2, fun δ s => (run δ s).trans ?_,
        .inl ⟨one.add .., cn, quiet (.inl nofun)⟩⟩
      refine congrArg (fun b' : Board ρ => PMF.pure ((some (False, []),
        (⟨w.add (.step 0 n (.inl t) False []), share δ, (), b'⟩ : Config (secret a).onBoard)), s)) ?_
      simp only [actOf, Board.act, cfg, fill, share, if_true]
      congr 1
      funext p j
      split_ifs
      · by_cases e : p = a <;> by_cases e' : j = 0 <;> simp [put, e, e']
      · rfl
    · by_cases go : ∃ u, b.offer 0 = some (a, u) ∧ (b.vowed a 0).isSome
      · obtain ⟨u, e, v⟩ := go
        refine ⟨some (True, []), w.add (.step 0 n (.inr false) True []),
          { b with counted := put b.counted a 0 u, heads := b.heads ++ [.release a] }, fun δ s => (run δ s).trans ?_,
          .inr ⟨u, fun δ => ⟨one.add .., rfl, by simp [cfg, fill, put], ?_, fun p => (quiet (.inl nofun) p).elim⟩⟩⟩
        · simp only [actOf, Board.act, cfg, fill, e, Option.isSome_map, v, cn, and_self, if_true, verdictOf]; rfl
        · obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 v
          simp [cfg, fill, e]
      · refine ⟨some (False, []), w.add (.step 0 n (.inr false) False []), b, fun δ s => (run δ s).trans ?_,
          .inl ⟨one.add .., cn, quiet (.inl nofun)⟩⟩
        have : (fill δ b).act isOne 0 (.release a) = (False, fill δ b) := by
          simp only [Board.act]
          split
          · rename_i a' u e
            refine if_neg fun c => go ⟨u, ?_, ?_⟩
            · rw [← c.1]; exact e
            · simpa [fill] using c.2.1
          · rfl
        simp only [actOf, cfg, this, verdictOf]; rfl
    · refine ⟨some (False, []), w.add (.step 0 n (.inr true) False []), b, fun δ s => (run δ s).trans ?_,
        .inl ⟨one.add .., cn, quiet (.inr id)⟩⟩
      have : (fill δ b).act isOne 0 (.passes a) = (False, fill δ b) := if_neg fun c => by
        obtain ⟨_, -, c⟩ := c.2
        obtain ⟨v, hv, -⟩ := c 0 (by rw [honest_one hS]; exact mem_singleton_self _)
        cases (cn a 0).symm.trans hv
      simp only [actOf, cfg, this, verdictOf]; rfl
  · exact ⟨none, w, b, fun δ s => by erw [Model.answer, if_neg fun h => h.1]; rfl, .inl ⟨one, cn, ps⟩⟩
  · by_cases c1 : ∀ i ∈ c, w.Corrupt i
    swap
    · exact ⟨none, w, b, fun δ s => by erw [Model.answer, if_neg c1]; rfl, .inl ⟨one, cn, ps⟩⟩
    rcases y with y | y | y
    · exact y.elim
    · change Act ρ ρ.V ρ.D at y
      refine ⟨(some (@Act.idle plainTypes ρ _ _ y) : Option (Act.Ans ρ y)), w, b, fun δ s => ?_, .inl ⟨one, cn, ps⟩⟩
      erw [Model.answer, if_pos c1]
      cases c with
      | none => rfl
      | some i =>
        show PMF.pure ((some (ite _ _ _ : _ × _).1, Config.mk _ _ (ite _ _ _ : _ × _).2), s) = _
        erw [if_pos (c1 i rfl)]
    · refine ⟨some (b.look w.Corrupt y).1, w, (b.look w.Corrupt y).2, fun δ s => ?_, .inl ⟨one, by cases y <;> exact cn, ps⟩⟩
      erw [Model.answer, if_pos c1]
      rcases y with p | p | _ | _
      · rfl
      · show PMF.pure ((some ((fill δ b).check _ p), _), s) = _
        rw [check_fill cn]; rfl
      · rfl
      · rfl
theorem wins_before (hS : a.2 = {0, 1}) (p) {w b} (hb : Before (a := a) w b) (s : σ) :
    mean (unif ρ.D) (fun δ => wins h p (cfg δ w b) s) ≤ (Fintype.card ρ.D : ℝ≥0∞)⁻¹ := by
  induction p generalizing w b s with
  | ret _ => exact mean_le _ fun δ _ => (mean_pure ..).trans_le ((ind_neg hb.2.2).trans_le (zero_le))
  | draw d k ih =>
    have e (δ) : wins h (.draw d k) (cfg δ w b) s = mean d fun c => wins h (k c) (cfg δ w b) s := mean_bind ..
    simp only [e]
    rw [mean_comm]
    exact mean_le _ fun c _ => ih c hb s
  | ask x k ih =>
    obtain ⟨y, w', b', run, nx⟩ := next h hS x hb
    have e (δ) : wins h (.ask x k) (cfg δ w b) s = wins h (k y) (cfg δ w' b') s := by
      rw [wins]; erw [mean_lawWith_seq, run, mean_pure]; rfl
    simp only [e]
    rcases nx with nx | ⟨u, nx⟩
    · exact ih y nx s
    · refine (mean_mono _ fun δ _ => wins_counts h hS _ s (nx δ)).trans_eq ?_
      rw [mean, tsum_eq_single (-u) fun δ ne => by rw [ind_neg fun e => ne (eq_neg_of_add_eq_zero_right e), mul_zero]]
      simp [ind]
theorem boardHolds : BoardHolds := fun ρ a hS E A => by
  rw [Model.adv, Env.pr_eq_mean, one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  refine ENNReal.toReal_mono (by simp) (mean_le _ fun s _ => ?_)
  refine le_of_eq_of_le ?_ (wins_before E.answer hS (A ((), fun i => if i ∈ ({1} : Finset ℕ) then some (0 : ρ.D) else none))
    (w := ⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩) (b := .init ρ) ⟨?_, fun _ _ => rfl, by simp [Passed]⟩ s)
  · erw [mean_lawWith_sample_seq]
    refine congrArg _ (funext fun δ => ?_)
    erw [mean_lawWith_seq]
    refine (mean_congr _ fun r _ => mean_pure (Passed a r.1.2.log, r.2) fun r => ind r.1).trans
      (congrArg (fun f => wins E.answer (A ((), f)) (cfg δ ⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩ (.init ρ)) s) (funext fun i => ?_))
    by_cases c : i = 1 <;> simp [c, share]
  · funext j; simp [Log.Corrupt, isOne]
end Common.Channels.Quantum.Witness
