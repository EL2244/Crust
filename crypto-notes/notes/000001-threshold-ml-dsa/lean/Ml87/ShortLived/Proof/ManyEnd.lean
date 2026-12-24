import Ml87.ShortLived.Proof.ManyEndClash
-- A copy of `ShortLived.Proof.ManyEnd` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The end of the bound for many signers

With all signers ideal, the key vectors are uniform and drawn at the start. Sessions of two signers on one digest, and a
win in which another signer has a session on the message's digest, need two keys with one high part, a collision among the game's own calls of `H`, or a value of `H`
that begins as a key does. For the other wins the keys are planted from one target, and a win solves SelfTargetMSIS. -/
noncomputable section
namespace ShortLived.Many.EndProof
open Common Common.Hop ShortLived ShortLived.Many ShortLived.Many.Plan ShortLived.Steps Classical Finset Function
open scoped ENNReal
variable {S : Signer} (a : Rho × Mat) (W : Widths) (U : ℕ) (𝒜 : Adversary S)

/-- The probability that the result is true, from the empty table. -/
abbrev start (p : Prg Prop) : ℝ≥0∞ := oddsAt p fun _ => none
theorem start_eq (p : Prg Prop) :
    start p = lazy (V := fun _ => Out) (fun _ => unif Out) ((fun e : Prop => decide e) <$> p) (fun _ => none) true := by
  rw [lazy_map, lazy_eq_lawWith, PMF.map_comp, map_true]
  exact congrArg (mean _) (funext fun r : Prop × Tab (fun _ : Bytes => Out) => by
    by_cases h : r.1 <;> simp [ind, indB, h, Function.comp_def])
theorem fixed_after {β : Type} (g : Bytes → Out) (q : Prg β) {f : β → Prg Bool} {E : β → Prop}
    (h : ∀ b, fixed (V := fun _ => Out) g (f b) = .pure (decide (E b))) :
    fixed (V := fun _ => Out) g (q >>= f) true = mean (fixed (V := fun _ => Out) g q) fun b => ind (E b) := by
  rw [Hop.fixed_bind, bind_true]
  exact congrArg _ (funext fun b => by by_cases e : E b <;> simp [h, ind, e])
/-- The vector `v` on all numbers. -/
def ext {β : Type} [Zero β] {U : ℕ} (v : Fin U → β) (i : ℕ) : β := if h : i < U then v ⟨i, h⟩ else 0
theorem keyed_leaves {U : ℕ} (v : Fin U → Vec 7 ℤ × Vec 8 Fq) (i : ℕ) (h : i < U) :
    Leaves (fun m => m.2 = ext (fun j => (v j).1) i ∧ ∃ p, m.1 = .sim p none (fun _ => none) ∧
      ∀ o, (p.key o).1 = ext (fun j => (v j).2) i) (makeFrom (keyed (S := S) W) v i) := by
  simp only [makeFrom, ext, dif_pos h, keyed, idealSlot]
  exact leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ => ⟨rfl, _, rfl, fun _ => rfl⟩
theorem keyed_calls {U : ℕ} (v : Fin U → Vec 7 ℤ × Vec 8 Fq) (i : ℕ) (h : i < U) :
    (makeFrom (keyed (S := S) W) v i).Calls (fun _ => true) S.cap ∧
      Leaves (fun m => ∃ p t ss, m.1 = .sim p t ss) (makeFrom (keyed (S := S) W) v i) := by
  refine ⟨?_, leaves_mono' (keyed_leaves W v i h) fun _ ⟨_, p, e, _⟩ => ⟨p, _, _, e⟩⟩
  simp only [makeFrom, dif_pos h, keyed, idealSlot, ahead]
  exact Prog.Calls.bind (b := 0) (Prog.Calls.sample_bind fun _ => Prog.Calls.bind (b := 0)
    ((Prog.Calls.each fun _ => (Prog.Calls.call_one _).map).mono (mul_one _).le) fun _ => trivial) fun _ _ _ => trivial

/-! ## Two signers on one digest -/
/-- A win, or sessions of two signers on one digest. -/
def orClash (r : (ℕ × Bytes × List Sig) × Desk S) : Prg Prop := (· ∨ Clash r.2) <$> winsOn S a r
theorem orClash_forget (r : (ℕ × Bytes × List Sig) × Desk S) : orClash a (r.1, r.2.forget) = orClash a r := by
  have e (i k : ℕ) : (r.2.forget.slots i).bind (·.sessions k) = (r.2.slots i).bind (·.sessions k) := by
    simp only [Desk.forget]; cases r.2.slots i <;> simp [Slot.sessions_setKey]
  simp only [orClash, winsOn_forget, Clash, e]
theorem wins_split (v : Fin U → Vec 7 ℤ × Vec 8 Fq) :
    start (played S U 𝒜 a (makeFrom (keyed W) v) >>= orClash a) ≤
      start (played S U 𝒜 a (makeFrom (keyed W) v) >>= winsAlone a) +
        (.ofReal ((noted a U (makeFrom (keyed W) v) Meets).chance 𝒜) +
          .ofReal ((noted a U (makeFrom (keyed W) v) (Begins a U (ext fun j => (v j).2))).chance 𝒜)) +
        ind (Twins fun j => (v j).2) := by
  obtain ⟨run, hrun⟩ : ∃ run, run = (𝒜 a).serve (gHost a U (makeFrom (keyed W) v)) (.empty, []) := ⟨_, rfl⟩
  have pl : played S U 𝒜 a (makeFrom (keyed W) v) = (fun r => (r.1, r.2.1)) <$> run := by rw [hrun, serve_gHost]; rfl
  have ch (E) : ENNReal.ofReal ((noted a U (makeFrom (keyed W) v) E).chance 𝒜) = lazy (V := fun _ => Out) (fun _ => unif Out)
      (run >>= fun r => test' a E r.1 r.2) (fun _ => none) true := by
    rw [noted, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), play, LawfulMonad.pure_bind, hrun]
  have ft (g : Bytes → Out) (E) : fixed (V := fun _ => Out) g (run >>= fun r => test' a E r.1 r.2) true =
      mean (fixed (V := fun _ => Out) g run) fun r => ind (E ((pts g (lastNotes a r.1 r.2)).map fun x => ⟨x, g x⟩)) :=
    fixed_after g run fun r => by rw [test', fixed_eval g (noDraw_map _ (noDraw_seen _)), eval_map, eval_seen]
  rw [start_eq, start_eq, ch, ch, pl]
  simp only [bind_map_left, _root_.map_bind]
  refine (lazy_le (V := fun _ => Out) (fun _ => unif Out) _ _
    (run >>= fun r => test' a (fun s => Meets s ∨ Begins a U (ext fun j => (v j).2) s) r.1 r.2) 1 _ fun g => ?_).trans
    (add_le_add (add_le_add (one_mul _).le ((lazy_le (V := fun _ => Out) (fun _ => unif Out) _ _ _ 1 0 fun g => ?_).trans
      (by rw [one_mul, add_zero]))) le_rfl)
  · rw [fixed_after g run fun r => by rw [Hop.fixed_map, orClash, Hop.fixed_map, fixed_winsOn, PMF.pure_map, PMF.pure_map],
      fixed_after g run fun r => by rw [Hop.fixed_map, fixed_winsAlone, PMF.pure_map], ft, one_mul, ← mean_add,
      ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨pt, inv⟩ := inv_run (keyed_leaves W v) (𝒜 a) r (hrun ▸ hr)
    by_cases tw : Twins fun j => (v j).2
    · rw [ind_pos tw]; exact (ind_le_one _).trans le_add_self
    by_cases cl : Clean a U g (ext fun j => (v j).2) (lastNotes a r.1 r.2)
    · have apart : ∀ i < U, ∀ j < U, high (ext (fun j => (v j).2) i) = high (ext (fun j => (v j).2) j) → i = j := by
        intro i hi j hj e
        by_contra ne
        exact tw ⟨⟨i, hi⟩, ⟨j, hj⟩, fun c => ne (congrArg Fin.val c), by simpa only [ext, dif_pos hi, dif_pos hj] using e⟩
      refine le_trans (ind_mono fun h => ?_) (le_self_add.trans le_self_add)
      have win := h.resolve_right (no_clash inv apart cl.tail)
      exact ⟨win, alone_of_clean inv win apart cl⟩
    · refine le_trans (ind_mono fun _ => ?_) (le_add_self.trans le_self_add)
      by_contra c
      obtain ⟨c1, c2⟩ := not_or.1 c
      exact cl ⟨fun x hx y hy e => not_not.1 c1 ⟨x, g x⟩ (List.mem_map_of_mem hx) ⟨y, g y⟩ (List.mem_map_of_mem hy) e,
        fun x hx e => c2 ⟨⟨x, g x⟩, List.mem_map_of_mem hx, e⟩⟩
  · rw [ft, ft, ft, one_mul, add_zero, ← mean_add]
    exact mean_mono _ fun r _ => ind_or_le _ _

/-! ## Planted keys -/
/-- A shift with the key planted by it. -/
def planting (A : Mat) (t : Vec 8 Fq) : PMF (Vec 7 ℤ × Vec 8 Fq) :=
  Ladder.wideShift.bind fun γ => (Ladder.plantedKey A t γ).map (γ, ·)
/-- How `toSisMany` makes a signer. -/
def plantMake (t : Vec 8 Fq) (_ : ℕ) : Prg (Slot S × Vec 7 ℤ) := do
  let γ ← sample Ladder.wideShift; let k ← sample (Ladder.plantedKey a.2 t γ)
  idealSlot S W (fun o => (k, k - o)) γ
theorem planted_le (t : Vec 8 Fq) :
    mean (each U fun _ => Ladder.wideShift.bind (Ladder.plantedKey a.2 t))
        (fun K => start (played S U 𝒜 a (makeFrom (fun k => keyed W (0, k)) K) >>= winsAlone a)) ≤
      start (played S U 𝒜 a (plantMake a W t) >>= solved a t) := by
  have e : Ladder.wideShift.bind (Ladder.plantedKey a.2 t) = (planting a.2 t).map Prod.snd := by
    simp only [planting, PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun γ => (PMF.map_id _).symm)
  rw [e, Ladder.each_map U (fun _ => planting a.2 t) fun _ => Prod.snd, mean_map, start,
    oddsAt_of_same (make_ahead a U 𝒜 (planting a.2 t) (keyed W) (fun _ _ => ?_) (solved a t)), oddsAt_sample]
  · refine mean_mono _ fun v hv => ?_
    rw [← played_unshift, bind_map_left]
    refine (ENNReal.toReal_le_toReal (oddsAt_ne_top _ _) (oddsAt_ne_top _ _)).1 ?_
    rw [← pr_eq, ← pr_eq]
    refine Plan.pr_le_of_fixed fun g => ?_
    rw [played, ← serve_gHost a U _ (𝒜 a) .empty [], bind_map_left, bind_map_left, Hop.fixed_bind, Hop.fixed_bind]
    refine Plan.bind_le _ fun r hr => ?_
    obtain ⟨pt, inv⟩ := inv_run (keyed_leaves W v) (𝒜 a) r hr
    refine alone_le_solved (fun i hi => ?_) inv
    obtain ⟨γ, hγ, hk⟩ := (PMF.mem_support_bind_iff ..).1 (Ladder.each_support hv ⟨i, hi⟩)
    obtain ⟨k, hk, e⟩ := (PMF.mem_support_map_iff ..).1 hk
    simp only [ext, dif_pos hi, ← e]
    exact ⟨Ladder.high_refill hk, Ladder.size_wideShift hγ⟩
  · exact ((Prog.Same.sample_bind Ladder.wideShift (fun γ => (Ladder.plantedKey a.2 t γ).map (γ, ·)) (keyed W)).trans
      (Prog.Same.right _ fun γ => Prog.Same.sample_map (Ladder.plantedKey a.2 t γ) (γ, ·) (keyed W))).symm
theorem stmsis_eq : World.rom.stmsis87 (toSisMany W U 𝒜) = (mean (unif (Rho × Mat)) fun a => mean (unif (Vec 8 Fq)) fun t =>
    start (played S U 𝒜 a (plantMake a W t) >>= solved a t)).toReal := by
  have : World.rom.stmsis87 (toSisMany W U 𝒜) = Pr (sample (unif (Rho × Mat)) >>= fun a => sample (unif (Vec 8 Fq)) >>= fun t =>
      played S U 𝒜 a (plantMake a W t) >>= solved a t) := by
    refine (Ladder.rom_pr _).trans (congrArg Pr (congrArg _ (funext fun a => congrArg _ (funext fun t => ?_))))
    have e : (toSisMany W U 𝒜 a t : Prg World.Target) = played S U 𝒜 a (plantMake a W t) >>= fun r =>
        (r.1.2.2.mapM fun sg => do
          let x ← recompute (look r.2.table) (named a r) r.1.2.1 sg
          pure (x.1, x.2.1, sg.z - scale x.2.2 (modq (r.2.shifts r.1.1)))) >>= fun found =>
        pure (Plan.pick r.2.table found) := rfl
    refine (congrArg (· >>= Plan.good a t) e).trans ?_
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
  rw [this, pr_eq, oddsAt_sample]
  simp only [oddsAt_sample]
end ShortLived.Many.EndProof

namespace ShortLived.Many.Plan
open Common Common.Hop ShortLived ShortLived.Many ShortLived.Many.EndProof ShortLived.Steps Classical
open scoped ENNReal
/-- **The end, under the rules on oracles.** The search term pays a value of `H` that begins as a signer's key does. -/
def EndsRules : Prop := ∀ (S : Signer) W U (𝒜 : Adversary S) (v : Rules), v.Bounds Move.isHash 𝒜 →
  Pr (hyb S W U 0 𝒜) ≤ World.rom.stmsis87 (toSisMany W U 𝒜) + U * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 +
    v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) + max 0 (v.search 1 (5 * U * S.cap + 2) (U / 2 ^ 512))
theorem endsClashRules : EndsClashRules := fun S W U 𝒜 v hv => by
  have c0 : 0 ≤ v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) := (chance_nonneg _ _).trans
    (meets_le (Classical.arbitrary _) (keyed_calls W fun _ : Fin U => 0) hv.1)
  have one (a : Rho × Mat) : start (played S U 𝒜 a (plainMake W U) >>= orClash a) ≤
      mean (unif (Vec 8 Fq)) (fun t => start (played S U 𝒜 a (plantMake a W t) >>= solved a t)) +
        U * .ofReal (Ladder.plantGap a.2) + U ^ 2 / 2 ^ 15357 + .ofReal (v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512)) +
        .ofReal (max 0 (v.search 1 (5 * U * S.cap + 2) (U / 2 ^ 512))) := by
    rw [start, oddsAt_of_same (make_ahead a U 𝒜 (unif (Vec 8 Fq)) (fun k => keyed W (0, k))
      (make := plainMake W U) (fun i hi => .of_eq (if_pos hi)) (orClash a)), oddsAt_sample]
    refine (mean_mono _ fun K _ => (wins_split a W U 𝒜 fun j => (0, K j)).trans (add_le_add (add_le_add le_rfl (add_le_add
      (ENNReal.ofReal_le_ofReal (meets_le a (keyed_calls W _) hv.1))
      (ENNReal.ofReal_le_ofReal (begins_le a (keyed_calls W _) hv.1 _)))) le_rfl)).trans ?_
    rw [mean_add, mean_add_const]
    refine (add_le_add (add_le_add ((Ladder.uniform_le_planted a.2 _ fun _ => mean_ind_le_one _ _).trans
      (add_le_add (mean_mono _ fun t _ => planted_le a W U 𝒜 t) le_rfl)) le_rfl) (twins_le U)).trans_eq ?_
    ring
  have law : World.rom.env.law World.rom.matrix = unif (Rho × Mat) := Ladder.law_sample' _ _
  have f1 : mean (unif (Rho × Mat)) (fun a => mean (unif (Vec 8 Fq)) fun t =>
      start (played S U 𝒜 a (plantMake a W t) >>= solved a t)) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _
  have f2 : mean (unif (Rho × Mat)) (fun a => ENNReal.ofReal (Ladder.plantGap a.2)) ≠ ⊤ :=
    mean_ne_top _ fun a => ENNReal.ofReal_le_one.2 (Ladder.plantGap_le_one _)
  refine (played_plain W U 𝒜 orClash orClash_forget).trans_le ?_
  rw [stmsis_eq, Ladder.World.plantLoss, law, pr_eq, oddsAt_sample]
  have all := (mean_mono (unif (Rho × Mat)) fun a _ => one a).trans_eq (by
    rw [mean_add_const, mean_add_const, mean_add_const, mean_add, mean_mul])
  have f3 := ENNReal.mul_ne_top (ENNReal.natCast_ne_top U) f2
  have f4 : (U : ℝ≥0∞) ^ 2 / 2 ^ 15357 ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top U)) (pow_ne_zero _ two_ne_zero)
  have g1 := ENNReal.add_ne_top.2 ⟨f1, f3⟩
  have g2 := ENNReal.add_ne_top.2 ⟨g1, f4⟩
  have g3 := ENNReal.add_ne_top.2 ⟨g2, ENNReal.ofReal_ne_top (r := v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512))⟩
  refine (toReal_le_add g3 ENNReal.ofReal_ne_top all).trans_eq ?_
  rw [ENNReal.toReal_add g2 ENNReal.ofReal_ne_top, ENNReal.toReal_add g1 f4, ENNReal.toReal_add f1 f3, ENNReal.toReal_ofReal c0,
    ENNReal.toReal_ofReal (le_max_left _ _), ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
theorem counted_le (S : Signer) (U q w : ℕ) : (Rules.counted q).collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) +
    max 0 ((Rules.counted q).search 1 (5 * U * S.cap + 2) (U / 2 ^ 512)) ≤ (calls S U q w : ℝ) ^ 2 / 2 ^ 512 := by
  have e : (q : ℝ) + (5 * U * S.cap + 2 : ℕ) + U ≤ calls S U q w := by
    have : q + (5 * U * S.cap + 2) + U ≤ calls S U q w := by unfold calls; nlinarith
    exact_mod_cast this
  simp only [Rules.counted, Gains.counted, Nat.cast_one, one_mul]
  have h0 : (0 : ℝ) ≤ q + (5 * U * S.cap + 2 : ℕ) := by positivity
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  generalize ((q : ℝ) + (5 * U * S.cap + 2 : ℕ)) = N at e h0 ⊢
  have key : N * (N - 1) / 2 + N * U ≤ (calls S U q w : ℝ) ^ 2 :=
    le_trans (by nlinarith [mul_nonneg h0 hU, sq_nonneg (U : ℝ)]) (pow_le_pow_left₀ (add_nonneg h0 hU) e 2)
  rw [max_eq_right (by positivity), div_eq_mul_one_div (U : ℝ) (2 ^ 512), div_eq_mul_one_div ((calls S U q w : ℝ) ^ 2),
    ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right key (by positivity)
theorem endsClash : EndsClash := fun S W U q w 𝒜 hq _ =>
  (endsClashRules S W U 𝒜 (.counted q) ((Common.Hop.rulesMeet _ _ _ _ _).1 𝒜 q fun a => (hq a).law)).trans
    ((add_assoc ..).trans_le (add_le_add le_rfl (counted_le S U q w)))
/-- With no signature in the output only a clash counts. -/
theorem endsMuteRules (S : Signer) (W U) (𝒜 : Adversary S) (v : Rules) (hv : v.Bounds Move.isHash 𝒜) (mute : ∀ a, Leaves (·.2.2 = []) (𝒜 a)) :
    Pr (endGame S W U 𝒜) ≤ U ^ 2 / 2 ^ 15357 + (v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) +
      max 0 (v.search 1 (5 * U * S.cap + 2) (U / 2 ^ 512))) := by
  have c0 : 0 ≤ v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) := (chance_nonneg _ _).trans
    (meets_le (Classical.arbitrary _) (keyed_calls W fun _ : Fin U => 0) hv.1)
  have none' (a make) : start (played S U 𝒜 a make >>= winsAlone a) = 0 := by
    refine le_antisymm ((ENNReal.toReal_le_toReal (oddsAt_ne_top _ _) ENNReal.zero_ne_top).1 ?_) zero_le
    rw [← pr_eq]
    refine (Plan.pr_le_of_fixed (p' := pure False) fun g => ?_).trans_eq ?_
    · rw [Hop.fixed_bind, PMF.bind_apply]
      refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun r => mul_eq_zero.2 (or_iff_not_imp_left.2 fun hr => ?_)) zero_le
      have out {σ : Type} (h : (x : Move S.X S.Off) → σ → Prg (x.Reply × σ)) (p) (l : Leaves (fun o : ℕ × Bytes × List Sig => o.2.2 = []) p) :
          ∀ s, Leaves (·.1.2.2 = []) (p.serve h s) := by
        induction p with
        | ret b => exact fun _ => l
        | draw q k ih => exact fun s b => ih b (l b) s
        | ask x k ih => exact fun s => leaves_seq' _ fun y => ih y.1 (l y.1) y.2
      have e : r.1.2.2 = [] := leaves_fixed g _ (out _ _ (mute a) _) r hr
      rw [fixed_winsAlone]
      refine PMF.pure_apply_of_ne _ _ fun c => (c ▸ trivial : won a g r ∧ _).1.elim fun _ ⟨_, _, _, _, _, k⟩ => ?_
      rw [e] at k; cases k
    · rw [pr_eq]
      show (mean (PMF.pure (False, fun _ => none)) fun r : Prop × Tab (fun _ : Bytes => Out) => ind r.1).toReal = _
      rw [mean_pure, ind_neg not_false]
  have one (a : Rho × Mat) : start (played S U 𝒜 a (plainMake W U) >>= orClash a) ≤ U ^ 2 / 2 ^ 15357 +
      (.ofReal (v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512)) + .ofReal (max 0 (v.search 1 (5 * U * S.cap + 2) (U / 2 ^ 512)))) := by
    rw [start, oddsAt_of_same (make_ahead a U 𝒜 (unif (Vec 8 Fq)) (fun k => keyed W (0, k))
      (make := plainMake W U) (fun i hi => .of_eq (if_pos hi)) (orClash a)), oddsAt_sample]
    refine (mean_mono _ fun K _ => (wins_split a W U 𝒜 fun j => (0, K j)).trans (add_le_add (add_le_add (none' ..).le (add_le_add
      (ENNReal.ofReal_le_ofReal (meets_le a (keyed_calls W _) hv.1))
      (ENNReal.ofReal_le_ofReal (begins_le a (keyed_calls W _) hv.1 _)))) le_rfl)).trans ?_
    rw [mean_add, mean_const, zero_add, add_comm]
    exact add_le_add (twins_le U) le_rfl
  have f4 : (U : ℝ≥0∞) ^ 2 / 2 ^ 15357 ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top U)) (pow_ne_zero _ two_ne_zero)
  refine (played_plain W U 𝒜 orClash orClash_forget).trans_le ?_
  rw [pr_eq, oddsAt_sample]
  refine (toReal_le_add f4 (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    ((mean_mono _ fun a _ => one a).trans_eq (mean_const ..))).trans_eq ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal c0, ENNReal.toReal_ofReal (le_max_left _ _),
    ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
theorem hyb_le_endGame (S : Signer) (W : Widths) (U : ℕ) (𝒜 : Adversary S) : Pr (hyb S W U 0 𝒜) ≤ Pr (endGame S W U 𝒜) :=
  ShortLived.Plan.pr_le_of_fixed fun g => by
    simp only [hyb, endGame, Hop.fixed_bind, Hop.fixed_map, fixed_winsOn, PMF.pure_map]
    refine ShortLived.Plan.bind_le _ fun a _ => ShortLived.Plan.bind_le _ fun r _ => ?_
    by_cases h : won a g r <;> simp [h]
theorem endsRules : EndsRules := fun S W U 𝒜 v hv => (hyb_le_endGame S W U 𝒜).trans (endsClashRules S W U 𝒜 v hv)
theorem ends : Ends := fun S W U q w 𝒜 hq hw => (hyb_le_endGame S W U 𝒜).trans (endsClash S W U q w 𝒜 hq hw)
end ShortLived.Many.Plan
