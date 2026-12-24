import Nunatak.Engine.Proof.Slips.DealerStep
import Nunatak.Engine.Proof.Slips.DealerCount
import Nunatak.Engine.Proof.Facts.Sizes
import Nunatak.Engine.Proof.Facts.Lanes
/-! # The chance that the first slip is a false relation of a corrupt dealer's proof

Such a run ends with a bad table. The forger and the engine together make at most `q = chain + 36 reads + names` calls of the
name, coin and digest oracles, and each raises the potential of the table in the mean by at most
`escapeChance + coinChance + 2 q / 2^512`. -/
noncomputable section
namespace Nunatak.Engine.Slips.Dealer
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac}

/-- The answers that a table allows, among those of the world and of the engine's oracles. -/
def HoldsW {W : World} (T : Tab (Call.Reply F M)) : (y : W.Q ⊕ Call F M) → Two W.R (Call.Reply F M) y → Prop
  | .inl _, _ => True
  | .inr x, v => T x = some v
theorem mem_rhW (H : Bytes → Out) (expandA : Rho → Mat) (y : (Bound.Wp H expandA).Q ⊕ Call F M) (T : Tab (Call.Reply F M)) :
    ∀ r ∈ (Bound.rhW H expandA y T).support, (∀ z v, T z = some v → r.2 z = some v) ∧ HoldsW r.2 y r.1 ∧
      (entries r.2).encard ≤ (entries T).encard + (countedW y).toNat := by
  rcases y with e | x
  · exact Empty.elim e
  intro r hr
  obtain ⟨h₁, h₂⟩ := mem_ro (ν F M) hr
  refine ⟨fun z v e => ?_, show r.2 x = some r.1 by rw [h₁, update_self], ?_⟩
  · rw [h₁]
    by_cases hz : z = x
    · subst hz; rw [update_self, h₂ v e]
    · rw [update_of_ne hz, e]
  · have sub : ∀ z ∈ entries r.2, z ≠ x → z ∈ entries T := fun z hz ne => ⟨hz.1, by
      have := hz.2; rwa [h₁, update_of_ne ne] at this⟩
    cases hx : counted x
    · refine (Set.encard_le_encard fun z hz => sub z hz ?_).trans le_self_add
      rintro rfl
      exact absurd (hz.1.symm.trans hx) (by decide)
    · refine (Set.encard_le_encard fun z hz => ?_).trans ((Set.encard_insert_le (entries T) x).trans_eq ?_)
      · by_cases ne : z = x
        · exact .inl ne
        · exact .inr (sub z hz ne)
      · show _ = _ + ((counted x).toNat : ℕ∞)
        rw [hx]; rfl

theorem slipIsBad (hS : Facts.Sizes) (hL : Facts.Lanes) : SlipIsBad := by
  intro _ H expandA F M c Fpr a s piece keys α p r hr
  refine (lawWith_inv (Inv := fun u : Bound.RunSt F M => Inv c a.2 (fun q => Fpr (keys q)) u.2 u.1.1.runs u.1.1.slips)
    (fun x u hu r hr => ?_) p (s := Bound.runStart) ⟨fun _ h => (by cases h), fun _ => List.nodup_nil, fun h => (by cases h)⟩ r hr).2.2
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨le, ran⟩ := ran_of_mem (le := fun T T' : Tab (Call.Reply F M) => ∀ z v, T z = some v → T' z = some v)
    (okOf := HoldsW) (fun _ _ _ => id) (fun _ _ _ h h' z v e => h' z v (h z v e))
    (fun T T' h y v e => by rcases y with y | y; exacts [trivial, h _ _ e])
    (fun y T r hr => ⟨(mem_rhW H expandA y T r hr).1, (mem_rhW H expandA y T r hr).2.1⟩) _ _ w hw
  refine Faithful.step (ok := HoldsW w.2) ⟨fun y st v h => ?_, fun q o sd st v hq h => ?_⟩ hS hL x (hu.mono le) ran
  · obtain ⟨v', h', rfl⟩ := ran_map.1 h
    exact ran_call.1 h'
  · have h' : Ran (HoldsW w.2) (if hiddenKey c q then _ else pure (Fpr (keys q) sd, st)) v := h
    rw [if_neg hq] at h'
    rw [ran_pure.1 h']

/-- The largest degree of a level, over the counts of slots up to `slotCap`. -/
def degCap : ℕ := (range (slotCap + 1)).sup fun ns => (range 5).sup (Check.deg ns)
theorem setting_small (hS : Facts.Sizes) (hL : Facts.Lanes) (c : Corruption) (A : Mat) (seedAt : Party → Sid → Seed F M) :
    (setting c A seedAt).Small degCap := by
  intro rq s h good
  have e : ((setting c A seedAt).inst rq s h).pr =
      Facts.laneShape rq.plan.fresh rq.plan.attempts.length Facts.dealerShape := inputsOf_shape hS hL A seedAt rq s 0 _
  rw [e]
  have hsum := (hS.2.1 _ _ good.1.1 good.1.2.2.1).1
  refine ⟨(hS.2.2.1 _ hsum).2.1, le_trans (List.length_le_sum_of_one_le _ fun i hi => ?_) (hsum.trans (by norm_num)),
    fun k hk => ?_⟩
  · simp only [Facts.laneShape, Facts.dealerShape, List.mem_append, List.mem_flatten, List.mem_replicate] at hi
    rcases hi with ⟨_, ⟨-, rfl⟩, hi⟩ | ⟨_, ⟨-, rfl⟩, hi⟩ <;> rw [(List.mem_replicate.1 hi).2] <;> norm_num
  · exact (le_sup (f := Check.deg _) (mem_range.2 hk)).trans
      (le_sup (f := fun ns => (range 5).sup (Check.deg ns)) (mem_range.2 (Nat.lt_succ_of_le hsum)))

/-- A program with at most `q` calls that count ends with a bad table with chance at most
`q (escapeChance + coinChance + 2 q / 2^512)`. -/
theorem mean_badTable (H : Bytes → Out) (expandA : Rho → Mat) {S : Setting F} {D : ℕ} (hS : S.Small D) {α : Type}
    {p : Prog ((Bound.Wp H expandA).Q ⊕ Call F M) (Two (Bound.Wp H expandA).R (Call.Reply F M)) α} {q : ℕ}
    (hp : p.Calls countedW q) :
    mean (lawWith (Bound.rhW H expandA) p fun _ => none) (fun r => ind (BadTable S r.2)) ≤
      q * (escapeChance F D + coinChance F + 2 * q * (1 / 2 ^ 512)) := by
  have := mean_lawWith_le_calls (h := Bound.rhW H expandA) (Ψ := potential S)
    (δ := escapeChance F D + coinChance F + 2 * q * (1 / 2 ^ 512)) (Inv := fun n T => (entries T).encard + n ≤ q) (o := countedW)
    (c := countedW) (fun y T n l i r hr => ?_) (fun y T n _ i => ?_) hp.law hp.law (s := fun _ => none) (by
      rw [show entries (fun _ => none : Tab (Call.Reply F M)) = ∅ from Set.eq_empty_of_forall_notMem fun _ h => h.2 rfl]
      simp)
  · have e : potential S (fun _ => none : Tab (Call.Reply F M)) = 0 := by
      rw [potential, if_neg, ENNReal.tsum_eq_zero]
      · exact fun z => by rw [ind_neg fun h => h.1 rfl, mul_zero]
      · rintro (⟨_, _, _, _, -, -, -, e, -⟩ | ⟨t, j, -, ⟨⟨-, e, -⟩, -⟩, -⟩) <;> cases e
    rw [e, zero_add] at this
    refine le_trans (mean_mono _ fun r _ => ?_) this
    unfold potential
    split_ifs with h
    · exact ind_le_one _
    · rw [ind_neg h]; exact zero_le
  · calc (entries r.2).encard + (n - (countedW y).toNat : ℕ)
        ≤ (entries T).encard + (countedW y).toNat + (n - (countedW y).toNat : ℕ) := by
          gcongr; exact (mem_rhW H expandA y T r hr).2.2
      _ = (entries T).encard + n := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' l]
      _ ≤ q := i
  · rcases y with e | x
    · exact Empty.elim e
    · exact oneEntry F M S D hS x T q (le_self_add.trans i)

theorem bound_le (F : Field₂) (b : Budget) :
    ((b.chain + 36 * b.reads + b.names : ℕ) * (escapeChance F degCap + coinChance F +
      2 * (b.chain + 36 * b.reads + b.names : ℕ) * (1 / 2 ^ 512))) ≤ ENNReal.ofReal (dealerTerm F b) := by
  have hE : (0 : ℝ) < Fintype.card F.E := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < (Fintype.card F.E - 2 ^ 16 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt (card_field F)
  have e : dealerTerm F b = (b.chain + 36 * b.reads + 18 * b.names) *
      (1 / Fintype.card F.E + degCap / ((Fintype.card F.E - 2 ^ 16 : ℕ) : ℝ) + 1 / Fintype.card F.E +
        1 / ((Fintype.card F.E - 2 ^ 16 : ℕ) : ℝ)) + (b.chain + 36 * b.reads + 18 * b.names) ^ 2 * (2 / 2 ^ 512) := rfl
  have hq : ((b.chain + 36 * b.reads + b.names : ℕ) : ℝ) ≤ b.chain + 36 * b.reads + 18 * b.names := by
    push_cast; have : (0 : ℝ) ≤ b.names := Nat.cast_nonneg _; linarith
  rw [e, escapeChance, coinChance]
  generalize (b.chain + 36 * b.reads + 18 * b.names : ℝ) = Q at hq
  generalize b.chain + 36 * b.reads + b.names = q at hq
  generalize degCap = D
  generalize Fintype.card F.E - 2 ^ 16 = N at hN
  generalize Fintype.card F.E = C at hE
  have hX : (0 : ℝ) < 2 ^ 512 := by positivity
  have eX : (2 : ℝ≥0∞) ^ 512 = ENNReal.ofReal (2 ^ 512) := by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [eX]
  generalize (2 : ℝ) ^ 512 = X at hX
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc (q : ℝ≥0∞) * (1 / C + D / N + 1 / N + 2 * q * (1 / ENNReal.ofReal X))
      = ENNReal.ofReal (q * (1 / C + D / N + 1 / N + 2 * q * (1 / X))) := by
        rw [ENNReal.ofReal_mul hq0, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_div_of_pos hE,
          ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_div_of_pos hX]
        simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have a₁ : (0 : ℝ) ≤ 1 / C := by positivity
        have h₁ : (q : ℝ) * (1 / C + D / N + 1 / N) ≤ Q * (1 / C + D / N + 1 / C + 1 / N) :=
          mul_le_mul hq (by linarith) (by positivity) (hq0.trans hq)
        have h₂ : (q : ℝ) ^ 2 * (2 / X) ≤ Q ^ 2 * (2 / X) := by gcongr
        calc (q : ℝ) * (1 / C + D / N + 1 / N + 2 * q * (1 / X)) = q * (1 / C + D / N + 1 / N) + q ^ 2 * (2 / X) := by ring
          _ ≤ _ := add_le_add h₁ h₂)

/-- **The first slip is a false relation of a corrupt dealer's proof** with chance at most `dealerTerm`, from the sizes and
lanes of a batch's proofs. -/
theorem firstSlip_dealerRel_of (hS : Facts.Sizes) (hL : Facts.Lanes) : FirstSlip .dealerRel := by
  intro _ H expandA F M Fpr c B b hb W
  have h0 : 0 ≤ dealerTerm F b := by unfold dealerTerm roundSound; positivity
  refine (Bound.pr_slipGame H expandA c Fpr B _).trans_le (ENNReal.toReal_le_of_le_ofReal h0 (le_trans ?_ (bound_le F b)))
  refine mean_le _ fun a _ => mean_le _ fun s _ => mean_le _ fun y _ => ?_
  refine (mean_ind_mono _ fun r hr => slipIsBad hS hL H expandA F M c Fpr a s _ y.2.1 _ _ r hr).trans ?_
  have calls := Prog.Calls.serve_sum (o' := countedW) (univ : Finset (Fin 3)) ![FAsk.isChain, FAsk.isRead, FAsk.isName]
    ![1, 36, 1] (h := engine (Hook.random W c a s (Bound.pieceOfNamed c s y.1) Fpr y.2.1) a.2 c (Bound.pieceOfNamed c s y.1))
    (fun x u => (askCalls W F M c Fpr a s _ y.2.1 x u).mono (by simp [Fin.sum_univ_three])) (p := B.rest y.2.2)
    (m := ![b.chain, b.reads, b.names]) (fun i _ => by
      obtain ⟨-, -, h₁, -, h₂, -, -, -, h₃, -⟩ := hb y.2.2
      fin_cases i
      exacts [h₃, h₂, h₁]) (RState.init F M, RandState.init)
  have := mean_badTable H expandA (setting_small hS hL c a.2 fun q => Fpr (y.2.1 q))
    (calls.mono (b := b.chain + 36 * b.reads + b.names) (by simp [Fin.sum_univ_three]))
  rw [mean_lawWith_serve] at this
  exact this
/-- **The first slip is a false relation of a corrupt dealer's proof** with chance at most `dealerTerm`. -/
theorem firstSlip_dealerRel : FirstSlip .dealerRel := firstSlip_dealerRel_of Facts.sizes Facts.lanes
end Nunatak.Engine.Slips.Dealer
