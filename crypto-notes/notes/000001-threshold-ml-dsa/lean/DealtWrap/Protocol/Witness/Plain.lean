import DealtWrap.Protocol.Witness.Points
import DealtWrap.Protocol.Proof.Join
import Gyre.Online.Proof.RateFail
/-! # Claims with no whole run: settings, forms, ranges, the mark and the threshold -/
noncomputable section
namespace DealtWrap.Protocol.Witness
open Common Finset Classical Function
open LowerBounds.Exact (fixedHash)
open Gyre.Online (passOut_valid)
open DealtWrap.Witness (zero_accepted)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] check onVec onDig star sampleInBall lock response Test Passes

theorem valid : Valid := by
  refine ⟨Base.valid, fun N hN sets names T attempts C loads h => ⟨fun i j e => Fin.ext ?_, fun i e => ?_, h⟩⟩
  · have := (ZMod.natCast_eq_natCast_iff' ..).1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff ..).1 e)) (by omega)

theorem one_part {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    (i : ι) (f : (ι → V) → V) (x : F)
    (hx : x ≠ 0) (h : ∀ m b, f (update m i b) = f (update m i 0) + x • b) (y : V) :
    (unif (ι → V)).toOuterMeasure {m | f m = y} ≤ (Fintype.card V : ℝ≥0∞)⁻¹ := by
  rw [← mean_ind]
  refine mean_meets (· i) (update · i) (fun _ _ => by simp) (fun _ _ => by simp) f (fun m b b' e => ?_) y
  dsimp only at e
  rw [h m b, h m b'] at e
  exact smul_right_injective V hx (add_left_cancel e)
theorem update_eq {ι V : Type} [DecidableEq ι] [AddCommGroup V] (m : ι → V) (i b) : update m i b = update m i 0 + Pi.single i b := by
  funext l
  by_cases e : l = i
  · subst e; simp
  · simp [e]
theorem forms : Forms := by
  have k : (Fintype.card K : ℝ≥0∞) = (M : ℝ≥0∞) ^ 11 := by rw [card_K, Nat.cast_pow]
  refine ⟨fun a ha => ?_, fun d d' h => ?_, fun A s Δ Δ' r κ D h1 h2 alone ne => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    exact k ▸ one_part i (onVec · a) (a i) hi (fun m b => by rw [update_eq m i b, onVec_add, onVec_single]) 0
  · obtain ⟨l, hl⟩ := words_differ h
    refine k ▸ one_part l (fun m => onDig m d - onDig m d') _ hl (fun m b => ?_) 0
    rw [update_eq m l b, onDig_add, onDig_add, onDig_single, onDig_single, sub_smul]; abel
  · obtain ⟨j, hj⟩ : ∃ j, product (checked A (image A s) (D - 4 - r) j) ≠ 0 := by
      by_contra n
      push Not at n
      exact alone ⟨D - 4 - r, fun e => ne (by rw [← e]; abel), fun j => product_eq_zero.1 (n j)⟩
    simp only [check_true]
    refine (one_part j (fun g : Place → Nine => κ + ∑ l, product (checked A (image A s) (D - 4 - r) l) • g l) _ hj (fun m b => ?_) κ).trans_eq
      (by rw [card_Nine, Nat.cast_pow])
    rw [update_eq m j b]
    simp only [Pi.add_apply, smul_add, sum_add_distrib, ← add_assoc]
    rw [sum_eq_single j (f := fun l => _ • (Pi.single j b : Place → Nine) l) (fun l _ e => by rw [Pi.single_eq_of_ne e, smul_zero]) (by simp),
      Pi.single_eq_same]

theorem loads : Loads := fun a => by
  have one (x : Fq) : mean (unif Fq) (fun y => ind (¬ 8 ≤ (x + y).val)) ≤ (8 : ℕ) / (q : ℕ) := by
    refine (mean_unif_equiv (Equiv.addLeft x) fun y => ind (¬ 8 ≤ y.val)).trans_le ?_
    refine (mean_unif_set {y : Fq | ¬ 8 ≤ y.val} 8 ?_).trans_eq (by rw [ZMod.card])
    refine (Set.encard_le_encard (t := ((range 8).image (Nat.cast : ℕ → Fq) : Finset Fq)) fun y hy => ?_).trans ?_
    · exact mem_coe.2 (mem_image.2 ⟨y.val, mem_range.2 (not_le.1 hy), ZMod.natCast_zmod_val y⟩)
    · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast card_image_le.trans (by simp)
  have bad : mean (unif (Vec 5 Fq)) (fun r => ind (¬ ∀ j, 8 ≤ ((a + r) j).val)) ≤ 2 / 1000 := by
    obtain ⟨U, hU, cU⟩ : ∃ U : Finset (Fin (5 * 256)), (∀ j, j ∈ U) ∧ #U = 5 * 256 := ⟨univ, mem_univ, Fintype.card_fin _⟩
    refine (mean_mono _ fun r _ => ind_mono (p' := ∃ j ∈ U, ¬ 8 ≤ (a j + r j).val) fun h =>
      (not_forall.1 h).imp fun j hj => ⟨hU j, hj⟩).trans ((mean_ind_exists_le U _ fun j (r : Vec 5 Fq) => ¬ 8 ≤ (a j + r j).val).trans ?_)
    refine (sum_le_card_nsmul U _ ((8 : ℕ) / (q : ℕ) : ℝ≥0∞) fun j _ => ?_).trans ?_
    · rw [mean_redraw (H := Vec 5 Fq) (· j) (update · j) (fun _ _ => by simp) (fun _ _ => by simp)]
      simp only [update_self, mean_const]
      exact one _
    · rw [cU, nsmul_eq_mul, ← mul_div_assoc, ← Nat.cast_mul, show (2 : ℝ≥0∞) / 1000 = (2 : ℕ) / (1000 : ℕ) by simp,
        Gyre.Online.ofReal_ratio _ _ (by norm_num [q]), Gyre.Online.ofReal_ratio _ _ (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num [q])
  have s := mean_ind_add_not (unif (Vec 5 Fq)) fun r => ∀ j, 8 ≤ ((a + r) j).val
  rw [← mean_ind]
  refine ENNReal.le_of_add_le_add_right (a := 2 / 1000) (ENNReal.div_ne_top (by simp) (by simp)) ?_
  rw [← ENNReal.add_div, show (998 : ℝ≥0∞) + 2 = 1000 by norm_num, ENNReal.div_self (by simp) (by simp), ← s]
  exact add_le_add le_rfl bad

theorem needsRange : NeedsRange := by
  intro A s h1 h2 sum
  refine ⟨fun f => ?_, fun f h => key_true (holds := false) A h1 ⟨_, rfl, h, by abel⟩, fun ⟨i, hi⟩ => ⟨(0, 0, -4 - modq s.1, 0, 0), fun e => ?_⟩⟩
  · rw [check_true, show modq s.1 + 4 + f.2.2.1 - 4 - f.2.2.1 = modq s.1 by abel]
    simp only [checked_key A ⟨h1, h2⟩, zero_smul, sum_const_zero, add_zero]
  · have e := congrFun e i
    have b := abs_le.1 (size_le_iff_abs.1 h1 i)
    have D : (modq s.1 + 4 + (-4 - modq s.1) : Vec 5 Fq) = 0 := by abel
    have r : (((-4 - modq s.1 : Vec 5 Fq) i).val : ℤ) = 8380417 - 4 - s.1 i :=
      val_of_int (by simp only [Pi.sub_apply, Pi.neg_apply, modq, Pi.ofNat_apply]; push_cast; linear_combination -q_zero) (by push_cast at b; omega)
        (by push_cast at b; omega)
    change -((((-4 - modq s.1 : Vec 5 Fq) i).val : ℕ) : ZMod M) + lowered (modq s.1 + 4 + (-4 - modq s.1)) i = _ at e
    rw [D, lowered, ← Int.cast_natCast, r, Pi.zero_apply, ZMod.val_zero] at e
    have : ((8380417 : ℤ) : ZMod M) = 0 := by push_cast at e ⊢; linear_combination -e
    exact absurd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 this) (by norm_num)

theorem needsBelow : NeedsBelow := fun n => ⟨by rw [Nat.cast_add, ZMod.natCast_self, add_zero], by
  rw [Nat.cast_add, sub_eq_add_neg]; exact congrArg _ (by decide +kernel)⟩

theorem needsMark : NeedsMark := by
  intro W o msg' h B
  have first (ch) (y) (hy : y ∈ W.ends ch B) : ∃ f : Full, f.W = W ∧ f.ch = ch ∧ f.o = o ∧ f.p = {} ∧ ∃ z ∈ (lawWith (serve f.W f.ch)
      (opening f.W.H f.W.a₀ f.W.t f.p f.y f.out f.ctW f.dgV f.dg msg' msg') (St f.g f.E (f.opened f.log o.msg o.msg))).support,
      y.1 = ((f.c o.msg, some (f.psi o.msg o.msg)), z.1.2) := by
    obtain ⟨sh, sh', κ, m', -, u, hy⟩ := (mem_ends W ch o {} _ y).1 hy
    let f : Full := ⟨⟨W, ch, o, {}, sh⟩, sh', κ, m', u⟩
    refine ⟨f, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only at hy
    rw [ask, lawWith_call_seq, on_ask, PMF.pure_bind, lawWith_seq] at hy
    erw [opens_fresh f (.inl h)] at hy
    rw [PMF.pure_bind] at hy
    obtain ⟨z, hz, e⟩ := mem_lawWith_seq.1 hy
    exact ⟨z, hz, congrArg Prod.fst (mem_lawWith_pure.1 e)⟩
  have hold (f : Full) (ho : f.o = o) : f.Ready := .inl (ho ▸ h)
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨f, rfl, hc, ho, hp, z, hz, e⟩ := first _ y hy
    rw [run_opening f _ msg' msg' (fun i hi => by rw [opened_vector]; exact f.log_vector (hold f ho) hi) (fun _ _ => .inl (show f.o.holds = true from ho ▸ h))
      (by simp only [wiped, if_pos hc, update_self]) (.inl hc)
      (by simp [Full.opened, Log.put, wiped_started, f.log_started])] at hz
    cases (PMF.mem_support_pure_iff ..).1 hz
    rw [e]
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [f.psi_eq rfl, f.psi_eq rfl, f.key_true' (.inl (ho ▸ h)) (by rw [hp]), add_sub_add_left_eq_sub, ← sub_scale]
    exact funext fun i => (cast_scale ..).symm
  · obtain ⟨f, rfl, hc, ho, hp, z, hz, e⟩ := first _ y hy
    obtain ⟨w, c, q⟩ := shut_opening f (f.opened f.log o.msg o.msg) msg' msg' fun i hi => by
      refine ⟨if_neg (by rw [hc]; nofun), fun s => ?_, fun r rq => ?_⟩ <;> rcases hi with rfl | rfl
      · cases (opened_two ..).symm.trans s.2.1
      · cases (opened_three ..).symm.trans s.2.1
      · rw [opened_two]; exact fun x => nomatch (Record.mk.inj (Option.some.inj x)).2.2
      · rw [opened_three]; exact fun x => nomatch (Record.mk.inj (Option.some.inj x)).2.2
    rw [q] at hz
    cases (PMF.mem_support_pure_iff ..).1 hz
    rw [e]
    exact ⟨nofun, rfl⟩

theorem needsThreshold : NeedsThreshold := by
  refine ⟨fun S s inj nz T0 hc points hp => ?_, fun S s s' v => ext_mean fun φ => ?_⟩
  · refine (sum_congr rfl fun i hi => ?_).trans (joins (S := { S with corrupt := ∅ }) ⟨inj, nz, T0⟩ hp S.corrupt hc)
    rw [leaked, if_pos hi]; rfl
  · rw [mean_map, mean_map, leaked_uniform v, leaked_uniform v]

theorem zeroMatrix : ZeroMatrix := by
  have h : Stock.key.toOuterMeasure {s | Second 0 s} = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro s hs
    have hk := Stock.key_short hs
    obtain ⟨s', h', ne⟩ := other_key s
    have z (v) : Mat.app 0 v = 0 := by funext k; simp [Mat.app, ringMul]
    have e : image 0 s = image 0 (s', s.2) := by rewrite [Common.image, Common.image, z, z]; rfl
    refine ⟨_, ne, fun j => product_eq_zero.1 ?_⟩
    rewrite [e]
    exact checked_key 0 (s := (s', s.2)) ⟨h', hk.2⟩ j
  simp only [ZeroMatrix, second, h, ENNReal.toReal_one]
  simp

/-! ## Search -/
def Ok (H : Bytes → Out) (pk : PK) (σ : Sig) : Prop := accepts (fixedHash H) 55 pk [] σ = pure True
def bad : Sig := ⟨[], 0, fun _ => true⟩
def found (H : Bytes → Out) (pk : PK) : Sig := @epsilon _ ⟨bad⟩ (Ok H pk)
theorem found_ok (H a) {s} (hs : s ∈ Stock.key.support) : Ok H (.of a (image a.2 s)) (found H (.of a (image a.2 s))) := by
  have hk := Stock.key_short hs
  obtain ⟨y, σ, h⟩ := zero_accepted H a.2 hk .V (Gyre.Online.muOf H (.of a (image a.2 s)) [])
  exact @epsilon_spec _ (Ok H _) ⟨σ, passOut_valid hk (forward hk ⟨fun _ => by simp, fun _ => by simp⟩ h).1⟩
/-- A caller with no call that hands in the found signature wins for sure. -/
theorem chance_one {S : Setting} (H e strong) (B : Adversary S) (h : ∀ rho, ∀ s ∈ Stock.key.support, ∀ p ∈ (sharing S s).support,
    B (((rho, e rho), image (e rho) s), leaked p) = .ret ([], found H (.of (rho, e rho) (image (e rho) s)))) : chance H e strong B = 1 := by
  rw [real_eq, mean_congr _ (g' := fun _ => 1) fun rho _ => ?_, mean_const, ENNReal.toReal_one]
  refine (mean_congr _ (g' := fun _ => 1) fun s hs => (mean_congr _ (g' := fun _ => 1) fun p hp => ?_).trans (mean_const ..)).trans
    (mean_const ..)
  rw [realVal]
  erw [h rho s hs p hp]
  refine (mean_pure ..).trans ?_
  rw [ending, Gyre.Online.valid]
  erw [found_ok H (rho, e rho) hs]
  rw [Gyre.Online.law_pure, PMF.pure_apply_self, one_mul]
  cases strong
  · exact ind_pos fun ⟨_, _, g, _⟩ => nomatch g
  · exact ind_pos fun ⟨_, _, g, _⟩ => nomatch g

/-- One party, the threshold 1, and this party is corrupt. -/
def single : Setting := ⟨1, 0, 0, 1, 0, fun _ => 1, univ, false⟩
/-- It forges if the first value of its point is short, and else gives up. -/
def reader (H : Bytes → Out) : Adversary single := fun x =>
  .ret ([], if (((x.2 ⟨0, by decide⟩).getD 0) ⟨0, by decide⟩).valMinAbs.natAbs ≤ 4 then found H (.of x.1.1 x.1.2) else bad)
theorem reader_real (H e) : chance H e false (reader H) = 1 := chance_one H e _ _ fun rho s hs p hp => by
  have hp' : p ⟨0, by decide⟩ = modq s.1 := by
    obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
    have : IsEmpty (Fin (single.T - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    simp
  rw [reader, if_pos]
  dsimp only
  rw [leaked, if_pos (show _ ∈ single.corrupt from mem_univ _), hp', Option.getD_some]
  exact product_eq_zero.1 (checked_key 0 (Stock.key_short hs) (.inl _))
theorem reader_less (H) (e : Rho → Mat) : (Common.World.plain H e).Pr (game _ false (reduce H e (reader H))) < 1 := by
  have : ∀ p : PMF Prop, False ∈ p.support → (p True).toReal < 1 := fun p h => by
    have ne : p True ≠ 1 := fun e => by
      rw [(PMF.apply_eq_one_iff p True).1 e] at h; exact absurd (h : False = True) (by simp)
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top (lt_of_le_of_ne (p.coe_le_one True) ne)
  refine this _ ?_
  simp only [Env.law, Common.World.plain, Env.closed, Env.fixed, PMF.pure_bind, PMF.support_map]
  refine ⟨(False, ()), ?_, rfl⟩
  change (False, ()) ∈ ((unif Rho).bind fun rho => Stock.key.bind fun s => (unif (Party single → Vec 5 Fq)).bind fun pts =>
    PMF.pure (_, ())).support
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  obtain ⟨s, hs⟩ := Stock.key.support_nonempty
  refine ⟨0, PMF.mem_support_uniformOfFintype _, s, hs, fun _ _ => 5, PMF.mem_support_uniformOfFintype _, ?_⟩
  have long : ¬ (((leaked (S := single) (fun _ _ => 5) ⟨0, by decide⟩).getD 0) ⟨0, by decide⟩).valMinAbs.natAbs ≤ 4 := by
    rw [leaked, if_pos (show _ ∈ single.corrupt from mem_univ _), Option.getD_some]
    show ¬ (5 : Fq).valMinAbs.natAbs ≤ 4
    decide +kernel
  refine Prod.ext (eq_false fun hw => ?_).symm rfl
  have w := hw.1.2
  simp only [if_neg long] at w
  simp [bad, Common.weight] at w
theorem thresholdWorks : ThresholdWorks := fun h => by
  have := h single 0 0 false (reader 0) 0 0 ⟨fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun _ => one_ne_zero, by decide⟩
    fun _ => ⟨trivial, trivial⟩
  rw [reader_real] at this
  have l := reader_less 0 0
  have z : machinery single 0 (reads 0 0) = 0 := by simp [machinery, reads, single]
  linarith
end DealtWrap.Protocol.Witness
