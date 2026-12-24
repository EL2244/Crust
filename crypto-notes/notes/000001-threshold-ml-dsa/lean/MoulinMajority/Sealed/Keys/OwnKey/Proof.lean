import MoulinMajority.Sealed.Keys.OwnKey.Statement
import MoulinMajority.Sealed.Keys.Stored.Main
import MoulinMajority.Sealed.Keys.Main
import MoulinMajority.Sealed.Keys.Secret.Main
/-! # The stricter goal lies between a forgery and a forgery or torn shares -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Approvals (pubs)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.LateNames (fixed_torn torn_mono tornAt)
variable {G : Setup} {W : Wire G}

def tornOut (_ : Claim) : Seats W → X Bool := partedAt ()
def noPick (G : Setup) : Pick G Claim := fun _ _ _ _ => .key 0 0
theorem tearing_opens (A) : tearing W A ≤ (keyed G).chance ((worldBy W tornOut).run A) := by
  refine opens_by _ (fun g a c s e st => le_of_eq (congrArg (fun p => fixed g p true) ?_)) A
  have k : kept c = s.kept := by simp only [kept, Seats.kept, e, st]
  simp only [parted, tornOut, partedAt, lifted, k, e, bind_pure_comp, Common.via_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem tearing_chain {M A} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Outcome (W := W) (tearing W A) tornOut (noPick G) (tornAt Win) A :=
  ⟨tearing_opens A, guarded_by A, Core.books_by (fin := tornOut) (pick := noPick G) (ver := tornAt Win) (fun o _ s b => parted_lost o () s b) (fun o _ w m J => parted_ends o () w m J) (fun _ _ _ _ h _ => torn_renumbered h.ds.fair h.sr.stored) room hM,
    Naming.names_by G _, game_by _ _ A⟩
theorem tearing_near {v : Gains} {M A} (room : Room G M) (mono : Mono v) (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) :
    Near (tearing W A) (checkError G + G.maxKeys / 2 ^ 146) (rootTerm v G (own G M) M) (addedTerm v G (own G M) M) :=
  near_up (near_by (nine Core.toBooks) room mono c0 hv hM (tearing_chain room hM)) le_rfl (add_le_add (LateNames.storedConsistent G _ _ room.1) le_rfl)
theorem torn_at (g : (z : Oracle G) → Oracle.Ans G z) (c : Config (layered W)) : fixed g ((fun b => decide b) <$> parted () c) =
    .pure (decide (((kept c).Torn fun ρ => g (.inl (.inl (.a ρ)))) ∧ Budget c.log ∧ Capped c.log)) := by
  have e : fixed g ((kept c).torn.via fun z => (.ask (.inl (.inl z)) .ret : Prog (Oracle G) (Oracle.Ans G) _)) = fixed (fun z => g (.inl (.inl z))) (kept c).torn := by
    generalize (kept c).torn = p
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
    | ask z k ih => exact ih _
  simp only [parted, _root_.map_bind, map_pure, fixed_bind, fixed_pure, e, fixed_torn, PMF.pure_bind]
  exact congrArg _ (decide_eq_decide.2 (by rw [decide_eq_true_eq]))
theorem between : Between := fun G W A => by
  have := countable_oracle (G := G)
  have game (win : Goal (layered W) Claim) (g) : fixed g ((fun b => decide b) <$> (model W).game G.corrupt win A) true =
      avg (fixed g ((model W).play G.corrupt A)) fun y => fixed g ((fun b => decide b) <$> win y.1 y.2) true := by
    rw [Model.game, _root_.map_bind, fixed_bind, bind_true]
  rw [forgery, forgeryHere, tearing, Model.adv, Model.adv, Model.adv, MoulinMajority.Threshold.pr_lazy, MoulinMajority.Threshold.pr_lazy, MoulinMajority.Threshold.pr_lazy]
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_le _ _ ((fun b => decide b) <$> (model W).game G.corrupt forgedHere A) (pure false) 1 0 fun g => ?_).trans (by simp [lazy_pure])), ?_⟩
  · rw [game, game, one_mul, add_zero]
    refine le_add_right (avg_le_avg fun y _ => ?_)
    simp only [forged, forgedHere, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun u => ⟨u.1, u.2.1, fun ⟨k, S, ts, a, b, _, c⟩ => u.2.2.1 ⟨k, S, ts, a, b, c⟩, u.2.2.2⟩)
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ((lazy_le _ _ ((fun b => decide b) <$> (model W).game G.corrupt forged A)
    ((fun b => decide b) <$> (model W).game G.corrupt (fun _ => parted ()) A) 1 0 fun g => ?_).trans (by rw [one_mul, add_zero]))
  have add {β : Type} (p : PMF β) (f f' : β → ENNReal) : avg p f + avg p f' = avg p fun b => f b + f' b := by
    unfold avg; rw [← ENNReal.tsum_add]; exact tsum_congr fun b => (mul_add ..).symm
  rw [game, game, game, one_mul, add_zero, add]
  refine avg_le_avg fun y m => ?_
  rw [torn_at]
  by_cases t : ((kept y.2).Torn fun ρ => g (.inl (.inl (.a ρ)))) ∧ Budget y.2.log ∧ Capped y.2.log
  · rw [decide_eq_true t, PMF.pure_apply, if_pos rfl]; exact (PMF.coe_le_one _ _).trans le_add_self
  refine le_add_right ?_
  simp only [forged, forgedHere, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun u => ⟨u.1, u.2.1, fun ⟨k, S, ts, a, b, c⟩ => u.2.2.1 ⟨k, S, ts, a, b, by_contra fun n => t ⟨?_, u.2.2.2⟩, c⟩, u.2.2.2⟩)
  have held {k} (s : Stored y.2.log k) : ∃ i v, (i, k, v) ∈ kept y.2 := let ⟨i, r⟩ := s; ⟨i, (keptIsStored G W _ g A y m i k).1 r⟩
  obtain ⟨i, v, mi⟩ := held u.2.1; obtain ⟨j, w, mj⟩ := held a
  exact tears G _ _ _ mi (.inl ⟨_, mj, b, n⟩)
theorem le_sq {a b x e : ℝ} (h : Near a b x e) (a0 : 0 ≤ a) : a ≤ (√(b + e) + x) ^ 2 :=
  (Real.sq_sqrt a0).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
theorem unforgeableHere : UnforgeableHere := fun G W n M A fit a m => by
  intro c
  have u := tearing_near (W := W) fit.1 (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m
  rw [show rootTerm (.counted n) G (own G M) M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero] at u
  have e0 := added_nonneg G n (own G M) M
  have c0 : 0 ≤ checkError G := by unfold checkError; positivity
  have := (Real.sqrt_le_sqrt_iff (by positivity)).1 u; have := (between G W A).2; have := unforgeable G W n M A fit a m
  linarith
theorem unforgeableHereQuantum : UnforgeableHereQuantum := fun G W n d k M A fit caps m =>
  (between G W _).2.trans (add_le_add (le_sq (unforgeable_quantum G W n d k M A fit caps m) (by rw [forgery, adv_eq']; exact chance_nonneg ..))
    (le_sq (tearing_near fit.1 (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity)) ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps) m)
      (by rw [tearing, adv_eq']; exact chance_nonneg ..)))
theorem borneHere : BorneHere := fun G W e A hG few => by
  have := countable_oracle (G := G)
  rw [adv_eq', forgeryHere, adv_eq' forgedHere A]
  refine on_le _ (fun _ c c' => c = c' ∧ Steady c) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, steady_start.support g y m⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (steady_step hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  · subst u
    simp only [forgedHere, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
    by_cases v : b ∧ Stored c.log f.1 ∧ ¬ ExcusedHere c.log f.1 f.2.1 ∧ Forked c.log e ∧ Capped c.log
    · simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2, budget_of hG few s v.2.2.2.1]
    · simp [v]
theorem tearing_is_risk (A : Threshold.Adversary (layered W) Claim) : tearing W A = risk W parted fun i => (fun _ => ()) <$> A i := by
  unfold tearing risk Model.adv Model.game Model.play
  refine congrArg _ ?_
  simp only [serve_map]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
theorem floor93 (G : Setup) (h c M : ℕ) (a b : ℝ) : let x := rootTerm (Gains.quantum (2 ^ 128) (2 ^ 32) h) G c M
    (1 / 2 ^ 93 : ℝ) ≤ (√a + x) ^ 2 + (√b + x) ^ 2 := by
  intro x
  have f : (1 / 2 ^ 47 : ℝ) ≤ x := floors.2.2 G h c M
  have p (y : ℝ) : (1 / 2 ^ 47 : ℝ) ^ 2 ≤ (√y + x) ^ 2 := pow_le_pow_left₀ (by positivity) (f.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) 2
  have := p a; have := p b
  have e : (1 / 2 ^ 93 : ℝ) = (1 / 2 ^ 47) ^ 2 + (1 / 2 ^ 47) ^ 2 := by norm_num
  linarith
theorem empty253 (G : Setup) (h c M : ℕ) (a b : ℝ) : let x := rootTerm (Gains.quantum (2 ^ 128) (2 ^ 125) h) G c M
    (1 : ℝ) ≤ (√a + x) ^ 2 + (√b + x) ^ 2 := by
  intro x
  have f : √(1 / 2 : ℝ) ≤ x := by
    have e : (2 : ℝ) * √(((1 : ℕ) : ℝ) * ((2 ^ 125 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) * (1 / 2 ^ 256)) = √(1 / 2) := by
      rw [show (((1 : ℕ) : ℝ) * ((2 ^ 125 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) * (1 / 2 ^ 256)) = (1 / 2) * (1 / 2) ^ 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
    simp only [x, rootTerm, Gains.quantum]
    rw [e]
    have : ∀ u v z : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ z → √(1 / 2 : ℝ) ≤ u + √(1 / 2) + v + z := fun u v z _ _ _ => by linarith
    exact this _ _ _ (by positivity) (by positivity) (by positivity)
  have p (y : ℝ) : (√(1 / 2 : ℝ)) ^ 2 ≤ (√y + x) ^ 2 := pow_le_pow_left₀ (by positivity) (f.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) 2
  have := p a; have := p b
  rw [Real.sq_sqrt (by norm_num)] at *
  linarith
end MoulinMajority.Sealed.Keys
