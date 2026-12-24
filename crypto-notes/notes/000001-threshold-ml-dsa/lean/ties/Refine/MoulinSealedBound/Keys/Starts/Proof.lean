import Refine.MoulinSealedBound.Keys.Starts.Statement
import Refine.MoulinSealedBound.Keys.Fresh.Proof
import MoulinMajority.Sealed.OnBytes.Keys.Starts.Proof.Relay
import MoulinMajority.Sealed.OnBytes.Keys.Starts.Proof.Counted
/-! # Few starts give few identifiers, with key generation -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys.Starts
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sessions (types)
open MoulinMajority.Sealed.OnBytes.Ids (Least)
open MoulinMajority.Sealed.OnBytes.Keys.Starts (few Suffices)
open Refine.MoulinSealedBound.Keys.Fresh (Sound forgedFree)
open MoulinMajority.Sealed.OnBytes.Keys.Starts (Counts Names Scarce)
open MoulinMajority.Sealed.OnBytes.Keys.Making.Fresh (hits reach_eq')
open Refine.MoulinSealedBound.Keys.Fresh (counted_small hits_small first_nonneg)
open scoped ENNReal
set_option exponentiation.threshold 2100
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

theorem counts_serve {P} {o : Call G → Bool} (ho : ∀ i run p task period seed t, Names T task t → P i t → o (.step i run (.inr (.open p task period seed)))) (g)
    (p : Prog (Call G) Call.Reply α) : ∀ L n k (c : Config (onBytes T K G)), Sound p L → Law.Calls o p n → Counts P c k →
    ∀ r ∈ (fixed g ((p.via (passed T K)).serve (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer c)).support, #(Sealed.OnBytes.Keys.Starts.marked P (RealKem.plain (asRead r.2)).log) ≤ k + n := by
  induction p with
  | ret a => exact fun _ _ _ c _ _ h r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact h.card.trans (Nat.le_add_right ..)
  | draw q k ih => exact fun L n _ c s f h r m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b L n _ c (s b mb) (f b mb) h r m
  | ask x f ih =>
    intro L n k c s u h r m
    have less := Nat.add_le_add_left (Nat.sub_le n (o x).toNat) k
    cases x with
    | ora z => exact (ih _ _ _ _ c (s.2.2 _) (u.2 _) h r m).trans less
    | fn z => exact (ih _ _ _ _ c (s.2.2 _) (u.2 _) h r m).trans less
    | key j =>
      obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
      rw [Model.answer, if_pos nofun] at my
      cases (PMF.mem_support_pure_iff ..).1 my
      exact (ih _ _ _ _ c (s.2.2 _) (u.2 _) h r m).trans less
    | step i run x =>
      by_cases short : MoulinSealedBound.Short x
      swap
      · simp only [Prog.via, passed, if_neg short] at m; exact (ih _ _ _ _ c (s.2.2 none) (u.2 _) h r m).trans less
      simp only [Prog.via, passed, if_pos short] at m
      obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
      have := ih _ _ _ _ y.2 (s.2.2 _) (u.2 _) (Sealed.OnBytes.leaves_at (h.step (w := (o (.step i run x)).toNat) (fun p p' e => s.1 i run p p' (e ▸ rfl))
        fun p task period seed t e a b => by rw [e, ho i run p task period seed t a b]; rfl) y my) r m
      have := u.1
      omega
theorem reach_few {A : Adversary G α} {S U V} (s : Sparing T A S U V) (win : Goal (layered (T.wire (G := G))) α) :
    reach T K win ((lift T K G α).run A) ≤ reach T K (few U V win) ((lift T K G α).run A) := by
  have := countable_octet (G := G)
  rw [reach_eq', reach_eq', Hop.chance_on, Hop.chance_on]
  have cut (a b : ℝ≥0∞) (u : a ≤ 1 * b + lazy (Making.Octet.law G) (pure false) (fun _ => none) true + 0) : a ≤ b := by
    simpa [show lazy (Making.Octet.law G) (pure false) (fun _ => none) = .pure false from rfl] using u
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (cut _ _ (Hop.lazy_le _ _ _ _ 1 0 fun g => ?_))
  rw [one_mul, add_zero, Hop.play, Hop.play, Hop.fixed_bind, Hop.fixed_bind, Hop.bind_true, Hop.bind_true]
  refine le_add_right (Hop.avg_le_avg fun y my => ?_)
  rw [Hop.fixed_bind, Hop.fixed_bind, Hop.bind_true, Hop.bind_true]
  refine Hop.avg_le_avg fun r mr => le_of_eq ?_
  rw [Hop.fixed_map] at my
  obtain ⟨z, mz, rfl⟩ := (PMF.mem_support_map_iff ..).1 my
  rw [lift_eq] at mr
  have blank (i) : (z.2.1 i).1.2 = {} := by
    obtain ⟨_, -, mz⟩ := (PMF.mem_support_bind_iff ..).1 mz
    obtain ⟨_, -, mz⟩ := (PMF.mem_support_bind_iff ..).1 mz
    obtain ⟨_, -, mz⟩ := (PMF.mem_support_bind_iff ..).1 mz
    cases (PMF.mem_support_pure_iff ..).1 mz; rfl
  have first (P) : Counts P (Sealed.OnBytes.begun (onBytes T K G) G.corrupt z).2 0 := by
    refine ⟨fun i => (blank i).symm ▸ nofun, [], fun j p t o v => by simp [Sealed.OnBytes.Keys.Starts.views, Sealed.OnBytes.begun, blank] at v, ?_⟩
    simp [Sealed.OnBytes.Keys.Starts.marked, asRead, RealKem.plain, Sealed.OnBytes.begun]
  have a := counts_serve (P := fun _ _ => True) (o := opens) (fun _ _ _ _ _ _ _ _ _ => rfl) _ _ _ _ _ _ (s.2 _).2.2 (s.2 _).1 (first _) r mr
  have b := counts_serve (P := Least) (o := leads T) (fun _ _ _ _ _ _ t ⟨t', y, u, e⟩ v => decide_eq_true ⟨t', y, u, by
    rcases e with rfl | ⟨_, _, _, ⟨_, _ | _, _⟩, rfl, rfl⟩ <;> exact v⟩) _ _ _ _ _ _ (s.2 _).2.2 (s.2 _).2.1 (first _) r mr
  rw [zero_add] at a b
  simp only [few, eq_true (show Scarce U V _ from ⟨a, b⟩), and_true, bind_pure]
theorem forged_le (r) (hT : Suits T G K) {A : Adversary G Claim} {M S U V} (p : Paced A M S) (s : Sparing T A S U V) :
    chance T K r forgedFree A ≤ reach T K (few U V forgedHere) ((lift T K G _).run A) + hits ((lift T K G _).run A) :=
  (Fresh.forged_le r hT p s.1 fun i => (s.2 i).2.2).trans (add_le_add (reach_few s _) le_rfl)
theorem found_le (r) (hT : Suits T G K) {A : Adversary G (Guess G)} {M S U V} (p : Paced A M S) (s : Sparing T A S U V) :
    chance T K r found A ≤ reach T K (few U V (RealKem.exposed T.wire)) ((lift T K G _).run A) + hits ((lift T K G _).run A) :=
  (Fresh.found_le r hT p s.1 fun i => (s.2 i).2.2).trans (add_le_add (reach_few s _) le_rfl)
theorem unforgeable : Unforgeable := fun G T K r n M S U V A hT f a p s => by
  intro m c B
  have h₁ := forged_le r hT p s
  have h₂ := Making.forgery_few (T := T) hT.kem f (lift_calls a) (lift_paced p)
  have h₃ := counted_small (T := T) (K := K) f.1.1 a p
  have : (2 : ℝ) / 2 ^ 1900 = 1 / 2 ^ 1900 + 1 / 2 ^ 1900 := by ring
  linarith
theorem fromStock : FromStock := fun G T K r n M S U V A hT f a p s L pre solver l₁ l₂ => by
  intro m c B F
  have := Forms.loss_mono (G := G) (fun κ => first_nonneg (F κ) c (moves m)) fun κ => add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le
    ((LowBits.Main.forStockKeys L l₁ l₂).1 pre solver (2 ^ 38) _).1).trans (add_le_add le_rfl LowBits.Main.total)) le_rfl
  exact (unforgeable G T K r n M S U V A hT f a p s).trans
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add this le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
theorem fromLattices : FromLattices := fun G T K r n M S U V A hT f a p s => by
  intro m c B F
  have := Forms.loss_mono (G := G) (fun κ => first_nonneg (F κ) c (moves m)) fun κ => add_le_add
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl
  exact (unforgeable G T K r n M S U V A hT f a p s).trans
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add this le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
theorem quantum : UnforgeableQuantum := fun G T K r n d h M S U V A hT f a p s => by
  intro m N v c B
  have g₁ := (lift_gains (T := T) (K := K) p.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)
  have g₂ := (lift_gains (T := T) (K := K) p.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a)
  have h₁ := forged_le r hT p s
  have h₂ := (Real.sqrt_le_iff.1 (Making.forgery_few_by hT.kem f g₁ g₂ (lift_paced p))).2
  have h₃ := hits_small f.1.1 (lift_paced p) (Sealed.OnBytes.mono_relayed n d h (4 * M)) (relay_gains relay_counts g₁ g₂ (lift_paced p)).1
  exact h₁.trans ((add_le_add h₂ h₃).trans_eq (add_assoc ..).symm)
theorem secret : Secret := fun G T K r n M S U V pre A hT f a p s => by
  intro m c B
  have h₁ := found_le r hT p s
  have h₂ := Making.secret_few (T := T) pre hT.kem f (lift_calls a) (lift_paced p)
  have h₃ := counted_small (T := T) (K := K) f.1.1 a p
  have : (2 : ℝ) / 2 ^ 1900 = 1 / 2 ^ 1900 + 1 / 2 ^ 1900 := by ring
  linarith
theorem secretQuantum : SecretQuantum := fun G T K r n d h M S U V pre A hT f a p s => by
  intro m N v c B
  have g₁ := (lift_gains (T := T) (K := K) p.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)
  have g₂ := (lift_gains (T := T) (K := K) p.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a)
  have h₂ := (Real.sqrt_le_iff.1 (Making.secret_few_by pre hT.kem f g₁ g₂ (lift_paced p))).2
  have h₃ := hits_small f.1.1 (lift_paced p) (Sealed.OnBytes.mono_relayed n d h (4 * M)) (relay_gains relay_counts g₁ g₂ (lift_paced p)).1
  exact (found_le r hT p s).trans ((add_le_add h₂ h₃).trans_eq (add_assoc ..).symm)
theorem atSize : AtSize := fun wide R hR => by
  have fits : Suffices (sized R) (2 ^ 64 - 1) (2 ^ 59 - 1) (2 ^ 128 + 4 * 2 ^ 72) (2 ^ 72 + 25) :=
    ⟨⟨sized_ok, by norm_num [sized], by norm_num [sized], by norm_num [sized]⟩, ⟨hR, by norm_num [sized], by norm_num [sized], by norm_num [Sealed.OnBytes.Keys.moves]⟩,
      by norm_num [own, sized]⟩
  refine ⟨fits, (Fresh.atSize wide R hR).2.1,
    fun T K r A Y Z hT fail spread a p s => ?_⟩
  intro B hY hZ
  refine (unforgeable _ T K r _ _ R _ _ A hT fits a p s).trans ?_
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have R1 : (R : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
  have n : (sized R).n = 25 := rfl
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ 72 + (sized R).n = m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ 128 + 4 * 2 ^ 72 = q := ⟨_, rfl⟩
  rw [hm, hq]
  have fp : fixedPoint (q + own (sized R) m) (moves m) ≤ 1 / 2 ^ 383 := by
    rw [← hm, ← hq]; norm_num [fixedPoint, own, n, Sealed.OnBytes.Keys.moves]
  have e : (2 : ℝ) ^ 8 * 2 ^ 23 * 25 * (2 * (1 / 2 ^ 174) + 3 * secrets (sized R) m * (1 / 2 ^ 255)) ≤ 1 / 2 ^ 131 := by rw [← hm]; norm_num [secrets, n]
  have t : ((sized R).maxRuns : ℝ) / 2 ^ 329 + MoulinMajority.collision (q + own (sized R) m) (moves m) + checkError (sized R) +
      RealKem.addedTerm' (.counted q) (sized R) (own (sized R) m) m + (Gains.counted q).collide 1 (own (sized R) m) (1 / 2 ^ 512) + 2 / 2 ^ 1900 + 1 / 2 ^ 131 ≤ 1 / 2 ^ 94 := by
    rw [← hm, ← hq]
    unfold MoulinMajority.collision checkError RealKem.addedTerm' addedTerm own secrets Sealed.OnBytes.Keys.moves
    dsimp only [Gains.counted, sized]
    norm_num
  clear hm hq fits a p s
  have u : ∑ κ ∈ range R, (1.07 * (World.rom.nma65 true (forgerLate _ κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint (q + own (sized R) m) (moves m)) ^ (511 / 512 : ℝ) +
      1 / 2 ^ 133) ≤ R * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) := by
    refine (sum_le_card_nsmul _ _ _ fun κ mκ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    have y := hY κ (mem_range.1 mκ)
    have y0 : 0 ≤ World.rom.nma65 true (forgerLate _ κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint (q + own (sized R) m) (moves m) :=
      add_nonneg ENNReal.toReal_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_two))) (pow_nonneg zero_le_two _))
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow y0 (add_le_add y fp) (by norm_num)) (by norm_num)) le_rfl
  have k : RealKem.kemTerm K T.wire (few (2 ^ 64 - 1) (2 ^ 59 - 1) forgedHere) m R B ≤ 2 * Z + 1 / 2 ^ 131 := by
    have z₀ := hZ false; have z₁ := hZ true
    have : ((2 ^ 8 * R : ℕ) : ℝ) * (sized R).n * (2 * K.fail + 3 * secrets (sized R) m * RealKem.spread K) ≤
        2 ^ 8 * 2 ^ 23 * 25 * (2 * (1 / 2 ^ 174) + 3 * secrets (sized R) m * (1 / 2 ^ 255)) := by
      have := RealKem.fail_nonneg K; have := RealKem.spread_ge K
      have c : ((2 ^ 8 * R : ℕ) : ℝ) * (sized R).n ≤ 2 ^ 8 * 2 ^ 23 * 25 := by rw [n]; push_cast; linarith
      have s0 : (0 : ℝ) ≤ 3 * secrets (sized R) m := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      exact mul_le_mul c (add_le_add (by linarith) (mul_le_mul_of_nonneg_left spread s0)) (add_nonneg (by linarith) (mul_nonneg s0 this)) (by norm_num)
    exact (add_le_add (add_le_add z₀ z₁) (this.trans e)).trans_eq (by ring)
  have w : (R : ℝ) / 2 ^ 146 ≤ R * (1 / 2 ^ 133) := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) R0
  have e' : (1 : ℝ) / 2 ^ 132 = 1 / 2 ^ 133 + 1 / 2 ^ 133 := by norm_num
  unfold loss
  show _ + ∑ κ ∈ range R, _ + _ + (_ + (R : ℝ) / _) + _ + _ + _ + _ ≤ _
  rw [e', ← add_assoc (1.07 * _), mul_add (R : ℝ) _ (1 / 2 ^ 133)]
  linarith
end Refine.MoulinSealedBound.Keys.Starts
