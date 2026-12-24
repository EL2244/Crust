import Ml87.Glaze.Game.Proof.Honest.PathStill
import Ml87.Glaze.Game.Proof.Honest.Positive
import Ml87.Glaze.Game.Proof.Honest.Hints
import Ml87.Glaze.Game.Witness.Fits
-- A copy of `Glaze.Game.Proof.Honest.Path` at the constants of ML-DSA-87.
/-! # The honest run signs with a positive chance -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly MeasureTheory Classical JointTest Real Prem
open Finset hiding image
namespace Path
variable {Γ : Setting} {Qa Qs : ℕ} {J : Job Γ} {ι α β Z : Type} {V : Z → Type}

theorem mem_indep [Fintype ι] {p : ι → PMF α} {x : ι → α} (h : ∀ i, x i ∈ (p i).support) : x ∈ (indep p).support := by
  rw [PMF.mem_support_iff, indep_apply]
  exact prod_ne_zero_iff.2 fun i _ => h i
theorem mem_fixed_seq {g : (z : Z) → V z} {p : Prog Z V α} {f : α → Prog Z V β} {b : β} (a : α) (ha : a ∈ (fixed g p).support)
    (hb : b ∈ (fixed g (f a)).support) : b ∈ (fixed g (p >>= f)).support :=
  fixed_seq g p f ▸ (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hb⟩
theorem mem_fixed_sample {g : (z : Z) → V z} {p : PMF α} {f : α → Prog Z V β} {b : β} (a : α) (ha : a ∈ p.support)
    (hb : b ∈ (fixed g (f a)).support) : b ∈ (fixed g (sample p >>= f)).support := (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hb⟩
theorem mem_fixed_pure {g : (z : Z) → V z} {a b : α} (h : a = b) : b ∈ (fixed g (pure a : Prog Z V α)).support :=
  (PMF.mem_support_pure_iff ..).2 h.symm
theorem mem_fixed_each {g : (z : Z) → V z} : ∀ {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α},
    (∀ j, a j ∈ (fixed g (f j)).support) → a ∈ (fixed g (each n f)).support
  | 0, _, _, _ => (PMF.mem_support_pure_iff ..).2 (Subsingleton.elim ..)
  | _ + 1, _, a, h => mem_fixed_seq _ (h 0) <| mem_fixed_seq _ (mem_fixed_each fun j => h j.succ) <|
    (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail a).symm
theorem findSome_const {n : ℕ} (hn : 0 < n) {a : α} {f : α → Option β} {b : β} (h : f a = some b) :
    (List.ofFn fun _ : Fin n => a).findSome? f = some b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [List.ofFn_succ, List.findSome?_cons, h]

/-- Each first part of a nonce goes with each vector of cells. -/
theorem exists_nonce (A : Mat) (v : Common.Vec 7 ℤ) (x : Pad 11) :
    ∃ y : Pair, y.1 = v ∧ (∀ i, image A y i ≠ -1) ∧ cells (image A y) = x := by
  let t : Common.Vec 8 Fq := fun i => (4092 * (x i).val : ℕ)
  have e : image A (v, centred (t - A.app (modq v))) = t := by rw [image, modq_centred, add_sub_cancel]
  have lt (i) : (x i).val < 2048 := (x i).val_lt
  have val (i) : (t i).val = 4092 * (x i).val := ZMod.val_cast_of_lt (by have := lt i; unfold q; omega)
  refine ⟨(v, centred (t - A.app (modq v))), rfl, ?_⟩
  rw [e]
  refine ⟨fun i z => ?_, funext fun i => ?_⟩
  · have a := val i
    have b : (-1 : Fq).val = 8380416 := by decide +kernel
    have := lt i
    rw [z, b] at a
    omega
  · rw [cells, val, Nat.mul_div_cancel_left _ (by norm_num), ZMod.natCast_zmod_val]

/-- One attempt can give a signature, where `H` has one value with an admissible challenge. -/
theorem trial_mem {S : Finset (Party Γ.ρ)} (h : Γ.row #S ∈ rows) (hS : #S = (Γ.row #S).T') {k : Public}
    (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {d : Deal Γ.ρ} {o : Out} (fit : Fit (sampleInBall o))
    (pass : ∀ i ∈ S, ((Γ.row #S).checked (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i))).Passes 60 54.9 0.0159925)
    (can : ∀ i ∈ S, Possible (Γ.row #S) Γ.R (Γ.Δ.shape #S (Γ.Δ.rest d S i)) (sampleInBall o))
    {g : (z : Bytes ⊕ Ora Γ) → Hashes Γ z} (hg : ∀ x, g (.inl x) = o) :
    ∃ σ, ∀ mu, (True, some (some σ)) ∈ (fixed g (plainAttempt S k d mu)).support := by
  obtain ⟨v, x, hx, some⟩ := exists_hints (Γ.rules #S) k even (take 64 o) (sampleInBall o)
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 some
  obtain ⟨y, y1, y2, y3⟩ := exists_nonce k.1.2 (v - scale (sampleInBall o) d.secret.1) x
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (show 0 < #S from (rowFacts h).t.1.trans_eq hS.symm)
  have zero : image k.1.2 0 = 0 := by simp [image, modq_zero, app_zero]
  let Y : S → Pair := Pi.single ⟨i₀, hi₀⟩ y
  have tw (l) : ∃ w ∈ Γ.R.twist.support, l ∈ S →
      ∃ j, source w j (fine (Γ.row #S) (Γ.Δ.shape #S (Γ.Δ.rest d S l)) w (sampleInBall o) j) ≠ 0 := by
    by_cases m : l ∈ S
    · exact (can l m).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact Γ.R.twist.support_nonempty.imp fun w p => ⟨p, fun c => (m c).elim⟩
  choose ω hω pos using tw
  have draws (i : S) : ∃ p ∈ (listed (Γ.Δ.shape #S (Γ.Δ.rest d S i))).support,
      ∃ r ∈ (committed (Γ.row #S) k.1.2 (Γ.Δ.rest d S i) p (ω i)).support,
      ∃ n ∈ (scored (Γ.row #S) (Γ.Δ.rest d S i) p.1.κ r.1.2 (sampleInBall o)).support,
        Mild (Γ.row #S) n ∧ p.1.Proves (Γ.row #S) (ω i) (sampleInBall o) r.1.1 n ∧ r.2 = Y i := by
    obtain ⟨j, p⟩ := pos i i.2
    obtain ⟨_, m, f⟩ := mem_drawn (signer h even (pass i i.2) fit).honest p (y := Y i) fun t => by
      by_cases e : i = ⟨i₀, hi₀⟩
      · rw [e]; simpa only [Y, Pi.single_eq_same] using y2 t
      · simp only [Y, Pi.single_eq_of_ne e, zero]; exact (by decide : (0 : Fq) ≠ -1)
    obtain ⟨p, hp, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨n, hn, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨p, hp, r, hr, n, hn, f⟩
  choose p hp r hr n hn mild proves nonce using draws
  obtain ⟨E, hE, window⟩ := exists_coin h (∑ i, n i) (by
    rw [Int.cast_sum, ← hS]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) Grid.unit_mem.1.le).trans ?_
    rw [sum_mul]
    exact (sum_le_card_nsmul _ _ _ fun i _ => mild i).trans_eq (by rw [card_univ, Fintype.card_coe, nsmul_eq_mul]))
  have sum : ∑ i, cells (image k.1.2 (r i).2) = x := by
    rw [sum_eq_single ⟨i₀, hi₀⟩ (fun i _ e => ?_) (by simp)] <;> rw [nonce]
    · simpa only [Y, Pi.single_eq_same] using y3
    · simp only [Y, Pi.single_eq_of_ne e, zero]
      exact funext fun t => by simp [cells]
  have first : modq (∑ i, (r i).2.1) + scale (sampleInBall o) (modq d.secret.1) = modq v := by
    simp only [nonce]
    rw [← Prod.fst_sum, sum_pi_single', if_pos (mem_univ _), y1, modq_sub, modq_scale, sub_add_cancel]
  refine ⟨σ, fun mu => ?_⟩
  unfold plainAttempt
  refine mem_fixed_sample p (mem_indep hp) (mem_fixed_sample ω (mem_indep hω) (mem_fixed_sample E hE ?_))
  have pick := (PMF.mem_support_pure_iff ..).2 rfl |> (steered_const g hg fit (Γ.rules #S) k mu hx ▸ ·)
  refine mem_fixed_sample r (mem_indep hr) ?_
  rw [sum]
  refine mem_fixed_seq _ pick ?_
  dsimp only
  refine mem_fixed_sample n (mem_indep hn) (mem_fixed_pure ?_)
  rw [if_pos ((add_zero E.1).symm ▸ window), if_pos proves, first, hσ, eq_true fun i => (proves i).1.1]

/-- A good matrix and a deal that passes give a valid signature with a positive chance, if proofs can hold. -/
theorem signs_at (runs : Runs) (correct : Correct) (h : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) {r : ℝ} (sound : Γ.Δ.Sound r) (fits : J.Fits Qa Qs) (B : 0 < J.B)
    (C : Finset (Party Γ.ρ)) {a : Rho × Mat} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2) {d : Deal Γ.ρ}
    (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) (can : ∀ x c, Fit c → Short (Γ.Δ.shape #J.S x) →
      ((Γ.row #J.S).checked x (Γ.Δ.shape #J.S x)).Passes 60 54.9 0.0159925 → Possible (Γ.row #J.S) Γ.R (Γ.Δ.shape #J.S x) c)
    {P : Public → Prop} (hP : P (a, image a.2 d.secret)) : 0 < J.signs Qa Qs C P := by
  obtain ⟨o, fit⟩ := exists_fit_out
  have ok := sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S fits.1 fits.2.2.2.2
  let g : (z : Bytes ⊕ Ora Γ) → Hashes Γ z := fun | .inl _ => o | .inr z => z.law.support_nonempty.some
  obtain ⟨σ, hσ⟩ := trial_mem (sized _) fits.1 (k := (a, image a.2 d.secret)) even fit (fun i hi => (ok i hi).2)
    (fun i hi => can _ _ fit (ok i hi).1 (ok i hi).2) (g := g) fun _ => rfl
  obtain ⟨mu, hmu⟩ := (fixed g (digest (world Γ).hash (Public.pk (a, image a.2 d.secret)) J.M)).support_nonempty
  refine signs_pos runs correct h sized fits C g (σ := σ) ?_ hP
  unfold Job.plain
  refine mem_fixed_sample a (PMF.mem_support_uniformOfFintype _) (mem_fixed_sample d hd (mem_fixed_seq mu hmu ?_))
  refine mem_fixed_seq (fun _ _ => (True, some (some σ))) (mem_fixed_each fun _ => mem_fixed_each fun _ => hσ mu) (mem_fixed_pure ?_)
  rw [if_pos fun _ _ => trivial, findSome_const B (b := σ) (by rw [findSome_const (b := some σ) (Witness.rows_block _ h).1] <;> rfl)]
theorem exists_even : ∃ A, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A := by
  by_contra none
  have m := goodMatrices
  rw [GoodMatrices, Smoothing.Mostly, mean_congr _ fun A _ => ind_pos fun e => none ⟨A, by rwa [one_div, ← inv_pow] at e⟩,
    mean_const, one_div, ENNReal.one_le_inv] at m
  exact absurd m (not_le.2 (one_lt_pow₀ (by norm_num) (by norm_num)))
end Path
open Game.Path

theorem signsUnder_of (runs : Runs) (correct : Correct) : SignsUnder := fun _ _ C _ fit fail fits B _ even _ hd =>
  signs_at runs correct fit.row fit.sized fit.dealer fits B C even hd (fun _ _ f short p => possible_of_fail (fit.sized _)
    (signer (fit.sized _) even p f).honest.1.2.2.1 (((fit.chances _).fail _ _ short f (room (fit.sized _) p f)).trans (ENNReal.ofReal_le_ofReal fail))) rfl
theorem signsPrinted_of (runs : Runs) (correct : Correct) (fig : ∀ ρ ∈ rows, ∃ Z tail long, Chances ρ .spec Z tail (1 / 2) long) :
    SignsPrinted := fun Γ _ _ C J _ row sized spec sound fits B _ even _ hd =>
  let ⟨_, _, _, h⟩ := fig _ (sized #J.S)
  signs_at runs correct row sized sound fits B C even hd (fun _ _ f short p => possible_of_fail (sized _)
    (signer (sized _) even p f).honest.1.2.2.1 (spec ▸ h.fail _ _ short f (room (sized _) p f))) rfl
theorem signs_of (runs : Runs) (correct : Correct) : Signs := fun ρ h L => by
  obtain ⟨r, sound⟩ := Witness.dealer_sound (ρ := ρ) L (fun _ => ρ.size) fun _ => h
  obtain ⟨A, even⟩ := exists_even
  obtain ⟨d, hd⟩ := (given (deal ρ) (Witness.dealer ρ L).pass).support_nonempty
  exact ⟨Witness.still, _, r, rfl, fun _ => rfl, sound, fun _ Qa Qs C J fits B => signs_at runs correct h (fun _ => h) sound fits B C (a := (0, A)) even hd
    (fun _ _ f _ p => possible_still h f (room h p f)) trivial⟩

end Glaze.Game
