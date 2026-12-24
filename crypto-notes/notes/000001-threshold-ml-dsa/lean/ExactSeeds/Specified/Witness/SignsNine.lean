import ExactSeeds.Specified.Witness.SignsTop
import ExactSeeds.Specified.Witness.Wins
import ExactSeeds.Specified.Proof.TopClaims
import ExactSeeds.Joined.Witness.KeySignsRate
/-! # The session among nine holders -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open Shares (Engine)
open Joined.Witness (nine key runs calls flat)
open Prep.Design (program)
open GyreHelped.Links (Key Digest)
open scoped ENNReal

theorem reading_small {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {z l l' m n t β} (sized : Z.Sized z l l' m n t β)
    (M : Mat) : reading Z M z n t ≤ 1 / 2 ^ 127 := by
  obtain ⟨hk, ha, most, hη⟩ := sized.numbers
  obtain ⟨paired, -, cap, reads, refused, fresh, first, sets⟩ := sized.batches M
  obtain ⟨a, b, c, d⟩ := Proof.small_terms (Y := Z.Y M) (N := raw n.batch) (p := n.batch.hashes) paired.digest ha most hη
    (Proof.typed_eq _ ▸ cap) reads refused fresh first sets
  rw [Proof.typed_eq] at b
  have e := sized.runs.2
  have f : (1 : ℝ) / 2 ^ 131 + (1 / 2 ^ 129 + 1 / 2 ^ 200) + 1 / 2 ^ 200 + 1 / 2 ^ 150 + 1 / 2 ^ 129 ≤ 1 / 2 ^ 127 := by norm_num
  exact (add_le_add (add_le_add (add_le_add (add_le_add a b) c) d) e).trans f
theorem even_within {n : ℕ} (h : n ≤ 2 ^ 64) : Within (small 1) (even n) 0 := by
  refine ⟨fun c k => ?_, by simp only [even, large]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl <;> simp only [small, even, large] <;> omega

variable (e : Rho → Mat) (A : Mat) (msg : Bytes)
/-- A session on the first order: 32 attempts, 32 gates, all nine online and five approvers. -/
def session : ((calm e).J A).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := Batches.order (key ∅ four (empty_subset _) A) false 0
  name ν := (ν, some none)
  write _ := (kit ∅ four (empty_subset _) e).write A
  O := univ
  S := {j | j.val < 5}
  msg := msg
theorem session_fits : (session e A msg).Fits ∅ 32 := by
  have all : ((calm e).J A).preparers (session e A msg).y = univ := filter_true_of_mem fun _ _ => mem_univ _
  refine ⟨fun ν => ⟨_, rfl, fun _ _ => rfl, Batches.get_order _ false 0 fun _ => rfl, rfl⟩,
    fun r m _ _ _ => (kit_good ∅ four (empty_subset _) e).read A _ r m, fun _ => rfl, disjoint_empty_right _, ?_,
    ⟨rfl, le_rfl, le_rfl⟩, (by decide : 0 < 32), le_rfl, (by norm_num : 32 ≤ 2 ^ 16), le_rfl⟩
  rw [all]
  exact ⟨Fintype.card_fin 9, Subset.rfl, Fintype.card_fin 9, subset_univ _, (by decide : #({j | j.val < 5} : Finset (Fin 9)) = 5)⟩
theorem calls_le : calls (session e A msg) 4 ≤ 2 ^ 14 := by
  have := Batches.last_eq (key ∅ four (empty_subset _) A) false 0
  change ((program (Batches.order (key ∅ four (empty_subset _) A) false 0)).last + 16 + 32 * (4 + 7)) * (9 + 1) ≤ _
  omega
theorem node_le : (program (session e A msg).y).nodeChance ≤ 1 / 2 ^ 240 := by
  have card : Fintype.card ((calm e).J A).E.Rg ≤ 3 := Joined.Witness.Blocks.card_rings
  unfold SeedEngine.Setting.Program.nodeChance
  refine (sum_le_card_nsmul _ _ (((9 : ℕ) : ℝ≥0∞) * (15 / (q ^ 11 : ℕ))) fun c _ => ?_).trans ?_
  · rw [show ((program (session e A msg).y).blocks c).length = 9 from List.length_replicate]
    gcongr
    exact Batches.least _ c (mem_univ _)
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 card) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_one]
    norm_num
theorem loss_le : (session e A msg).loss (flat (calls (session e A msg) 4)) 32 (q ^ 11) ≤ 1 / 2 ^ 30 := by
  have n := calls_le e A msg
  have sized := (paging_sized ∅ four (empty_subset _) e true (even_within (n.trans (by norm_num)))).batches A
  have h₁ := Joined.Proof.size _ _ ((calm e).J A) 256 (flat (calls (session e A msg) 4)) sized.1 sized.2.1 Subset.rfl
    (Joined.Witness.runs_sized ..) (by
      obtain ⟨a, b, c, d, f⟩ := sized.2.2.1
      exact ⟨le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) a, b, c, d, f⟩)
    (by simp only [flat, Counts.runs, Engine.Counts.calls]; omega) (by simp only [flat]; omega) (by simp only [flat]; omega)
  have h₂ := Joined.Witness.bound_nonneg (runs true ∅ four (empty_subset _)) (flat (calls (session e A msg) 4)).runs (q ^ 11)
  have h₃ : (program (session e A msg).y).nodeChance.toReal ≤ 1 / 2 ^ 240 :=
    (ENNReal.toReal_mono (by finiteness) (node_le e A msg)).trans_eq (by simp)
  have h₄ := mul_le_mul_of_nonneg_left (Joined.Witness.runs_node true ∅ four (empty_subset _)) (Nat.cast_nonneg (α := ℝ) 32)
  have h₅ : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 240 + (32 : ℕ) * (1 / 2 ^ 240) ≤ 1 / 2 ^ 30 := by norm_num
  exact (add_le_add (add_le_add ((le_add_of_nonneg_right h₂).trans h₁.le) h₃) h₄).trans h₅
open Batch in
theorem gives (κ : Prep.Witness.Key) (b : Bool) (hb : b = false) : let G := (Batches.design κ).batch
    (openings G (Batches.request b)).toOuterMeasure
      {o | ¬ ∀ P, ∀ i < made (Batches.request b) P, o.Gives G 0 (Batches.request b) P i} ≤ 7 / 2 ^ 70 := by
  intro G
  have sound : G.Sound := ExactSeeds.Witness.onCodes_sound 4 (by decide : 2 ≤ 3) (by decide) ..
  have h := (ExactSeeds.Proof.roundsOutput 9 G ⟨κ.A, 0, Batches.request b, 0, fun _ _ => none, 0⟩ 32 sound
    (show Names 0 (Batches.request b) 32 by cases b <;> intro k <;> cases k <;> decide) ⟨?_, fun u => ?_⟩).1
  · refine le_trans (MeasureTheory.measure_mono (t := {o : Opened | ¬ o.UpTo G 0 (Batches.request b) 32})
      fun o ho up => ho fun P i hi => up P i (lt_min ?_ hi)) h
    exact hi.trans_le (by cases b <;> cases P <;> decide)
  · refine .inr ⟨(1151, 456), by simp, ?_⟩
    cases b <;> simp [G, Batches.request, Prep.Witness.Full.request]
  · refine .inr ⟨(1112, 50), by simp, ?_⟩
    have e : made (Batches.request b) u.1 = 32 := by rw [hb]; cases u.1 <;> decide
    change 1112 * ((ExactSeeds.Witness.layouts u.1).slots * min 32 (made (Batches.request b) u.1)) + 1000 * 50 ≤
      1000 * (if made (Batches.request b) u.1 = 0 then 0 else
        (1112 * ((ExactSeeds.Witness.layouts u.1).slots * made (Batches.request b) u.1) + 999) / 1000 + 50)
    rw [e, if_neg (by decide), min_self]
    omega
theorem short_le : Setup.short (session e A msg).y 32 ≤ 7 / 2 ^ 70 :=
  Joined.Witness.short_nine true _ _ _ (Joined.Witness.short_of (N := 9) _ _ ⟨rfl, gives (key ∅ four (empty_subset _) A) false rfl⟩) rfl rfl
/-- **A short key that is not odd signs often,** on all known streams and points. -/
theorem delivers (H : Bytes → Out) (rid rho) (s : Pair) (t u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (even : ¬ Odd (S := calm e) H (rid, rho, image (e rho) s) msg) :
    0.132 ≤ Setup.Session.delivers { session e (e rho) msg with table := t, streams := u, key := y } H ∅ (rho, e rho) s := by
  have Y := session_fits e (e rho) msg
  have f := paging_fits ∅ four (empty_subset _) e true
  have rt := Joined.Proof.releases H _ _ _ ∅ (rho, e rho) s { session e (e rho) msg with table := t, streams := u, key := y } 32 _ _ _
    (f.batches _).1 f.runs.1 ⟨Y.parse, Y.read, Y.unpacked, Y.honest, Y.sets, Y.attempts, Y.sizes⟩ h₁ h₂
    (Joined.Witness.sign_keeps H _ _ (Joined.Witness.levels_le true ∅ four (empty_subset _))) (ExactSeeds.Proof.digest_fixedHash ..)
  exact (Joined.Witness.Signing.rate (not_not.1 (not_or.1 even).1) h₁ h₂
    (not_lt.1 fun l => (not_or.1 even).2 ⟨_, ExactSeeds.Proof.digest_fixedHash .., l⟩) ((short_le e _ msg).trans (by norm_num))
    (loss_le e _ msg)).trans rt

/-- What a salt hashes beside its fresh bytes. -/
def beside (A : Mat) (j : Fin 9) : (((kit ∅ four (empty_subset _) e).paging true).Y A).Beside := ((0 : Digest), (0 : Digest), j)
theorem same_read {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (K : Kit S) (A : Mat) (Q Q') :
    ((K.paging true).low A).read Q = ((K.paging true).low A).read Q' := rfl
theorem same_fill {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (K : Kit S) (A : Mat) (Q j r sent x m) (k : (S.J A).X.read Q r x = some m)
    (own : ∀ w, Q.when w = r → Q.owner w = some j → m w = sent w) : (K.paging true).fill A Q j r sent x = x :=
  ExactSeeds.Joined.Specified.Witness.ownFill_same _ _ k (funext fun w => ite_eq_right_iff.2 fun c => (own w c.1 c.2).symm)
open SeedEngine.Setup.Witness in
theorem signs_of (hT : ToTyped) (hA : AsSession) (hC : ToCell) (hM : Makes) (hS : Splits) : Signs := by
  refine ⟨nine true, ⟨rfl, rfl, rfl⟩, fun e => ?_⟩
  have good := kit_good ∅ four (empty_subset _) e
  have fits := paging_fits ∅ four (empty_subset _) e true
  have sizes : (calm e).K.c = 6308 ∧ (calm e).K.g = 630 := ⟨by simp only [suite, Prep.Key.Nine.bare], by simp only [suite, Prep.Key.Nine.bare]⟩
  have wraps := filled_wraps good (p := plan e) (fun _ => rfl) (Joined.Witness.Keygen.no_target _)
  obtain ⟨t, r⟩ := exists_ready (p := plan e) fits.keys.1 rfl (Keygen.flat _ e) (fun _ _ h => by cases h; rfl) (plan_fits e)
    (fun _ _ => rfl) sizes wraps fits.keys.2.1.2.2.1 (by decide)
  refine ⟨_, _, _, _, _, _, instance_met ∅ four (empty_subset _) e true, fun h₁ h₂ h₃ => ?_⟩
  have all : Fintype.card (calm e).E.H = 9 := Fintype.card_fin 9
  let T := ((kit ∅ four (empty_subset _) e).paging true).top.short
  have ok := Serving.under_ok (E := (calm e).E) (K := T) (j₀ := (0 : Fin 9)) (K' := Key) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
    ((by decide : 4 + 2 ≤ 9).trans_eq all.symm) fun _ h => (notMem_empty _ h).elim
  obtain ⟨F, steady⟩ := exists_steady good Unit (plan e).prog t
  have most : (1 + 2 ^ 36) * 2 ^ 14 ≤ 2 ^ 64 := by norm_num
  exact signed_of (Serving.serves (E := (calm e).E) (K := T) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (.refl _)) (F () (0 : Key)) hT hA hC hM hS ok all all
    (τ := ()) trivial injective_id fits r (fun _ _ => steady () (0 : Key)) (fun j => (0, 0, j)) (b := 2 ^ 36) (n := 2 ^ 14)
    (by norm_num : ∑ _ : Fin 2, 2 ^ 35 ≤ 2 ^ 36) ((Nat.mul_le_mul_left _ (plan_calls e)).trans (by norm_num)) (plan_small e) (session e)
    (fun _ _ => rfl) (session_fits e) (beside e) (same_read _)
    (same_fill _) (fun _ => (by norm_num : ∑ _ : Fin 2, 2 ^ 35 ≤ 2 ^ 36))
    (fun H A m pk => (Joined.Witness.sign_calls H pk _ (Joined.Witness.levels_le true ∅ four (empty_subset _))).mono (calls_le e A m)) most
    (reading_small (paging_sized ∅ four (empty_subset _) e true (even_within most))) fun H m rid rho s t u y => delivers e m H rid rho s t u y
end ExactSeeds.Joined.Specified.Witness.Signing
