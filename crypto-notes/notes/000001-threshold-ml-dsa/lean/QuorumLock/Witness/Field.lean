import QuorumLock.Main
import QuorumLock.Witness.Opener
/-! # The hiding game over the field of the design

The field has `q^9` elements. Messages have 48 bytes, salts 16, seeds 32 and payloads 736. The premises are met at 100
parties, and the game is played at four parties, where two honest votes complete a quorum. -/
open Finset
open scoped BigOperators ENNReal Classical
namespace QuorumLock
open Shared.QueryTrees
open Common (Prog)

instance modulus_prime : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

noncomputable instance finField : Fintype (GaloisField 8380417 9) := Fintype.ofFinite _

/-- A committee of `N` parties at the points `1, …, N`, with two slots, `K` multipliers and the corrupt set `C`. -/
@[reducible] noncomputable def committee (N f K : ℕ) (C : Finset (Fin N)) (hN : N < 8380417) : Params where
  F := GaloisField 8380417 9
  finF := finField
  decF := Classical.decEq _
  Slot := Bool
  Party := Fin N
  x i := (((i : ℕ) + 1 : ℕ) : GaloisField 8380417 9)
  x_inj i j h := by
    have := (CharP.natCast_eq_natCast (GaloisField 8380417 9) 8380417).1 h
    have hi := i.2; have hj := j.2
    exact Fin.ext (by unfold Nat.ModEq at this; omega)
  x_ne i h := by
    have := Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff (GaloisField 8380417 9) 8380417 _).1 h)
    have hi := i.2
    omega
  Corrupt := C
  Msg := Fin 384 → Bool
  decMsg := Classical.decEq _
  Salt := Fin 128 → Bool
  decSalt := Classical.decEq _
  Seed := Fin 256 → Bool
  decSeed := Classical.decEq _
  Payload := Fin 5888 → ZMod 2
  decPayload := Classical.decEq _
  K := K
  f := f

section
variable {N f K : ℕ} {C : Finset (Fin N)} {hN : N < 8380417}
theorem committee_N : (committee N f K C hN).N = N := by simp [Params.N]
theorem committee_F : Fintype.card (committee N f K C hN).F = Common.q ^ 9 := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 8380417 9 (by norm_num)
theorem committee_valid (h1 : 3 * f + 1 ≤ N) (h2 : C.card ≤ f) : (committee N f K C hN).Valid :=
  ⟨by rwa [committee_N], h2, by rw [committee_F]; norm_num⟩
theorem committee_loss (h1 : 3 * f + 1 ≤ N) (h2 : C.card ≤ f) (h3 : N ≤ 200) (Q : ℕ) (hQ : Q ≤ 2 ^ 192) :
    loss (committee N f 5 C hN) Q Q ≤ Q / 2 ^ 206 :=
  loss_at_field _ Q (committee_valid h1 h2) committee_F rfl (by simp) (by rwa [committee_N]) hQ
end

/-- One hundred parties, of which 33 are corrupt. -/
@[reducible] noncomputable def hundred : Params := committee 100 33 5 (Finset.Iio 33) (by norm_num)

/-- **The premises hold at 100 parties.** Every adversary with `Q ≤ 2^192` calls of each kind has a gap of at most `Q / 2^206`. -/
theorem hundred_hides (A : Prog (Query hundred) (fun _ => Answer hundred) Prop) (Q : ℕ) (hQ : Q ≤ 2 ^ 192)
    (h1 : A.Calls Query.isHash Q) (h2 : A.Calls Query.isMult Q) :
    |(real hundred).Pr A - (ideal hundred).Pr A| ≤ Q / 2 ^ 206 :=
  (lock_hides _ A Q Q (committee_valid (by norm_num) (by simp)) h1 h2).trans
    (committee_loss (by norm_num) (by simp) (by norm_num) Q hQ)

/-- Four parties, of which the last is corrupt, with `K` multipliers. -/
@[reducible] noncomputable def four (K : ℕ) : Params := committee 4 1 K {3} (by norm_num)

theorem four_D (K : ℕ) : (four K).D = 2 := by simp [Params.D, Params.N, Params.g]
theorem four_valid (K : ℕ) : (four K).Valid := committee_valid (by norm_num) (by simp)
theorem ones_ne_zero (K : ℕ) : (fun _ => 1 : (four K).Payload) ≠ 0 := fun h => one_ne_zero (congrFun h 0)

/-- The adversary that opens a lock from a quorum of rows for one message. -/
noncomputable def quorumOpener : Prog (Query (four 5)) (fun _ => Answer (four 5)) Prop :=
  (claims (opener (P := four 5) false true (fun _ => false) ⟨0, by decide⟩ ⟨1, by decide⟩ (fun _ => 1) 0)).toProg

/-- **A quorum opens the lock in both games, and the leak is needed.** With four calls the adversary reads the payload in
the real and in the ideal game. Against a simulator that never gets a payload it fails, so that simulator misses the
bound. -/
theorem quorum_opens_in_both : quorumOpener.Calls Query.isHash 4 ∧ quorumOpener.Calls Query.isMult 4 ∧
    (real _).Pr quorumOpener = 1 ∧ (ideal _).Pr quorumOpener = 1 ∧ (idealNoLeak _).Pr quorumOpener = 0 ∧
    ¬ |(real _).Pr quorumOpener - (idealNoLeak _).Pr quorumOpener| ≤ loss (four 5) 4 4 := by
  obtain ⟨h1, h2, h3⟩ := open_probs (P := four 5) (four_D 5) (i0 := ⟨0, by decide⟩) (i1 := ⟨1, by decide⟩) (by decide)
    (s := false) (s' := true) (by decide) (fun _ => false) (fun _ => 1) 0 (ones_ne_zero 5)
  have a : (real _).Pr quorumOpener = 1 := by
    unfold Common.Env.Pr quorumOpener; rw [law_real, decided_claims, h1]; rfl
  have b : (idealNoLeak _).Pr quorumOpener = 0 := by
    unfold Common.Env.Pr quorumOpener; rw [law_idealNoLeak, decided_claims, h3]; rfl
  refine ⟨calls_claims _ _ _ ((open_bound ..).of_imp fun q h => .inl ((isHash_iff q).1 h)),
    calls_claims _ _ _ ((open_bound ..).of_imp fun q h => .inr ((isMult_iff q).1 h)), a, ?_, b, ?_⟩
  · unfold Common.Env.Pr quorumOpener; rw [law_ideal, decided_claims, h2]; rfl
  · rw [a, b, not_le]
    exact (committee_loss (by norm_num) (by simp) (by norm_num) 4 (by norm_num)).trans_lt (by norm_num)

/-- The same queries for the game with a dealer, where each slot is dealt with the zero polynomials as the known part. -/
def redeal {P : Params} : Alg (Query P) (Answer P) Bool → Alg (DealtQuery P) (Answer P) Bool
  | .ret b => .ret b
  | .ask (.deal s _) k => .ask (.inr (s, 0)) fun a => redeal (k a)
  | .ask x k => .ask (.inl x) fun a => redeal (k a)

theorem undeal_redeal_opener {P : Params} (s s' : P.Slot) (g : P.Msg) (i0 i1 : P.Honest) (p p' : P.Payload) :
    undeal (redeal (opener s s' g i0 i1 p p')) = opener s s' g i0 i1 p p' := by
  have z : asFunctions (0 : Polys P) = 0 := by funext k a b; simp [asFunctions]
  simp only [opener, redeal, undeal, z]
  congr! 10 with _ _ _ a0 a1
  split <;> rfl

/-- The adversary `quorumOpener` in the game with a dealer. -/
noncomputable def dealtOpener : Prog (DealtQuery (four 5)) (fun _ => Answer (four 5)) Prop :=
  (claims (redeal (opener (P := four 5) false true (fun _ => false) ⟨0, by decide⟩ ⟨1, by decide⟩ (fun _ => 1) 0))).toProg

/-- **A quorum opens the lock in both games with a dealer.** -/
theorem quorum_opens_dealt : (realDealt _).Pr dealtOpener = 1 ∧ (idealDealt _).Pr dealtOpener = 1 := by
  obtain ⟨h1, h2, -⟩ := open_probs (P := four 5) (four_D 5) (i0 := ⟨0, by decide⟩) (i1 := ⟨1, by decide⟩) (by decide)
    (s := false) (s' := true) (by decide) (fun _ => false) (fun _ => 1) 0 (ones_ne_zero 5)
  unfold Common.Env.Pr dealtOpener
  rw [law_realDealt, law_idealDealt, decided_claims, treeDealt_eq (four_valid 5).1 (four_valid 5).2.1,
    undeal_redeal_opener, h1, h2]
  exact ⟨rfl, rfl⟩

/-- The adversary that asks party 0 to lock the message of zeros and party 1 to lock the message `g'`. -/
noncomputable def twoVotes (K : ℕ) (g' : (four K).Msg) : Prog (Query (four K)) (fun _ => Answer (four K)) Prop :=
  (claims (crossOpener (P := four K) false (fun _ => false) g' ⟨0, show 0 ∉ ({3} : Finset (Fin 4)) by decide⟩
    ⟨1, show 1 ∉ ({3} : Finset (Fin 4)) by decide⟩ fun _ => 1)).toProg

/-- For two different messages the adversary meets the premises of `PayloadsHiddenByCount`, for every rule `π`. Together its two
votes reach `D = 2`, and each message has one vote. -/
theorem twoVotes_premises (K : ℕ) : (twoVotes K fun _ => true).Calls Query.isHash 2 ∧
    (twoVotes K fun _ => true).Calls Query.isMult 2 ∧
    ∀ s g, (twoVotes K fun _ => true).Calls (Query.isLock s g) ((four K).D - 1) := by
  refine ⟨calls_claims _ _ _ (cross_bound _ 0 0 2 _ _ _ _ _ _ ?_ ?_ ?_ ?_),
    calls_claims _ _ _ (cross_bound _ 1 1 0 _ _ _ _ _ _ ?_ ?_ ?_ ?_), fun s g => ?_⟩
  any_goals simp [Query.isHash, Query.isMult]
  rw [four_D]
  by_cases e : g = fun _ => false
  · refine calls_claims _ _ _ (cross_bound _ 1 0 0 _ _ _ _ _ _ ?_ ?_ ?_ ?_) <;> simp [Query.isLock, e, funext_iff]
  · refine calls_claims _ _ _ (cross_bound _ 0 1 0 _ _ _ _ _ _ ?_ ?_ ?_ ?_) <;> simp [Query.isLock, Ne.symm e]

/-- **With five multipliers the two rows do not add up.** -/
theorem twoVotes_blind (π : Bool → (four 5).Honest → (four 5).Msg → (four 5).Payload → (four 5).Payload) :
    |(real _).Pr (twoVotes 5 fun _ => true) - (swapped _ π).Pr (twoVotes 5 fun _ => true)| ≤ 4 / 2 ^ 206 := by
  obtain ⟨h1, h2, h3⟩ := twoVotes_premises 5
  refine (payloads_hidden_by_count (four 5) _ π 2 2 (four_valid 5) h1 h2 fun s g => .inr (h3 s g)).trans ?_
  exact (mul_le_mul_of_nonneg_left (committee_loss (by norm_num) (by simp) (by norm_num) 2 (by norm_num))
    zero_le_two).trans (by norm_num)

/-- **Control: with no multipliers the two rows add up.** The same adversary reads the payload, and sees it change. -/
theorem twoVotes_reads_without_multipliers :
    (real _).Pr (twoVotes 0 fun _ => true) = 1 ∧ (swapped _ fun _ _ _ _ => 0).Pr (twoVotes 0 fun _ => true) = 0 :=
  cross_probs (four_D 0) (by decide) _ _ _ _ _ (ones_ne_zero 0).symm fun _ => Subsingleton.elim _ _

/-- **Control: the guarded game can be won with no multipliers.** The guard refuses neither vote, and the adversary sees
the change. -/
theorem guarded_won_without_multipliers :
    (guarded _ (fun _ _ _ _ => 0) false).Pr (twoVotes 0 fun _ => true) = 1 ∧
      (guarded _ (fun _ _ _ _ => 0) true).Pr (twoVotes 0 fun _ => true) = 0 :=
  ⟨(cross_guarded (four_D 0) (by decide) _ (by simp [funext_iff]) _ _ _ fun _ => Subsingleton.elim _ _).trans (if_pos rfl),
    (cross_guarded (four_D 0) (by decide) _ (by simp [funext_iff]) _ _ _ fun _ => Subsingleton.elim _ _).trans
      (if_neg (ones_ne_zero 0).symm)⟩

/-- **Control: the bound on lock requests is needed.** With five multipliers, two votes for one message show the change. -/
theorem twoVotes_reads_at_quorum :
    (real _).Pr (twoVotes 5 fun _ => false) = 1 ∧ (swapped _ fun _ _ _ _ => 0).Pr (twoVotes 5 fun _ => false) = 0 :=
  cross_probs (four_D 5) (by decide) _ _ _ _ _ (ones_ne_zero 5).symm fun _ => rfl

end QuorumLock
