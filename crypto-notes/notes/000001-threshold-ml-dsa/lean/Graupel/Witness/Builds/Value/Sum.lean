import Graupel.Witness.Builds.Value.Twin
open Graupel.Proof
/-! # Graupel: what the two signers send in step W2, and what the sum shows -/
noncomputable section
namespace Graupel.Builds.Value
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F F' : Primitives E} {g : (z : Oracle) → z.Ans} {msg : Bytes} {κ : Keys} {a₀ : Fin (2 - 1) → RQ}
  {K : Party × Party → Key}

/-! ## Shares and pads -/
theorem weights : lagrange pair.signers 0 = 2 ∧ lagrange pair.signers 1 = -1 := by
  have zero : pair.signers.erase 0 = {1} := by decide
  have one : pair.signers.erase 1 = {0} := by decide
  have inverse : Ring.inverse (-1 : ZQ) = -1 := by simpa using Ring.inverse_unit (-1 : ZQˣ)
  rw [lagrange, lagrange, zero, one, prod_singleton, prod_singleton]
  norm_num [inverse]
theorem twice (x : RQ) : (2 : ZQ) • x = 2 * x := (two_smul ZQ x).trans (two_mul x).symm
theorem share_eq (i : Party) : (dealt F 2 4 κ a₀ K i).share = ringElement κ.ok + ((i.val + 1 : ℕ) : ZQ) • a₀ 0 := by
  simp [dealt]
theorem key_eq : 2 * (dealt F 2 4 κ a₀ K 0).share - (dealt F 2 4 κ a₀ K 1).share = ringElement κ.ok := by
  rw [share_eq, share_eq]
  norm_num [twice]
  ring
theorem one_half : (2 : ZQ) * ((Q + 1) / 2 : ℕ) = 1 := by
  have : 2 * ((Q + 1) / 2) = Q + 1 := by have := q_odd; omega
  rw [show (2 : ZQ) = (2 : ℕ) from rfl, ← Nat.cast_mul, this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
variable (F) in
/-- The hash that names the pad and the noise of party p on v. -/
def named (p : Secrets) (a : Attempt) (k : Kept E × Pick) : Digest :=
  F.hash (.ciphertext (E.valueAt p.id p.table k.1.block a.position k.2.2))
variable (F) in
/-- The share of v before its pad. -/
def bare (p : Secrets) (view : Digest) (a : Attempt) (k : Kept E × Pick) : ValueShare :=
  smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare p pair.signers (E.valueAt p.id p.table k.1.block a.position k.2.2)) 0)
    (coin F p k.1.string .valueNoise ⟨view, a, named F p a k⟩ 0)
theorem sent_sum (view a k₀ k₁) : let p := dealt F 2 4 κ a₀ K
    valueOf F' (p 0) pair.signers view a k₀ + valueOf F' (p 1) pair.signers view a k₁ =
      bare F' (p 0) view a k₀ + bare F' (p 1) view a k₁ + (F'.prf (K (0, 1)) (.pad 0 1 .value ⟨view, a, named F' (p 0) a k₀⟩) -
        F'.prf (K (0, 1)) (.pad 0 1 .value ⟨view, a, named F' (p 1) a k₁⟩)) := by
  intro p
  have one : pair.signers.erase 0 = {1} := by decide
  have zero : pair.signers.erase 1 = {0} := by decide
  have pad₀ (x) : padValue F' (p 0) pair.signers .value x = F'.prf (K (0, 1)) (.pad 0 1 .value x) := by
    unfold padValue
    rw [show (p 0).id = 0 from rfl, one]
    dsimp only
    rw [sum_eq_single 1 (fun j _ ne => by simp [ne]) (by simp), if_pos (by decide), if_pos (mem_singleton_self _)]
    rfl
  have pad₁ (x) : padValue F' (p 1) pair.signers .value x = -F'.prf (K (0, 1)) (.pad 0 1 .value x) := by
    unfold padValue
    rw [show (p 1).id = 1 from rfl, zero]
    dsimp only
    rw [sum_eq_single 0 (fun j _ ne => by simp [ne]) (by simp), if_neg (by decide), if_pos (mem_singleton_self _)]
    rfl
  rw [sub_eq_add_neg, ← pad₀, ← pad₁, add_add_add_comm]
  rfl
/-- If the pads cancel, the reading is the value of the form at ok, for all noise. -/
theorem reading_eq (apart : Apart E) (right : E.Right κ) (short : ∀ i, |κ.ok i| ≤ 1) {α} (passes : E.passes (E.eval κ.table α))
    {k₀ k₁ : Kept E} (b₀ : k₀.block = E.eval κ.table α) (b₁ : k₁.block = E.eval κ.table α) {c : Pick} (good : GoodChallenge c.2)
    (view a) : let p := dealt F 2 4 κ a₀ K
    reading (p 3).share c.2 (bare F' (p 0) view a (k₀, c) + bare F' (p 1) view a (k₁, c)) = form c.2 (ringElement κ.ok) := by
  intro p
  obtain ⟨e, small, aim⟩ := holds_at (right.test α a.position c.2 0 passes good).1 (by
    have := Up.Sums.Wit.small_le (x := -101.49) 102 (by norm_num)
    have := one_div_le_one_div_of_le (by positivity) big
    linarith) (by positivity)
  have less {x : ℝ} (h : x ≤ -51) : (2 : ℝ) ^ x ≤ 1 / 2 ^ 51 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, show (51 : ℝ) = (51 : ℕ) by norm_num, Real.rpow_natCast, one_div])
  rw [form_eq (good_short good) short]
  unfold bare
  rw [show (p 0).id = 0 from rfl, show (p 1).id = 1 from rfl, show (p 0).table = κ.table from rfl,
    show (p 1).table = κ.table from rfl, b₀, b₁, apart]
  generalize E.valueAt 0 κ.table (E.eval κ.table α) a.position c.2 = ct at aim
  refine half_eq (X := -coefficients (challengeElement c.2 * (p 1).share) 0) (e := e) (Eq.mpr (congrArg (EqModOne · _) ?_) aim) ?_ ?_
    ((scale_short (good_short good) short 0).trans (by norm_num))
  · have least : IsLeast (pair.signers : Set Party) 0 := ⟨first, fun _ _ => Fin.zero_le _⟩
    have next : ¬ IsLeast (pair.signers : Set Party) 1 := fun u => absurd (u.2 first) (by decide)
    rw [sub_neg_eq_add, ← Pi.add_apply, ← Pi.add_apply, ← map_add, ← map_add, phase, ← key_eq (F := F) (a₀ := a₀) (K := K)]
    refine congrArg (coefficients · 0) ?_
    simp only [phaseShare, show (p 0).id = 0 from rfl, show (p 1).id = 1 from rfl, if_pos least, if_neg next, weights.1, weights.2,
      Prod.snd_add, twice, show ∀ x : RQ, (-1 : ZQ) • x = -x from fun x => neg_one_smul ZQ x, p]
    ring
  · have := less (x := -101.49) (by norm_num)
    have := less (x := -118.55) (by norm_num)
    have : (0 : ℝ) ≤ 1 / Q := by positivity
    linarith
  · have value : coefficients (challengeElement c.2 * ringElement κ.ok) 0 = (scale (n := 60) c.2 κ.ok 0 : ℤ) := by
      rw [Actual.turn_red, Actual.coef_red]
    rw [mul_add, ← mul_assoc, one_half, ← value]
    simp only [p, share_eq, mul_add, mul_smul_comm, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
    ring

/-! ## The guess -/
variable {r : Seen} {w : Conf F 2 4} {rid view x k} {share : RQ}
theorem Poised.dealt (h : Poised F g msg (dealtBy F 2 4 κ a₀ K) r w rid view x k) {j} (m : j ∈ pair.signers) :
    (w.state j).secrets = dealt F 2 4 κ a₀ K j := h.secrets j m
theorem Poised.live (h : Poised F g msg (dealtBy F 2 4 κ a₀ K) r w rid view x k) {j} (m : j ∈ pair.signers) (a) :
    liveAt (w.state j) r.2 a = (r.2 a).map (k j a, ·) := by simp only [liveAt, h.run j m, Option.bind_some]
theorem Poised.good (h : Poised F g msg (dealtBy F 2 4 κ a₀ K) r w rid view x k) {a c} (pick : r.2 a = some c) :
    GoodChallenge c.2 := by
  rw [h.picks, chosen, pickOf_eq] at pick
  obtain ⟨⟨_, _, _⟩, e, rfl⟩ := Option.map_eq_some_iff.1 pick
  exact (offsetOf_spec e).1
theorem Poised.guess (h : Poised F g msg (dealtBy F 2 4 κ a₀ K) r w rid view x k) (a) :
    let p := Live.dealt F 2 4 κ a₀ K; let v := F'.hash (.openers view r.1)
    guessAt F' share r w.state a = (r.2 a).map fun c => (c.2, reading share c.2
      (valueOf F' (p 0) pair.signers v a (k 0 a, c) + valueOf F' (p 1) pair.signers v a (k 1 a, c))) := by
  simp only [guessAt, Value.guess, sharesIn, h.live first, h.live second, h.dealt first, h.dealt second, viewAt, h.run 0 first,
    h.run 1 second]
  cases r.2 a <;> rfl
theorem guess_failed {D} (h : Failed g D pair w) : guessAt F' share r w.state = fun _ => none := funext fun a => by
  simp only [guessAt, guess, liveAt, (h.2 0 first).2.1]
  cases r.2 a <;> rfl
variable {y : Point F Seen} {n : ℕ} {s s' : Party → State E}
/-- The attempts that the signers answer do not depend on the PRF in step W2. -/
theorem answered_same (h : After F g msg y) (u : Answered n (guessAt F y.1.2 y.2.1 y.2.2.state) s) :
    Answered n (guessAt F' y.1.2 y.2.1 y.2.2.state) s' := by
  obtain ⟨-, a, K, -, failed | ⟨rid, view, x, k, h⟩⟩ := h
  · rwa [guess_failed failed] at u ⊢
  · simpa only [Answered, h.guess, Option.isSome_map] using u
/-- In the variant, each bit is right. -/
theorem right_of (h : After F g msg y) (apart : Apart E) (ignores : Ignores F') (right : E.Right y.1.1)
    (ended : Ended y.2.1 y.2.2.state s) (u : Answered n (guessAt F' y.1.2 y.2.1 y.2.2.state) s) :
    Right n (guessAt F' y.1.2 y.2.1 y.2.2.state) s := by
  refine ⟨u, fun b z m => ?_⟩
  obtain ⟨short, a, K, e, failed | ⟨rid, view, x, k, h⟩⟩ := h
  · rw [guess_failed failed] at m; cases m
  rw [h.guess] at m
  obtain ⟨c, pick, rfl⟩ := Option.map_eq_some_iff.1 m
  obtain ⟨α, passes, blocks⟩ := h.blocks b
  dsimp only
  rw [(ended 0 first).1, (ended 1 second).1, h.dealt first, h.dealt second, key_eq, sent_sum, e,
    show named F' (dealt F 2 4 y.1.1 a K 1) b (k 1 b, c) = named F' (dealt F 2 4 y.1.1 a K 0) b (k 0 b, c) from ignores .., sub_self,
    add_zero]
  exact reading_eq apart right short passes (blocks 0 first) (blocks 1 second) (h.good pick) ..
/-- After step W2 the signers hold two encryptions of v that differ by a good challenge. -/
theorem Poised.formed (h : Poised F g msg (dealtBy F 2 4 κ a₀ K) r w rid view x k) (apart : Apart E) (ended : Ended r w.state s)
    (a) : ∃ ct : Pick → Ciphertext, formed (s 0) a = (r.2 a).map ct ∧
      formed (s 1) a = (r.2 a).map (fun c => ct c + (0, challengeElement c.2)) ∧ ∀ c,
      named F (Live.dealt F 2 4 κ a₀ K 0) a (k 0 a, c) = F.hash (.ciphertext (ct c)) ∧
      named F (Live.dealt F 2 4 κ a₀ K 1) a (k 1 a, c) = F.hash (.ciphertext (ct c + (0, challengeElement c.2))) := by
  obtain ⟨α, -, blocks⟩ := h.blocks a
  have other (c : Pick) : E.valueAt 1 κ.table (k 1 a).block a.position c.2 =
      E.valueAt 0 κ.table (k 0 a).block a.position c.2 + (0, challengeElement c.2) := by
    rw [blocks 0 first, blocks 1 second, apart]
  refine ⟨fun c => E.valueAt 0 κ.table (k 0 a).block a.position c.2, ?_, ?_, fun c => ⟨rfl, congrArg (F.hash <| .ciphertext ·) (other c)⟩⟩
  · rw [(ended 0 first).2, h.live first, h.dealt first, Option.map_map]; rfl
  · rw [(ended 1 second).2, h.live second, h.dealt second, Option.map_map]
    exact congrArg (Option.map · _) (funext other)
end Graupel.Builds.Value
