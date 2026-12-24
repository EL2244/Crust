import MoulinMajority.Live.Thief.Statement
import MoulinMajority.Live.Hints.Main
import MoulinMajority.Live.Proof.PastMet
/-! # The thief's signer, and the key that the shares give -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Live.Thief
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {t : Task G} {rho : Common.Rho} {A : Mat} {k : Pair} {m : Bytes} {δ : ℝ≥0∞}

attribute [local irreducible] digest pickOffset in
theorem calls_attempt : Law.Calls (fun _ => true) (attempt t rho A k m) 34 := by
  unfold attempt
  exact Hop.calls_add (n := 0) (m := 34) (calls_sample _) fun _ => Hop.calls_add (n := 0) (m := 34) (calls_sample _) fun _ =>
    Hop.calls_add (n := 2) (m := 32) (Chain.calls_digest calls_hash ..) fun _ =>
      Hop.calls_add (n := 32) (m := 0) (Chain.calls_steer calls_hash ..) fun _ => trivial
theorem lazy_sample {β : Type} (p : PMF β) (f : β → X Bool) (T : Tab Ora.Ans) :
    lazy Ora.law (sample p >>= f) T true = Common.mean p fun b => lazy Ora.law (f b) T true := PMF.bind_apply ..
theorem none_bind {β γ : Type} (p : X β) (f : β → X (Option γ)) : Option.isNone <$> (p >>= f) = p >>= fun b => Option.isNone <$> f b :=
  Law.bind_assoc ..
section
variable {β : Type} {p : X (Option β)} {c : ℕ}
theorem calls_retry (h : Law.Calls (fun _ => true) p c) : ∀ N, Law.Calls (fun _ => true) (retry p N) (c * N)
  | 0 => trivial
  | N + 1 => by
    rw [retry, Nat.mul_succ, Nat.add_comm]
    refine Hop.calls_add h fun σ => ?_
    split_ifs
    exacts [trivial, calls_retry h N]
theorem retry_fails (h : Law.Calls (fun _ => true) p c) {B : ℕ} {u : ℝ≥0∞}
    (one : ∀ T : Tab Ora.Ans, T.size ≤ B → lazy Ora.law (Option.isNone <$> p) T true ≤ u) :
    ∀ N (T : Tab Ora.Ans) (Q : ℕ), T.size ≤ Q → Q + c * N ≤ B → lazy Ora.law (Option.isNone <$> retry p N) T true ≤ u ^ N
  | 0, _, _, _, _ => by rw [pow_zero]; exact PMF.coe_le_one ..
  | N + 1, T, Q, hT, hB => by
    have o := one T (hT.trans (by exact_mod_cast le_trans (Nat.le_add_right ..) hB))
    rw [Common.map_eq_bind, lazy_bind, PMF.bind_apply] at o
    rw [retry, none_bind, lazy_bind, PMF.bind_apply, pow_succ']
    refine le_trans ?_ (mul_le_mul_left o _)
    rw [← ENNReal.tsum_mul_right]
    refine (mean_mono (g' := fun r => lazy Ora.law (pure (Option.isNone r.1) : X Bool) r.2 true * u ^ N) _ fun r hr => ?_).trans
      (le_of_eq (tsum_congr fun r => (mul_assoc ..).symm))
    rcases e : r.1 with _ | σ
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.isNone_none, lazy_pure, PMF.pure_apply, if_true, one_mul]
      exact retry_fails h one N r.2 (Q + c) (size_add hT (size_calls Ora.law h T r hr)) (by rw [Nat.mul_succ] at hB; omega)
    · simp [lazy_pure]
theorem retry_from (g : Oracles) {y} : ∀ N, some y ∈ (fixed g (retry p N)).support → some y ∈ (fixed g p).support
  | 0, h => by cases (PMF.mem_support_pure_iff ..).1 h
  | N + 1, h => by
    rw [retry, fixed_bind] at h
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    split_ifs at h
    · cases (PMF.mem_support_pure_iff ..).1 h; exact hy
    · exact retry_from g N h
end
theorem calls_sign (N) : Law.Calls (fun _ => true) (sign t rho A k m N) (34 * N) := calls_retry calls_attempt N
theorem none_iff (q : Option Pick) (P : Pick → Prop) (f : Pick → Sig) :
    ((q.filter fun p => P p).map f).isNone = !decide (∃ p ∈ q, P p) := by
  cases q with
  | none => simp
  | some p => by_cases h : P p <;> simp [Option.filter, h]
attribute [local irreducible] digest pickOffset in
theorem attempt_fails (ok : (⟨t, 0, 0, 0, 0⟩ : Past G).Ok) (range : InRange k) (pass : Passes Class.c32.row k) (fit : Fit δ A k)
    {T : Tab Ora.Ans} {Q : ℕ} (hT : T.size ≤ Q) : lazy Ora.law (Option.isNone <$> attempt t rho A k m) T true ≤ δ + oldPoints (Q + 2) := by
  refine le_trans (le_of_eq ?_) (past_step ok range pass fit rho 0 ⟨rho, A, high (image A k)⟩ m hT)
  unfold attempt
  rw [none_bind, lazy_sample]
  refine mean_congr _ fun z _ => ?_
  rw [none_bind, lazy_sample]
  refine mean_congr _ fun e _ => ?_
  dsimp only
  rw [none_bind]
  refine congrArg (fun f => lazy Ora.law (digest hash _ m >>= f) T true) (funext fun mu => ?_)
  rw [none_bind]
  refine congrArg _ (funext fun q => congrArg Prog.ret ?_)
  convert none_iff q _ _
theorem old_mono {Q Q' : ℕ} (h : Q ≤ Q') : oldPoints Q ≤ oldPoints Q' := by unfold oldPoints; gcongr
theorem sign_fails (ok : (⟨t, 0, 0, 0, 0⟩ : Past G).Ok) (range : InRange k) (pass : Passes Class.c32.row k) (fit : Fit δ A k) (B N : ℕ)
    (T : Tab Ora.Ans) (Q : ℕ) (hT : T.size ≤ Q) (hB : Q + 34 * N + 2 ≤ B) :
    lazy Ora.law (Option.isNone <$> sign t rho A k m N) T true ≤ (δ + oldPoints B) ^ N :=
  retry_fails calls_attempt (B := Q + 34 * N) (fun _ h => (attempt_fails ok range pass fit h).trans (add_le_add le_rfl (old_mono hB))) N T Q hT le_rfl
attribute [local irreducible] digest pickOffset in
theorem attempt_valid (g : Oracles) {σ} (h : some σ ∈ (fixed g (attempt t rho A k m)).support) :
    Correct.Accepted g ⟨rho, A, high (image A k)⟩ m σ := by
  simp only [attempt, fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at h
  obtain ⟨z, -, e, -, mu, hm, q, hq, h⟩ := h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h.symm
  obtain ⟨rfl, good⟩ := Option.filter_eq_some_iff.1 hp
  refine Correct.honest g Class.c32.row rho A k m _ p ?_ (of_decide_eq_true good).2
  rw [Correct.Picked, fixed_bind, Opens.pure_of (Opens.still_digest _ _) hm, PMF.pure_bind]
  exact Opens.pure_of (Opens.still_pick ..) hq
theorem sign_valid (g : Oracles) {σ} (N) (h : some σ ∈ (fixed g (sign t rho A k m N)).support) : Correct.Accepted g ⟨rho, A, high (image A k)⟩ m σ :=
  attempt_valid g (retry_from g N h)

variable {s : State G} {key : KeyInfo} {R : Finset (Party G)}
/-- Each party has one share under a record. -/
def Single (s : State G) : Prop := ∀ j key y y', (j, key, y) ∈ s.stored → (j, key, y') ∈ s.stored → y = y'
theorem through_read (hG : G.Ok) (one : Single s) (more : OneMore G key.committee R) (h : s.Consistent A key k) :
    through G.point R (read R key s) 0 = keyAndGram (G.params key.committee).row k := by
  obtain ⟨-, -, -, c, c0, hc⟩ := h
  have e : through G.point R (read R key s) 0 = through G.point R (fun j => curve (G.f key.committee) c (G.point j)) 0 :=
    sum_congr rfl fun j hj => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hc j (more.1 hj), by simp⟩ :
        (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
      obtain ⟨rfl, rfl⟩ : y.1 = j ∧ y.2.1 = key := by simpa using List.find?_some hy
      rw [read, if_pos hj, hy, Option.elim, one _ _ _ _ (List.mem_of_find?_eq_some hy) (hc _ (more.1 hj))]
  rw [through_curve ((hG.2 key.committee).1.injOn.mono fun a ha => (mem_sdiff.1 (more.1 ha)).1) (fun a _ => (hG.1 a).2) more.2.ge] at e
  rw [e, ← c0]; simp [curve, sum_range_succ']
theorem key_read (hG : G.Ok) (one : Single s) (more : OneMore G key.committee R) (h : s.Consistent A key k) : keyFrom R (read R key s) = k :=
  centredP_eq (x := fun i => (through G.point R (read R key s) 0 i).1) (fun n hn => by rw [through_read hG one more h, plain_P _ k hn])
    fun n => (flat_small h.1 n).trans (by norm_num)
theorem at_place (more : OneMore G key.committee R) (h : s.Consistent A key k) : ∃ j y, s.stored[place key s]? = some (j, key, y) := by
  obtain ⟨-, -, -, c, -, hc⟩ := h
  obtain ⟨j, hj⟩ := card_pos.1 (more.2 ▸ Nat.succ_pos _ : 0 < #R)
  have lt : place key s < s.stored.length := List.findIdx_lt_length_of_exists ⟨_, hc j (more.1 hj), by simp⟩
  have := List.findIdx_getElem (w := lt)
  exact ⟨_, _, (List.getElem?_eq_getElem lt).trans (congrArg some (Prod.ext rfl (Prod.ext (of_decide_eq_true this) rfl)))⟩
theorem new_message : ∀ y ∈ s.sessions, y.2.2.1 ≠ newMessage s := fun y hy e => by
  have := List.single_le_sum (l := s.sessions.map (·.2.2.1.length)) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
  rw [e, newMessage, List.length_replicate] at this
  omega
end MoulinMajority.Live.Thief
