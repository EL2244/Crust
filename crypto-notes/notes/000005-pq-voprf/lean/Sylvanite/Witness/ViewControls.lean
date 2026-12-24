import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Protocol.Client.Session
/-!
The hypotheses of `Suite.ViewHides` hold together in each suite, as do those of exact decryption; its conclusion fails at a point
`x` with `k + x = 0` and for a client whose `w` is fixed.
-/
open ENNReal Matrix
namespace Sylvanite.Witness.View
open Privacy Params Nizk

/-- The key 1 in each block, encrypted without randomness. -/
noncomputable def one (P : Params) : P.PkWit := ⟨0, 0, 0, fun _ => 1⟩
noncomputable def oneKey (P : Params) : P.FullKey := ⟨⟨0, 0, P.tinv • (one P).diag.map P.red⟩, 0⟩

theorem one_encrypts (P : Params) : (one P).Encrypts (oneKey P) := by
  constructor <;> simp [one, oneKey]

theorem one_key (P : Params) : P.tagKey (one P).key 0 = 1 := by
  simp [tagKey, mult, PkWit.key, one, dotProduct, Fin.sum_univ_succ]

theorem short_zero (P : Params) (b : Fin P.e) : Neg.nsq (P.short ((0 : Fin P.e → P.F) b)) ≤ P.Fh2 := by
  have : (Neg.ofCoeff fun _ => 0 : P.Rd) = 0 := map_zero _
  simp [short, this]

theorem one_good {P : Params} {c : Privacy.Consts} (h : P.e + 1 ≤ c.F2) : c.Good (one P) :=
  ⟨by simp [one], by simp [one], by simpa [one] using (Nat.cast_le (α := ℝ)).2 h, fun ω hω => by simp [one]⟩

theorem Pr_mono_zero {α} {p : PMF α} {E : α → Prop} (h : ∀ a ∈ p.support, ¬ E a) : Pr p E = 0 :=
  le_antisymm ((Pr_mono _ (F := fun _ => False) h).trans (Pr_false _).le) zero_le

section
variable {S : Suite} (X : S.cl.Sim) (ck : S.ClientKey) (tag : S.H.Tag) (h : Fin S.P.e → S.P.F)

theorem mem_view {xs z v} (hv : some v ∈ (S.view X ck tag h xs z).support) :
    ∃ c, some c ∈ (S.encCoins h xs).support ∧ v.2.2.2 = z c := by
  obtain ⟨_ | c, hc, e⟩ := (PMF.mem_support_bind_iff ..).1 hv
  · cases (PMF.mem_support_pure_iff ..).1 e
  · obtain ⟨ρ, -, e⟩ := (PMF.mem_support_map_iff ..).1 e
    cases e; exact ⟨c, hc, rfl⟩

theorem mem_coins {xs c} (hc : some c ∈ (S.encCoins h xs).support) :
    c.w ∈ S.Dw.support ∧ ∀ j, S.P.slots c.w j ≠ 0 := by
  obtain ⟨w, hw, e⟩ := (PMF.mem_support_bind_iff ..).1 hc
  split_ifs at e with h0
  · cases (PMF.mem_support_pure_iff ..).1 e
  simp only [bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at e
  obtain ⟨_, -, _, -, _, -, _, -, e⟩ := e
  cases e; exact ⟨hw, by simpa using h0⟩

/-- The dummy view is a restart no more often than a dummy attempt fails. -/
theorem dummy_none {f} (hf : S.DummyFails 0 f) (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) :
    Pr (S.dummyView X ck tag h) (· = none) ≤ f := by
  refine le_trans ?_ (hf ck tag h hh [] le_rfl)
  simp only [Suite.dummyAttempt, Suite.dummyView, Suite.view, Comp.coin_bind, Comp.run_sample, Pr_bind]
  refine ENNReal.tsum_le_tsum fun o => mul_le_mul' le_rfl ?_
  cases o with
  | none => simp [Pr_pure]
  | some c => exact ((Pr_map ..).trans (Pr_eq_zero _ fun _ h => by cases h)).trans_le zero_le

/-- An event that no real view meets and every dummy view meets. -/
theorem apart {p : PMF (Option (S.View X))} {ε f} (E : S.View X → Prop) (hc : Close ε p (S.dummyView X ck tag h))
    (hf : Pr (S.dummyView X ck tag h) (· = none) ≤ f) (hp : ∀ v, some v ∈ p.support → ¬ E v)
    (hd : ∀ v, some v ∈ (S.dummyView X ck tag h).support → E v) : 1 ≤ ε + f := by
  rw [← Pr_add_not (S.dummyView X ck tag h) (· ≠ none)]
  refine add_le_add (((Pr_mono _ (F := fun o => ∃ v, o = some v ∧ E v) fun o ho n => ?_).trans (hc _).2).trans_eq ?_)
    ((Pr_mono' _ fun _ => not_not.1).trans hf)
  · obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 n
    exact ⟨v, rfl, hd v ho⟩
  · rw [le_antisymm ((Pr_mono _ (F := fun _ => False) fun o ho ⟨v, e, h⟩ => hp v (e ▸ ho) h).trans (Pr_false _).le) zero_le,
      zero_add]

end

variable (s : SuiteId) (kid : s.suite.H.Kid) (tag : s.suite.H.Tag)

/-- A key with a witness, a tag value and points that meet the hypotheses. -/
theorem met : ∃ (ck : s.suite.ClientKey) (h : _) (w : s.P.PkWit) (x : s.P.F), w.Encrypts ck.K ∧ s.priv.Good w ∧
    (∀ b, Neg.nsq (s.P.short (h b)) ≤ s.P.Fh2) ∧ x ≠ 0 ∧ s.P.tagKey w.key h + x ≠ 0 :=
  ⟨⟨Classical.arbitrary _, oneKey _⟩, 0, one _, 1, one_encrypts _, one_good (by cases s <;> decide), short_zero _,
    one_ne_zero, by rw [one_key]; cases s <;> decide +kernel⟩

/-- At `x = -k` the slots decrypt to zero, and the two views are at least `1 - dummyRate / 1000` apart, more than 0.82 in each suite. -/
theorem zero_seen (X : s.suite.cl.Sim) {ε}
    (hc : Close ε (s.suite.view X ⟨kid, oneKey _⟩ tag 0 (fun _ => some (-1))
      fun c => s.P.slots fun γ => c.w γ + (one _).K *ᵥ c.β γ) (s.suite.dummyView X ⟨kid, oneKey _⟩ tag 0)) :
    1 ≤ ε + (s.dummyRate : ℕ) / 1000 := by
  have j : s.P.Slot := ⟨0, by cases s <;> decide⟩
  refine apart X _ tag 0 (fun v => v.2.2.2 j ≠ 0) hc (dummy_none X _ tag 0 (s.blind zero_le).2 (short_zero _))
    (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨c, hc, e⟩ := mem_view X _ tag 0 hv
    rw [e, not_not]
    refine (Suite.slots_view hc _ j).trans ?_
    erw [one_key]
    simp [Suite.muOf, div_neg]
  · obtain ⟨c, hc, e⟩ := mem_view X _ tag 0 hv
    exact e ▸ (mem_coins 0 hc).2 j

include kid tag in
/-- Some `w` that clients draw has no slot equal to zero. -/
theorem exists_w : ∃ w ∈ s.suite.Dw.support, ∀ j, s.P.slots w j ≠ 0 := by
  by_contra n
  have X : s.suite.cl.Sim := s.clOk.sim (H := s.C.hashes)
  have := (Pr_true _).ge.trans ((Pr_mono _ fun o ho _ => Option.eq_none_iff_forall_ne_some.2 fun v e => by
    obtain ⟨c, hc, -⟩ := mem_view X _ tag 0 (e ▸ ho)
    exact n ⟨_, mem_coins 0 hc⟩).trans (dummy_none X ⟨kid, oneKey _⟩ tag 0 (s.blind zero_le).2 (short_zero _)))
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul] at this
  have : 1000 ≤ s.dummyRate := by exact_mod_cast this
  revert this; cases s <;> decide

include kid tag in
/-- A client that always uses the same `w` does not meet the notion. -/
theorem fixed_w (X : s.suite.cl.Sim) (w) (hw : ∀ j, s.P.slots w j ≠ 0) {ε}
    (hv : Suite.ViewHides { s.suite with Dw := PMF.pure w } X s.priv.Good ε) : 1 ≤ ε := by
  have j : s.P.Slot := ⟨0, by cases s <;> decide⟩
  have two : (1 : s.P.F) + 1 ≠ 0 := by cases s <;> decide +kernel
  have hc := hv ⟨kid, oneKey _⟩ tag 0 (one _) (fun _ => some 1) (one_encrypts _) (one_good (P := s.P) (by clear * -; cases s <;> decide))
    (short_zero _) fun _ x e => by cases e; exact ⟨one_ne_zero, (one_key s.P).symm ▸ two⟩
  refine (apart (S := { s.suite with Dw := PMF.pure w }) X _ tag 0 (f := 0) (fun v => v.2.2.2 j = s.P.slots w j) hc ?_
    (fun v hv => ?_) fun v hv => ?_).trans_eq (add_zero _)
  · refine (Pr_mono _ (F := fun _ => False) ?_).trans (Pr_false _).le
    rintro _ ho rfl
    obtain ⟨_ | c, hc, e⟩ := (PMF.mem_support_bind_iff ..).1 ho
    · obtain ⟨w', hw', e⟩ := (PMF.mem_support_bind_iff ..).1 hc
      cases (PMF.mem_support_pure_iff ..).1 hw'
      erw [if_neg (not_exists.2 hw)] at e
      simp only [bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at e
      obtain ⟨_, -, _, -, _, -, _, -, e⟩ := e
      cases e
    · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 e
      cases e
  · obtain ⟨c, hc, e⟩ := mem_view (S := { s.suite with Dw := PMF.pure w }) X _ tag 0 hv
    have ew : c.w = w := (PMF.mem_support_pure_iff ..).1 (mem_coins 0 hc).1
    rw [e]
    erw [Suite.slots_view hc _ j, one_key, ew]
    simp only [Suite.muOf, div_one, mul_one]
    exact fun e => hw j (add_eq_left.1 e)
  · obtain ⟨c, hc, e⟩ := mem_view (S := { s.suite with Dw := PMF.pure w }) X _ tag 0 hv
    have ew : c.w = w := (PMF.mem_support_pure_iff ..).1 (mem_coins 0 hc).1
    exact (congrFun e j).trans (congrArg (s.P.slots · j) ew)

theorem coins_none {S : Suite} (h xs) :
    Pr (S.encCoins h xs) (· = none) = Pr (S.encCoins h fun _ => none) (· = none) := by
  simp only [Suite.encCoins, bind, Pr_bind (p := S.Dw)]
  refine tsum_congr fun w => congrArg _ ?_
  split_ifs
  · rfl
  · rw [Pr_mono_zero, Pr_mono_zero] <;> simp +contextual [pure]

include kid tag in
/-- The hypotheses of `Params.decrypt_eq` and of the certificate hold together, for a key that KeyGen keeps and
a request that Blind makes under it. -/
theorem decrypt_met : ∃ c : s.P.KeyCoins, s.key.C.Test c.wit ∧ c.K2 ∧ ∀ A, ∃ e, some e ∈
    (s.suite.encCoins 0 fun _ => some 1).support ∧ e.wit.Short ⟨c.pub A, A⟩ 0 (e.ct ⟨c.pub A, A⟩) := by
  have ⟨c, hc⟩ : ∃ c : s.P.KeyCoins, s.suite.cert c.wit ∧ c.K2 := by
    by_contra n
    have := s.keyRate_le ([], [], []) ⟨by simp, by simp, rfl, by simp⟩
    rw [Pr_mono_zero] at this
    · revert this; cases s <;> simp [SuiteId.keyRate]
    · simp only [Suite.keyAttempt, Comp.run_bind, PMF.mem_support_bind_iff]
      rintro o ⟨a, -, b, -, h⟩
      split at h
      · simp only [Comp.run_bind, PMF.mem_support_bind_iff, Comp.run_pure, PMF.mem_support_pure_iff] at h
        obtain ⟨c, -, h⟩ := h
        erw [if_pos (not_exists.1 n c.1)] at h
        cases (PMF.mem_support_pure_iff ..).1 h; simp
      · cases (PMF.mem_support_pure_iff ..).1 h; simp
  refine ⟨c, hc.1, hc.2, fun A => ?_⟩
  by_contra n
  push Not at n
  have a := Privacy.shortWhp_concrete s.privFits s.privMatches (proofs s.C.hashes s.cl s.key) ⟨c.pub A, A⟩ 0
    (fun _ => some 1) (short_zero _)
  have b : Pr (s.suite.encCoins 0 fun _ => some 1) (· = none) ≤ (s.dummyRate : ℕ) / 1000 := by
    refine (coins_none ..).trans_le (le_trans ?_ (dummy_none (s.clOk.sim (H := s.C.hashes)) ⟨kid, oneKey _⟩ tag 0
      (s.blind zero_le).2 (short_zero _)))
    conv_lhs => rw [← PMF.bind_pure (s.suite.encCoins 0 fun _ => none)]
    erw [Suite.dummyView, Suite.view, Pr_bind, Pr_bind]
    exact ENNReal.tsum_le_tsum fun o => mul_le_mul' le_rfl (by cases o <;> simp [Pr_pure])
  have := (Pr_true _).ge.trans ((Pr_mono _ fun o ho _ => by
    cases o with
    | none => exact .inl rfl
    | some e => exact .inr ⟨e, rfl, n e ho⟩).trans ((Pr_or ..).trans (add_le_add b a)))
  have u : Privacy.encUnits s.C ≤ 2 ^ 30 ∧ s.dummyRate ≤ 200 := by cases s <;> decide +kernel
  have u1 : (Privacy.encUnits s.C : ℝ) ≤ 2 ^ 30 := by exact_mod_cast u.1
  have u2 : (s.dummyRate : ℝ) ≤ 200 := by exact_mod_cast u.2
  have := ENNReal.toReal_mono (by finiteness) this
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at this
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one] at this
  linarith

end Sylvanite.Witness.View
