import Channels.Proof.Agree
import Channels.Proof.Composite
import Channels.Proof.Steps
import Consensus.Proof.Standard
import Fips204.Proof.Claims
/-! The joins of the theorems, the count of signing queries, and honest runs. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

theorem calls_ite {Q α : Type} {R : Q → Type} {o : Q → Bool} {c : Prop} [Decidable c] {p p' : Prog Q R α} {k : ℕ}
    (h : p.Calls o k) (h' : p'.Calls o k) : (if c then p else p').Calls o k := by split <;> assumption
theorem few_queries : FewQueries := fun G N n m i q fake A pk hA => by
  refine forger_calls _ N i (Consensus.calls_serve (fun x st => ?_) hA _) pk
  cases x <;>
    simp only [answer, real, Consensus.bind_eq, map_eq, pure_eq, call_eq, sample_eq, ask_bind, ret_bind, draw_bind] <;>
    repeat' first | trivial | refine calls_ite ?_ ?_ | split | (refine ⟨by simp [KeyCall.signs, Call.signs], fun _ => ?_⟩; beta_reduce) | intro _

theorem drawn_authentication : DrawnAuthentication := fun G F N n m γ fake A u sp => by
  have h1 := abs_le.1 (draws G F N n m fake A (fun r => Broken r.2) u)
  have h2 := authentication G N n m γ fake A.plain sp
  linarith [h1.2]

theorem drawn_agreement : DrawnAgreement := fun G F N n m J fake A u => by
  linarith [(abs_le.1 (draws G F N n m fake A (Split J) u)).2, agreement G N n m J fake A.plain]

theorem chance_unif {β : Type} [Fintype β] [Nonempty β] (k : β → Closed Prop) :
    chance (.draw (unif β) k) = (∑ r, chance (k r)) / Fintype.card β := by
  simp only [chance_eq, ex_draw, tsum_fintype, unif_apply]
  rw [ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (by simp)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_const fun _ => Consensus.ind_le_one _)), Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
theorem mean_abs_le {β : Type} [Fintype β] {f g e : β → ℝ} (h : ∀ r, |f r - g r| ≤ e r) :
    |(∑ r, f r) / Fintype.card β - (∑ r, g r) / Fintype.card β| ≤ (∑ r, e r) / Fintype.card β := by
  rw [← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_sub_distrib]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => h r)
theorem chance_const {β : Type} (μ : PMF β) (p : Closed Prop) : chance (.draw μ fun _ => p) = chance p := by
  simp only [chance_eq, ex_draw, tsum_const]

theorem drawn_secrecy : DrawnSecrecy := fun G F N n m J γ A u sp => by
  have h0 := abs_le.1 (secrecy G N n m J γ A.plain sp)
  have a1 : winsDrawn G F n m N J true A = chance (Wins J <$> close G N (runDrawn G F n m none A)) := by
    simp only [winsDrawn, Consensus.bind_eq, sample_eq, draw_bind, ret_bind, if_true, chance_const]
  have a2 : wins G n m N J true A.plain = chance (Wins J <$> close G N (run G n m none A.plain)) := by
    simp only [wins, Consensus.bind_eq, sample_eq, draw_bind, ret_bind, if_true, chance_const]
  have a3 : winsDrawn G F n m N J false A =
      (∑ r : Key, chance (Wins J <$> close G N (runDrawn G F n m (some r) A))) / Fintype.card Key := by
    simp only [winsDrawn, Consensus.bind_eq, sample_eq, draw_bind, ret_bind, Bool.false_eq_true, if_false, chance_unif]
  have a4 : wins G n m N J false A.plain =
      (∑ r : Key, chance (Wins J <$> close G N (run G n m (some r) A.plain))) / Fintype.card Key := by
    simp only [wins, Consensus.bind_eq, sample_eq, draw_bind, ret_bind, Bool.false_eq_true, if_false, chance_unif]
  have h1 := abs_le.1 (draws G F N n m none A (Wins J) u)
  have h2 := abs_le.1 (mean_abs_le fun r => draws G F N n m (some r) A (Wins J) u)
  rw [← a1, ← a2] at h1
  rw [← a3, ← a4] at h2
  rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem over_composite : OverComposite := fun G X γ e h1 h2 => by
  refine ⟨?_, ?_, ?_, fun D => ?_⟩
  · show G.toKem.Uniform; rw [e]; exact ⟨rfl, rfl⟩
  · show G.toKem.Spread γ; rw [e]; exact composite_spread X γ h1
  · show G.toKem.failure ≤ _; rw [e]; exact composite_failure X h2
  · show |G.toKem.cpa D| ≤ _; rw [e, composite_secret]; exact abs_add_le _ _

section Parts
abbrev Host := (c : Empty ⊕ Bytes) → Closed (Two (fun _ => Unit) (fun _ => Blocks) c)
theorem via_zero {α : Type} {D : Asking Blocks α} (h : D.Calls Sum.isRight 0) (H H' : Host) : D.via H = D.via H' := by
  induction D with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (h b))
  | ask x k ih =>
    cases x with
    | inl e => exact e.elim
    | inr x => exact absurd h.1 (by simp)
/-- For a solver with one call, a draw inside the answer may be made before the run. -/
theorem via_early {β : Type} (μ : PMF β) {D : Asking Blocks Prop} (h : D.Calls Sum.isRight 1) (H : Host) (H' : β → Host)
    (e : ∀ x ψ, ex (H (.inr x)) ψ = ∑' b, μ b * ex (H' b (.inr x)) ψ) :
    ex (D.via H) Consensus.ind = ∑' b, μ b * ex (D.via (H' b)) Consensus.ind := by
  induction D with
  | ret a => exact (tsum_const μ _).symm
  | draw p k ih => simp only [via_draw, ex_draw, fun b => ih b (h b)]; exact tsum_swap _ _ _
  | ask x k ih =>
    cases x with
    | inl e => exact e.elim
    | inr x => simp only [via_ask, Consensus.ex_bind, e, fun r b => via_zero (h.2 r) (H' b) H]
theorem via_via {α : Type} (D : Asking Blocks α) (H : (c : Empty ⊕ Bytes) → Asking Blocks (Two (fun _ => Unit) (fun _ => Blocks) c))
    (H' : Host) : (D.via H).via H' = D.via fun c => (H c).via H' := by
  induction D with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => simp [ih, via_bind]
theorem mac_calls (stretch : Key → Blocks) {D : Asking Blocks Prop} {q : ℕ} (h : D.Calls Sum.isRight q) :
    (toMac stretch D).Calls Sum.isRight q := by
  unfold toMac
  induction D generalizing q with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | inl e => exact e.elim
    | inr x => exact ⟨h.1, fun r => ih _ (h.2 _)⟩

theorem two_parts : TwoParts := fun mac stretch D h => by
  refine ⟨?_, mac_calls stretch h⟩
  let mid : Host := outer fun x => (fun y : Blocks => if x.head? = some 0 then stretch y.1 else y) <$> sample (unif Blocks)
  let given (z : Blocks) : Host := outer fun x => if x.head? = some 0 then pure z else sample (unif Blocks)
  have eg : ∀ z, toStretch D z = D.via (given z) := fun z =>
    congrArg (Prog.via · D) (funext fun c => by cases c with | inl e => exact e.elim | inr x => rfl)
  have e1 : ∀ k, (toMac stretch D).via (outer fun x => pure (mac k x)) =
      D.via (outer fun x => pure (twoParts mac stretch k x)) := fun k => by
    rw [toMac, via_via]
    exact congrArg (Prog.via · D) (funext fun c => by cases c with | inl e => exact e.elim | inr x => rfl)
  have e2 : (toMac stretch D).via (fresh (unif Blocks)) = D.via mid := by
    rw [toMac, via_via]
    exact congrArg (Prog.via · D) (funext fun c => by cases c with | inl e => exact e.elim | inr x => rfl)
  have e3 : ex (D.via mid) Consensus.ind = ∑' s, unif Key s * ex (D.via (given (stretch s))) Consensus.ind :=
    via_early _ h _ _ fun x ψ => by
      simp only [mid, given, outer]
      split
      · show mean (unif Blocks) (fun y => ψ (stretch y.1)) = mean (unif Key) fun s => ψ (stretch s)
        rw [unif_prod]; simp only [mean_bind, mean_map, mean_const]
      · exact (tsum_const _ _).symm
  have e4 : ex (D.via (fresh (unif Blocks))) Consensus.ind = ∑' z, unif Blocks z * ex (D.via (given z)) Consensus.ind :=
    via_early _ h _ _ fun x ψ => by
      simp only [given, outer, fresh]
      split
      · rfl
      · exact (tsum_const _ _).symm
  simp only [prfOf, prf_eq, prg, chance_eq, once _ _ h, once _ _ (mac_calls stretch h), e1, e2, e3, e4, eg, Consensus.bind_eq,
    sample_eq, draw_bind, ret_bind, ex_draw]
  ring
end Parts

theorem completes : Completes := fun M kdf D L ns seed coins body hn hv ho ok hb hL hD => by
  unfold Passes at hL hD
  let x := M.enc (M.pub seed) coins
  let k := kdf x.2 (body ++ ns)
  have lx : x.1.length = M.ctLen := M.enc_len _ _
  have hb' : L.name ++ D.name ++ M.pub seed ++ x.1 = body := hb.symm
  refine ⟨k, x.1 ++ L.sign (ns ++ listenerLabel) body ++ k.1.1, D.sign (ns ++ dialerLabel) body ++ k.2.1.1, ?_, ?_, ?_⟩
  · subst hb; simp [listenStart, M.pub_len, hn, hv, x, k]
  · have t1 : (x.1 ++ L.sign (ns ++ listenerLabel) body ++ k.1.1).take M.ctLen = x.1 := by
      rw [List.append_assoc, List.take_left' lx]
    have t2 : ((x.1 ++ L.sign (ns ++ listenerLabel) body ++ k.1.1).drop M.ctLen).take D.sigLen =
        L.sign (ns ++ listenerLabel) body := by rw [List.append_assoc, List.drop_left' lx, List.take_left' hL.1]
    have t3 : (x.1 ++ L.sign (ns ++ listenerLabel) body ++ k.1.1).drop (M.ctLen + D.sigLen) = k.1.1 :=
      List.drop_left' (by simp [lx, hL.1])
    simp only [dialEnd, t1, t2, t3, hb', show M.dec seed x.1 = x.2 from ok]
    rw [if_neg (by simp [lx, hL.1, hn, Nat.add_assoc]), if_neg (not_not.2 hL.2), if_neg (not_not.2 ho), if_neg (not_not.2 rfl)]
  · simp only [listenEnd, List.take_left' hD.1, List.drop_left' hD.1]
    rw [if_neg (by simp [hD.1]), if_neg (not_not.2 hD.2), if_neg (not_not.2 rfl)]

open Fips204 in
theorem on_standards : OnStandards := fun b rnd test G e => by
  have v : ∀ pk M s, G.verify pk (0 :: 0 :: M) s ↔
      test pk ∧ Fips204.verify ml65 Fips204.real b pk M s [] = some (some true) := by
    intro pk M s
    show G.toSuite.verify _ _ _ ↔ _
    rw [e]; simp [Suite.afterTest, Consensus.standard]
  refine ⟨fun peer ns msg s => and_congr_right fun _ => v _ _ _, fun k hk ne ht ns msg sig hs => ?_⟩
  change k ∈ G.toSuite.keygen.support at hk
  change _ ∈ (G.toSuite.sign _ _).support at hs
  have kl : G.keyLen = 1952 := by show G.toSuite.keyLen = _; rw [e]; rfl
  rw [e] at hk hs
  obtain ⟨xi, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
  cases eg : keyGen ml65 Fips204.real b (List.ofFn xi) with
  | none => exact absurd (by rw [eg]; rfl) ne
  | some k =>
    obtain ⟨pk, sk⟩ := k
    have c := Fips204.correct ml65 (.inr (.inl rfl)) Fips204.real b pk sk
    obtain ⟨l1, l2, hp⟩ := c.1 _ eg
    obtain ⟨r, -, hr⟩ := (PMF.mem_support_map_iff ..).1 hs
    simp only [eg, Option.getD_some, frame, unformat_format, Option.bind_some] at hr ht ⊢
    have ok := (c.2 l2 hp _ r [] [] sig).2.2.1 (Option.join_eq_some_iff.1 hr)
    have lk : pk.length = G.keyLen := kl ▸ l1
    have e1 : keyOf G (name G pk) (wrap G pk sig) = pk := by
      unfold keyOf name wrap; split
      · exact List.take_left' lk
      · rfl
    have e2 : bare G (wrap G pk sig) = sig := by
      unfold bare wrap; split
      · exact List.drop_left' lk
      · rfl
    exact ⟨by rw [e1], by rw [e1, e2]; exact (v _ _ _).2 ⟨ht, ok⟩⟩

open Fips204 in
theorem lens (b pk M s) (h : Fips204.verify ml65 Fips204.real b pk M s [] = some (some true)) :
    pk.length = ml65.pkLen ∧ s.length = ml65.sigLen := by
  by_contra c
  have c' : pk.length ≠ ml65.pkLen ∨ s.length ≠ ml65.sigLen := by tauto
  simp [Fips204.verify, verifyInternal, verifyMu, c'] at h

open Fips204 in
theorem completes_on_standards : CompletesOnStandards := by
  intro b rnd test G e kD hD kL hL nD nL tD tL σD σL ns seed coins body hv ho ok hb sL sD len
  obtain ⟨v, c⟩ := on_standards b rnd test G e
  have vL := c kL hL nL tL _ _ _ sL
  have vD := c kD hD nD tD _ _ _ sD
  have kl : G.keyLen = 1952 := by show G.toSuite.keyLen = _; rw [e]; rfl
  have pl : ml65.pkLen = 1952 := by decide
  have sl : ml65.sigLen = 3309 := by decide
  have key : ∀ pk x s, Verifies G (name G pk) (frame x body) (wrap G pk s) →
      (wrap G pk s).length = len ∧ (name G pk).length = if G.digests then 48 else 1952 := by
    intro pk x s h
    have := lens _ _ _ _ ((v _ _ _ _).1 h).2.2
    unfold keyOf bare at this
    by_cases d : G.digests
    · simp only [d, if_true, List.length_take, List.length_drop, kl, pl, sl] at this
      refine ⟨by simp only [len, d, if_true, pl, sl]; omega, by simp [name, d]⟩
    · simp only [d, Bool.false_eq_true, if_false, pl, sl] at this
      exact ⟨by simp only [len, d, Bool.false_eq_true, if_false, sl]; exact this.2,
        by simp only [d, Bool.false_eq_true, if_false]; exact this.1⟩
  exact completes G.toKem G.kdf (G.identity len kD.1 σD) (G.identity len kL.1 σL) ns seed coins body
    ((key _ _ _ vD).2.trans (key _ _ _ vL).2.symm) hv ho ok hb ⟨(key _ _ _ vL).1, vL⟩ ⟨(key _ _ _ vD).1, vD⟩

end Channels
