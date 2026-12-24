import GyreHelped.Witness.BlameRun
import GyreHelped.Main
/-! # Public blame: a guess frames an honest coordinator with chance `q^-r`

`GyreHelped.Blame.Soundness` bounds the chance that a certificate names an honest coordinator by `nb q^-r` for `nb`
batches. This file shows that the term is attained (`guess_frames`, `soundness_tight`).

**The guess.** Two holders, holder 1 corrupt, threshold two, an honest coordinator. The adversary makes one batch, prepares
one attempt, has the coordinator request a binding and the honest holder sign it, starts the attempt and delivers the honest
holder's digits. The corrupt holder then sends its true share of the digits, with its tag share for holder 0 moved by
`δ ≠ 0`, and a uniform guess in place of its tag for the coordinator. The coordinator's key covers the tag shares too, so
the guess passes its test exactly when it equals the tag that the coordinator expects, which has chance `q^-r` whatever the
keys. Then the coordinator has taken a false tag share, the sum of the digits for holder 0 fails holder 0's test, and the
judge names the coordinator on that sum (`frames_after`). When the guess misses, the coordinator publishes the message and
the judge names holder 1. So the chance is at least `q^-r`, and soundness makes it exactly `q^-r`.

`frames_after` holds for every value in place of the tag, so it is also the control for the coordinator's test: a
coordinator that took the corrupt holder's message without its key test would be framed whatever that value is.

The chance is computed by lower bounds along the run (`lo_bind`, `lo_draw`, `lo_guess`, `lo_ask`), with each step of the
parties as an equation (`batch_eq` to `deliverC_eq`). -/
noncomputable section
namespace GyreHelped.Witness.BlameGuess
open Classical Function Common
open Finset hiding image
open GyreHelped.Blame
open GyreHelped.Witness (Can can_bind can_support can_mono can_ask)
open GyreHelped.Witness.BlameRun
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

variable {N r : ℕ}

/-! ## Lower bounds on the chance of a run -/

/-- Programs that draw and call no oracle. -/
abbrev Closed := Prog Empty (fun _ : Empty => Unit)

theorem lo_bind {α : Type} {p : Closed α} {f : α → Closed Prop} {c : ℝ≥0∞}
    (h : ∀ a ∈ (law p).support, c ≤ law (f a) True) : c ≤ law (p >>= f) True := by
  rw [LowerBounds.Exact.law_bind, PMF.bind_apply]
  calc c = ∑' a, law p a * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' a, law p a * law (f a) True := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ (law p).support
        · exact mul_le_mul_right (h a ha) _
        · rw [(PMF.apply_eq_zero_iff _ _).2 ha, zero_mul, zero_mul]

theorem lo_draw {β α : Type} {D : PMF β} {k : β → Closed α} {f : α → Closed Prop} {c : ℝ≥0∞}
    (h : ∀ b ∈ D.support, c ≤ law (k b >>= f) True) : c ≤ law (Prog.draw D k >>= f) True := by
  change c ≤ law (Prog.draw D fun b => k b >>= f) True
  rw [LowerBounds.Exact.law_draw, PMF.bind_apply]
  calc c = ∑' b, D b * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' b, D b * law (k b >>= f) True := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : b ∈ D.support
        · exact mul_le_mul_right (h b hb) _
        · rw [(PMF.apply_eq_zero_iff _ _).2 hb, zero_mul, zero_mul]

/-- A uniform guess hits one value with the chance of that value. -/
theorem lo_guess {β α : Type} [Fintype β] [Nonempty β] {k : β → Closed α} {f : α → Closed Prop} {c : ℝ≥0∞} (b₀ : β)
    (h : c ≤ law (k b₀ >>= f) True) : (Fintype.card β : ℝ≥0∞)⁻¹ * c ≤ law (Prog.draw (unif β) k >>= f) True := by
  change _ ≤ law (Prog.draw (unif β) fun b => k b >>= f) True
  rw [LowerBounds.Exact.law_draw, PMF.bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum b₀)
  rw [PMF.uniformOfFintype_apply]
  exact mul_le_mul_right h _

theorem lo_pure {P : Prop} (h : P) : (1 : ℝ≥0∞) ≤ law (pure P : Closed Prop) True := by
  rw [LowerBounds.Exact.law_pure, PMF.pure_apply, if_pos (eq_true h).symm]

section Serve
variable {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → Closed (R x × σ)} {f : α × σ → Closed Prop} {c : ℝ≥0∞}

/-- A step whose answer is fixed. -/
theorem lo_ask (x : Q) (k : R x → Prog Q R α) (s : σ) (v : R x × σ) (hv : h x s = pure v)
    (hc : c ≤ law (((k v.1).serve h v.2) >>= f) True) : c ≤ law (((Prog.ask x k).serve h s) >>= f) True := by
  change c ≤ law (((h x s).bind fun r => (k r.1).serve h r.2) >>= f) True
  rw [hv]
  exact hc

/-- A step that draws: the bound holds for every draw. -/
theorem lo_ask_draw {β : Type} (x : Q) (k : R x → Prog Q R α) (s : σ) (D : PMF β) (g : β → Closed (R x × σ))
    (hv : h x s = (sample D).bind g)
    (hc : ∀ b ∈ D.support, c ≤ law (((g b).bind fun r => (k r.1).serve h r.2) >>= f) True) :
    c ≤ law (((Prog.ask x k).serve h s) >>= f) True := by
  change c ≤ law (((h x s).bind fun r => (k r.1).serve h r.2) >>= f) True
  rw [hv]
  exact lo_draw hc

theorem lo_draw_bind {β γ : Type} (D : PMF β) (g : β → Closed γ) (k : γ → Closed (α × σ))
    (hc : ∀ b ∈ D.support, c ≤ law (((g b).bind k) >>= f) True) : c ≤ law ((((sample D).bind g).bind k) >>= f) True :=
  lo_draw hc
end Serve

theorem lo_pure_bind {α : Type} {v : α} {f : α → Closed Prop} {c : ℝ≥0∞} (h : c ≤ law (f v) True) :
    c ≤ law ((pure v : Closed α) >>= f) True := h

/-! ## The steps of the parties as equations -/

section
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq)

theorem batch_eq (st : State N r) (X : Hidden) (S : Finset (Fin N)) (hS : S.card = Γ.T) (honest : Bool)
    (sgA : Fin N → SignerBatch N r) (coA : CoordBatch N r) :
    host Γ A sh (.inr (.batch S honest sgA coA)) (st, X) =
      (sample (SignerBatch.draw N r)).bind fun sg₀ => (sample (CoordBatch.draw N r)).bind fun co₀ =>
        pure (some (loadPub S (fun j => if j ∈ Γ.C then sgA j else sg₀ j) (if honest then co₀ else coA) sh),
          st ++ [⟨S, honest, fun j => if j ∈ Γ.C then sgA j else sg₀ j, if honest then co₀ else coA,
            loadPub S (fun j => if j ∈ Γ.C then sgA j else sg₀ j) (if honest then co₀ else coA) sh, [], [], fun _ => [], 0,
            fun _ => none⟩], X) := by
  simp only [host, parties, hS, ne_eq, not_true_eq_false, if_false]
  rfl

theorem prepare_eq (st : State N r) (X : Hidden) (b : ℕ) (B : Batch N r) (hb : st[b]? = some B)
    (hn : ∀ j, B.bindings j = []) (d : Vec 6 Fq) (sgA : Fin N → SignerAtt N r) (coA : CoordAtt N r) :
    host Γ A sh (.inr (.prepare b d sgA coA)) (st, X) =
      (sample (SignerAtt.draw N r)).bind fun sg₀ => (sample (unif (CoordAtt N r))).bind fun co₀ =>
        (sample (unif (Vec 5 Fq))).bind fun xi => (sample (unif (Vec 6 (ZMod 16)))).bind fun u =>
        (sample maskKey).bind fun e =>
        pure (some (attPub B (fun j => if j ∈ Γ.C then sgA j else sg₀ j) (if B.honest then co₀ else coA)
            (drawnRows A d xi u e)),
          st.set b { B with attempts := B.attempts ++ [⟨d, fun j => if j ∈ Γ.C then sgA j else sg₀ j,
            if B.honest then co₀ else coA, attPub B (fun j => if j ∈ Γ.C then sgA j else sg₀ j) (if B.honest then co₀ else coA)
            (drawnRows A d xi u e), none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩] },
          update X (b, B.attempts.length) (drawnRows A d xi u e)) := by
  simp only [host, parties, hb, hn, implies_true, if_true]
  rfl

theorem request_eq (st : State N r) (X : Hidden) (b : ℕ) (B : Batch N r) (hb : st[b]? = some B) (β : Binding)
    (hh : B.honest = true) (hc : B.cert none = none) (hq : ∀ β' ∈ B.requests, β'.counter < β.counter)
    (hf : ∀ a t, B.attempts[a]? = some t → t.started.isSome → a < β.first) :
    host Γ A sh (.inr (.request b β)) (st, X) = pure (.taken, st.set b { B with requests := β :: B.requests }, X) := by
  simp only [host, parties, hb]
  rw [if_pos ⟨hh, hc, hq, hf⟩]

theorem bind_eq (st : State N r) (X : Hidden) (b : ℕ) (B : Batch N r) (hb : st[b]? = some B) (j : Fin N) (β : Binding)
    (hj : j ∈ B.S \ Γ.C) (hc : B.cert (some j) = none) (hq : B.honest = true → β ∈ B.requests)
    (hl : ∀ β' ∈ B.bindings j, β'.counter < β.counter) (ht : B.top j ≤ β.first) :
    host Γ A sh (.inr (.bind b j β)) (st, X) =
      pure (.taken, st.set b { B with bindings := update B.bindings j (β :: B.bindings j) }, X) := by
  simp only [host, parties, hb]
  rw [if_pos ⟨hj, hc, hq, hl, ht⟩]

theorem start_eq (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t))
    (β : Binding) (hh : B.honest = true) (hc : B.cert none = none) (hs : t.started = none) (hq : B.requests.head? = some β)
    (hbd : B.Bound Γ β) (ha : β.first ≤ a) :
    host Γ A sh (.inr (.start b a β)) (st, X) = pure (.taken, st.set b (B.put a { t with started := some β }), X) := by
  simp only [host, parties, hf]
  rw [if_pos ⟨hh, hc, hs, hq, hbd, ha⟩]

theorem first_eq {B₀ : Batch N r} {t₀ : Attempt N r} (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r)
    (t : Attempt N r) (hf : find st b a = some (B, t)) (j : Fin N) (β : Binding) (hβ : (B.bindings j).head? = some β)
    (hj : j ∈ B.S \ Γ.C) (hc : B.cert (some j) = none) (hu : t.under j = none) (ha : β.first ≤ a) (hbd : B.Bound Γ β)
    (hs : B.honest = true → t.started = some β) (hm : Same B t B₀ t₀) :
    host Γ A sh (.inr (.first b a j)) (st, X) =
      pure (.sends [message B₀ t₀ j .digits 0], st.set b { B.put a { t.send j .digits (message B₀ t₀ j .digits 0) with
        under := update t.under j (some β) } with top := update B.top j (max (B.top j) (a + 1)) }, X) := by
  simp only [host, parties, hf, hβ]
  rw [if_pos ⟨hj, hc, hu, ha, hbd, hs⟩, ← message_congr hm]
  rfl

/-- An honest signer's message is taken by an honest coordinator. -/
theorem deliver_eq {B₀ : Batch N r} {t₀ : Attempt N r} (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r)
    (t : Attempt N r) (hf : find st b a = some (B, t)) (row : Row) (j : Fin N) (m₀ : Msg N r) (c : Fin 256 → ℤ)
    {X' : Row → Vec 6 Fq} (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X') (hj : j ∉ Γ.C)
    (hm : Same B t B₀ t₀) (hsent : t.sent j row = some (message B₀ t₀ j row c))
    (hch : rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S)) (hc0 : rowChal row c = rowChal row (t.chal0 Γ B.S))
    (hh : B.honest = true) (hc : B.cert none = none) (hjS : j ∈ B.S) (hd : t.Due Γ B.S row) (hg : t.got j row = none) :
    host Γ A sh (.inr (.deliver b a row j m₀)) (st, X) =
      pure (.taken, st.set b (B.put a { t with got := update t.got j (update (t.got j) row (some (message B₀ t₀ j row c))) }),
        X) := by
  rw [← message_congr hm] at hsent ⊢
  simp only [host, parties, hf, hj, if_false, hch, if_true, hsent]
  rw [if_pos ⟨hh, hc, hjS, hd, hg⟩, if_pos]
  rw [← hc0, shareTag_rowChal]
  exact (shareTag_message hpub hatt hjS row c).symm

/-- A corrupt signer's message: the honest coordinator takes it if its tag passes, and else publishes it. -/
theorem deliverC_eq (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r)
    (hf : find st b a = some (B, t)) (row : Row) (j : Fin N) (m : Msg N r) (hj : j ∈ Γ.C) (hh : B.honest = true)
    (hc : B.cert none = none) (hjS : j ∈ B.S) (hd : t.Due Γ B.S row) (hg : t.got j row = none) :
    host Γ A sh (.inr (.deliver b a row j m)) (st, X) =
      if m.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m.1 m.2.1 then
        pure (.taken, st.set b (B.put a { t with got := update t.got j (update (t.got j) row (some m)) }), X)
      else pure (.opens0 B.co (B.attempts.map (·.co)),
        st.set b { B with cert := update B.cert none (some (.share b a row (rowChal row (t.chal0 Γ B.S)) j m)) }, X) := by
  simp only [host, parties, hf, hj, if_true]
  rw [if_pos ⟨hh, hc, hjS, hd, hg⟩]
end

/-- A uniform guess of the coordinator's tag on a corrupt signer's message: with the chance of one value, the guess is the tag
that the honest coordinator expects, and the message is taken. -/
theorem lo_deliver_guess (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) {st : State N r} {X : Hidden} {b a : ℕ}
    {B : Batch N r} {t : Attempt N r} (hf : find st b a = some (B, t)) (row : Row) (j : Fin N) (m₁ : Vec 6 Fq)
    (m₂ : Fin N → Tag r) (hj : j ∈ Γ.C) (hh : B.honest = true) (hc : B.cert none = none) (hjS : j ∈ B.S)
    (hd : t.Due Γ B.S row) (hg : t.got j row = none) (out : Bytes × Sig) {f : (Bytes × Sig) × (State N r × Hidden) → Closed Prop}
    (hgoal : 1 ≤ law (f (out, st.set b (B.put a { t with got := update t.got j (update (t.got j) row
      (some (m₁, m₂, shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m₁ m₂))) }), X)) True) :
    (Fintype.card (Tag r) : ℝ≥0∞)⁻¹ * 1 ≤
      law (((Prog.draw (unif (Tag r)) fun g => (Prog.ask (Sum.inr (.deliver b a row j (m₁, m₂, g)))
        fun _ => Prog.ret out : Prog (Empty ⊕ Ask N r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig))).serve
          (host Γ A sh) (st, X)) >>= f) True := by
  refine lo_guess (shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m₁ m₂) ?_
  exact lo_ask _ _ _ _ ((deliverC_eq Γ A sh st X b a B t hf row j _ hj hh hc hjS hd hg).trans (if_pos rfl)) hgoal

/-- The message of a signer whose coins are zero, on the digits: zero. -/
theorem message_zero (B : Batch N r) (t : Attempt N r) (j : Fin N) (h1 : B.sg j = ⟨0, 0, 0, 0⟩) (h2 : t.sg j = ⟨0, 0⟩) :
    message B t j .digits 0 = (0, 0, 0) := by
  have hc : rowChal Row.digits (0 : Fin 256 → ℤ) = 0 := rowChal_ne (by decide) 0
  simp only [message, hc, h1, h2, zero_scale, smul_zero, toRow_zero, add_zero, combine, zero_smul, Finset.sum_const_zero,
    Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, zero_add, ite_self]
  rfl

theorem find_put {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hf : find st b a = some (B, t))
    (t' : Attempt N r) : find (st.set b (B.put a t')) b a = some (B.put a t', t') := by
  unfold find at hf ⊢
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hf
  obtain ⟨B₁, hB₁, t₁, ht₁, rfl, rfl⟩ := hf
  have hb : b < st.length := (List.getElem?_eq_some_iff.1 hB₁).1
  have ha : a < B₁.attempts.length := (List.getElem?_eq_some_iff.1 ht₁).1
  simp [List.getElem?_set, hb, Batch.put, ha]

/-- **After a false tag share is taken, an honest coordinator is framed.** Let an honest coordinator of two signers, 0 honest
and 1 with zero coins, hold signer 0's true digits, and take signer 1's message whose share is true (zero) and whose tag share
for signer 0 is moved by `δ ≠ 0`, whatever its tag for the coordinator. Then the sum of the digits for signer 0 and its tag
fail signer 0's test, and the judge names the coordinator. -/
theorem frames_after (Γ : Setting 2) (s : Pair) (sh : Fin 2 → Vec 5 Fq) (out : Bytes × Sig) (X : Hidden) {st : State 2 r}
    {B : Batch 2 r} {t : Attempt 2 r} {B₀ : Batch 2 r} {t₀ : Attempt 2 r} {X' : Row → Vec 6 Fq}
    (hf : find st 0 0 = some (B, t)) (hh : B.honest = true) (hS : B.S = univ) (hpub : B.pub = loadPub B.S B.sg B.co sh)
    (hatt : t.pub = attPub B t.sg t.co X') (hm : Same B t B₀ t₀) (h0 : t.got 0 .digits = some (message B₀ t₀ 0 .digits 0))
    (hz1 : B.sg 1 = ⟨0, 0, 0, 0⟩) (hz2 : t.sg 1 = ⟨0, 0⟩) (δ g : Tag r) (hδ : δ ≠ 0) :
    (⟨Γ, s, sh, out, st.set 0 (B.put 0 { t with got := update t.got 1 (update (t.got 1) .digits
      (some (0, Pi.single 0 δ, g))) }), X⟩ : Final 2 r).FramesCoord := by
  set t' : Attempt 2 r := { t with got := update t.got 1 (update (t.got 1) .digits (some (0, Pi.single 0 δ, g))) } with ht'
  have hf' := find_put hf t'
  set m₀ := message B t 0 .digits 0 with hm₀
  have hg0 : t'.got 0 .digits = some m₀ := by
    simp only [t', update_of_ne (show (0 : Fin 2) ≠ 1 by decide), h0, hm₀, message_congr hm]
  have hg1 : t'.got 1 .digits = some (0, Pi.single 0 δ, g) := by simp [t']
  have hS' : (B.put 0 t').S = univ := hS
  have hsum : t'.sum (B.put 0 t').S .digits =
      some (t.pub.handed .digits + (m₀.1 + 0), m₀.2.1 + Pi.single 0 δ) := by
    unfold Attempt.sum
    rw [if_pos (fun j _ => by fin_cases j <;> simp [hg0, hg1])]
    rw [hS', Fin.sum_univ_two, Fin.sum_univ_two, hg0, hg1]
    rfl
  have hz : message B t 1 .digits 0 = (0, 0, 0) := message_zero B t 1 hz1 hz2
  have key := sumTag_messages hpub hatt (i := 0) (by rw [hS]; exact mem_univ _) .digits 0
  rw [hS, Fin.sum_univ_two, Fin.sum_univ_two, hz] at key
  have hfail : (m₀.2.1 + Pi.single (0 : Fin 2) δ : Fin 2 → Tag r) 0 ≠ sumTag (B.put 0 t') t' 0 .digits 0 (t.pub.handed .digits + (m₀.1 + 0)) := by
    rw [sumTag_congr rfl rfl rfl rfl rfl]
    change _ ≠ sumTag B t 0 .digits 0 (t.pub.handed .digits + (m₀.1 + (0, (0 : Fin 2 → Tag r), (0 : Tag r)).1))
    rw [key]
    simp only [← hm₀, Pi.add_apply, Pi.single_eq_same, Prod.snd_zero, Pi.zero_apply, add_zero]
    intro h
    exact hδ (by simpa using h)
  refine ⟨.sum 0 0 .digits 0 0 (t.pub.handed .digits + (m₀.1 + 0)) ((m₀.2.1 + Pi.single (0 : Fin 2) δ : Fin 2 → Tag r) 0), B.put 0 t', ?_, hh, ?_⟩
  · simp only [Stmt.batch]
    exact (find_some hf').1
  · refine if_pos ⟨fun B'' t'' h'' _ => ?_, B.put 0 t', t', hf', by rw [hS']; exact mem_univ _, hfail⟩
    rw [hf'] at h''
    cases h''
    exact ⟨_, hsum, rfl, rfl⟩

/-! ## A guess that frames an honest coordinator -/

/-- The binding that the adversary has the coordinator request. -/
def bind₀ : Binding := ⟨[], 1, 0⟩

/-- The network of the guess, with holder 1 corrupt and holder 0 honest. The adversary makes a batch for both with an honest
coordinator, prepares one attempt, has the coordinator request a binding and the honest holder sign it, starts the attempt,
and delivers the honest holder's digits. Then the corrupt holder sends its true share of the digits, which is zero since its
coins are zero, with its tag share for holder 0 moved by `δ` and a uniform guess in place of the tag for the coordinator. -/
def guessNet (δ : Tag r) : Prog (Empty ⊕ Ask 2 r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig) :=
  .ask (.inr (.batch univ true noBatch noCoord)) fun _ =>
  .ask (.inr (.prepare 0 0 noAtt 0)) fun _ =>
  .ask (.inr (.request 0 bind₀)) fun _ =>
  .ask (.inr (.bind 0 0 bind₀)) fun _ =>
  .ask (.inr (.start 0 0 bind₀)) fun _ =>
  .ask (.inr (.first 0 0 0)) fun _ =>
  .ask (.inr (.deliver 0 0 .digits 0 0)) fun _ =>
  .draw (unif (Tag r)) fun g =>
  .ask (.inr (.deliver 0 0 .digits 1 (0, Pi.single 0 δ, g))) fun _ =>
  .ret ([], ⟨[], 0, 0⟩)

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- The adversary of the guess: it names holder 1 as corrupt and runs `guessNet`. -/
def guessForger (δ : Tag r) : Forger H expandA 2 r where
  σ := Unit
  first _ := pure ({1}, ())
  rest _ _ := guessNet δ

theorem guessForger_bounds (δ : Tag r) : (guessForger H expandA δ).Bounds 1 1 := by
  intro _ _
  constructor <;> simp [guessForger, guessNet, Prog.Calls, Ask.isBatch, Ask.isPrepare, Sum.elim]

set_option maxRecDepth 20000 in
theorem guess_lo (δ : Tag r) (hδ : δ ≠ 0) :
    (Fintype.card (Tag r) : ℝ≥0∞)⁻¹ * 1 ≤ law (play 2 (guessForger (r := r) H expandA δ) Final.FramesCoord) True := by
  unfold play
  refine lo_bind fun a _ => ?_
  refine lo_bind fun s _ => ?_
  refine lo_pure_bind (v := (({1} : Finset (Fin 2)), ())) ?_
  dsimp only
  rw [if_neg (by decide)]
  refine lo_bind fun coef _ => ?_
  set Γ : Setting 2 := ⟨H, a, image a.2 s, 2, {1}⟩ with hΓ
  set sh := Layer.shamir (modq s.1) coef with hsh
  have hC0 : (0 : Fin 2) ∉ Γ.C := by simp [Γ]
  have hC1 : (1 : Fin 2) ∈ Γ.C := by simp [Γ]
  refine lo_ask_draw _ _ _ _ _ (batch_eq Γ a.2 sh [] 0 univ (by simp [Γ]) true noBatch noCoord) fun sg₀ _ => ?_
  refine lo_draw_bind _ _ _ fun co₀ _ => ?_
  dsimp only [pure, Prog.bind]
  refine lo_ask_draw _ _ _ _ _ (prepare_eq Γ a.2 sh _ _ 0 _ rfl (fun _ => rfl) 0 noAtt 0) fun sg₁ _ => ?_
  refine lo_draw_bind _ _ _ fun co₁ _ => ?_
  refine lo_draw_bind _ _ _ fun xi _ => ?_
  refine lo_draw_bind _ _ _ fun u _ => ?_
  refine lo_draw_bind _ _ _ fun e _ => ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (request_eq Γ a.2 sh _ _ 0 _ rfl bind₀ rfl rfl (by simp) (fun a t h hs => by
      cases a with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp at hs
      | succ a => simp at h)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (bind_eq Γ a.2 sh _ _ 0 _ rfl 0 bind₀ (Finset.mem_sdiff.2 ⟨mem_univ _, hC0⟩) rfl (fun _ => by simp)
    (by simp) (by simp)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (start_eq Γ a.2 sh _ _ 0 0 _ _ rfl bind₀ rfl rfl rfl rfl (fun j hj => by
      fin_cases j
      · exact List.mem_singleton.2 rfl
      · exact absurd (Finset.mem_sdiff.1 hj).2 (by simp [Γ])) le_rfl) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  set sgB : Fin 2 → SignerBatch 2 r := fun j => if j ∈ Γ.C then noBatch j else sg₀ j with hsgB
  set coB : CoordBatch 2 r := if true = true then co₀ else noCoord with hcoB
  set sgT : Fin 2 → SignerAtt 2 r := fun j => if j ∈ Γ.C then noAtt j else sg₁ j with hsgT
  set Bref := refBatch univ sgB coB (loadPub univ sgB coB sh) with hBref
  set tref := refAtt sgT with htref
  refine lo_ask _ _ _ _ (first_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl 0 bind₀ rfl
    (Finset.mem_sdiff.2 ⟨mem_univ _, hC0⟩) rfl rfl le_rfl (fun j hj => by
      fin_cases j
      · exact List.mem_singleton.2 rfl
      · exact absurd (Finset.mem_sdiff.1 hj).2 (by simp [Γ])) (fun _ => rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (deliver_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl .digits 0 0 0
    (X' := drawnRows a.2 0 xi u e) (by rfl) (by rfl) hC0 (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (mem_univ _) (by rfl) (by rfl)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_deliver_guess Γ a.2 sh rfl .digits 1 0 (Pi.single 0 δ) hC1 rfl rfl (mem_univ _) (by rfl) (by rfl)
    ([], ⟨[], 0, 0⟩) ?_
  exact lo_pure (frames_after Γ s sh _ _ (X' := drawnRows a.2 0 xi u e) (B₀ := Bref) (t₀ := tref) rfl rfl rfl (by rfl) (by rfl)
    (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by rfl) δ _ hδ)

/-- **A guess frames an honest coordinator with chance `q^-r`.** With two holders, holder 1 corrupt, one batch and one
prepared attempt, the guessing forger makes the judge name the honest coordinator with chance exactly `q^-r`, for every hash,
ExpandA and `δ ≠ 0`. So the term `nb q^-r` of `GyreHelped.Blame.Soundness` is attained at `nb = 1` and cannot be
dropped. -/
theorem guess_frames (δ : Tag r) (hδ : δ ≠ 0) :
    (guessForger H expandA δ).Bounds 1 1 ∧
      (World.plain H expandA).Pr (play 2 (guessForger (r := r) H expandA δ) Final.FramesCoord) = 1 / (q : ℝ) ^ r := by
  refine ⟨guessForger_bounds H expandA δ, le_antisymm ?_ ?_⟩
  · have h := (Blame.soundness H expandA 2 r 2 1 1 (guessForger H expandA δ) (guessForger_bounds H expandA δ)).2
    simpa using h
  · have h := guess_lo H expandA δ hδ
    have hc : Fintype.card (Tag r) = q ^ r := by simp [Tag, Fintype.card_fun, ZMod.card]
    rw [hc, mul_one] at h
    have h' := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast] at h'
    change _ ≤ (LowerBounds.Exact.law _ True).toReal
    simpa [one_div] using h'

/-- **The term `q^-r` of soundness is needed**, for every `r ≥ 1`: some forger with one batch and one prepared attempt frames
an honest coordinator with chance exactly `q^-r`. -/
theorem soundness_tight (hr : 0 < r) : ∃ F : Forger H expandA 2 r, F.Bounds 1 1 ∧
    (World.plain H expandA).Pr (play 2 F Final.FramesCoord) = 1 / (q : ℝ) ^ r := by
  refine ⟨_, guess_frames H expandA (Pi.single ⟨0, hr⟩ 1) ?_⟩
  intro h
  have := congrFun h ⟨0, hr⟩
  simp at this
end Game

end GyreHelped.Witness.BlameGuess
