import Refine.Nunatak.Proof.Signer.ProvingParts
/-! # The two proofs begin -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine Prove
open Aeneas.Std.WP

variable [nunatak.Ext] (W : Words64) (T : Proofs) (R : Serves S I) (h : Core S I P st x)
include W T R h
theorem start_proofs_spec (d : theirsN st = I.total) (e : x.prover = none) : Signer.start_proofs x ⦃ r x' =>
    r = .Ok () ∧ Core S I P st x' ∧ Kept x x' ∧ x'.prover.isSome ⦄ := by
  obtain ⟨plan, ok'⟩ := h.fixed.plan
  obtain ⟨f₆₄, -, a₆₄, a₀, -⟩ := id ok'
  have a₀ := List.length_pos_iff.2 a₀
  simp only [Engine.cap] at f₆₄ a₆₄
  have wn : sideWords I .nonce = 20 * I.rq.plan.fresh := Nat.mul_comm _ _
  have wc : sideWords I .commit = 24 * I.rq.plan.attempts.length := Nat.mul_comm _ _
  have me := h.fixed.me
  have j₁ : signerOf x.first = I.me := by rw [me]; generalize I.me = m; revert m; decide
  have j₂ : signerOf (decide (¬ x.first = true)) = I.other := by rw [me, Inputs.other]; generalize I.me = m; revert m; decide
  have ne : decide (I.other = I.me) = false := by rw [Inputs.other]; generalize I.me = m; revert m; decide
  let r₁ : Rel := fun s k c => Adder.signerRel₁ s.shape I.me (I.loc P st s k c)
  let r₂ (j : Protocol.Signer) : Rel := fun s k c =>
    Adder.signerRel₂ s.shape j (I.indices st s k c).2 (I.openedOn st s k c) (I.sentOn st false s k c)
  let Q (v : alloc.vec.Vec nunatak.adder.Part) (rel : Rel) : Prop := (v.val.head?.isSome ↔ 0 < I.rq.plan.fresh) ∧
    ∀ p ∈ v.val.head?, IsPart p (20 * I.rq.plan.fresh) (flat .nonce (rel .nonce))
  obtain ⟨c, hc, C⟩ : ∃ c, x.commit = some c ∧ EvalAt I P st .Commit c 15 := by
    have := h.adding.commit
    unfold Inputs.total at d
    cases o : x.commit <;> rw [o] at this
    · omega
    · exact ⟨_, rfl, by rw [← show theirsN st - I.nonceOpenings = 15 by omega]; exact this.2⟩
  unfold Signer.start_proofs
  refine spec_bind (lane_shape_plan plan ok' .First) fun sh hsh => ?_
  refine spec_bind (show _ ⦃ (r : _ × _ × _ × _) => r.1 = x.nonce ∧ Q r.2.1 r₁ ∧ Q r.2.2.1 (r₂ I.me) ∧ Q r.2.2.2 (r₂ I.other) ⦄
    from ?_) fun ⟨o, v₁, v₂, v₃⟩ ⟨ho, q₁, q₂, q₃⟩ => ?_
  · have N := h.adding.nonce
    cases hn : x.nonce <;> rw [hn] at N
    · simp [Q, N]
    · rename_i e
      obtain ⟨pos, N⟩ := N
      have t : theirsN st = 31 := by rw [d, Inputs.total, Inputs.nonceOpenings, if_pos pos]
      rw [t] at N
      simp only [nunatak.adder.Evaluator.impl.shares, nunatak.adder.Evaluator.impl.r, nunatak.adder.Evaluator.impl.opened,
        bind_tc_ok]
      refine spec_bind (T.relations.signerDealer .Nonce _ e.shares _ I.me (by show sideWords I .nonce < _; omega) N.1.choose_spec.2.shares)
        fun p₁ h₁ => ?_
      step as ⟨u₁, e₁⟩
      refine spec_bind (part_peer T.relations (side := .Nonce) _ _ j₁ rfl N h.adding.got.1 (by rw [t]; decide)
        (by show 0 < sideWords I .nonce; omega) (by show sideWords I .nonce < _; omega)) fun p₂ h₂ => ?_
      step as ⟨u₂, e₂⟩
      refine spec_bind (part_peer T.relations (side := .Nonce) _ _ j₂ rfl N h.adding.got.1 (by rw [t]; decide)
        (by show 0 < sideWords I .nonce; omega) (by show sideWords I .nonce < _; omega)) fun p₃ h₃ => ?_
      step as ⟨u₃, e₃⟩
      have one {u : alloc.vec.Vec nunatak.adder.Part} {p rel} (a : u.val = (alloc.vec.Vec.new _).val ++ [p])
          (b : IsPart p (sideWords I .nonce) (flat .nonce (rel .nonce))) : Q u rel := by
        simp only [Q, a]; simpa [pos, ← wn] using b
      exact ⟨one (rel := r₁) e₁ h₁, one (rel := r₂ I.me) e₂ h₂, one (rel := r₂ I.other) e₃ h₃⟩
  subst ho
  have got := h.adding.got.2
  have g₁₅ : Side.n .commit - 3 ≤ theirsN st - I.nonceOpenings := by unfold Inputs.total at d; show 15 ≤ _; omega
  simp only [hc, core.option.Option.as_ref, core.option.Option.ok_or, core.slice.Slice.first, deref_val,
    nunatak.adder.Evaluator.impl.shares, nunatak.adder.Evaluator.impl.r, nunatak.adder.Evaluator.impl.opened, res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (T.relations.signerDealer .Commit _ c.shares _ I.me (by show sideWords I .commit < _; omega) C.1.choose_spec.2.shares)
    fun p₁ h₁ => ?_
  refine spec_bind (tables_spec (rel := r₁) ok' (sized_signer₁ _ _) q₁.1 q₁.2 (wc ▸ h₁)) fun ⟨u, _⟩ ⟨hu, _, lu, _⟩ => ?_
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (part_peer T.relations (side := .Commit) _ _ j₁ rfl C got g₁₅
    (by show 0 < sideWords I .commit; omega) (by show sideWords I .commit < _; omega)) fun p₂ h₂ => ?_
  refine spec_bind (tables_spec (rel := r₂ I.me) ok' (sized_signer₂ _ _ _ _) q₂.1 q₂.2 (wc ▸ h₂)) fun ⟨v, _⟩ ⟨hv, _, lv, _⟩ => ?_
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (part_peer T.relations (side := .Commit) _ _ j₂ rfl C got g₁₅
    (by show 0 < sideWords I .commit; omega) (by show sideWords I .commit < _; omega)) fun p₃ h₃ => ?_
  refine spec_bind (tables_spec (rel := r₂ I.other) ok' (sized_signer₂ _ _ _ _) q₃.1 q₃.2 (wc ▸ h₃))
    fun ⟨w, l⟩ ⟨hw, hl, lw, ll⟩ => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  rw [batchTables_fst (sized_signer₁ _ _), ← hsh] at lu
  rw [batchTables_fst (sized_signer₂ _ _ _ _), ← hsh] at lv lw ll
  have cap : Check.Capped (Check.products sh) := by
    have := lane_le (proof := .First) ok'; rw [hsh]; constructor <;> omega
  have pr := h.proving.prover
  rw [e] at pr
  obtain ⟨lo, co, -⟩ := pr
  have li : (levelsIn st).length = 0 := by have := h.proving.counts.2.2.2.2.2.1; omega
  refine spec_bind (T.proves.prover_new sh _ _ (ownCoins S I st) cap (fun _ _ => trivial) fun _ _ => trivial) fun r hr => ?_
  cases r with
  | Err e => exact absurd hr.2 (by simp only [deref_val]; exact not_or.2 ⟨not_not.2 lu, not_not.2 lv⟩)
  | Ok y =>
  simp only [deref_val] at hr
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (T.proves.second_new sh _ _ (peerCoins S I) (Check.given₂ (I.secondTables st I.other).1.sum
    fun i => Check.Field.vals gfField ((levelsIn st).getD i 0)) cap (fun _ _ => trivial) fun _ _ => trivial) fun r hr' => ?_
  cases r with
  | Err e => exact absurd hr'.2 (by simp only [deref_val]; exact not_or.2 ⟨not_not.2 lw, not_not.2 ll⟩)
  | Ok z =>
  simp only [deref_val] at hr'
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine ⟨rfl, ⟨{ h.fixed with }, ?_, h.proving.counts, h.proving.coins, ⟨d, _, v.val.val, hu, ?_, ?_⟩, ?_,
    h.proving.streams⟩, kept_refl x, rfl⟩
  · rw [← hc]; exact { h.adding with }
  · exact hv.trans (factors_free _ _ _ _ _ _)
  · rw [lo, first_shape, ← hsh]; exact hr.2.2
  refine fun _ => ⟨by omega, w.val.val, l.val.val, ?_, ?_, ?_⟩
  · unfold Inputs.secondTables; rw [ne]; exact hw
  · unfold Inputs.secondTables; rw [ne]; exact hl
  · rw [li]; nth_rewrite 1 [second_shape]; rw [← hsh]; exact hr'.2

end Refine.Nunatak.Engine.Exchange
