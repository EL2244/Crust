import Refine.Nunatak.Proof.Dealer.Sealed
import Refine.Nunatak.Proof.Dealer.Proofs
/-! # The dealer's message -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

variable [nunatak.Ext] {rq : Request} {s : Sid} {A : Mat} {seedA seedB : Seeds} {g : Oracle} {tr : Bytes}
theorem final_of {u v} {t : alloc.vec.Vec nunatak.field.Gf256} {x : FinalPair gfField} {T : Fin 5 → GF} (a : (gf u, gf v) = x)
    (b : t.val.map gf = List.ofFn T) : nunatak.engine.final_bytes (u, v) t.deref ⦃ z =>
      bytes z.val.val = finalBytes x T ∧ z.val.val.length = 224 ⦄ := by
  have n : t.val.length = 5 := (List.length_map gf).symm.trans ((congrArg List.length b).trans List.length_ofFn)
  subst a
  refine WP.spec_mono (final_bytes_spec u v t.deref (by rw [deref_val]; omega)) fun z f => ?_
  rw [deref_val, b] at f
  exact ⟨f, (bytes_length _).symm.trans ((congrArg List.length f).trans (finalBytes_length (gf u, gf v) T))⟩
theorem proof_parts_spec (H : Check.Proves Check.gfReading gfInst) (L : Check.GfLaws) (W : CoinWords) (G : Answers tr rq.plan g)
    (ok : rq.plan.Ok) {d v} (D : IsDeal A rq s seedA seedB d) (V : IsViews A rq s seedA seedB v) (run : nunatak.engine.DealerRun)
    (small : run.chain.digests.val.length < 2 ^ 30 ∧ run.levels.val.length < 2 ^ 30) :
    nunatak.engine.Deal.proof_parts d v run ⦃ o => ∃ y₁ y₂, o = .Ok (y₁, y₂) ∧
      let own (j : Signer) := batchTables rq fun side k i => Adder.signerRel₁ side.shape j (localAtDealer A rq s seedA seedB j side k i)
      let c₁ := (seedB s).coins 0; let c₂ := (seedA s).coins 1
      bytes y₁.val.val = bytes run.chain.digests.val ++ finalBytes (Check.Field.pair₁ gfField (own 1).1 (own 1).2.1 (own 1).2.2
        (weightsFrom (g (.weights c₂.1))) ((seedB s).proof 1) (points c₂)) (coinTags ((seedB s).coinKeys 1) c₂) ∧
      bytes y₂.val.val = bytes run.levels.val ++ finalBytes (Check.Field.pair₁ gfField (own 0).1 (own 0).2.1 (own 0).2.2
        (weightsFrom (g (.weights c₁.1))) ((seedA s).proof 0) (points c₁)) (coinTags ((seedA s).coinKeys 0) c₁) ⦄ := by
  have m := usize_big
  unfold nunatak.engine.Deal.proof_parts
  simp only [core.option.Option.as_ref, bind_tc_ok]
  obtain ⟨_, e₁, u₁, v₁, t₁, rfl, a₁, b₁⟩ := WP.spec_imp_exists (verifier_one_spec H L W G 0 true rfl D.keys.1 D.keys.2 D.plan ok V.1)
  obtain ⟨_, e₂, u₂, v₂, t₂, rfl, a₂, b₂⟩ := WP.spec_imp_exists (verifier_one_spec H L W G 1 false rfl D.keys.2 D.keys.1 D.plan ok V.2)
  simp only [e₁, e₂, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new]
  step with final_of a₂ b₂ as ⟨z₂, f₂, l₂⟩
  step with joined_spec run.chain.digests.deref z₂.val.deref (by rw [deref_val, deref_val]; omega) as ⟨y₁, g₁⟩
  step with final_of a₁ b₁ as ⟨z₁, f₁, l₁⟩
  step with joined_spec run.levels.deref z₁.val.deref (by rw [deref_val, deref_val]; omega) as ⟨y₂, g₂⟩
  refine ⟨⟨y₁⟩, ⟨y₂⟩, rfl, ?_, ?_⟩
  · rw [g₁, deref_val, deref_val, bytes_append, f₂]
  · rw [g₂, deref_val, deref_val, bytes_append, f₁]
theorem deals_spec (H : Check.Proves Check.gfReading gfInst) (L : Check.GfLaws) (keys) (x : Slice U8) {keyA keyB}
    (h : Asked keys rq A keyA keyB seedA seedB g)
    (hx : bytes x.val = requestBytes (bytes keys.tr.val) rq ++ tagsOn seedA seedB (g (.sid rq))) :
    nunatak.engine.dealer keys x ⦃ r => ∃ y₁ y₂ v, r = .Ok (y₁, y₂) ∧
      Common.fixed g (dealer A rq (g (.sid rq)) seedA seedB keyA keyB) = PMF.pure v ∧
      oneOf rq.plan (bytes y₁.val) = v.1.1 ∧ (bytes y₁.val).drop (oneLen rq.plan) = b32Bytes v.1.2 ∧
      twoOf rq.plan (bytes y₂.val) = v.2.1 ∧ (bytes y₂.val).drop (twoLen rq.plan) = b32Bytes v.2.2 ⦄ := by
  have ok := h.plan
  obtain ⟨_, e₀, p₀⟩ := WP.spec_imp_exists (deal_new_spec keys x h (by simp [tagsOn, b32Bytes_length]) hx)
  rw [if_pos rfl] at p₀
  obtain ⟨d, rfl, D⟩ := p₀
  have G := h.digests; have S := h.seals
  generalize g (.sid rq) = s at D G S ⊢
  obtain ⟨y, e₁, ny, hy⟩ := WP.spec_imp_exists (dealt_bytes_spec ok D)
  obtain ⟨v, e₂, V⟩ := WP.spec_imp_exists (views_spec D)
  obtain ⟨_, e₃, run, rfl, ⟨u, w, hP, hu, hw⟩, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, hl, hc⟩ :=
    WP.spec_imp_exists (own_proof_spec H G ok D V y.val.deref (by rw [deref_val, ny]))
  rw [deref_val, hy] at hc
  obtain ⟨ns, cap⟩ := dealer_shape (A := A) (s := s) (seedA := seedA) (seedB := seedB) ok
  obtain ⟨_, e₄, run', rfl, dg, lv⟩ := WP.spec_imp_exists (run_levels_spec (dealerTable A rq s seedA seedB 0).2.2
    (dealerTable A rq s seedA seedB 1).2.2 H L h.oracles G ns cap run d.sid D.keys.1.named hP h₁ h₂ hl hc)
  rw [hu, hw] at dg lv
  have off := offset_le cap.1 (k := 5) le_rfl
  obtain ⟨_, e₅, z₁, z₂, rfl, a₁, a₂⟩ := WP.spec_imp_exists (proof_parts_spec H L h.coins h.oracles ok D V run'
    ⟨by rw [← bytes_length, dg, digests_length, chainAfter_length]; norm_num,
      by rw [← bytes_length, lv, levelsBytes_length, ← ns]; omega⟩)
  rw [dg] at a₁; rw [lv] at a₂
  obtain ⟨⟨y₁, y₂⟩, e₆, b₁, b₂⟩ := WP.spec_imp_exists (sealed_spec D S ok h.mat h.a h.b z₁.val.deref y.val.deref z₂.val.deref
    (chainAfter_length 5) (by rw [deref_val]; exact a₁) (by rw [deref_val]; exact a₂)
    (fun i hi j hj => proofLevel_zero _ _ hi j (ns ▸ hj))
    (by rw [deref_val]; exact ⟨ny, hy⟩))
  unfold nunatak.engine.dealer
  simp only [e₀, e₁, e₂, e₃, e₄, e₅, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.as_ref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  show (d.sealed keys z₁.val.deref y.val.deref z₂.val.deref >>= fun p => Result.ok (core.result.Result.Ok p)) ⦃ _r => _ ⦄
  rw [e₆, bind_tc_ok]
  refine (WP.spec_ok _).2 ⟨y₁, y₂, ((_, _), _, _), rfl, ?_, b₁.1, b₁.2, b₂.1, b₂.2⟩
  unfold dealer
  refine (fixed_seq (p := proveFS ..) (fixed_proveFS g s _ _ _ _ _ _ _ _ _) _).trans ?_
  show PMF.pure _ = PMF.pure _
  congr <;> (funext i; fin_cases i <;> rfl)
theorem refused {keys} {x : Slice U8} {e} (h : nunatak.engine.Deal.new keys x ⦃ o => o = .Err e ⦄) :
    nunatak.engine.dealer keys x ⦃ r => r = .Err e ⦄ := by
  obtain ⟨_, e₀, rfl⟩ := WP.spec_imp_exists h
  unfold nunatak.engine.dealer
  simp [e₀, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- Deal.new up to the test of the party: the request that the bytes hold, if any. -/
theorem deal_new_early (keys) (x : Slice U8) (hx : x.val.length < 2 ^ 30) (e : nunatak.Abort)
    (h : ∀ (rq : Request) (t : Bytes), rq.plan.Ok → rq.plan.old.Nodup → t.length = 64 →
      bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t →
      keys.party.val ≠ (rq.plan.roles 0).val ∧ e = .Order)
    (h' : (∀ (rq : Request) (t : Bytes), rq.plan.Ok → rq.plan.old.Nodup → t.length = 64 →
      bytes x.val ≠ requestBytes (bytes keys.tr.val) rq ++ t) →
      e = .Malformed) : nunatak.engine.Deal.new keys x ⦃ o => o = .Err e ⦄ := by
  unfold nunatak.engine.Deal.new
  have T : nunatak.engine.REQUEST_TAG.val = 32 := by simp [nunatak.engine.REQUEST_TAG]
  step as ⟨a, ea⟩
  split
  · rename_i l
    rw [h' fun rq t _ _ n w => by have := congrArg List.length w; simp at this l; omega]
    exact (WP.spec_ok _).2 rfl
  rename_i l
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step as ⟨y, z, ny, nz, ey, ez⟩
  have yz : y.val ++ z.val = x.val := by rw [ey, ez, List.take_append_drop]
  have split : bytes x.val = bytes y.val ++ bytes z.val := by rw [← bytes_append, yz]
  have n : (bytes z.val).length = 64 := by rw [bytes_length]; scalar_tac
  obtain ⟨o, eo, po⟩ := WP.spec_imp_exists (forms.readRequest keys.tr y (by simp at ny ec ⊢; omega))
  rw [eo, bind_tc_ok]
  match o, po with
  | none, po =>
    rw [h' fun rq t ok on nt w => po rq ok on (List.append_inj_left' (split.symm.trans w) (n.trans nt.symm))]
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some (r, n₁, n₂), ⟨rq, P, ok, _, _, w⟩ =>
    obtain ⟨d, rfl⟩ := h rq _ ok P.once n (by rw [split, w])
    have : r.roles.dealer ≠ keys.party := fun q => d (by rw [← q]; exact P.roles.1)
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    show (if r.roles.dealer != keys.party then _ else _) ⦃ _o => _ ⦄
    rw [if_pos (by simpa using this)]
    exact (WP.spec_ok _).2 rfl
theorem requestBytes_short {tr : Bytes} (htr : tr.length = 64) (ok : rq.plan.Ok) : (requestBytes tr rq).length < 2 ^ 20 := by
  have h₁ := ok.2.1; have h₂ := ok.2.2.1
  have : (rq.plan.old.flatMap fun o => b64Bytes o.1 ++ le 4 o.2.val).length = 68 * rq.plan.old.length := by
    simp [List.length_flatMap, b64Bytes_length, le, Nat.mul_comm]
  unfold Engine.cap at h₁ h₂
  simp only [requestBytes, planBytes, List.length_append, List.length_cons, this, List.length_map, b32Bytes_length, htr,
    show (lab "request").length = 15 by decide]
  omega
theorem deals (H : Check.Proves Check.gfReading gfInst) (L : Check.GfLaws) : Deals where
  malformed keys x hx h := refused (deal_new_early keys x hx _ (fun rq t a o b c => (h rq t a o b c).elim) fun _ => rfl)
  other keys x rq t ok once n hx d := by
    have := requestBytes_short (tr := bytes keys.tr.val) (by simp) ok
    refine refused (deal_new_early keys x (by rw [← bytes_length, hx, List.length_append]; omega) _
      (fun rq' t' ok' _ n' w => ?_) fun h => (h rq t ok once n hx).elim)
    obtain rfl := requestBytes_inj ok ok' (List.append_inj_left' (hx.symm.trans w) (n.trans n'.symm))
    exact ⟨d, rfl⟩
  untagged keys x _ _ _ _ _ ok once me a b G n hx d := refused (deal_new_untagged keys x ok once me a b G n hx d)
  deals keys x _ _ _ _ _ _ _ h hx := deals_spec H L keys x h hx

end Refine.Nunatak.Engine
