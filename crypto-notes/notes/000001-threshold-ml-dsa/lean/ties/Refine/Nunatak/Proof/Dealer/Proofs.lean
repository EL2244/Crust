import Refine.Nunatak.Proof.Wipe
import Refine.Nunatak.Proof.Dealer.Starts
import Refine.Nunatak.Proof.Dealer.Tables
import Refine.Nunatak.Proof.Dealer.Congr
import Refine.Nunatak.Proof.Dealer.Coins
/-! # The tables, the coins and the dealer as first verifier -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

variable [nunatak.Ext] {rq : Request} {s : Sid} {A : Mat} {seedA seedB own other : Seeds} {g : Oracle} {tr : Bytes}
/-- The source of a signer's weights: the seed that the first coin shows. -/
theorem agrees_weights (G : Answers tr rq.plan g) (seed : Arr 32#usize) (C : Check.Coins Check.gfReading) {n : ℕ}
    (hn : n ≤ 2 ^ 24) (hC : C.w = weightsFrom (g (.weights (fieldAt (bytes seed.val) 0)))) (k : ℕ) :
    Check.Agrees Check.gfReading gfInst C n k (.Weights seed) := fun _ m hm => by
  obtain ⟨v, e, h⟩ := WP.spec_imp_exists (G.weights seed m (hm.le.trans hn))
  show gfInst.weights seed m ⦃ _ => _ ⦄
  rw [Check.gf_laws.2.2.2.1 seed m v e, WP.spec_ok, hC]
  exact held_weights (hm ▸ h) hn
/-- The coin of each level agrees with the model's coins and is of the kind that the level takes. -/
theorem coins_agree (G : Answers tr rq.plan g) {c co} (h : IsCoins c co) (C : Check.Coins Check.gfReading) {n : ℕ}
    (hn : n ≤ 2 ^ 24) (hw : C.w = weightsFrom (g (.weights co.1))) (hp : C.pts = points co) (level : Usize)
    (h₁ : 1 ≤ level.val) (h₅ : level.val ≤ 5) : nunatak.engine.Coins.at c level ⦃ x =>
      Check.Agrees Check.gfReading gfInst C n (level.val - 1) x ∧ ¬ Check.WrongCoin Check.gfReading (level.val - 1) x ⦄ := by
  refine WP.spec_mono (coins_at_spec h level h₁ (by omega)) fun x hx => ?_
  split at hx
  · rename_i e; subst hx
    exact ⟨agrees_weights G _ C hn (by rw [hw, h.1]) _, fun w => w (by omega)⟩
  · obtain ⟨y, rfl, e⟩ := hx
    refine ⟨fun _ _ => ⟨trivial, e.trans (hp ▸ rfl)⟩, fun w => w.elim (by omega) fun w => point_not_node (co.2 ⟨level.val - 2, by omega⟩) ?_⟩
    have w' : Check.IsNode gfOf (gf y) := w
    rw [e] at w'; exact w'
theorem first_levels_loop (H : Check.Proves Check.gfReading gfInst) (G : Answers tr rq.plan g) {c co} (h : IsCoins c co)
    {pr u l f} (C : Check.Coins Check.gfReading) (hn : pr.length ≤ 2 ^ 24) (hw : C.w = weightsFrom (g (.weights co.1)))
    (hp : C.pts = points co) (hu : C.u0 = Check.drawn Check.gfReading f 0 (Check.offset pr.sum 4)) (it V st why)
    (hi : it.start.val = 1 ∧ it.end.val = 5 ∧ it.exhausted = false) (hs : Mldsa.Gives st f 0)
    (hV : Check.SideAt V.side true pr u l C (Check.given₁ pr.sum (Check.drawn Check.gfReading f 0)) 0) :
    nunatak.engine.verifier_one_loop0 it V c st true why ⦃ r => r.2.1 = true ∧
      Check.SideAt r.1.side true pr u l C (Check.given₁ pr.sum (Check.drawn Check.gfReading f 0)) 5 ⦄ := by
  unfold nunatak.engine.verifier_one_loop0
  refine incl_loop (fun y : _ × _ × _ × _ × _ => nunatak.engine.verifier_one_loop0.body c y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun j x => x.2.2.1 = true ∧ Check.SideAt x.1.side true pr u l C (Check.given₁ pr.sum (Check.drawn Check.gfReading f 0)) (j - 1) ∧
      Mldsa.Gives x.2.1 f (Check.place Check.gfReading f 0 (Check.used pr.sum (j - 1)))) _ it _ hi.2.2 (by omega)
    (by rw [hi.1]; exact ⟨rfl, hV, hs⟩) ?_ ?_
  · rintro j it it' ⟨V, st, _, why⟩ h₁ h₅ e ⟨rfl, a, b⟩
    rw [hi.1] at h₁; rw [hi.2.1] at h₅
    simp only [nunatak.engine.verifier_one_loop0.body, e, bind_tc_ok, if_true]
    step with coins_agree G h C hn hw hp j h₁ h₅ as ⟨x, ag, good⟩
    obtain ⟨⟨r, V', st'⟩, e', post⟩ := WP.spec_imp_exists (H.first_level V pr u l C _ x st f 0 a ag (fun _ => trivial) b hu)
    simp only [e', bind_tc_ok]
    cases r with
    | Ok _ =>
      obtain ⟨-, -, a', b'⟩ := post
      rw [show j.val - 1 + 1 = j.val + 1 - 1 by omega] at a' b'
      exact ⟨_, rfl, rfl, a', b'⟩
    | Err _ => exact post.2.2.elim (fun x => absurd x.1 (by omega)) fun x => absurd x.2.1 good
  · rintro it it' ⟨V, st, _, why⟩ e ⟨rfl, a, -⟩
    rw [hi.2.1] at a
    simp only [nunatak.engine.verifier_one_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, rfl, a⟩
omit [nunatak.Ext] in
theorem coin_tags_loop {c co d} {b : alloc.vec.Vec nunatak.field.Gf256} {κ} (h : IsCoins c co) (hk : IsCoinKeys d b.val κ) :
    nunatak.engine.verifier_one_loop1 ⟨0#usize, nunatak.params.LEVELS⟩ c d b (alloc.vec.Vec.with_capacity _ nunatak.params.LEVELS) ⦃ t =>
      t.val.map gf = List.ofFn (coinTags κ co) ⦄ := by
  obtain ⟨len, at'⟩ := map_gf_at hk.2
  unfold nunatak.engine.verifier_one_loop1 nunatak.params.LEVELS
  refine index_loop (fun y : Span × _ => nunatak.engine.verifier_one_loop1.body c d b y.1 y.2)
    (fun j x => x.val.map gf = (List.ofFn (coinTags κ co)).take j) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' p hj e z
    have hj : j.val < 5 := hj
    have : p.val.length ≤ j.val := by
      have := congrArg List.length z
      rw [List.length_map] at this
      exact this.le.trans (List.length_take_le _ _)
    have big : p.val.length < Usize.max := by have := @usize_big; omega
    simp only [nunatak.engine.verifier_one_loop1.body, e, bind_tc_ok]
    step with coins_value_spec h j hj as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨w, hw⟩
    step as ⟨v, hv⟩
    step as ⟨p', hp⟩
    refine ⟨_, rfl, ?_⟩
    rw [hp, List.map_append, z, ofFn_take _ _ hj, List.map_singleton, hv, hy, hx, hw, at' _ hj, hk.1]; rfl
  · rintro it it' p e z
    simp only [nunatak.engine.verifier_one_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, z.trans (List.take_of_length_le (by simp))⟩
omit [nunatak.Ext] in
theorem lane_shape_plan {r p} (h : IsPlan r p) (ok : p.Ok) (proof) : nunatak.engine.lane_shape proof r.fresh r.attempts.len ⦃ sh =>
    Check.products sh = laneProducts proof p.fresh p.attempts.length ⦄ := by
  have len : r.attempts.len.val = p.attempts.length := by simpa [nats] using congrArg List.length h.attempts
  obtain ⟨a, -, b, -⟩ := ok
  refine WP.spec_mono (relations.laneShape proof _ _ (h.fresh ▸ a) (len ▸ b)) fun sh e => ?_
  rw [← h.fresh, ← len]; exact e
/-- The dealer's final pair of signer i's proof, and its tags on the coins of that proof. -/
theorem verifier_one_spec (H : Check.Proves Check.gfReading gfInst) (L' : Check.GfLaws) (W : CoinWords) (G : Answers tr rq.plan g)
    {k k' sid r n c} (i : Signer) (who : Bool) (hi : who = decide (i = 0)) (K : Keyed k sid s own) (K' : Keyed k' sid s other)
    (h : IsPlan r rq.plan) (ok : rq.plan.Ok) {L} (hL : HoldsBoth rq L n c) :
    nunatak.engine.verifier_one k k' sid who r n c ⦃ o => ∃ u v t, o = .Ok ((u, v), t) ∧
      let tb := batchTables rq fun side k j => Adder.signerRel₁ side.shape i (L side k j)
      let co := (other s).coins i
      (gf u, gf v) = Check.Field.pair₁ gfField tb.1 tb.2.1 tb.2.2 (weightsFrom (g (.weights co.1))) ((own s).proof i) (points co) ∧
      t.val.val.map gf = List.ofFn (coinTags ((own s).coinKeys i) co) ⦄ := by
  obtain ⟨hn, pn, pc⟩ := hL
  obtain ⟨a, -, b, -⟩ := id ok
  simp only [Engine.cap] at a b
  have sz := sized_signer₁ i L
  have fst := batchTables_fst (rq := rq) sz
  obtain ⟨c₁, c₂⟩ := lane_le (proof := .First) ok
  unfold nunatak.engine.verifier_one
  step with lane_shape_plan h ok as ⟨sh, hsh⟩
  have part : (match n with
      | none => Result.ok none
      | some s => do let p ← nunatak.adder.signer_dealer .Nonce s; Result.ok (some p)) ⦃ (o : Option nunatak.adder.Part) =>
      (o.isSome ↔ 0 < rq.plan.fresh) ∧ ∀ P ∈ o, IsPart P (20 * rq.plan.fresh)
        (flat .nonce fun k j => Adder.signerRel₁ (Side.shape .nonce) i (L .nonce k j)) ⦄ := by
    cases n with
    | none => simp only [WP.spec_ok]; exact ⟨hn, fun _ x => by cases x⟩
    | some x =>
      step with relations.signerDealer .Nonce _ x _ i (by omega) (pn x rfl) as ⟨P, hP⟩
      exact ⟨hn, fun _ e => by cases e; exact hP⟩
  step with part as ⟨o, ho, po⟩
  step with relations.signerDealer .Commit _ c _ i (by omega) pc as ⟨P, hP⟩
  simp only [core.option.Option.as_ref, bind_tc_ok]
  step with tables_spec ok sz ho po hP as ⟨u, l, tu, tl, lu, ll⟩
  obtain ⟨u⟩ := u
  obtain ⟨l⟩ := l
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [← fst] at hsh c₁ c₂
  have new (C given) := H.first_new sh u.deref l.deref C given ⟨by rw [hsh]; omega, by rw [hsh]; omega⟩
    (fun _ _ => trivial) fun _ _ => trivial
  obtain ⟨x, e, -⟩ := WP.spec_imp_exists (new ⟨0, 0, 0, 0⟩ 0)
  simp only [e, WP.spec_ok, hsh] at new
  simp only [e, bind_tc_ok]
  cases x with
  | Err _ => exact (new ⟨0, 0, 0, 0⟩ 0).2.elim (absurd (vec_deref u ▸ lu)) (absurd (vec_deref l ▸ ll))
  | Ok V =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with label_of "coins" who i hi (by decide) (by decide) as ⟨y₁, h₁⟩
    step with hidden_spec W K' i y₁.deref (vec_deref y₁ ▸ h₁) as ⟨co, hco⟩
    step with label_of "proof" who i hi (by decide) (by decide) as ⟨y₂, h₂⟩
    obtain ⟨st, e₂, f, hst, hf⟩ := WP.spec_imp_exists (K.seed.proof s i k sid y₂.deref 0#u32 rfl K.named (vec_deref y₂ ▸ h₂) rfl)
    simp only [e₂, bind_tc_ok, core.ops.range.RangeInclusive.new]
    let C : Check.Coins Check.gfReading := ⟨weightsFrom (g (.weights ((other s).coins i).1)), points ((other s).coins i),
      Check.drawn Check.gfReading f 0 (Check.offset (batchTables rq fun side k j => Adder.signerRel₁ side.shape i (L side k j)).1.sum 4), 0⟩
    step with first_levels_loop H G hco C (by omega) rfl rfl rfl ⟨1#usize, nunatak.params.LEVELS, false⟩ V st .Proof
      ⟨rfl, by show nunatak.params.LEVELS.val = 5; unfold nunatak.params.LEVELS; rfl, rfl⟩ hst (new C _).2 as ⟨V', fine, why, good, hV⟩
    rw [if_pos good]
    step with coins_last_spec hco as ⟨ρ, hρ⟩
    obtain ⟨z, e₃, post⟩ := WP.spec_imp_exists (H.first_finish V' _ _ _ C f 0 5 ρ hV trivial hρ rfl)
    simp only [e₃, bind_tc_ok]
    cases z with
    | Err _ => exact post.elim (fun x => absurd rfl x.1) fun x => (point_not_node (((other s).coins i).2 4) (by
        have w : Check.IsNode gfOf (gf ρ) := x.2.2
        rw [hρ] at w; exact w)).elim
    | Ok q =>
      simp only [bind_tc_ok]
      step with label_of "coin-keys" who i hi (by decide) (by decide) as ⟨y₃, h₃⟩
      step with coin_keys_spec K i y₃.deref (vec_deref y₃ ▸ h₃) as ⟨d, bs, hk⟩
      step with coin_tags_loop hco hk as ⟨t, ht⟩
      have : Clears (nunatak.zeroize.Zeroize.Blanket nunatak.field.Gf256.Insts.ZeroizeDefaultIsZeroes) := ⟨fun _ => L'.1.wipe.1⟩
      have wipe : zeroize.Zeroize.Blanket.zeroize nunatak.field.Gf256.Insts.ZeroizeDefaultIsZeroes d ⦃ _ => True ⦄ :=
        this.returns d
      step with wipe
      step
      simp only [zeroize.Zeroizing.new, bind_tc_ok, WP.spec_ok]
      refine ⟨q.1, q.2, ⟨t⟩, rfl, ?_, ht⟩
      rw [← tu, ← tl, ← vec_deref u, ← vec_deref l]
      exact post.2.2.2.2.trans (pair₁_gf c₁ _ _ _ _ fun j => (hf j).trans (drawn_gf f j).symm)
theorem nonce_part_spec {d} (h : IsDeal A rq s seedA seedB d) (second : Bool) {n : Option nunatak.adder.Shares}
    (hn : n.isSome ↔ 0 < rq.plan.fresh) (pn : ∀ x ∈ n, HoldsLocal .Nonce (20 * rq.plan.fresh)
      (flat .nonce (localAtDealer A rq s seedA seedB (if second then 1 else 0) .nonce)) x) (a : rq.plan.fresh ≤ 64) :
    nunatak.engine.nonce_dealer_part d.nonce n second ⦃ o => (o.isSome ↔ 0 < rq.plan.fresh) ∧ ∀ P ∈ o,
      IsPart P (20 * rq.plan.fresh) (flat .nonce fun k j => if second then
        Adder.dealerRel₂ (Side.shape .nonce) (localAtDealer A rq s seedA seedB 1 .nonce k j)
        else Adder.dealerRel₁ (Side.shape .nonce) (localAtDealer A rq s seedA seedB 0 .nonce k j)) ⦄ := by
  obtain ⟨hd, pd⟩ := h.nonce
  unfold nunatak.engine.nonce_dealer_part
  cases e : d.nonce with
  | none => simp only [WP.spec_ok]; exact ⟨by rw [e] at hd; exact hd, fun _ x => by cases x⟩
  | some q =>
    have S := pd q e
    cases n with
    | none => simp only [WP.spec_ok]; exact ⟨hn, fun _ x => by cases x⟩
    | some x =>
      cases second
      · simp only [Bool.false_eq_true, if_false]
        step with relations.dealer .Nonce _ q.ia q.draw.carry x _ false (by omega) S.index.1.1 S.shapes.1.1 (pn x rfl)
          (fun c hc i hi => ⟨(S.own c hc i hi).1, (S.own c hc i hi).2.1⟩) as ⟨P, hP⟩
        exact ⟨hn, fun _ e => by cases e; exact hP⟩
      · simp only [if_true]
        step with relations.dealer .Nonce _ q.ib q.dealt.carry x _ true (by omega) S.index.2.1 S.shapes.2.2.1 (pn x rfl)
          (fun c hc i hi => (S.own c hc i hi).2.2) as ⟨P, hP⟩
        exact ⟨hn, fun _ e => by cases e; exact hP⟩
theorem own_proof_spec (H : Check.Proves Check.gfReading gfInst) (G : Digests rq.plan s g) (ok : rq.plan.Ok) {d v}
    (h : IsDeal A rq s seedA seedB d) (hv : IsViews A rq s seedA seedB v) (y : Slice U8) (hy : y.val.length = dealtLen rq.plan) :
    nunatak.engine.Deal.own_proof d v y ⦃ o => ∃ run, o = .Ok run ∧ Starts (A := A) (rq := rq) (s := s) (seedA := seedA)
      (seedB := seedB) run (g (.digest (seedB s).salt s (.dealt (dealtOf rq.plan (bytes y.val))))) ⦄ := by
  obtain ⟨a, -, b, -⟩ := id ok
  simp only [Engine.cap] at a b
  have s₁ := sized_dealer₁ (localAtDealer A rq s seedA seedB 0)
  have s₂ := sized_dealer₂ (localAtDealer A rq s seedA seedB 1)
  have f₁ := batchTables_fst (rq := rq) s₁
  have f₂ := batchTables_fst (rq := rq) s₂
  obtain ⟨c₁, c₂⟩ := lane_le (proof := .Dealer) ok
  unfold nunatak.engine.Deal.own_proof
  simp only [core.option.Option.as_ref, bind_tc_ok]
  step with nonce_part_spec h false hv.1.1 hv.1.2.1 a as ⟨un, hun, pun⟩
  step with relations.dealer .Commit _ d.commit.ia d.commit.draw.carry v.c1 _ false (by omega) h.commit.index.1.1
    h.commit.shapes.1.1 hv.1.2.2 (fun c hc i hi => ⟨(h.commit.own c hc i hi).1, (h.commit.own c hc i hi).2.1⟩) as ⟨uc, puc⟩
  step with nonce_part_spec h true hv.2.1 hv.2.2.1 a as ⟨vn, hvn, pvn⟩
  step with relations.dealer .Commit _ d.commit.ib d.commit.dealt.carry v.c2 _ true (by omega) h.commit.index.2.1
    h.commit.shapes.2.2.1 hv.2.2.2 (fun c hc i hi => (h.commit.own c hc i hi).2.2) as ⟨vc, pvc⟩
  step with lane_shape_plan h.plan ok as ⟨sh, hsh⟩
  step with tables_spec ok s₁ hun pun puc as ⟨u, u', tu, tu', lu, lu'⟩
  step with tables_spec ok s₂ hvn pvn pvc as ⟨w, w', tw, tw', lw, lw'⟩
  obtain ⟨u⟩ := u
  obtain ⟨w⟩ := w
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [f₂, ← f₁] at lw
  rw [← f₁] at hsh c₁ c₂
  have new (C) := H.prover_new sh u.deref w.deref C ⟨by rw [hsh]; omega, by rw [hsh]; omega⟩
    (fun _ _ => trivial) fun _ _ => trivial
  obtain ⟨x, e, -⟩ := WP.spec_imp_exists (new ⟨0, 0, 0, 0⟩)
  simp only [e, WP.spec_ok, hsh] at new
  simp only [e, bind_tc_ok]
  cases x with
  | Err _ => exact (new ⟨0, 0, 0, 0⟩).2.elim (absurd (vec_deref u ▸ lu)) (absurd (vec_deref w ▸ lw))
  | Ok P =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨l₁, h₁⟩
    obtain ⟨t₁, e₁, g₁⟩ := WP.spec_imp_exists (h.keys.1.seed.proofDealer s d.ka d.sid l₁ 0#u32 rfl h.keys.1.named
      (by rw [h₁]; rfl) rfl)
    simp only [e₁, bind_tc_ok]
    step as ⟨l₂, h₂⟩
    obtain ⟨t₂, e₂, g₂⟩ := WP.spec_imp_exists (h.keys.2.seed.proofDealer s d.kb d.sid l₂ 0#u32 rfl h.keys.2.named
      (by rw [h₂]; rfl) rfl)
    simp only [e₂, bind_tc_ok]
    step with chain_new_spec h.keys.2 G ok y hy as ⟨ch, hch⟩
    exact ⟨_, rfl, ⟨u.deref.val, w.deref.val, fun C => (new C).2.2, vec_deref u ▸ tu, vec_deref w ▸ tw⟩, g₁, g₂, rfl, hch⟩

end Refine.Nunatak.Engine
