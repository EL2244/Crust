import Refine.MoulinUnaided.Proof.DealKeys
import Refine.MoulinUnaided.Proof.Engine.Sample
/-! # src/deal.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {K : Kem} (hK : Encapsulates K) {n : channel.Channel} {ch : Chan} (hn : ChannelIs n ch) (hp : ch.party)
  {c C} (hc : CoinsIs c C) {L : channel.Landed} {l : Landed} {fs : List Field}
include w
theorem points_zero : deal.Points.zero ⦃ p => PointsIs p 0 ⦄ :=
  points_zero'
theorem test_values_spec {p x} (h : PointsIs p x) (t) : deal.Points.test_values p t ⦃ r =>
    Ends (fun y z => bytes y.val = z ∧ y.val.length = 33) r (testValues calls (coinOf t) x) ⦄ :=
  test_values_of w h t
theorem test_round_spec (hf : ch.parties.Fine) {x : Slice U64} {v} (hx : Holding x.val v) (hv : 6 ≤ v.length ∧ v.length ≤ 2 ^ 24) (s)
    {y : alloc.vec.Vec U8} (hy : ch.party → ch.place ∈ ch.parties.places (sideOf s) → y.val.length = 33) :
    deal.test_round x s y ⦃ r => RoundIs r ch (testRound v (sideOf s) (bytes y.val)) ⦄ :=
  test_round_of w hf hx hv s hy
theorem test_degree_spec {s k} (hl : Heard ch (dealFields s k) L l) {t : Usize} (ht : t.val ≤ (ch.parties.places s).length)
    (few : (ch.parties.places s).length ≤ 128) : deal.test_degree L t ⦃ r => Ends (fun _ _ => True) r (testDegree l t.val) ⦄ :=
  test_degree_of w hl ht few
theorem receive_test_spec {s k p} {Q : List Fp → program.Program → Prop} (hl : Heard ch (dealFields s k) L l) (old : ch.party → ¬ ch.parties.IsNew ch.place)
    (h : ∀ (y : Slice U64) v, Holding y.val v → v.length = 6 + k → program.Program.receive p y ⦃ Q v ⦄) :
    deal.receive_test p L ⦃ Q (l.values P 0 ++ l.values P 2) ⦄ :=
  receive_test_of w hl old h
theorem listed_q {i : Usize} {s} (hl : Heard ch fs L l) (hf : fs[i.val]? = some (listedQ s)) :
    channel.Landed.listed moulin_core.field.Fq.Insts.Moulin_coreFieldScalar L i ⦃ v =>
      Holding v.val (l.listed q i) ∧ v.val.length = 21 * (ch.parties.places s).length ⦄ :=
  listed_of w (c := 21) (fun y _ _ a b c => read_into_q y a b c) (by simp [Form.mod, Form.len, bitsOf_q])
    (by simp [Form.mod, Form.len, bitsOf_q]) hl hf
include hc
theorem wide_spec : deal.wide_integers c ⦃ r => Ends (fun v f => IntsAre v.val (wideMasks calls f) ∧ size (wideMasks calls f) ≤ 2 ^ 61) r
    (C.stream calls .early "wide" 0 []) ⦄ := by
  have word : bytes (Array.make 4#usize [119#u8, 105#u8, 100#u8, 101#u8]).to_slice.val = ascii "wide" := by decide
  unfold deal.wide_integers engine.params.WIDE convert.WIDE
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (early_spec hc word 0#u16) fun o ho => ?_
  replace ho : Ends _ o (C.stream calls .early "wide" 0 []) := ho
  generalize C.stream calls .early "wide" 0 [] = f at ho ⊢
  rcases f with _ | f <;> cases o <;> simp only [Ends] at ho <;> simp only [asks, bind_tc_ok]
  · exact (spec_ok _).2 ho
  subst ho
  refine spec_bind (Engine.fresh_spec (MoulinUnaided.yields_opened _ (by decide) f)) fun d hd => ?_
  refine spec_bind (Engine.chain_plain 13#usize (by decide)) fun ch hch => ?_
  refine spec_bind (Pₘ := fun i : Usize => i.val = 1301) (by unfold convert.BASE convert.CHECKS; step*) fun i hi => ?_
  have same (j) : Engine.chain calls (bytes d.val) 13 0 "wide" 0 j = wideDraw (13, 0)
      (fun j => calls.g (purpose "draw") [f.first 64, ascii "wide", le 2 j]) j := by
    rw [show bytes d.val = f.first 64 from hd]
    simp only [Engine.chain, Engine.stream, wideDraw, Nat.mul_zero, Nat.zero_add]; rfl
  refine spec_bind (Engine.wide_calls (s := "wide") (w := 13) (ascii_lit "wide" (ascii "wide")) 0#usize i (by decide) (by omega) hch rfl (by decide +kernel)) fun v hv => (spec_ok _).2 ⟨?_, ?_⟩
  · exact intsAre_iff.2 ⟨hv.1.trans hi, fun j hj => (hv.2 j (by omega)).trans (same j)⟩
  · refine Finset.sup_le fun j _ => ?_
    have := Engine.chain_le calls (bytes d.val) 13 0 "wide" 0 j
    have top : Engine.top 13 0 < 2 ^ 61 := by decide +kernel
    rw [same, Int.abs_eq_natAbs] at this
    exact (Int.ofNat_le.1 this).trans top.le
omit hc
include hn hp
theorem stored_keys_spec (s) (hs : ch.place ∈ ch.parties.places (sideOf s)) : deal.stored_keys n s ⦃ y =>
    bytes y.val = storedKeys calls ch (sideOf s) ∧ y.val.length = 32 * (ch.parties.places (sideOf s)).length ⦄ :=
  stored_keys_of w hn hp s hs
theorem add_dealt_spec {p x s} {i : Usize} (h : PointsIs p x) (hl : Heard ch fs L l) (hi : i.val + 1 = fs.length)
    (hf : fs[i.val]? = some (dealt s)) (gets : ch.place ∈ ch.parties.places s) :
    deal.Points.add_dealt p n L i ⦃ r => Ends (fun _ z => PointsIs r.2 z) r.1 (addDealt calls ch x (l.tail 1)) ⦄ :=
  add_dealt_of w hn hp h hl hi hf gets
include hc
theorem deal_spec {r R} (hr : ComIs r R) (s) (hs : (ch.parties.places (sideOf s)).length = R.N) {m : Slice U64} {x} (hm : Below P m.val x)
    {v : Slice I128} {z} (hv : IntsAre v.val z) (small : size z ≤ 2 ^ 61) : deal.deal n c s r m v ⦃ y => Ends (fun a b =>
      bytes a.1.val = b.1 ∧ PointsIs a.2 b.2 ∧ b.1.length = 36197 * (ch.parties.others (sideOf s) ch.place).length) y
      (dealOut calls ch C (sideOf s) R x z) ⦄ :=
  deal_of' w hn hp hc hr s hs hm hv small
include hK
theorem encapsulate_spec {o O' r R} (ho : ComIs o O') (hr : ComIs r R) (kind : n.parties.kind ≠ .Batch)
    (inside : (∀ i ∈ ch.parties.signers, 1 ≤ i ∧ i ≤ O'.N) ∧ ch.parties.new ≤ R.N) :
    deal.Encapsulated.new n o r c ⦃ x => Ends (SealedIs ch) x (encapsulate calls K ch C O' R) ⦄ :=
  encapsulate_of w hK hn hp hc ho hr kind inside
omit hc
theorem set_keys_spec {e mine} (he : SealedIs ch e mine) (kind : n.parties.kind ≠ .Batch) (seed : Slice U8) (ctx : Array U8 64#usize) (full : seed.val.length = 64)
    {y : Slice U8} (hy : y.val.length = 1568 * mine.length) : deal.Encapsulated.set_keys e n seed ctx y ⦃ x =>
      Ends (fun _ ch' => ChannelIs x.2.2 ch' ∧ ch' = { ch with key := ch'.key } ∧ x.2.2.parties = n.parties) x.1
        (setKeys calls K ch (bytes seed.val) (bytes ctx.val) mine (bytes y.val)) ⦄ :=
  set_keys_of w hK hn hp he kind seed ctx full hy
end Refine.MoulinUnaided.Wire
