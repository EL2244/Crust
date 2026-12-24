import Refine.MoulinMajorityFull.Proof.LinkKeysOwn
open MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem wc_val (n : Usize) : (alloc.vec.Vec.with_capacity U8 n).val = [] := rfl

theorem told_loop_spec {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s) (hn : H.l.n ≠ 0)
    (hr : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (keys : Slice U8) (hk : bytes keys.val = ((partnersOf H.l.task x.place.val).map fun q => H.runs (placeParty H.l.task q H.l.party)).flatten)
    (partners : alloc.vec.Vec Usize) (hp : nats partners.val = partnersOf H.l.task x.place.val)
    (hashes : alloc.vec.Vec U8) (k : Usize) (hk0 : k.val ≤ (partnersOf H.l.task x.place.val).length)
    (hinv : bytes hashes.val = (((partnersOf H.l.task x.place.val).take k.val).map fun q => toldOf H (placeParty H.l.task q H.l.party)).flatten) :
    link.key_hashes_loop x.rid x.quorum.val x.place keys partners hashes k ⦃ r =>
      bytes r.val = ((partnersOf H.l.task x.place.val).map fun q => toldOf H (placeParty H.l.task q H.l.party)).flatten ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hc := hx.group
  have hrid := hx.sid hn
  have hplen : partners.val.length = (partnersOf H.l.task x.place.val).length := by
    have := congrArg List.length hp; simp only [nats, List.length_map] at this; exact this
  have hN := allParties_length_le f.ok f.task
  have hbig := Code.usize_big
  have hPN := partnersOf_length_le H.l.task x.place.val
  have h64 : ∀ q ∈ partnersOf H.l.task x.place.val, (H.runs (placeParty H.l.task q H.l.party)).length = 64 := by
    intro q hq
    have e := partnersOf_placeParty f.task hpl H.l.party
    rw [hseat] at e
    apply hr
    rw [← e]
    exact List.mem_map_of_mem hq
  have hkl : keys.val.length = 64 * (partnersOf H.l.task x.place.val).length := by
    have := congrArg List.length hk
    simp only [bytes, List.length_map] at this
    rw [this, seeds_flatten_length _ (by
      intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact h64 q hq), List.length_map]
  have hrk : link.RUN_KEY.val = 64 := by simp [link.RUN_KEY]
  have t192 : ∀ q, (toldOf H q).length = 192 := fun q => by simp [toldOf, Stream.read]
  unfold link.key_hashes_loop
  refine loop.spec_decr_nat (fun y => (partnersOf H.l.task x.place.val).length - y.2.val)
    (fun y => y.2.val ≤ (partnersOf H.l.task x.place.val).length ∧
      bytes y.1.val = (((partnersOf H.l.task x.place.val).take y.2.val).map fun q => toldOf H (placeParty H.l.task q H.l.party)).flatten)
    _ _ _ ?_ ⟨hk0, hinv⟩
  rintro ⟨hs, kk⟩ ⟨a1, a2⟩
  unfold link.key_hashes_loop.body
  dsimp only at *
  split
  · rename_i lt
    have lt' : kk.val < (partnersOf H.l.task x.place.val).length := by scalar_tac
    step as ⟨i1, hi1⟩
    rw [if_pos (by simp only [Slice.len]; scalar_tac)]
    obtain ⟨hoN, hoP, hoS⟩ := keys_partnersOf_at f.task hpl lt'
    step as ⟨other, ho1⟩
    have hov : other.val = (partnersOf H.l.task x.place.val)[kk.val] := by
      have := congrArg (·[kk.val]?) hp
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (by omega : kk.val < partners.val.length),
        List.getElem?_eq_getElem lt', Option.map_some, Option.some.injEq] at this
      rw [ho1]; exact this
    have hoN' : other.val < (allParties H.l.task).length := by rw [hov]; exact hoN
    step with link.lower_first_spec x.place other as ⟨lf, hlf⟩
    have l2 : lf.val.length = 2 := by simp
    step as ⟨low, hlow⟩
    step as ⟨high, hhigh⟩
    have vl : low.val = min x.place.val other.val := by
      have := congrArg (·[0]?) hlf; simp only [List.getElem?_map] at this
      rw [hlow]; simpa [List.getElem?_eq_getElem (by omega : 0 < lf.val.length)] using this
    have vh : high.val = max x.place.val other.val := by
      have := congrArg (·[1]?) hlf; simp only [List.getElem?_map] at this
      rw [hhigh]; simpa [List.getElem?_eq_getElem (by omega : 1 < lf.val.length)] using this
    step with link.block_spec keys kk (by omega) as ⟨bl, hbl⟩
    simp only [Std.lift, bind_tc_ok]
    step with quorum_wide_spec f.ok f.task f.points hc low (by rw [vl]; omega) as ⟨a3, ha3⟩
    step with quorum_wide_spec f.ok f.task f.points hc high (by rw [vh]; omega) as ⟨a4, ha4⟩
    step with g_under_spec bl (spells_toStr "key" (by decide +kernel)) _ as ⟨s5, hs5⟩
    step with ReadsAt.bytes (Opens.at hs5) 192#usize (by norm_num) as ⟨pr, hpr, hpr2⟩
    have hsl : hs.val.length = 192 * kk.val := by
      have := congrArg List.length a2
      simp only [bytes, List.length_map] at this
      rw [this, List.length_flatten, List.map_map]
      have : ∀ q ∈ (partnersOf H.l.task x.place.val).take kk.val, (List.length ∘ fun q => toldOf H (placeParty H.l.task q H.l.party)) q = 192 :=
        fun q _ => t192 _
      rw [List.map_congr_left this, List.map_const', List.sum_replicate, List.length_take]
      simp; omega
    have hprl : pr.val.length = 192 := by simp
    step with Code.extend_spec hs pr.to_slice (by simp [hsl, Array.to_slice]; omega) as ⟨hs', hhs'⟩
    step as ⟨k1, hk1⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [hhs', hk1, List.take_succ_eq_append_getElem lt']
    simp only [bytes, List.map_append] at a2 ⊢
    rw [a2]
    simp only [List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_cancel_left_eq]
    have hb2 : bytes bl.val = H.runs (placeParty H.l.task (partnersOf H.l.task x.place.val)[kk.val] H.l.party) := by
      rw [hbl]
      have := seeds_flatten_block ((partnersOf H.l.task x.place.val).map fun q => H.runs (placeParty H.l.task q H.l.party))
        (by intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact h64 q hq) kk.val (by simp; omega)
      rw [List.getElem_map] at this
      rw [← this, ← hk]
      simp [bytes, List.map_take, List.map_drop]
    have e1 : (Array.to_slice pr).val = pr.val := by simp [Array.to_slice]
    rw [show List.map byte (Array.to_slice pr).val = bytes pr.val by rw [e1]; rfl, hpr2]
    rw [placeParty_eq _ hoN] at hb2 ⊢
    simp only [← hov] at hb2 ⊢
    have hj : (allParties H.l.task)[other.val] ∈ H.l.task.partners H.l.party := by
      rw [← hseat]; simp only [hov]; exact hoS
    have hnum := number_lt_iff f.ok f.task hpl hoN'
    rw [hseat] at hnum
    have hne' : other.val ≠ x.place.val := by rw [hov]; exact hoP
    unfold toldOf Link.ends
    rw [← hb2]
    rcases Nat.lt_or_gt_of_ne hne' with c | c
    · rw [if_neg (fun h => absurd (hnum.1 h) (by omega))]
      rw [min_eq_right c.le] at vl; rw [max_eq_left c.le] at vh
      simp only [vl] at ha3; simp only [vh, hseat] at ha4
      simp [parts, Array.to_slice, Array.make, ha3, ha4, hrid]
    · rw [if_pos (hnum.2 c)]
      rw [min_eq_left c.le] at vl; rw [max_eq_right c.le] at vh
      simp only [vl, hseat] at ha3; simp only [vh] at ha4
      simp [parts, Array.to_slice, Array.make, ha3, ha4, hrid]
  · rename_i ge
    have e : kk.val = (partnersOf H.l.task x.place.val).length := by scalar_tac
    simp only [spec_ok]
    rw [a2, e, List.take_length]

theorem key_hashes_main {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    (hr : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) :
    x.key_hashes ⦃ r => bytes r.val = (H.l.task.partners H.l.party).flatMap (toldOf H) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hc := hx.group
  have hN := allParties_length_le f.ok f.task
  have hbig := Code.usize_big
  have e2 := partnersOf_placeParty f.task hpl H.l.party
  rw [hseat] at e2
  unfold link.Link.key_hashes
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with own_main f hx hn (fun _ _ => hr) as ⟨ow, how⟩
  rw [if_neg hl, List.flatMap_def, ← e2, List.map_map] at how
  unfold link.key_hashes
  step with quorum_partners_spec hc f.small x.place as ⟨ps, hps⟩
  have hPN := partnersOf_length_le H.l.task x.place.val
  have owl : ow.val.length ≤ 64 * 256 := by
    have := congrArg List.length how
    simp only [bytes, List.length_map] at this
    rw [this, seeds_flatten_length _ (by
      intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      apply hr; rw [← e2]; exact List.mem_map_of_mem hq), List.length_map]
    omega
  have hT : link.TOLD.val = 192 := by simp [link.TOLD]
  have hR : link.RUN_KEY.val = 64 := by simp [link.RUN_KEY]
  have hlen' : (alloc.vec.Vec.deref ow).len.val = ow.val.length := by simp [pads_vec_deref_val]
  step*
  refine spec_mono (told_loop_spec f hx hn hr (alloc.vec.Vec.deref ow)
    (by simpa [pads_vec_deref_val, Function.comp_def] using how) ps hps (alloc.vec.Vec.with_capacity U8 _) 0#usize (by simp)
    (by simp [bytes, wc_val])) ?_
  intro r hr'
  rw [hr', List.flatMap_def, ← e2, List.map_map]
  rfl
end Refine.MoulinMajorityFull
