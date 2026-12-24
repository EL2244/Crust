import Refine.MoulinMajorityFull.Proof.LinkKeysPlaced
import Refine.MoulinMajorityFull.Proof.LinkKeysReplay
import Refine.MoulinMajorityFull.Proof.LinkKeysTold
open _root_.Rust MoulinMajority
open moulin_majority_full.link moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

variable {x : link.Link} {H : Here G} {s : Stage}

@[step] theorem link.Link.key_run_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    (hk : ¬ H.bare → ∀ j ∈ H.l.task.partners H.l.party, (H.keys j).length = 64) :
    x.key_run ⦃ x' => x'.line = x.line ∧ x'.passed = x.passed ∧ (H.bare → x' = x) ∧
      (¬ H.bare → LinkIs x' { H with runs := keyRuns H } s) ⦄ := by
  exact key_run_main f hx hl hn hk

@[step] theorem link.Link.own_run_keys_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hn : H.l.n ≠ 0)
    (hr : s ≠ .committed → x.run_keys.val ≠ [] → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) :
    x.own_run_keys ⦃ r => bytes r.val = if s = .committed then [] else (H.l.task.partners H.l.party).flatMap H.runs ⦄ := by
  exact own_main f hx hn hr

@[step] theorem link.Link.key_hashes_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    (hr : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) :
    x.key_hashes ⦃ r => bytes r.val = (H.l.task.partners H.l.party).flatMap (toldOf H) ⦄ := by
  exact key_hashes_main f hx hl hn hr

omit X in
@[step] theorem link.Link.seed_spec (hx : LinkIs x H .shows) (c : Usize) (hc : c.val < H.seeds.length)
    (hs : ∀ y ∈ H.seeds, y.length = 64) :
    x.seed c ⦃ r => bytes r.val = H.seeds[c.val] ⦄ := by
  have e := hx.seeds rfl
  have hl := seeds_flatten_length H.seeds hs
  have hlen : 64 * c.val + 64 ≤ x.seeds.val.length := by
    have := congrArg List.length e
    simp only [bytes, List.length_map] at this
    rw [this, hl]; nlinarith
  have hrk : link.RUN_KEY.val = 64 := by simp [link.RUN_KEY]
  have hmax : x.seeds.val.length ≤ Usize.max := x.seeds.property
  unfold link.Link.seed
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step*
  all_goals try scalar_tac
  rw [r_post, s_post, i_post, hrk, ← seeds_flatten_block H.seeds hs c.val hc, ← e]
  simp [bytes, List.slice, List.map_take, List.map_drop]

omit X in
@[step] theorem link.Link.may_show_spec (hx : LinkIs x H .early) (hbatch : H.l.task.attempts ≠ 0) (hrun : H.l.runBelow.isLeft)
    (hn : H.l.n = 1) (hstart : H.l.start = 0) (hkind : x.quorum.val.kind = .Batch ∨ x.quorum.val.kind = .Packed)
    (seeds : secret.Secret (alloc.vec.Vec U8)) (hs : bytes seeds.val = H.seeds.flatten) :
    x.may_disclose seeds ⦃ x' => x'.line = x.line ∧ LinkIs x' H .shows ⦄ := by
  have hf := hx.round_eq nofun
  have hm := hx.mode
  unfold Link.may_disclose
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have e1 : task.Kind.is_batch x.quorum.val.kind = ok true := by rcases hkind with e | e <;> rw [e] <;> rfl
  have e2 : x.round = 2#usize := by scalar_tac
  have e3 : massert (x.round = 2#usize) = ok () := by simp [massert, e2]
  have e4 : massert True = ok () := by simp [massert]
  simp only [e1, bind_tc_ok, e3, e4]
  have hm' : x.mode.val = if H.bare then 2 else 0 := by simpa [modeOf] using hm
  have hsh : H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft := ⟨hbatch, by omega, hrun⟩
  split
  · apply (spec_ok _).2
    refine ⟨rfl, hx.group, hx.place, hx.keys, hx.sid, hx.digest, .inl hf, (fun _ => hx.runs (by simp)),
      (fun h => by cases h), (fun h => by cases h), (fun _ => hs), ?_, (fun _ => hsh)⟩
    simp only [modeOf, if_true]
    split_ifs at hm' ⊢ <;> simp_all [DISCLOSES, link.CLOSED]
  · apply (spec_ok _).2
    refine ⟨rfl, hx.group, hx.place, hx.keys, hx.sid, hx.digest, .inl hf, (fun _ => hx.runs (by simp)),
      (fun h => by cases h), (fun h => by cases h), (fun _ => hs), ?_, (fun _ => hsh)⟩
    simp only [modeOf, if_true]
    split_ifs at hm' ⊢ <;> simp_all [link.CLOSED]

@[step] theorem link.placed_spec {c : quorum.Quorum} {t : MoulinMajority.Task G} (f : LinkFits t) (hc : QuorumIs c t)
    (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8)))
    (hk : ∀ j ∈ t.partyList, 64 * G.point j ≤ keys.val.val.length) :
    link.placed keys c ⦃ r => (bytes r.val).length = 64 * (allParties t).length ∧
      (∀ k (hk : k < t.partyList.length), blockAt 64 k (bytes r.val) = blockAt 64 (G.point t.partyList[k] - 1) (bytes keys.val.val)) ∧
      (∀ k, t.partyList.length ≤ k → k < (allParties t).length → blockAt 64 k (bytes r.val) = List.replicate 64 0) ⦄ := by
  exact placed_main f hc keys hk

@[step] theorem link.Link.replaying_spec {t : MoulinMajority.Task G} (f : LinkFits t) (l : link.line.Line) (c : alloc.sync.Arc quorum.Quorum)
    (hc : QuorumIs c.val t) (p : Usize) (hp : p.val < (allParties t).length) (shown : Slice U8) (dl : Option (alloc.sync.Arc packed.deal.PackedDeals))
    (hsm : shown.val.length % 64 = 0) :
    link.Link.replaying l c p shown dl ⦃ x' => x'.line = l ∧ x'.quorum = c ∧ x'.place = p ∧ x'.keys.val.val = [] ∧
      x'.mode = link.REPLAYS ∧ x'.round.val = 1 ∧ x'.seeds.val = [] ∧ x'.passed.val = 0 ∧
      x'.rid.val = List.replicate 64 0#u8 ∧ x'.digest.val = List.replicate 64 0#u8 ∧ x'.deals = dl ∧
      (bytes x'.run_keys.val).length = 64 * (allParties t).length ∧
      ∀ k (hk : k < (partnersOf t p.val).length), 64 * k < shown.val.length →
        blockAt 64 (partnersOf t p.val)[k] (bytes x'.run_keys.val) = blockAt 64 k (bytes shown.val) ⦄ := by
  exact replaying_main f l c hc p hp shown dl hsm
end Refine.MoulinMajorityFull
