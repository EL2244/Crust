import Refine.GlazeLevers.Proof.Desk.Loops
import Refine.GlazeLevers.Statement.Hub
import Refine.GlazeLevers.Proof.Pool.Values
/-! # The calls on a block -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical Finset
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open GlazeJoined GlazeJoined.Coord
open GlazeLasting.Desk (Summed link_val owned_get text_length erase_succ)
open GlazeLasting (Built)
open GlazeSamples (Beside.Laws frame)
open GlazeSamples.Desk (Small)
open GlazeLevers.Pool (Ask)
open GlazeLasting.Desk (sized_spec add_parts_spec add_checks_spec totals_spec summed_spec least_spec fp_bytes_spec verifies)
open GlazeLasting.Inner

variable [X : glaze_lasting_levers.Ext]
def blk (b : coordinator.Block) : GlazeSamples.Block := ⟨deskOf b.inner, b.proofs.val.map partsOf⟩
/-- What each block that calls reach keeps. -/
structure Fine (g : glaze_joined.keys.Group) (Γ : Setting) (b : coordinator.Block) : Prop where
  (inner : Good g Γ b.inner) (group : b.group = g) (head : text b.head = head (blk b).d.sid (blk b).d.block ∧ b.head.val.length = 12)
  (block : b.block.val = (blk b).d.block) (size : b.size.val = Γ.signers)
  (picks : b.picks.val.map (·.map (·.val)) = (blk b).d.picks.map (·.map (·.score))) (sums : Holds b.sums.val ((blk b).d.scores.map List.sum))
  (proofs : ∀ p ∈ b.proofs.val, Small (Γ.T - 1) (partsOf p))

omit X in
theorem requests_spec' [Beside.Laws] (w64 : Words64) (Z : check.BYTES ⦃ r => r.val = 179 ⦄) (hd : Slice U8) (hh : hd.val.length = 12) (x : Replies)
    (pr : Slice coordinator.Parts) (T : Usize) (hx : x.val.length ≤ 32 ∧ ∀ y ∈ owned x.val, (x.val.length - 1) * 179 ≤ y.length)
    (hT : 1 ≤ T.val ∧ T.val ≤ x.val.length) (hp : pr.val.length = x.val.length ∧ ∀ p ∈ pr.val, Small (T.val - 1) (partsOf p)) :
    let P := pr.val.map partsOf; let t := x.val.length
    coordinator.requests hd x pr T ⦃ r => owned r.val = (List.range t).map fun j => bytes hd.val ++
      ((List.range t).erase j).flatMap (fun l => ((owned x.val)[l]!.drop (179 * if l < j then j - 1 else j)).take 179) ++
      (verified j t T.val).flatMap (P[·]!.1) ++ (verified j t T.val).zipIdx.flatMap fun (l, i) => frame P[l]!.2[i]! ⦄ := by
  intro P t
  have := usize_big
  generalize hf : (fun j => bytes hd.val ++ ((List.range t).erase j).flatMap (fun l => ((owned x.val)[l]!.drop (179 * if l < j then j - 1 else j)).take 179) ++
    (verified j t T.val).flatMap (P[·]!.1) ++ (verified j t T.val).zipIdx.flatMap fun (l, i) => frame P[l]!.2[i]!) = f
  unfold coordinator.requests coordinator.requests_loop
  refine index_loop _ (fun i (s : Vec (Vec U8)) => owned s.val = (List.range i).map f) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · intro j it it' v hj e k1
    have hj : j.val < x.val.length := by simpa using hj
    have lv : v.val.length = j.val := by simpa [owned] using congrArg List.length k1
    simp only [coordinator.requests_loop.body, e, bind_tc_ok, add_checks_eq]
    step as ⟨r0, e0⟩
    step with Z as ⟨w, hw⟩
    step with add_checks_spec w64 r0 x j w ⟨hj, hx.1⟩ (by omega) (hw ▸ hx.2) (by rw [e0]; omega) as ⟨r1, e1, l1⟩
    step with verifies j x.len T (by simpa using hj) (by simpa using hx.1) hT.1 (by simpa using hT.2) as ⟨pl, hpl⟩
    rw [show x.len.val = t by simp [t]] at hpl
    have lp : pl.val.length = T.val - 1 := by simpa [verified] using congrArg List.length hpl
    step with add_proofs_spec w64 r1 pr pl.deref ⟨by simpa using lp.le, by omega, fun l m => hp.1 ▸ verified_lt (by omega)
      (by rw [← hpl]; exact List.mem_map.2 ⟨l, by simpa using m, rfl⟩)⟩ hp.2 (by rw [e0] at l1; omega) as ⟨r2, g2⟩
    rw [deref_val, hpl] at g2
    step as ⟨u, eu⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← k1, List.map_singleton, ← hf, eu]
    simp only [owned, List.map_append, List.map_singleton]
    rw [← text, g2, e1, text, e0, hw]; rfl
  · intro it it' v e k
    simp only [coordinator.requests_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [t] using k⟩

variable {g : glaze_joined.keys.Group} {A Φ} (w64 : Words64) (h : Built g A Φ)
include w64 h
theorem new_spec' (p : glaze_joined.pool.Public) (b : Usize) (x : Replies) :
    coordinator.Block.new g p b x ⦃ r => r.map blk =
      (if p.set.length = (setting g A Φ).signers then (Desk.start cshake (setting g A Φ) (bytes p.sid.val) (nats p.set.val) b.val (owned x.val)).map (⟨·, []⟩) else none) ∧
      ∀ d ∈ r, Fine g (setting g A Φ) d ⦄ := by
  unfold coordinator.Block.new
  step with GlazeLasting.Inner.new_spec w64 h p b x as ⟨o, h1, h2⟩
  by_cases hp : p.set.length = (setting g A Φ).signers
  swap
  · rw [if_neg hp] at h1 ⊢
    cases o with
    | none => simp
    | some d => cases h1
  rw [if_pos hp] at h1 ⊢
  rw [← h1]
  cases o with
  | none => simp
  | some d =>
    have e := h1.symm
    unfold Desk.start at e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    have e := (Option.some.inj e).symm
    simp only [branch_some, bind_tc_ok]
    step with head_spec p.sid b as ⟨hd, o1, o2⟩
    refine ⟨rfl, ?_⟩
    rintro _ ⟨⟩
    exact ⟨h2 d rfl, rfl, ⟨by rw [blk, e]; exact o1, o2⟩, by rw [blk, e], by simpa using hp, by rw [blk, e]; rfl, by rw [blk, e]; exact ⟨nofun, rfl⟩, nofun⟩
variable {b : coordinator.Block} (k : Fine g (setting g A Φ) b)
include k
theorem seeds_spec' (M : Slice U8) (hM : M.length < 2 ^ 32) (x : Replies) (hx : x.length < 2 ^ 32) : b.take_seeds M x ⦃ r =>
    (r.1, (blk r.2).d) = (blk b).d.takeSeeds cshake (setting g A Φ) (bytes M.val) (owned x.val) ∧ r.2.proofs = b.proofs ∧ Fine g (setting g A Φ) r.2 ⦄ := by
  unfold coordinator.Block.take_seeds
  step with GlazeLasting.Inner.take_seeds_spec w64 h k.inner M hM x hx as ⟨o, d, h1, h2⟩
  have e : (deskOf d).sid = (deskOf b.inner).sid ∧ (deskOf d).block = (deskOf b.inner).block ∧ (deskOf d).picks = (deskOf b.inner).picks ∧
      (deskOf d).scores = (deskOf b.inner).scores := by
    rw [show deskOf d = _ from congrArg Prod.snd h1]; unfold Desk.takeSeeds; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨h1, h2, k.group, ⟨?_, k.head.2⟩, ?_, k.size, ?_, ?_, k.proofs⟩ <;> simp only [blk, e]
  exacts [k.head.1, k.block, k.picks, k.sums]
theorem score_spec' (x : Vec (Option glaze_joined.steer.Pick)) (hx : PicksOk (setting g A Φ) x) : b.score_request x ⦃ r =>
    (text r.1, (blk r.2).d) = (blk b).d.scoreRequest (setting g A Φ) (x.val.map (·.map pickOf)) ∧ r.2.proofs = b.proofs ∧ Fine g (setting g A Φ) r.2 ⦄ := by
  have := x.property
  unfold coordinator.Block.score_request
  refine spec_bind (Pₘ := fun v : Vec (Option U64) => v.val = x.val.map (·.map (·.score))) ?_ fun v hv => ?_
  · unfold coordinator.Block.score_request_loop
    refine index_loop _ (fun j (v : Vec (Option U64)) => v.val = (x.val.take j).map (·.map (·.score))) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' v hj e k1
      have hj : j.val < x.val.length := by simpa using hj
      have lv : v.val.length = j.val := by rw [k1]; simp; omega
      simp only [coordinator.Block.score_request_loop.body, e, bind_tc_ok]
      step as ⟨o, eo⟩
      refine spec_bind (Pₘ := fun s => s = o.map (·.score)) (by cases o <;> simp [coordinator.score_of]) fun s es => ?_
      step as ⟨u, eu⟩
      exact ⟨_, rfl, by rw [eu, k1, List.take_succ_eq_append_getElem hj, List.map_append, es, eo]; rfl⟩
    · intro it it' v e k1
      simp only [coordinator.Block.score_request_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using k1⟩
  step with GlazeLasting.Inner.score_request_spec w64 h k.inner x hx as ⟨o, d, h1, h2⟩
  have e : deskOf d = _ := congrArg Prod.snd h1
  refine ⟨h1, h2, k.group, ⟨?_, k.head.2⟩, ?_, k.size, ?_, ?_, k.proofs⟩ <;> simp only [blk, e]
  exacts [k.head.1, k.block, by simp [hv, Desk.scoreRequest, Function.comp_def, pickOf], ⟨nofun, rfl⟩]
theorem scores_spec' (x : Replies) (hx : ∀ y ∈ x.val, y.length < 2 ^ 32) : b.take_scores x ⦃ r =>
    (r.1, (blk r.2).d) = (blk b).d.takeScores (setting g A Φ) (owned x.val) ∧ r.2.proofs = b.proofs ∧ Fine g (setting g A Φ) r.2 ⦄ := by
  unfold coordinator.Block.take_scores
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, k.group]
  step with GlazeLasting.Inner.take_scores_spec w64 h k.inner x hx as ⟨o, d, h1, h2⟩
  have h0 := h1
  unfold Desk.takeScores at h0
  split at h0 <;> obtain ⟨rfl, e⟩ := Prod.mk.inj h0
  · rename_i v hv
    obtain ⟨_, -, hv⟩ := Option.bind_eq_some_iff.1 hv
    simp only [if_true]
    rw [totals_eq]
    step with totals_spec w64 x hx g.row.core.per_block hv as ⟨s, hs⟩
    refine ⟨h1, h2, rfl, ⟨?_, k.head.2⟩, ?_, k.size, ?_, ?_, k.proofs⟩ <;> simp only [blk, e]
    exacts [k.head.1, k.block, k.picks, by rw [List.map_map]; exact hs]
  · simp only [Bool.false_eq_true, if_false]
    refine (spec_ok _).2 ⟨h1, rfl, h2, rfl, ⟨?_, k.head.2⟩, ?_, k.size, ?_, ?_, k.proofs⟩ <;> simp only [blk, e]
    exacts [k.head.1, k.block, k.picks, k.sums]
theorem prove_spec' (j n : Usize) : b.prove_request j n ⦃ r => text r = (blk b).proveRequest j.val n.val ⦄ := by
  have big := w64.max
  unfold coordinator.Block.prove_request
  step with GlazeLasting.Inner.prove_request_spec w64 h k.inner j as ⟨o, ho, lo⟩
  simp only [lift, bind_tc_ok]
  step as ⟨u, eu⟩
  rw [text, eu, bytes_append, ← text, ho, to_slice_val, Glaze.two_bytes]; rfl
omit k in
theorem window_spec (p : Slice (Option U64)) (s : Slice Fp) (last : Slice (Option Fp)) {v} (a : Usize) (hl : s.val.length ≤ p.val.length ∧ a.val + s.val.length ≤ last.val.length)
    (hs : Words s.val) (hw : List.Forall₂ (Option.Rel fun x y => Canon x ∧ fp x = y) last.val v) : coordinator.in_window g p s last a ⦃ r => nats r.val =
      (List.range s.val.length).filter fun k => p.val[k]!.isSome ∧ ∃ x ∈ v[a.val + k]!, InWindow (setting g A Φ) [fp s.val[k]!, x] ⦄ := by
  have big := w64.max; have := last.property
  unfold coordinator.in_window coordinator.in_window_loop
  refine index_loop _ (fun j (u : Vec Usize) => u.val.length ≤ j ∧ nats u.val = (List.range j).filter fun k => p.val[k]!.isSome ∧
      ∃ x ∈ v[a.val + k]!, InWindow (setting g A Φ) [fp s.val[k]!, x]) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro k it it' u hk e ⟨h0, h1⟩
    have hk : k.val < s.val.length := by simpa using hk
    simp only [coordinator.in_window_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    rw [List.range_succ, List.filter_append, ← h1, List.filter_singleton, getElem!_pos p.val _ (by omega), ← eo]
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, by omega, by simp⟩
    | some y =>
      simp only [Option.isSome_some, if_true]
      step as ⟨f, ef⟩; step as ⟨i, ei⟩; step as ⟨o, eo⟩
      have rel := Pool.rel_at hw i.val
      rw [getElem!_pos last.val _ (by omega), ← eo, ei] at rel
      refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∃ x ∈ v[a.val + k.val]!, InWindow (setting g A Φ) [fp s.val[k.val]!, x]) ?_ fun b hb => ?_
      · generalize v[a.val + k.val]! = z at rel
        cases rel with
        | none => exact (spec_ok _).2 (by simp)
        | @some f1 z q =>
          simp only [coordinator.passes, lift, bind_tc_ok]
          refine spec_mono (Built.in_window h (Array.make 2#usize [f, f1]).to_slice fun w m => ?_) fun b hb => by rw [hb, getElem!_pos s.val _ hk, ← ef]; simp [q.2]
          rcases (by simpa using m : w = f ∨ w = f1) with rfl | rfl
          exacts [hs _ (ef ▸ List.getElem_mem _), q.1]
      split <;> rename_i d
      · step as ⟨w, ew⟩
        exact ⟨_, rfl, by rw [ew]; simp; omega, by rw [ew, decide_eq_true (hb.1 d)]; simp [nats]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [decide_eq_false fun z => d (hb.2 z)]; simp⟩
  · intro it it' u e hv
    simp only [coordinator.in_window_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv.2⟩
theorem passing_spec' [Pools] {p a u} (H : HubIs p a u) : b.passing p ⦃ r => nats r.val = passing (setting g A Φ) (blk b) a u ⦄ := by
  have big := w64.max; have nb := GlazeLasting.Inner.numbers h; have := k.block; have sc := k.inner.scores.1
  have ep : g.row.core.per_block.val = (setting g A Φ).per := rfl
  have ls : b.sums.val.length = b.inner.scores.val.length := by simpa [blk, deskOf] using congrArg List.length k.sums.2
  have lp : b.picks.val.length = b.inner.picks.val.length := by simpa [blk, deskOf] using congrArg List.length k.picks
  have ll : p.last.val.length = a.L.coins := H.last.1.length_eq.trans H.last.2
  have el : p.request.layout.per_block.val = a.L.per := (congrArg (·.per) H.request.layout.shape).symm
  have most := (Lay.sizes H.request.layout.fits.1).2.2.2.2.1
  unfold coordinator.Block.passing passing
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, k.group]
  split <;> rename_i q
  · rw [if_pos fun z => by scalar_tac]; exact (spec_ok _).2 rfl
  have per : a.L.per = (setting g A Φ).per := by scalar_tac
  refine spec_bind ((Pools.reads H).2.2.2.2.1 b.block) fun c hc => ?_
  rw [k.block] at hc
  split <;> rename_i d
  swap
  · rw [if_pos fun z => d (hc.2 z.2)]; exact (spec_ok _).2 rfl
  rw [if_neg (not_not.2 ⟨per, hc.1 d⟩)]
  have room : ((blk b).d.block + 1) * a.L.per ≤ a.L.coins := by rw [Layout.coins, mul_comm a.L.per]; exact Nat.mul_le_mul_right _ (hc.1 d).1
  rw [Nat.succ_mul, per, ← k.block, ← ep] at room
  step as ⟨n, en⟩
  refine spec_mono (window_spec w64 h _ _ _ n (by simp only [deref_val]; omega) (by rw [deref_val]; exact k.sums.1) (by rw [deref_val]; exact H.last.1)) fun r hr => ?_
  rw [hr]
  simp only [deref_val, ls, en, k.block, ep]
  rw [show (blk b).d.scores.length = b.inner.scores.val.length by simp [blk, deskOf]]
  refine List.filter_congr fun j hj => decide_eq_decide.2 ?_
  have hj := List.mem_range.1 hj
  have e1 := congrArg (·[j]!.isSome) k.picks
  rw [Base.map_at _ _ _ (by omega), Base.map_at _ _ _ (by simp [blk, deskOf]; omega), Option.isSome_map, Option.isSome_map,
    ← getElem!_pos _ j, ← getElem!_pos _ j] at e1
  have e2 := congrArg (·[j]!) k.sums.2
  rw [Base.map_at _ _ _ (by omega), Base.map_at _ _ _ (by simp [blk, deskOf]; omega), ← getElem!_pos _ j, ← getElem!_pos _ j] at e2
  rw [e1, e2]
  simp [InWindow, add_comm]
theorem call_spec' [Pools] {p a u} (H : HubIs p a u) : b.call p ⦃ r => r.map (·.val) = call (setting g A Φ) (blk b) a u ⦄ := by
  unfold coordinator.Block.call
  step with passing_spec' w64 h k H as ⟨v, hv⟩
  rw [first_least_eq]
  refine spec_mono (least_spec b.picks.deref v.deref (fun j => (blk b).d.picks[j]!.elim 0 (·.score)) fun j m => ?_) fun r hr => by rw [hr, deref_val, hv]; rfl
  simp only [deref_val] at m ⊢
  have : j.val ∈ passing (setting g A Φ) (blk b) a u := hv ▸ List.mem_map_of_mem m
  unfold passing at this
  split at this
  · cases this
  obtain ⟨c1, c2⟩ := List.mem_filter.1 this
  have lp : b.picks.val.length = (blk b).d.picks.length := by simpa using congrArg List.length k.picks
  have lt : j.val < (blk b).d.picks.length := by have := k.inner.scores.1; simp [blk, deskOf] at c1 ⊢; omega
  have e1 := List.getElem_of_eq k.picks (i := j.val) (by simp; omega)
  simp only [List.getElem_map] at e1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true c2).1
  rw [hy]; rw [getElem!_pos (blk b).d.picks _ lt] at hy
  rw [hy] at e1
  obtain ⟨z, z1, z2⟩ := Option.map_eq_some_iff.1 e1
  exact ⟨by omega, z, z1, z2.symm⟩
variable [Beside.Laws]
theorem weigh_spec' (p : coordinator.Pool) (n m : ℕ) (hn : claims.Lanes.count p.request.layout ⦃ r => r.val = n ⦄ ∧ n ≤ 2 ^ 20)
    (hm : p.request.listed g ⦃ r => r.val = m ∧ r.val < 2 ^ 14 ⦄) (x : Replies) (hx : ∀ y ∈ x.val, y.length < 2 ^ 32) :
    b.weigh_request p x ⦃ r => Fine g (setting g A Φ) r.2 ∧ r.2.inner = b.inner ∧ match (blk b).weighRequest (setting g A Φ) n m (owned x.val) with
      | some y => r.1.map text = some y.1 ∧ r.2.proofs.val.map partsOf = y.2
      | none => r.1 = none ∧ r.2 = b ⦄ := by
  have big := w64.max; have nb := GlazeLasting.Inner.numbers h; have := k.size; have l := link_val; have hh := k.head.2
  have ls : (blk b).d.set.length = b.size.val := by rw [k.size, ← k.inner.set]; simp [blk, deskOf]
  have et : g.row.core.t.val = (setting g A Φ).T := rfl
  unfold coordinator.Block.weigh_request GlazeSamples.Block.weighRequest
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, k.group, sized_eq, summed_eq, add_parts_eq]
  rw [ls, owned_length]
  step with hn.1 as ⟨c, hc⟩
  subst hc
  refine spec_bind (Pₘ := fun r : Usize => r.val = (44 * c.val + 7) / 8) (fp_bytes_spec c hn.2) fun i hi => ?_
  have := hn.2
  step as ⟨e, he⟩
  step with hm as ⟨a, ha, la⟩
  subst ha
  step as ⟨u, hu⟩
  have he : e.val = 22 + (44 * c.val + 7) / 8 := by omega
  rw [← he, ← hu, guard]
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 ⟨k, rfl, rfl, rfl⟩
  have cx : x.val.length = b.size.val := by scalar_tac
  step with sized_spec x u false as ⟨s, hs⟩
  simp only [Bool.false_eq_true, false_imp_iff, and_true] at hs
  split <;> rename_i d
  swap
  · rw [if_neg fun z => d (hs.2 z.2)]; exact (spec_ok _).2 ⟨k, rfl, rfl, rfl⟩
  have all := hs.1 d
  rw [if_pos (And.intro cx all)]
  step with summed_spec w64 x glaze_joined.wire.LINK c (by omega) hn.2 (fun y z => by have := all y z; omega) as ⟨o, ho⟩
  simp only [Option.bind_eq_bind, Option.bind_some, l] at ho ⊢
  rw [← Option.bind_assoc]
  generalize Option.bind (α := Unit) _ _ = q at ho ⊢
  cases ho with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 ⟨k, rfl, rfl, rfl⟩
  | @some s v hs =>
    simp only [branch_some, bind_tc_ok, vec_clone, Option.bind_some]
    step as ⟨t, ht⟩
    step with proofs_spec w64 x e u t hx ⟨by omega, all⟩ as ⟨o, o1, o2⟩
    rw [ht, et, show u.val - e.val = a.val by omega] at o1
    rw [← o1]
    cases o with
    | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 ⟨k, rfl, rfl, rfl⟩
    | some pr =>
      simp only [branch_some, bind_tc_ok]
      step with add_parts_spec w64 b.head x 0#usize glaze_joined.wire.LINK (by scalar_tac) ⟨by omega, fun y z => by have := all y z; omega⟩ (by omega) as ⟨o1, e1, l1⟩
      step with put_fps_spec s.deref _ (by rw [deref_val]; exact hs) (by have := hs.length; simp; omega) as ⟨w, w1, w2⟩
      have : o1.val.length + w.deref.val.length ≤ Usize.max := by simp at w2; rw [deref_val]; scalar_tac
      step as ⟨o3, e3⟩
      refine ⟨⟨k.inner, rfl, k.head, k.block, k.size, k.picks, k.sums, by rw [← et, ← ht]; exact o2 pr rfl⟩, ?_, rfl⟩
      rw [Option.map_some, text, e3, bytes_append, ← text, e1, deref_val, ← text, w1, k.head.1, l]; simp
theorem answer_spec' (Z : check.BYTES ⦃ r => r.val = 179 ⦄) (x : Replies) : b.answer_requests x ⦃ r =>
    r.map (owned ·.val) = (blk b).answerRequests (setting g A Φ) (owned x.val) ⦄ := by
  have big := w64.max; have nb := GlazeLasting.Inner.numbers h; have := k.size; have hh := k.head.2
  have ls : (blk b).d.set.length = b.size.val := by rw [k.size, ← k.inner.set]; simp [blk, deskOf]
  have et : g.row.core.t.val = (setting g A Φ).T := rfl
  unfold coordinator.Block.answer_requests GlazeSamples.Block.answerRequests
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, k.group, sized_eq]
  rw [ls, owned_length, show (blk b).proofs.length = b.proofs.val.length from List.length_map _]
  refine spec_bind (Pₘ := fun e : Usize => e.val = (b.size.val - 1) * 179) ?_ fun e he => ?_
  · unfold coordinator.checks
    rw [if_neg (by scalar_tac)]
    step as ⟨i, hi⟩; step with Z as ⟨c, hc⟩; step as ⟨e, he⟩
    rw [he, hi, hc]
  rw [← he, guard]
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 rfl
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 rfl
  have c1 : x.val.length = b.size.val := by scalar_tac
  have c2 : b.proofs.val.length = b.size.val := by scalar_tac
  step with sized_spec x e true as ⟨s, hs⟩
  split <;> rename_i d
  swap
  · rw [if_neg fun z => d (hs.2 fun y m => ⟨(z.2.2 y m).ge, z.2.2 y m⟩)]; exact (spec_ok _).2 rfl
  have all := fun y m => (hs.1 d y m).2
  rw [if_pos (And.intro c1 (And.intro c2 all)), ← c1, ← k.head.1, ← et]
  refine spec_bind (requests_spec' w64 Z b.head.deref (by simpa using hh) x b.proofs.deref g.row.core.t ⟨by omega, fun y z => by rw [c1, ← he, all y z]⟩ (by omega)
    ⟨by simp [c1, c2], by simpa [et] using k.proofs⟩) fun r hr => (spec_ok _).2 ?_
  rw [Option.map_some, hr, deref_val, deref_val]; rfl

end Refine.GlazeLevers.Desk
