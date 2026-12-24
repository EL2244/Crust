import Refine.GlazeLasting.Statement.Desk
import Refine.GlazeLasting.Proof.Desk.Sums
import Refine.GlazeLasting.Proof.Desk.Inner
/-! # The calls on a block -/
noncomputable section
namespace Refine.GlazeLasting.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open GlazeJoined GlazeJoined.Coord

variable [X : glaze_lasting.Ext]
def blk (b : coordinator.Block) : Block := ⟨deskOf b.inner, owned b.proofs.val⟩
/-- What each block that calls reach keeps. -/
structure Fine (g : glaze_joined.keys.Group) (Γ : Setting) (b : coordinator.Block) : Prop where
  (inner : Good g Γ b.inner) (group : b.group = g) (head : text b.head = head (blk b).d.sid (blk b).d.block ∧ b.head.val.length = 12)
  (block : b.block.val = (blk b).d.block) (size : b.size.val = Γ.signers)
  (picks : b.picks.val.map (·.map (·.val)) = (blk b).d.picks.map (·.map (·.score))) (sums : Holds b.sums.val ((blk b).d.scores.map List.sum))
  (proofs : ∀ y ∈ owned b.proofs.val, y.length < 2 ^ 32)
def Verifies : Prop := ∀ j t T : Usize, j.val < t.val → t.val ≤ 32 → 1 ≤ T.val → T.val ≤ t.val →
  strings.verified j t T ⦃ r => nats r.val = verified j.val t.val T.val ⦄

theorem requests_spec' (w64 : Words64) (V : Verifies) (hd : Slice U8) (hh : hd.val.length = 12) (x pr : Replies) (w a T : Usize)
    (hx : x.val.length ≤ 32 ∧ ∀ y ∈ owned x.val, (x.val.length - 1) * w.val ≤ y.length) (hw : w.val ≤ 2 ^ 16) (hT : 1 ≤ T.val ∧ T.val ≤ x.val.length)
    (hp : pr.val.length = x.val.length ∧ ∀ y ∈ owned pr.val, a.val ≤ y.length) :
    let P := (owned pr.val).map (·.drop a.val); let t := x.val.length
    coordinator.requests hd x w pr a T ⦃ r => r.map (owned ·.val) = do
      guard (∀ j < t, ∀ l ∈ verified j t T.val, P[l]!.length < 2 ^ 16)
      pure <| (List.range t).map fun j => bytes hd.val ++
        ((List.range t).erase j).flatMap (fun l => ((owned x.val)[l]!.drop (w.val * if l < j then j - 1 else j)).take w.val) ++
        (verified j t T.val).flatMap fun l => two P[l]!.length ++ P[l]! ⦄ := by
  intro P t
  have := usize_big
  generalize hf : (fun j => bytes hd.val ++ ((List.range t).erase j).flatMap (fun l => ((owned x.val)[l]!.drop (w.val * if l < j then j - 1 else j)).take w.val) ++
    (verified j t T.val).flatMap fun l => two P[l]!.length ++ P[l]!) = f
  unfold coordinator.requests
  refine spec_bind (Pₘ := fun s : Vec (Vec U8) × Bool => (s.2 = true → owned s.1.val = (List.range t).map f) ∧
    (s.2 = true ↔ ∀ j < t, ∀ l ∈ verified j t T.val, P[l]!.length < 2 ^ 16)) ?_ ?_
  · unfold coordinator.requests_loop
    refine index_loop _ (fun i (s : Vec (Vec U8) × Bool) => s.1.val.length = i ∧ (s.2 = true → owned s.1.val = (List.range i).map f) ∧
      (s.2 = true ↔ ∀ j < i, ∀ l ∈ verified j t T.val, P[l]!.length < 2 ^ 16)) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
    · rintro j it it' ⟨v, o⟩ hj e ⟨lv, k1, k2⟩
      have hj : j.val < x.val.length := by simpa using hj
      dsimp only at lv k1 k2
      simp only [coordinator.requests_loop.body, e, bind_tc_ok]
      step as ⟨r0, e0⟩
      step with add_checks_spec w64 r0 x j w ⟨hj, hx.1⟩ hw hx.2 (by rw [e0]; omega) as ⟨r1, e1, l1⟩
      step with V j x.len T (by simpa using hj) (by simpa using hx.1) hT.1 (by simpa using hT.2) as ⟨pl, hpl⟩
      rw [show x.len.val = t by simp [t]] at hpl
      have lp : pl.val.length ≤ 32 := by have := congrArg List.length hpl; simp [verified] at this; omega
      step with add_proofs_spec w64 r1 pr a pl.deref ⟨by simpa using lp, fun l m => hp.1 ▸ verified_lt (by omega)
        (by rw [← hpl]; exact List.mem_map.2 ⟨l, by simpa using m, rfl⟩)⟩ hp.2 (by rw [e0] at l1; omega) as ⟨b, r2, g1, g2⟩
      rw [deref_val, hpl] at g1 g2
      step as ⟨u, eu⟩
      refine ⟨_, rfl, by rw [eu]; simp [lv], fun z => ?_, by simp only [Bool.and_eq_true, k2, g1, Nat.forall_lt_succ_right]; rfl⟩
      obtain ⟨z1, z2⟩ := Bool.and_eq_true_iff.1 z
      rw [List.range_succ, List.map_append, ← k1 z1, List.map_singleton, ← hf, eu]
      simp only [owned, List.map_append, List.map_singleton]
      rw [← text, g2 z2, e1, text, e0]; rfl
    · rintro it it' ⟨v, o⟩ e k
      simp only [coordinator.requests_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [t] using k.2⟩
  rintro ⟨s, o⟩ ⟨k1, k2⟩
  dsimp only at k1 k2
  show WP.spec (if _ then _ else _) _
  split <;> rename_i c
  · rw [spec_ok, guard, if_pos (k2.1 c), ← k1 c]; rfl
  · rw [spec_ok, guard, if_neg (mt k2.2 c)]; rfl

variable {g : glaze_joined.keys.Group} {A Φ} (w64 : Words64) (h : Built g A Φ)
include w64 h
theorem new_spec' (p : glaze_joined.pool.Public) (b : Usize) (x : Replies) :
    coordinator.Block.new g p b x ⦃ r => r.map blk =
      (if p.set.length = (setting g A Φ).signers then (Desk.start cshake (setting g A Φ) (bytes p.sid.val) (nats p.set.val) b.val (owned x.val)).map (⟨·, []⟩) else none) ∧
      ∀ d ∈ r, Fine g (setting g A Φ) d ⦄ := by
  unfold coordinator.Block.new
  step with Inner.new_spec w64 h p b x as ⟨o, h1, h2⟩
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
  step with Inner.take_seeds_spec w64 h k.inner M hM x hx as ⟨o, d, h1, h2⟩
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
  step with Inner.score_request_spec w64 h k.inner x hx as ⟨o, d, h1, h2⟩
  have e : deskOf d = _ := congrArg Prod.snd h1
  refine ⟨h1, h2, k.group, ⟨?_, k.head.2⟩, ?_, k.size, ?_, ?_, k.proofs⟩ <;> simp only [blk, e]
  exacts [k.head.1, k.block, by simp [hv, Desk.scoreRequest, Function.comp_def, pickOf], ⟨nofun, rfl⟩]
theorem scores_spec' (x : Replies) (hx : ∀ y ∈ x.val, y.length < 2 ^ 32) : b.take_scores x ⦃ r =>
    (r.1, (blk r.2).d) = (blk b).d.takeScores (setting g A Φ) (owned x.val) ∧ r.2.proofs = b.proofs ∧ Fine g (setting g A Φ) r.2 ⦄ := by
  unfold coordinator.Block.take_scores
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, k.group]
  step with Inner.take_scores_spec w64 h k.inner x hx as ⟨o, d, h1, h2⟩
  have h0 := h1
  unfold Desk.takeScores at h0
  split at h0 <;> obtain ⟨rfl, e⟩ := Prod.mk.inj h0
  · rename_i v hv
    obtain ⟨_, -, hv⟩ := Option.bind_eq_some_iff.1 hv
    simp only [if_true]
    step with totals_spec w64 x hx g.row.core.per_block hv as ⟨s, hs⟩
    refine ⟨h1, h2, rfl, ⟨?_, k.head.2⟩, ?_, k.size, ?_, ?_, k.proofs⟩ <;> simp only [blk, e]
    exacts [k.head.1, k.block, k.picks, by rw [List.map_map]; exact hs]
  · simp only [Bool.false_eq_true, if_false]
    refine (spec_ok _).2 ⟨h1, rfl, h2, rfl, ⟨?_, k.head.2⟩, ?_, k.size, ?_, ?_, k.proofs⟩ <;> simp only [blk, e]
    exacts [k.head.1, k.block, k.picks, k.sums]
theorem prove_spec' (j n : Usize) : b.prove_request j n ⦃ r => text r = (blk b).proveRequest j.val n.val ⦄ := by
  have big := w64.max
  unfold coordinator.Block.prove_request
  step with Inner.prove_request_spec w64 h k.inner j as ⟨o, ho, lo⟩
  simp only [lift, bind_tc_ok]
  step as ⟨u, eu⟩
  rw [text, eu, bytes_append, ← text, ho, to_slice_val, Glaze.two_bytes]; rfl
theorem passing_spec' (p : coordinator.Pool) {last n} (hl : Holds p.last.val last) (hn : p.request.layout.blocks.val = n ∧ n ≤ 4096) :
    b.passing p ⦃ r => nats r.val = (blk b).passing (setting g A Φ) (if (blk b).d.block < n then last else []) ⦄ := by
  have big := w64.max; have nb := Inner.numbers h; have := k.block; have sc := k.inner.scores.1
  have ep : g.row.core.per_block.val = (setting g A Φ).per := rfl
  have ls : b.sums.val.length = b.inner.scores.val.length := by simpa [blk, deskOf] using congrArg List.length k.sums.2
  have lp : b.picks.val.length = b.inner.picks.val.length := by simpa [blk, deskOf] using congrArg List.length k.picks
  have ll : p.last.val.length = last.length := by simpa using congrArg List.length hl.2
  unfold coordinator.Block.passing
  split <;> rename_i c
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 (by simp [Block.passing, nats])
  have c : b.block.val < n := by scalar_tac
  rw [if_pos (by omega)]
  have m : b.block.val * g.row.core.per_block.val ≤ 4096 * 306 := Nat.mul_le_mul (by omega) (by omega)
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, k.group]
  step as ⟨a, ea⟩
  refine spec_mono (window_spec h w64 _ _ _ a (by omega) (by simp only [deref_val]; omega) (by rw [deref_val]; exact k.sums.1) (by rw [deref_val]; exact hl.1)) fun r hr => ?_
  rw [hr, Block.passing]
  simp only [deref_val, ls, ll, ea, k.block, ep]
  rw [show (blk b).d.scores.length = b.inner.scores.val.length by simp [blk, deskOf]]
  refine List.filter_congr fun j hj => decide_eq_decide.2 ?_
  have hj := List.mem_range.1 hj
  have e1 := congrArg (·[j]!.isSome) k.picks
  rw [Base.map_at _ _ _ (by omega), Base.map_at _ _ _ (by simp [blk, deskOf]; omega), Option.isSome_map, Option.isSome_map,
    ← getElem!_pos _ j, ← getElem!_pos _ j] at e1
  have e2 := congrArg (·[j]!) k.sums.2
  rw [Base.map_at _ _ _ (by omega), Base.map_at _ _ _ (by simp [blk, deskOf]; omega), ← getElem!_pos _ j, ← getElem!_pos _ j] at e2
  rw [e1, e2]
  refine and_congr_right fun _ => and_congr_right fun c => ?_
  rw [← hl.2, Base.map_at _ _ _ (by omega), getElem!_pos p.last.val _ (by omega)]
  simp [InWindow, add_comm]
theorem call_spec' (p : coordinator.Pool) {last n} (hl : Holds p.last.val last) (hn : p.request.layout.blocks.val = n ∧ n ≤ 4096) :
    b.call p ⦃ r => r.map (·.val) = (blk b).call (setting g A Φ) (if (blk b).d.block < n then last else []) ⦄ := by
  unfold coordinator.Block.call
  step with passing_spec' w64 h k p hl hn as ⟨v, hv⟩
  generalize (if (blk b).d.block < n then last else []) = read at hv ⊢
  refine spec_mono (least_spec b.picks.deref v.deref (fun j => (blk b).d.picks[j]!.elim 0 (·.score)) fun j m => ?_) fun r hr => by rw [hr, deref_val, hv]; rfl
  simp only [deref_val] at m ⊢
  have : j.val ∈ (blk b).passing (setting g A Φ) read := hv ▸ List.mem_map_of_mem m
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
omit h X in
theorem open_spec' (x : Replies) (hs : (setting g A Φ).signers ≤ 32) : b.open_request x ⦃ r => r.map text = (blk b).openRequest (owned x.val) ⦄ := by
  have o : glaze_lasting.glaze_joined.tossed.OPENING ⦃ n => n.val = 80 ⦄ := by
    unfold glaze_lasting.glaze_joined.tossed.OPENING
    step as ⟨n, hn⟩
    · simp [glaze_joined.tossed.SECRET, glaze_joined.tossed.SHORT, glaze_joined.form.TOSSED_BLOCK, glaze_joined.form.NARROW_BLOCK]; scalar_tac
    · rw [hn]; simp [glaze_joined.tossed.SECRET, glaze_joined.tossed.SHORT, glaze_joined.form.TOSSED_BLOCK, glaze_joined.form.NARROW_BLOCK]
  have ls : (blk b).d.set.length = b.size.val := by rw [k.size, ← k.inner.set]; simp [blk, deskOf]
  have := k.size
  unfold coordinator.Block.open_request Block.openRequest
  rw [ls, owned_length, guard]
  dsimp only
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 rfl
  have c : x.val.length = b.size.val := by scalar_tac
  step with o as ⟨n, hn⟩
  step with sized_spec x n true as ⟨s, hs⟩
  rw [hn] at hs
  split <;> rename_i d
  swap
  · rw [if_neg fun z => d (hs.2 fun y m => ⟨(z.2 y m).ge, z.2 y m⟩)]; exact (spec_ok _).2 rfl
  have all := fun y m => (hs.1 d y m).2
  simp only [vec_clone, bind_tc_ok]
  step with o as ⟨n', hn'⟩
  step with add_parts_spec w64 b.head x 0#usize n' (by scalar_tac) ⟨by omega, fun y m => by rw [hn', all y m]⟩ (by have := k.head.2; omega) as ⟨r, hr, _⟩
  rw [if_pos ⟨c, all⟩, Option.map_some, hr, k.head.1, hn', List.flatMap_def, List.map_congr_left (g := id) fun y m => by simp [all y m]]
  simp
theorem weigh_spec' (p : coordinator.Pool) (n : ℕ) (hn : claims.Lanes.count p.request.layout ⦃ r => r.val = n ⦄ ∧ n ≤ 2 ^ 20) (x : Replies)
    (hx : ∀ y ∈ x.val, y.length < 2 ^ 32) : b.weigh_request p x ⦃ r => Fine g (setting g A Φ) r.2 ∧ r.2.inner = b.inner ∧
      match (blk b).weighRequest n p.request.tossed (owned x.val) with
      | some y => r.1.map text = some y.1 ∧ owned r.2.proofs.val = y.2
      | none => r.1 = none ∧ r.2 = b ⦄ := by
  have big := w64.max; have nb := Inner.numbers h; have := k.size; have l := link_val; have hh := k.head.2
  have ls : (blk b).d.set.length = b.size.val := by rw [k.size, ← k.inner.set]; simp [blk, deskOf]
  unfold coordinator.Block.weigh_request Block.weighRequest
  rw [ls, owned_length]
  step with hn.1 as ⟨c, hc⟩
  subst hc
  generalize em : (if p.request.tossed = true then 48 else 0) = m
  have m48 : m ≤ 48 := by rw [← em]; split <;> omega
  refine spec_bind (Pₘ := fun a : Usize => a.val = 22 + m) ?_ fun a ha => ?_
  · have : strings.SHORT.val = 48 := by simp [strings.SHORT]
    unfold coordinator.front
    split <;> rename_i d
    · step as ⟨a, ha⟩; rw [← em, if_pos d]; omega
    · rw [spec_ok, ← em, if_neg d, l]
  step with fp_bytes_spec c hn.2 as ⟨i, hi⟩
  have := hn.2
  step as ⟨e, he⟩
  have he : e.val = 22 + m + (44 * c.val + 7) / 8 := by omega
  rw [← he, ← ha, guard]
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 ⟨k, rfl, rfl, rfl⟩
  have cx : x.val.length = b.size.val := by scalar_tac
  step with sized_spec x e p.request.tossed as ⟨s, hs⟩
  split <;> rename_i d
  swap
  · rw [if_neg fun z => d (hs.2 z.2)]; exact (spec_ok _).2 ⟨k, rfl, rfl, rfl⟩
  have all := fun y z => (hs.1 d y z).1
  rw [if_pos (And.intro cx (hs.1 d))]
  step with summed_spec w64 x a c (by omega) hn.2 (fun y z => by have := all y z; omega) as ⟨o, ho⟩
  simp only [Option.bind_eq_bind, Option.bind_some, pure] at ho ⊢
  rw [← Option.bind_assoc]
  generalize Option.bind _ _ = u at ho ⊢
  cases ho with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 ⟨k, rfl, rfl, rfl⟩
  | @some s v hs =>
    simp only [branch_some, bind_tc_ok, vec_clone]
    step with add_parts_spec w64 b.head x 0#usize glaze_joined.wire.LINK (by scalar_tac) ⟨by omega, fun y z => by have := all y z; omega⟩ (by omega) as ⟨o1, e1, l1⟩
    step with add_parts_spec w64 o1 x glaze_joined.wire.LINK a (by omega) ⟨by omega, fun y z => by have := all y z; omega⟩ (by omega) as ⟨o2, e2, l2⟩
    step with put_fps_spec s.deref _ (by rw [deref_val]; exact hs) (by have := hs.length; simp; omega) as ⟨w, w1, w2⟩
    have : o2.val.length + w.deref.val.length ≤ Usize.max := by simp at w2; rw [deref_val]; scalar_tac
    step as ⟨o3, e3⟩
    step with tails_spec x e all as ⟨t, ht⟩
    refine ⟨⟨k.inner, k.group, k.head, k.block, k.size, k.picks, k.sums, fun y z => ?_⟩, ?_, ht⟩
    · rw [ht] at z
      obtain ⟨u, m, rfl⟩ := List.mem_map.1 z
      obtain ⟨u', m', rfl⟩ := List.mem_map.1 m
      have := hx u' m'; simp at this ⊢; omega
    · rw [Option.map_some, text, e3, bytes_append, ← text, e2, e1, deref_val, ← text, w1, k.head.1, l, ha]; simp
theorem answer_spec' (V : Verifies) (p : coordinator.Pool) (w : ℕ) (hw : check.bytes p.request.plan.lanes ⦃ r => r.val = w ⦄ ∧ w ≤ 2 ^ 16) (x : Replies)
    (hx : ∀ y ∈ x.val, y.length < 2 ^ 32) : b.answer_requests p x ⦃ r =>
      r.map (owned ·.val) = (blk b).answerRequests (setting g A Φ) w p.request.tossed (owned x.val) ⦄ := by
  have big := w64.max; have nb := Inner.numbers h; have := k.size; have hh := k.head.2
  have ls : (blk b).d.set.length = b.size.val := by rw [k.size, ← k.inner.set]; simp [blk, deskOf]
  have et : g.row.core.t.val = (setting g A Φ).T := rfl
  unfold coordinator.Block.answer_requests Block.answerRequests
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, k.group]
  rw [ls, owned_length, show (blk b).proofs.length = b.proofs.val.length from owned_length _]
  step with hw.1 as ⟨c, hc⟩
  subst hc
  step as ⟨i, hi⟩
  have : i.val * c.val ≤ 32 * 2 ^ 16 := Nat.mul_le_mul (by omega) hw.2
  step as ⟨e, he⟩
  rw [show (b.size.val - 1) * c.val = e.val by rw [he, hi], guard]
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 rfl
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 rfl
  have c1 : x.val.length = b.size.val := by scalar_tac
  have c2 : b.proofs.val.length = b.size.val := by scalar_tac
  step with sized_spec x e (decide (¬ p.request.tossed = true)) as ⟨s, hs⟩
  simp only [decide_eq_true_eq] at hs
  split <;> rename_i d
  swap
  · rw [if_neg fun z => d (hs.2 z.2.2)]; exact (spec_ok _).2 rfl
  have all : x.val.length ≤ 32 ∧ ∀ y ∈ owned x.val, (x.val.length - 1) * c.val ≤ y.length := ⟨by omega, fun y z => by rw [c1, ← hi, ← he]; exact (hs.1 d y z).1⟩
  rw [if_pos (And.intro c1 (And.intro c2 (hs.1 d))), ← c1, ← k.head.1, ← et]
  show WP.spec (if _ then _ else _) _
  by_cases ts : p.request.tossed = true
  · rw [if_pos ts, if_pos ts]
    exact spec_mono (requests_spec' w64 V b.head.deref (by simpa using hh) x x c e g.row.core.t all hw.2 (by omega)
      ⟨rfl, fun y z => (hs.1 d y z).1⟩) fun r hr => by rw [hr, deref_val]; rfl
  · rw [if_neg ts, if_neg ts]
    refine spec_mono (requests_spec' w64 V b.head.deref (by simpa using hh) x b.proofs.deref c 0#usize g.row.core.t all hw.2 (by omega)
      ⟨by simp [c1, c2], fun y z => by simp⟩) fun r hr => ?_
    rw [hr, deref_val, deref_val]
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, List.map_id']; rfl

end Refine.GlazeLasting.Desk
