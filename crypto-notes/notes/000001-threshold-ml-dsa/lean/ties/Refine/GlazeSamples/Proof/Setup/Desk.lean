import Refine.GlazeSamples.Proof.Setup.DeskTake
import Refine.GlazeSamples.Proof.Setup.Task
/-! # The coordinator of a set-up opens and closes a round, and the claim -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup.Board
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open _root_.Refine.MoulinUnaided _root_.Refine.MoulinUnaided.Wire
open GlazeLasting (ZQ AreZ Arith.Laws need packZ unpackZ isZ_zero unpackZ_length packZ_length)
open GlazeLasting.Setup (Ask Desk addAt partner big32 size_spec offset_le dealtBy_length dealtBy_lt partner_lt places_eq others_length parties_fine need_pos need_neg
  from_engine' pair_set pair_get each each_succ each_keeps residues addAt_nil addAt_length word_at holding_of_get mem_ite pair_replicate wide_of)
open Shape.Own (handed_spec sums_spec near_spec dealt_by_spec places_spec common_spec linked_le fields_spec four_wide)
open glaze_lasting (error.Abort zq.Zq)
variable [X : Ext] [Arith.Laws] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ L} {c : setup.coordinator.Coordinator E} {d : Desk}
  (w : Wide) (B : Box I L En σ)

include w B in
theorem open_spec {a ch k} (sg : σ.signers = a.indices) (hs : ShapeIs c.shape a) (hr : c.round.val = k ∧ k ≤ 23) (lay : c.prep.layout = L)
    (hc : ChannelIs c.channel ch ∧ ¬ ch.party ∧ ch.parties = ⟨false, a.indices, 0⟩ ∧ (ch.task ≠ none → k = 0)) :
    setup.coordinator.Coordinator.«open» I c ⦃ r => DeskIs En L r (opened En a k ch) ⦄ := by
  have ⟨_, _, hN, _, _, h4, h32⟩ := hs; have := big32; have := lift_val; have := deal_val
  unfold setup.coordinator.Coordinator.«open» setup.coordinator.Coordinator.open_loop
  simp only [moulin_mpc.prep.Prep.impl.layout, lay, bind_tc_ok, parties_clone]
  refine spec_bind (fields_spec w B sg hs c.round) fun v hv => spec_bind (gather_new w (ps := ch.parties) ⟨hc.1.parties, hc.1.fine⟩ (by rw [hc.2.2.1]; exact hv)) fun G hG => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (Rust.vec_clone _)) fun v1 ⟨e1, _⟩ =>
    spec_bind (alloc.vec.from_elem_spec _ _ _ (Wire.vec_clone _ _ Rust.vec_clone)) fun v2 ⟨e2, _⟩ => ?_
  refine spec_bind (index_loop _ (fun m (r : alloc.vec.Vec (alloc.vec.Vec U64) × alloc.vec.Vec (alloc.vec.Vec zq.Zq)) =>
      List.Forall₂ (Holding ·.val ·) r.1.val ((List.range m).map fun h => List.replicate (if k = 10 then a.handed h else 0) (0 : Fp)) ∧
      List.Forall₂ (AreZ ·.val ·) r.2.val (.replicate m (.replicate (if k = 11 then a.sums else 0) 0)))
    (fun r => List.Forall₂ (Holding ·.val ·) r.1.val ((List.range a.N).map fun h => List.replicate (if k = 10 then a.handed h else 0) (0 : Fp)) ∧
      List.Forall₂ (AreZ ·.val ·) r.2.val (.replicate a.N (.replicate (if k = 11 then a.sums else 0) 0))) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro h it it' ⟨s, t⟩ hh e ⟨hs', ht⟩
    have ls := hs'.length_eq; have lt := ht.length_eq
    simp only [List.length_map, List.length_range, List.length_replicate] at ls lt
    have zero (n : ℕ) : Holding (List.replicate n moulin_core.field.Fp.ZERO) (List.replicate n (0 : Fp)) := by simp [Holding, nats, moulin_core.field.Fp.ZERO]
    have fin {n1 n2 : ℕ} (h1 : n1 = if k = 10 then a.handed h.val else 0) (h2 : n2 = if k = 11 then a.sums else 0) {u1 u2 s' t' : alloc.vec.Vec _}
        (g1 : u1.val = List.replicate n1 moulin_core.field.Fp.ZERO) (g2 : u2.val = List.replicate n2 zq.Zq.ZERO) (g3 : s'.val = s.val ++ [u1]) (g4 : t'.val = t.val ++ [u2]) :
        List.Forall₂ (Holding ·.val ·) s'.val ((List.range (h.val + 1)).map fun h => List.replicate (if k = 10 then a.handed h else 0) (0 : Fp)) ∧
        List.Forall₂ (AreZ ·.val ·) t'.val (.replicate (h.val + 1) (.replicate (if k = 11 then a.sums else 0) 0)) := by
      rw [g3, g4, List.range_succ, List.map_append, List.replicate_succ']
      exact ⟨List.rel_append hs' (.cons (by rw [g1, h1]; exact zero _) .nil), List.rel_append ht (.cons (by rw [g2, h2]; exact .replicate isZ_zero _) .nil)⟩
    have cf (x) : moulin_core.field.Fp.Insts.CoreCloneClone.clone x = ok x := rfl
    have cz (x) : zq.Zq.Insts.CoreCloneClone.clone x = ok x := rfl
    simp only [setup.coordinator.Coordinator.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · refine spec_bind (handed_spec (s := c.shape) hs h) fun n1 h1 => ?_
      step as ⟨u1, g1⟩; step as ⟨s', g3⟩
      rw [if_neg (by scalar_tac)]
      step as ⟨u2, g2⟩; step as ⟨t', g4⟩
      exact ⟨_, rfl, fin (by rw [if_pos (by scalar_tac), h1]) (if_neg (by scalar_tac)).symm g1 g2 g3 g4⟩
    · step as ⟨u1, g1⟩; step as ⟨s', g3⟩
      split
      · refine spec_bind (sums_spec (s := c.shape) hs) fun n2 h2 => ?_
        step as ⟨u2, g2⟩; step as ⟨t', g4⟩
        exact ⟨_, rfl, fin (if_neg (by scalar_tac)).symm (by rw [if_pos (by scalar_tac), h2]) g1 g2 g3 g4⟩
      · step as ⟨u2, g2⟩; step as ⟨t', g4⟩
        exact ⟨_, rfl, fin (if_neg (by scalar_tac)).symm (if_neg (by scalar_tac)).symm g1 g2 g3 g4⟩
  · rintro it it' ⟨s, t⟩ e h
    simp only [setup.coordinator.Coordinator.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hN ▸ h⟩
  · rintro ⟨s, t⟩ ⟨h1, h2⟩
    refine (spec_ok _).2 ⟨hs, hr, lay, hc, .some ⟨hr.1 ▸ hG, rfl, rfl⟩, ⟨h1, by simp [opened, Desk.opened], fun h hh => by simp [opened, Desk.opened] at hh ⊢; simp [hh]; rfl⟩,
      ⟨h2, by simp [opened, Desk.opened], fun h hh => by simp [opened, Desk.opened] at hh ⊢; simp [hh]; rfl⟩, ?_, by simp [opened, Desk.opened], fun h hh => by simp [opened, Desk.opened] at hh ⊢; simp [hh]⟩
    show List.Forall₂ _ v2.val (List.replicate a.N (List.replicate a.N []))
    rw [e2, hN]; exact pair_replicate (by simp [e1, owned, hN, bytes]) _
include w in
theorem beside_spec (hd : DeskIs En L c d) (o) (h : Usize) (hh : h.val < d.ask.N) (y : alloc.vec.Vec U8) (hy : y.val.length ≤ 2 ^ 62) :
    setup.coordinator.Coordinator.beside I { c with gather := o } h y ⦃ r =>
      bytes r.val = bytes y.val ++ packMod d.small[h.val]! ++ packZ d.large[h.val]! ++ d.links[h.val]!.flatten ⦄ := by
  have ⟨_, _, hN, _, _, h4, h32⟩ := hd.shape; have big := w; unfold Wide at big
  have l1 := hd.small.1.length_eq.trans hd.small.2.1; have l2 := hd.large.1.length_eq.trans hd.large.2.1; have l3 := hd.links.1.length_eq.trans hd.links.2.1
  have s1 : d.small[h.val]!.length ≤ 32 * 1296 := by have := handed_le hd.shape.2.2.2 h.val; rw [hd.small.2.2 _ hh]; split <;> omega
  have s2 : d.large[h.val]!.length ≤ 143360 := by rw [hd.large.2.2 _ hh, Ask.sums]; split_ifs <;> omega
  have p1 := pair_get hd.small.1 (i := h.val) (by omega); have p2 := pair_get hd.large.1 (i := h.val) (by omega); have p3 := pair_get hd.links.1 (i := h.val) (by omega)
  obtain ⟨r1, r2⟩ := hd.links.2.2 _ hh
  have lr : c.links.val[h.val].val.length = d.ask.N := by rw [← r1, ← p3, owned, List.length_map]
  unfold setup.coordinator.Coordinator.beside setup.coordinator.Coordinator.beside_loop
  dsimp only
  step as ⟨v, hv⟩
  refine spec_bind (write_values_p (x := v.deref) (by rw [vec_deref, hv]; exact p1) (by omega)) fun u hu => ?_
  have lu : u.val.length ≤ 2 ^ 20 := by rw [← bytes_length, hu, packMod, show bitsOf P = 44 from clog_p, pack, List.length_ofFn, List.length_map]; omega
  step as ⟨y1, e1⟩
  · simp; omega
  step as ⟨v2, hv2⟩
  have l4 := p2.length
  refine spec_bind (Arith.Laws.pack v2.deref y1 (by rw [vec_deref, hv2]; exact p2) (by simp [e1, hv2]; omega)) fun y2 e2 => ?_
  have ly : y2.val.length ≤ 2 ^ 62 + 2 ^ 23 := by
    rw [← bytes_length, e2, List.length_append, packZ_length, bytes_length, e1, List.length_append, vec_deref]; omega
  refine index_loop _ (fun m (r : alloc.vec.Vec U8) => bytes r.val = bytes y2.val ++ (d.links[h.val]!.take m).flatten ∧ r.val.length ≤ y2.val.length + m * 2 ^ 20)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e ⟨hr, lr'⟩
    simp only [setup.coordinator.Coordinator.beside_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩; subst hx; step as ⟨z, hz⟩
    have ez : bytes z.val = (d.links[h.val]!)[j.val]'(by omega) := by simp only [← p3, hz, owned, List.getElem_map]
    have lz : z.val.length < 2 ^ 20 := by rw [← bytes_length, ez]; exact r2 _ (List.getElem_mem _)
    step as ⟨r', hr'⟩
    · simp; omega
    exact ⟨_, rfl, by rw [hr', bytes_append, hr, List.take_succ_eq_append_getElem (by omega), List.flatten_append, vec_deref, ez]; simp, by simp [hr']; omega⟩
  · intro it it' r e ⟨hr, _⟩
    simp only [setup.coordinator.Coordinator.beside_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, List.take_of_length_le (by omega), e2, e1, bytes_append, vec_deref, hu]⟩
include B in
theorem sole {a : Ask} (sg : σ.signers = a.indices) (k) : ∀ f ∈ Shape.fields a En k, ∀ x y, f.route = .products x y → (En.fields .multiply a.N)[0]? = some f := by
  intro f hf x y e
  have one {l : List Wire.Field} (h : l.all (fun g => match g.route with | .products .. => false | _ => true)) (hf : f ∈ l) : (En.fields .multiply a.N)[0]? = some f := by
    have := List.all_eq_true.1 h f hf; rw [e] at this; cases this
  unfold Shape.fields at hf
  exact mem_ite hf (one rfl) fun hf => mem_ite hf (one rfl) fun hf => mem_ite hf (one rfl) fun hf => GlazeLasting.Setup.sole B sg k f hf x y e
include w B in
theorem close_spec' (sg : σ.signers = d.ask.indices) (hd : DeskIs En L c d) : c.close I ⦃ r => match close calls En d with
    | .ok (x, d') => (∃ y, r.1 = .Ok y ∧ owned y.1.val = x.1 ∧ y.2.map (bytes ·.val) = x.2) ∧ DeskIs En L r.2 d'
    | .error e => r.1 = .Err e ∧ r.2 = c ⦄ := by
  have ⟨_, _, hN, fits⟩ := hd.shape
  have ⟨_, _, h4, h32⟩ := fits
  have ⟨hr, r23⟩ := hd.round; have big := w; unfold Wide at big
  have := last_val
  have rel := hd.gather
  unfold setup.coordinator.Coordinator.close setup.coordinator.Coordinator.complete close
  generalize eG : c.gather = oG at rel; generalize eg : d.gather = og at rel
  cases rel with
  | none => simp [GlazeLasting.check_eq, branch_err, residual_err, throw, throwThe, MonadExceptOf.throw]
  | @some G g rel =>
  obtain ⟨hG, gp, gf⟩ := rel
  have ep : g.parties = d.ask.parties := gp.trans hd.channel.2.2.1
  dsimp only
  simp only [LawfulMonad.bind_assoc]
  refine spec_bind (gather_owing w hG) fun v hv => ?_
  by_cases all : g.owing = []
  swap
  · have : v.val ≠ [] := fun z => all (by rw [← hv, z]; rfl)
    rw [need_neg all]; simp [alloc.vec.Vec.is_empty, this, GlazeLasting.check_eq, branch_err, residual_err]
  have ev : v.val = [] := by simpa [nats, all] using hv
  rw [need_pos all]
  simp only [alloc.vec.Vec.is_empty, ev, List.isEmpty_nil, GlazeLasting.check_eq, if_true, branch_ok, bind_tc_ok, core.option.Option.take, core.option.Option.ok_or, Std.uncurry_apply_pair]
  refine spec_bind (gather_products w hG) fun s hs => ?_
  obtain ⟨hands, ho⟩ := prep_hand_out w B (g := g) (m := c.shape.parties) hd.layout (by simp [sg, Ask.indices, hN]) (by omega) (by omega) hs
    (by simp [ep, Ask.parties, Ask.indices, hN]) (by rw [gf, hN]; exact sole B sg _)
  rw [hN] at hands ho
  refine spec_bind ho fun u hu => spec_bind (gather_close w hG all hu hands) fun ⟨M, pv⟩ ⟨hM, hpv, short⟩ => ?_
  dsimp only at hM hpv short
  generalize En.handOut d.ask.N g.products = handed at *
  rw [ep, (places_eq _).2] at hpv
  have lpv : pv.val.length = d.ask.N := by simpa [owned] using congrArg List.length hpv
  have hc : bytes M.common.val = (g.landed handed).common.flatten := by simpa [Gather.landed] using hM.common
  have lc : M.common.val.length ≤ 2 ^ 60 := by rw [← bytes_length, hc]; exact hM.short
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (alloc.vec.Vec U8) => owned r.val = (List.range d.ask.N).map fun h =>
    g.reply handed calls h ++ packMod d.small[h]! ++ packZ d.large[h]! ++ d.links[h]!.flatten) ?_ fun rs hrs => ?_
  · unfold setup.coordinator.Coordinator.close_loop
    refine index_loop _ (fun m (r : alloc.vec.Vec (alloc.vec.Vec U8)) => owned r.val = (List.range m).map fun h =>
      g.reply handed calls h ++ packMod d.small[h]! ++ packZ d.large[h]! ++ d.links[h]!.flatten) _ _ _ _ (by simp) (by simp [owned, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro h it it' r hh e hr'
      have lr : r.val.length = h.val := by simpa [owned] using congrArg List.length hr'
      simp only [setup.coordinator.Coordinator.close_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, moulin_mpc.channel.Landed.all_common]
      step as ⟨y, hy⟩; step as ⟨z, hz⟩
      have lz := short z (hz ▸ List.getElem_mem _)
      have ly : y.val.length ≤ 2 ^ 60 := by simpa [hy] using lc
      step as ⟨y1, e1⟩
      · simp; omega
      refine spec_bind (beside_spec w hd none h (by omega) y1 (by simp [e1, hy]; omega)) fun y2 e2 => ?_
      step as ⟨r', er⟩
      refine ⟨_, rfl, ?_⟩
      have own := List.getElem_of_eq hpv (i := h.val) (by simp [owned]; omega)
      simp only [owned, List.getElem_map, List.getElem_range, ← hz] at own
      have old : ¬ g.parties.IsNew h.val := by simp [ep, Parties.IsNew, Ask.parties, Ask.indices]; omega
      rw [List.range_succ, List.map_append, ← hr', er]
      simp only [owned, List.map_append, List.map_cons, List.map_nil, e2, e1, bytes_append, vec_deref, hy, hc, own, Gather.reply, if_pos old]
    · intro it it' r e hr'
      simp only [setup.coordinator.Coordinator.close_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hN ▸ hr'⟩
  obtain ⟨c1, c2, c3, c4⟩ := hd.channel
  have moved : moulin_mpc.channel.Channel.absorb c.channel M ⦃ n => ChannelIs n (d.ch.absorb calls (g.landed handed)) ⦄ :=
    absorb_spec w answers c1 hM (fun z => absurd rfl z) fun t => by
      show g.fields ≠ []
      rw [gf, c4 t]; simp [Shape.fields, Ask.fields, nonces]
  refine spec_bind (common_spec (s := c.shape) c.round) fun b hb => ?_
  rw [hr] at hb
  refine spec_bind (Pₘ := fun n => ChannelIs n (if d.round < 11 ∨ d.round = 12 ∨ 19 ≤ d.round then d.ch.absorb calls (g.landed handed) else d.ch)) ?_ fun n hn => ?_
  · cases b
    · rw [if_neg (by simp), if_neg (by simpa using hb)]; exact (spec_ok _).2 c1
    · rw [if_pos rfl, if_pos (hb.1 rfl)]; exact moved
  generalize ec : (if d.round < 11 ∨ d.round = 12 ∨ 19 ≤ d.round then d.ch.absorb calls (g.landed handed) else d.ch) = ch at *
  have kept : ¬ ch.party ∧ ch.parties = ⟨false, d.ask.indices, 0⟩ ∧ ch.task = none := by
    obtain ⟨s, dg, e, -⟩ := absorb_eq calls d.ch (g.landed handed)
    subst ec; split
    · rw [e]; exact ⟨c2, c3, rfl⟩
    · exact ⟨c2, c3, by by_contra t; have := c4 t; omega⟩
  by_cases last : d.round = 23
  · rw [if_pos (by scalar_tac), if_pos last]
    exact (spec_ok _).2 ⟨⟨_, rfl, hrs, congrArg some hn.dg⟩, hd.shape, hd.round, hd.layout, ⟨hn, kept.1, kept.2.1, fun t => absurd kept.2.2 t⟩, .none, hd.small, hd.large, hd.links⟩
  · rw [if_neg (by scalar_tac), if_neg last]
    step as ⟨i, hi⟩
    exact spec_bind (open_spec w B (c := { c with round := i, channel := n, gather := none }) sg hd.shape ⟨by rw [← hr]; exact hi, by omega⟩ hd.layout
      ⟨hn, kept.1, kept.2.1, fun t => absurd kept.2.2 t⟩) fun c' h' => (spec_ok _).2 ⟨⟨_, rfl, hrs, rfl⟩, h'⟩
include w B in
theorem new_spec {q a} (hq : RequestIs q a) (lay : q.shape.layout = .ok L) (sg : σ.signers = a.indices) :
    setup.coordinator.Coordinator.new I q ⦃ r => DeskIs En L r.1 (start En a).1 ∧ Glaze.text r.2 = (start En a).2 ⦄ := by
  have fits := hq.1.2.2.2
  obtain ⟨p, ep⟩ := Box.public B
  unfold setup.coordinator.Coordinator.new moulin_mpc.channel.Channel.coordinator
  refine spec_bind (task_spec hq) fun t ht => ?_
  have cl : setup.shape.Shape.Insts.CoreCloneClone.clone q.shape = ok q.shape := by
    simp [setup.shape.Shape.Insts.CoreCloneClone.clone, params.Form.Insts.CoreCloneClone.clone, lift]
  simp only [cl, bind_tc_ok]
  refine spec_bind (write_task ht fits w) fun y hy => ?_
  simp only [lay, bind_tc_ok, moulin_mpc.prep.Prep.new, ep, moulin_mpc.toss.Tosses.new, Prog.layout_clone, secret_new, LawfulMonad.bind_assoc]
  refine spec_bind (seed_spec hq) fun s hs => spec_bind (channel_spec (key := fun _ => []) ht fits hs false nofun) fun n hn => ?_
  exact spec_bind (open_spec w B (k := 0) sg hq.1 ⟨rfl, by omega⟩ rfl ⟨hn.1, nofun, rfl, fun _ => rfl⟩) fun c h => (spec_ok _).2 ⟨h, hy.1⟩
omit X [Arith.Laws] in
theorem _root_.Refine.GlazeSamples.Setup.Desk.claim : Desk.Claim := fun {_} => ⟨fun key T N => by
    unfold setup.Request.new
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ Ask.Fits ⟨bytes key.val, T.val, N.val⟩) ?_ fun b hb => ?_
    · have : params.MOST_PARTIES.val = 32 := by simp [params.MOST_PARTIES]
      unfold Ask.Fits; split_ifs <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
    · cases b <;> simp only [GlazeLasting.check_eq, if_true, if_false, Bool.false_eq_true, branch_ok, branch_err, residual_err, bind_tc_ok, spec_ok]
      · rw [need, if_neg (by simpa using hb)]; rfl
      · rw [need, if_pos (hb.1 rfl)]; exact ⟨⟨rfl, rfl, rfl, hb.1 rfl⟩, rfl⟩,
  fun {_ _ _ _} w64 _ _ _ _ _ _ _ _ _ B hq lay sg => ⟨new_spec (wide_of w64) B hq lay sg, fun _ _ hd e =>
    ⟨take_spec (wide_of w64) B (e ▸ sg) hd, close_spec' (wide_of w64) B (e ▸ sg) hd⟩⟩⟩
end Refine.GlazeSamples.Setup.Board
