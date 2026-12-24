import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundMisc
import Refine.MoulinMajorityFull.Proof.ReplayCodeBase
import Refine.MoulinMajorityFull.Proof.ReplayCodeKept
open Common Refine.MoulinMajorityFull.Coordinator.Out MoulinMajority
open _root_.Rust MoulinMajority moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {A : replay.Log} {L : Log G} {B : replay.Inquiry} {I : Inquiry G} {p : Usize}
namespace Rc
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)

theorem log_open (h : QuorumFits c t) (e : LogIs c t A L) (fields : Slice wire.Field) {fs : List (_root_.MoulinMajority.Field G)} (few : L.sent.length < 32)
    (deal : L.sent.length = 1 → List.Forall₂ (Stands t 1 false) fields.val fs ∧ List.Forall₂ (Tabled t []) fields.val fs) :
    A.open fields ⦃ A' => LogIs c t A' (L.open fs) ∧ (t.slots ≠ 0 → A'.fields.val = fields.val) ⦄ := by
  have := big; have n := e.sent.length_eq
  unfold replay.Log.open
  simp only [deref_arc, e.group, bind_tc_ok]
  refine spec_bind (quorum_len h) fun i hi => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (by simp [core.option.Option.Insts.CoreCloneClone.clone])) fun v ⟨hv, _⟩ => ?_
  step as ⟨v1, h1⟩
  have s : List.Forall₂ (fun v y => v.val.map (Option.map (bytes ·.val)) = t.partyList.map y) v1.val (L.sent ++ [fun _ => none]) := by
    rw [h1]; exact List.rel_append e.sent (.cons (by rw [hv, hi]; simp) .nil)
  have l1 : v1.val.length = L.sent.length + 1 := by simp [h1, n]
  obtain ⟨v2, e2, h2⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec wire.Field.Insts.CoreCloneClone fields fun x _ => Out.field_clone x)
  have fin (d f : alloc.vec.Vec wire.Field) (hd : 2 ≤ (L.open fs).sent.length →
      List.Forall₂ (Stands t 1 false) d.val (L.open fs).deal ∧ List.Forall₂ (Tabled t []) d.val (L.open fs).deal) :
      LogIs c t { A with sent := v1, deal := d, fields := f } (L.open fs) :=
    ⟨e.group, e.parts, e.parties, e.attempts, e.kind, e.cls, s, e.commons, e.told, hd, by simp [Log.open]; have := e.short; omega, e.brief,
      e.size, e.privates, e.first, e.count, e.c32⟩
  simp only [is_packed h, e2, bind_tc_ok]
  split
  · rename_i u
    have u : L.sent.length = 1 := by have := congrArg UScalar.val u; simp [l1] at this; omega
    have hd : 2 ≤ (L.open fs).sent.length → List.Forall₂ (Stands t 1 false) v2.val (L.open fs).deal ∧ List.Forall₂ (Tabled t []) v2.val (L.open fs).deal :=
      fun _ => by simp only [Log.open, if_pos u]; have := deal u; rwa [h2] at this
    simp only [bind_tc_ok]
    split
    exacts [(spec_ok _).2 ⟨fin _ _ hd, fun _ => by rw [h2]; rfl⟩, (spec_ok _).2 ⟨fin _ _ hd, fun z => by simp_all⟩]
  · rename_i u
    have u : L.sent.length ≠ 1 := fun w => u (UScalar.eq_of_val_eq (by simp [l1, w]))
    have hd : 2 ≤ (L.open fs).sent.length → List.Forall₂ (Stands t 1 false) A.deal.val (L.open fs).deal ∧ List.Forall₂ (Tabled t []) A.deal.val (L.open fs).deal :=
      fun w => by simp only [Log.open, if_neg u]; exact e.deal (by simp [Log.open] at w; omega)
    simp only [bind_tc_ok]
    split
    exacts [(spec_ok _).2 ⟨fin _ _ hd, fun _ => by rw [h2]; rfl⟩, (spec_ok _).2 ⟨fin _ _ hd, fun z => by simp_all⟩]
theorem forall₂_set {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) (k : ℕ) (a : α) (f : β → β)
    (u : ∀ hk : k < m.length, R a (f m[k])) : List.Forall₂ R (l.set k a) (m.modify k f) := by
  induction h generalizing k with
  | nil => simp
  | cons r h ih =>
    cases k with
    | zero => exact .cons (u (by simp)) h
    | succ k => exact .cons r (ih k fun hk => u (by simpa using hk))
theorem log_sent (e : LogIs c t A L) (some' : L.sent ≠ []) (hp : At t p j) (y : Array U8 64#usize) :
    replay.Log.impl.sent A p y ⦃ A' => LogIs c t A' (L.note j (bytes y.val)) ∧ A'.fields = A.fields ⦄ := by
  have n := e.sent.length_eq
  have z : 0 < L.sent.length := List.length_pos_iff.2 some'
  unfold replay.Log.impl.sent
  step as ⟨last, hl⟩
  have hl : last.val = L.sent.length - 1 := by simpa [n] using hl
  step as ⟨v, back, hv, hb⟩
  have r := (List.forall₂_iff_get.1 e.sent).2 last.val (by omega) (by omega)
  simp only [List.get_eq_getElem, ← hv] at r
  have lv : v.val.length = t.partyList.length := by simpa using congrArg List.length r
  have := at_lt hp
  step as ⟨_, back1, _, hb1⟩
  refine ⟨e.group, e.parts, e.parties, e.attempts, e.kind, e.cls, ?_, e.commons, e.told, fun w => e.deal (by simpa [Log.note] using w),
    by simpa [Log.note] using e.short, e.brief, e.size, e.privates, e.first, e.count, e.c32⟩
  simp only [hb, hb1, Log.note, alloc.vec.Vec.set_val_eq, ← hl]
  exact forall₂_set e.sent _ _ _ fun _ => by rw [alloc.vec.Vec.set_val_eq, List.map_set, r, ← map_set _ _ hp]; rfl
variable [X : Rust.Ext] in
theorem log_landed (h : QuorumFits c t) (e : LogIs c t A L) (few : L.commons.length < 32) {F : coordinator.Round} {M : Round G}
    (fs : t.slots ≠ 0 → A.fields = F.fields) (at' : M.b.n = L.commons.length) {y : Inbound} {rs : Slice link.Reply} (R : Replied c t F M y rs.val)
    (told : Option Usize) (ht : told.map (·.val) = M.b.told) : A.received y told rs ⦃ A' => LogIs c t A' (L.landed (M.b.cargo t M.m) M.b.told
      fun j => if t.slots ≠ 0 ∧ 2 ≤ L.commons.length ∧ j ∈ t.parties then some (M.b.own t M.m j fun f => !(f matches .echo ..)) else none) ⦄ := by
  have := big
  generalize ho : (fun j => if t.slots ≠ 0 ∧ 2 ≤ L.commons.length ∧ j ∈ t.parties then some (M.b.own t M.m j fun f => !(f matches .echo ..)) else none) = own
  have n : A.commons.val.length = L.commons.length := by simpa using congrArg List.length e.commons
  have nt : A.told.val.length = L.told.length := by simpa using congrArg List.length e.told
  have np : A.privates.val.length = L.commons.length := e.privates.length_eq.trans e.count
  unfold replay.Log.received
  simp only [clone_arc, deref_arc, e.group, is_packed h, replay.Kept.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine spec_bind (Pₘ := fun r : Inbound × replay.Kept => r.1 = y ∧ KeptIs t r.2 own) ?_ ?_
  · have none (u : ¬ (t.slots ≠ 0 ∧ 2 ≤ L.commons.length)) : KeptIs t ⟨0#usize, .new _, .new _⟩ own :=
      .inl ⟨rfl, rfl, ho ▸ funext fun j => if_neg fun v => u ⟨v.1, v.2.1⟩⟩
    split
    swap; · exact (spec_ok _).2 ⟨rfl, none fun u => by simp_all⟩
    have z : t.slots ≠ 0 := by simp_all
    split
    swap; · exact (spec_ok _).2 ⟨rfl, none fun u => by scalar_tac⟩
    have two : 2 ≤ L.commons.length := by scalar_tac
    obtain ⟨rt, piece, P, u⟩ := R.kept z (at' ▸ two)
    refine spec_bind (kept_parts_spec (fs := A.fields.deref) (held := y.held.deref) (rt := rt) (piece := piece) (huge h)
      (by simpa only [Code.deref_val, fs z] using P)) fun x hx => (spec_ok _).2 ⟨rfl, ?_⟩
    convert hx using 2 with j
    rw [← ho]
    by_cases m : j ∈ t.parties
    · simp only [z, two, m, ne_eq, not_false_eq_true, and_self, if_true, Code.deref_val, fs z, u j m]
      congr 2
    · simp only [m, and_false, if_false]
  rintro ⟨_, x⟩ ⟨rfl, hx⟩
  simp only [uncurry_apply_pair]
  step as ⟨pr, hpr⟩
  step as ⟨v, hv⟩
  have pp : List.Forall₂ (KeptIs t) pr.val (L.privates ++ [own]) := hpr ▸ List.rel_append e.privates (.cons hx .nil)
  have p2 : ∀ z ∈ (L.privates ++ [own]).take 2, z = fun _ => none := fun z m => by
    rw [List.take_append] at m
    refine (List.mem_append.1 m).elim (e.first z) fun u => ?_
    have : L.privates.length < 2 := by by_contra q; rw [show 2 - L.privates.length = 0 by omega] at u; cases u
    rw [List.mem_singleton.1 (List.mem_of_mem_take u), ← ho]; exact funext fun j => if_neg fun v => by have := e.count; omega
  have pc : (L.privates ++ [own]).length = (L.commons ++ [(M.b.cargo t M.m).common]).length := by simp [e.count]
  have cs : v.val.map (bytes ·.val.val) = L.commons ++ [(M.b.cargo t M.m).common] := by rw [hv, List.map_append, e.commons, List.map_singleton, R.common.1]; rfl
  have sh : L.sent.length ≤ 32 ∧ (L.commons ++ [(M.b.cargo t M.m).common]).length ≤ 32 := ⟨e.short.1, by simp; omega⟩
  have br : ∀ z ∈ L.commons ++ [(M.b.cargo t M.m).common], z.length ≤ 2 ^ 44 := fun z m =>
    (List.mem_append.1 m).elim (e.brief z) fun u => List.mem_singleton.1 u ▸ R.common.2
  have tl := R.told
  rw [← ht] at tl ⊢
  cases told with
  | none => exact (spec_ok _).2 ⟨e.group, e.parts, e.parties, e.attempts, e.kind, e.cls, e.sent, cs, e.told, e.deal, sh, br, e.size, pp, p2, pc, e.c32⟩
  | some k =>
    obtain ⟨z, ez, oz⟩ := tl k.val rfl
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ez
    dsimp only
    split
    · rename_i u
      have u : L.told.length < 2 := by scalar_tac
      step as ⟨v1, h1⟩
      rw [clone_vec _ clone_bytes, bind_tc_ok]
      step as ⟨v3, h3⟩
      refine ⟨e.group, e.parts, e.parties, e.attempts, e.kind, e.cls, e.sent, cs, ?_, e.deal, sh, br, e.size, pp, p2, pc, e.c32⟩
      simp only [Log.landed, Option.map_some, if_pos u, h3, List.map_append, e.told, List.map_cons, List.map_nil, h1, oz]
    · rename_i u
      have u : ¬ L.told.length < 2 := by scalar_tac
      refine (spec_ok _).2 ⟨e.group, e.parts, e.parties, e.attempts, e.kind, e.cls, e.sent, cs, ?_, e.deal, sh, br, e.size, pp, p2, pc, e.c32⟩
      simp only [Log.landed, Option.map_some, if_neg u, e.told]
variable [X : Rust.Ext] in
theorem inquiry_new (h : QuorumFits c t) (e : LogIs c t A L) (w : L.Whole t) : replay.Inquiry.new A ⦃ B => InquiryIs c t B { log := L } ⦄ := by
  unfold replay.Inquiry.new
  simp only [deref_arc, e.group, bind_tc_ok]
  refine spec_bind (quorum_len h) fun i hi => ?_
  have := big; have sh := e.short.2; have np : A.privates.val.length = L.commons.length := e.privates.length_eq.trans e.count
  let S (o : Option (Array (alloc.vec.Vec field.Fp) 3#usize)) (y : replay.Part) : Prop := match y with
    | .Given g s h => ∃ z u, o = some z ∧ packed.given.given_sides g.val s.deref h.deref = ok (z, u) | .Bytes _ => o = none
  obtain ⟨j₀, hj₀⟩ := h.batch.1.2.1
  have one := at_of_lt (p := 0#usize) (List.length_pos_of_mem (mem_olds.2 hj₀))
  have gv (g₀ : alloc.vec.Vec _) (z : g₀.val = []) : replay.Inquiry.new_loop0 ⟨0#usize, A.privates.len⟩ A.privates g₀ ⦃ g =>
      List.Forall₂ (fun (v : alloc.vec.Vec _) (x : replay.Kept) => List.Forall₂ S v.val x.parts.val) g.val A.privates.val ⦄ := by
    unfold replay.Inquiry.new_loop0
    refine span_loop _ (fun k (g : alloc.vec.Vec _) => List.Forall₂ (fun (v : alloc.vec.Vec _) (x : replay.Kept) => List.Forall₂ S v.val x.parts.val)
      g.val (A.privates.val.take k)) _ _ _ _ (by simp) (by simp [z]) (fun k it it' g _ hk nx hs => ?_) fun it g nx hs => ?_
    · have hk : k.val < A.privates.val.length := by simpa using hk
      simp only [replay.Inquiry.new_loop0.body, nx, bind_tc_ok]
      step as ⟨x, hx⟩
      have kx := (List.forall₂_iff_get.1 e.privates).2 k.val hk (e.privates.length_eq ▸ hk)
      simp only [List.get_eq_getElem, ← hx] at kx
      have ok' : x.parts.val.length ≤ 4 ∧ ∀ q ∈ x.parts.val, ∃ y, PartGives 0#usize q y := by
        rcases kx with ⟨-, z, -⟩ | ⟨-, -, f, -, u⟩
        · simp [z]
        · obtain ⟨l, a, -⟩ := u _ _ one
          exact ⟨f, fun q m => let ⟨y, _, r⟩ := forall₂_left a q m; ⟨y, r⟩⟩
      have : replay.Inquiry.new_loop0_loop0 ⟨0#usize, x.parts.len⟩ A.privates k (alloc.vec.Vec.new _) ⦃ v => List.Forall₂ S v.val x.parts.val ⦄ := by
        unfold replay.Inquiry.new_loop0_loop0
        refine span_loop _ (fun q (v : alloc.vec.Vec _) => List.Forall₂ S v.val (x.parts.val.take q)) _ _ _ _ (by simp) (by simp)
          (fun q it it' v _ hq nx hs => ?_) fun it v nx hs => ?_
        · have hq : q.val < x.parts.val.length := by simpa using hq
          have lv : v.val.length ≤ 4 := by have := hs.length_eq; simp at this; omega
          simp only [replay.Inquiry.new_loop0_loop0.body, nx, bind_tc_ok]
          step as ⟨x', hx'⟩
          obtain rfl : x' = x := hx'.trans hx.symm
          step as ⟨r, hr⟩
          obtain ⟨y, hy⟩ := ok'.2 r (hr ▸ List.getElem_mem hq)
          rw [List.take_succ_eq_append_getElem hq, ← hr]
          cases r with
          | Bytes b =>
            step as ⟨v', hv'⟩
            rw [hv']; exact List.rel_append hs (.cons rfl .nil)
          | Given g s hh =>
            obtain ⟨z, u, -, ez, -⟩ := hy
            simp only [deref_arc, ez, bind_tc_ok, uncurry_apply_pair]
            step as ⟨v', hv'⟩
            rw [hv']; exact List.rel_append hs (.cons ⟨z, u, rfl, ez⟩ .nil)
        · simp only [replay.Inquiry.new_loop0_loop0.body, nx, bind_tc_ok]; exact (spec_ok _).2 (by simpa using hs)
      have lg : g.val.length ≤ 32 := by have := hs.length_eq; simp at this; omega
      step with this as ⟨ps, hps⟩
      step as ⟨g', hg⟩
      rw [hg, List.take_succ_eq_append_getElem hk, ← hx]; exact List.rel_append hs (.cons hps .nil)
    · simp only [replay.Inquiry.new_loop0.body, nx, bind_tc_ok]; exact (spec_ok _).2 (by simpa using hs)
  refine spec_bind (gv _ (Code.with_capacity_val _)) fun g hg => ?_
  step as ⟨v, hv, _⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_bytes _)) fun v1 ⟨h1, _⟩ => ?_
  refine spec_bind Cf.nothing_spec fun f hf => (spec_ok _).2 ⟨e, w, by simp [hv, hi], ?_, hf, fun _ _ => .inl rfl, by simp, rfl, hg⟩
  simp [owned, h1, hi]
theorem inquiry_owing (h : QuorumFits c t) (e : InquiryIs c t B I) : B.owing ⦃ r => nats r.val = (I.owing t).map t.partyList.idxOf ⦄ := by
  have := olds_le h; have := big
  have n : B.answered.val.length = t.partyList.length := by simp [e.answered]
  unfold replay.Inquiry.owing replay.Inquiry.owing_loop
  refine span_loop _ (fun k (s : alloc.vec.Vec Usize) => nats s.val = ((t.partyList.take k).filter (¬ I.answered ·)).map t.partyList.idxOf) _ _ _ _
    (by simp) rfl (fun k it it' s _ hk nx hs => ?_) fun it s nx hs => ?_
  · have hk : k.val < t.partyList.length := by simpa [n] using hk
    have ls : s.val.length ≤ 128 := by
      have := congrArg List.length hs
      simp only [nats_length, List.length_map] at this
      exact this.trans_le ((List.length_filter_le ..).trans (by simp; omega))
    simp only [replay.Inquiry.owing_loop.body, nx, bind_tc_ok]
    step as ⟨b, hb⟩
    have hb : b = I.answered t.partyList[k.val] := by simp [hb, e.answered]
    rw [take_succ hk, List.filter_append, List.map_append, ← hs]
    split
    · exact (spec_ok _).2 ⟨rfl, by have : I.answered t.partyList[k.val] = true := hb ▸ ‹b = true›; simp [this]⟩
    · step as ⟨o, ho⟩
      have : I.answered t.partyList[k.val] = false := by simpa [← hb] using ‹¬ b = true›
      simp [ho, this, nats, (nodup t).idxOf_getElem]
  · simp only [replay.Inquiry.owing_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 (by simpa [n, Inquiry.owing] using hs)
theorem countP_update (y : Party G → Bool) (hj : j ∈ t.partyList) (u : y j = false) :
    t.partyList.countP (Function.update y j true) = t.partyList.countP y + 1 := by
  have nd := nodup t
  obtain ⟨a, b, e⟩ := List.append_of_mem hj
  rw [e] at nd ⊢
  have na : j ∉ a := fun m => List.nodup_append.1 nd |>.2.2 j m j (by simp) rfl
  have nb : j ∉ b := (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1
  have c (l : List (Party G)) (n : j ∉ l) : l.countP (Function.update y j true) = l.countP y :=
    List.countP_congr fun x hx => by rw [Function.update_of_ne fun (e : x = j) => n (e ▸ hx)]
  simp [c a na, c b nb, u]; omega
theorem blame_size (d : Bytes) (y : Told) : (blame t j d y).blamed.length + (blame t j d y).disputes.length = y.blamed.length + y.disputes.length + 1 ∧
    (blame t j d y).silent = y.silent := by
  unfold blame; dsimp only; split <;> simp <;> omega
theorem inquiry_take (h : QuorumFits c t) (e : InquiryIs c t B I) (hp : At t p j) (d : Slice U8) :
    B.take p d ⦃ r B' => match I.take t j (bytes d.val) with
      | none => r = .Err .NoRun ∧ B' = B
      | some I' => r = .Ok () ∧ InquiryIs c t B' I' ⦄ := by
  have := olds_le h; have lt := at_lt hp
  have n : B.answered.val.length = t.partyList.length := by simp [e.answered]
  have ns : B.disclosures.val.length = t.partyList.length := by simpa [owned] using congrArg List.length e.shows
  unfold replay.Inquiry.take Inquiry.take
  rw [if_neg (by scalar_tac)]
  step as ⟨b, hb⟩
  have hb : b = I.answered j := by simp [hb, e.answered, at_get hp]
  subst hb
  split
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  have no : I.answered j = false := by simpa using ‹¬ I.answered j = true›
  step as ⟨_, back, _, hb⟩
  refine spec_bind (length_spec h e.log hp) fun len hl => ?_
  have an : (back true).val = t.partyList.map (Function.update I.answered j true) := by
    rw [hb, alloc.vec.Vec.set_val_eq, e.answered, map_set _ _ hp]
  have ct := countP_update I.answered (at_mem hp) no
  have few := e.few
  split
  · rename_i u
    have u : (bytes d.val).length = disclosureLength t j := by rw [← hl, ← u]; simp
    refine spec_bind (Code.to_vec_spec d) fun v hv => ?_
    step as ⟨_, back1, _, hb1⟩
    rw [if_pos u]
    refine ⟨e.log, e.whole, an, ?_, e.found, fun i hi => ?_, by dsimp only; omega, e.silent, e.given⟩
    · have := e.shows
      simp only [owned] at this ⊢
      rw [hb1, alloc.vec.Vec.set_val_eq, List.map_set, this, hv, map_set _ _ hp]
    · by_cases w : i = j
      · subst w; simp [← u]
      · simpa [Function.update_of_ne w] using e.long i hi
  · rename_i u
    have u : ¬ (bytes d.val).length = disclosureLength t j := fun w => u (UScalar.eq_of_val_eq (by simpa [hl] using w))
    simp only [deref_arc, e.log.group, bind_tc_ok]
    have cl : t.partyList.countP I.answered ≤ 128 := List.countP_le_length.trans this
    have sz : B.found.cheaters.val.length + B.found.pairs.val.length < 2 ^ 16 := by
      rw [← e.found] at few; simp [toldOf] at few; omega
    refine spec_bind (Cf.blame_spec h hp d B.found sz) fun f hf => (spec_ok _).2 ?_
    rw [if_neg u]
    have bs := blame_size (t := t) (j := j) (bytes d.val) I.found
    exact ⟨rfl, e.log, e.whole, an, e.shows, by rw [hf, e.found], e.long, by dsimp only; omega, bs.2.trans e.silent, e.given⟩
end Rc
end Refine.MoulinMajorityFull.Coordinator
