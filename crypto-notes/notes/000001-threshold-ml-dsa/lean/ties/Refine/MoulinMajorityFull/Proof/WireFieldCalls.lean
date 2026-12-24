import Refine.MoulinMajorityFull.Proof.WireFieldSent
open MoulinMajority
attribute [-step] Rust.extend_spec Rust.to_vec_spec
open moulin_majority_full.quorum moulin_majority_full.wire
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

theorem vector_clone (v : alloc.vec.Vec wire.Vector) : alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := wire.Vector.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem packing_default : packed.routes.Packing.Insts.CoreDefaultDefault.default =
    ok ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize, none, alloc.vec.Vec.new _, none⟩ := by
  simp [packed.routes.Packing.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    core.default.DefaultUsize.default, core.option.Option.Insts.CoreDefaultDefault.default]
  rfl
@[step] theorem field_of_spec (r : wire.Route) (e : alloc.vec.Vec wire.Vector) :
    wire.Field.of r e ⦃ c => c.kind.val = routeKind r ∧ c.name = routeName r ∧ c._fill.val = 0 ∧ c.entry = e ∧
      c.other_entry = e ∧ c.from = routeFrom r ∧ c.to = routeTo r ∧ c.named.val = [] ⦄ := by
  unfold wire.Field.of
  cases r <;> simp [vector_clone, routeKind, routeName, routeFrom, routeTo, packing_default, alloc.sync.Arc.new]
@[step] theorem field_from_spec (c : wire.Field) (s : Side) : wire.Field.impl.from c s ⦃ d => d = { c with «from» := s } ⦄ := by
  simp [wire.Field.impl.from]
@[step] theorem field_route_spec (c : wire.Field) : c.route ⦃ r => r = routeOf c ⦄ := by
  simp only [wire.Field.route, routeOf]
  split <;> split <;> simp_all

@[step] theorem vector_values_spec (n : Usize) : wire.Vector.values n ⦃ v => VecIs v (false, n.val) ⦄ := by
  unfold wire.Vector.values
  exact spec_bind fpLaws.modulus fun m hm => (spec_ok _).2 ⟨rfl, by rw [Bits.bits_p]; rfl, hm⟩
@[step] theorem vector_values_q_spec (n : Usize) : wire.Vector.values_q n ⦃ v => VecIs v (true, n.val) ⦄ := by
  unfold wire.Vector.values_q
  exact spec_bind fqLaws.modulus fun m hm => (spec_ok _).2 ⟨rfl, by rw [Bits.bits_q]; rfl, hm⟩
@[step] theorem vector_bytes_spec (n : Usize) : wire.Vector.bytes n ⦃ v => OctetsIs v n.val ⦄ := by
  simp [wire.Vector.bytes, wire.Vector.integers, OctetsIs]
@[step] theorem name_bytes_spec (w : wire.Name) : w.bytes ⦃ r => Rust.bytes r.val = text (nameOf w) ⦄ := by
  cases w <;> simp only [wire.Name.bytes] <;> step* <;>
    (subst_vars; rw [show (r.val : List U8) = r.slice.val from rfl, ← s_post]; rfl)

variable {c : wire.Field} {cr : quorum.Quorum} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {f : MoulinMajority.Field G}
@[step] theorem field_sends_spec (hc : QuorumIs cr t) (hs : Small t) (p : Usize) :
    c.sends cr p ⦃ b => b = decide (inSide t c.from p.val) ⦄ := by
  unfold wire.Field.sends
  exact quorum_has_spec hc hs _ p
@[step] theorem field_takers_spec (hc : QuorumIs cr t) (hs : Small t) :
    c.takers cr ⦃ r => r.start.val = (Loops.takersOf t c).1 ∧ r.end.val = (Loops.takersOf t c).2 ⦄ := Loops.takers_spec' hc hs c
@[step] theorem field_takes_spec (hc : QuorumIs cr t) (hs : Small t) (p : Usize) :
    c.takes cr p ⦃ b => b = decide ((Loops.takersOf t c).1 ≤ p.val ∧ p.val < (Loops.takersOf t c).2) ⦄ := Loops.takes_spec' hc hs c p
@[step] theorem field_entry_of_spec (hc : QuorumIs cr t) (hs : Small t) (p : Usize) :
    c.entry_of cr p ⦃ r => r.val = if p.val < Loops.addsEnd t c then c.entry.val else c.other_entry.val ⦄ :=
  Loops.entry_of_spec' hc hs c p
theorem field_entry_of_dealers (hc : QuorumIs cr t) (hs : Small t) (h : t.slots = 0 ∨ c.kind.val ≠ 2) (p : Usize) :
    c.entry_of cr p ⦃ r => r.val = if p.val < dealersEnd t then c.entry.val else c.other_entry.val ⦄ := by
  rw [← h.elim (Loops.addsEnd_zero · c) Loops.addsEnd_kind]; exact Loops.entry_of_spec' hc hs c p

@[step] theorem field_common_in_spec (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) (hf : FieldIs t n kept c f)
    (hb : (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max) :
    c.common_in cr ⦃ r => Shaped r.val (commonAt t f) ⦄ :=
  spec_mono (Loops.common_in_spec' hc hs ok hf hb) fun _ h => h.1
@[step] theorem wire_common_form_spec (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) (cs : Slice wire.Field) (fs : List (MoulinMajority.Field G))
    (hf : List.Forall₂ (FieldIs t n kept) cs.val fs)
    (hb : ∀ c ∈ cs.val, (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max)
    (hn : Loops.piecesCount (fs.flatMap (commonAt t)) + Loops.packedCount fs ≤ Usize.max) :
    wire.common_form cs cr ⦃ r => Shaped r.val (fs.flatMap (commonAt t)) ⦄ := by
  exact Loops.common_form_spec' hc hs ok cs fs hf hb hn
@[step] theorem field_private_in_spec (gok : G.Ok) (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) (hf : FieldIs t n kept c f) (p : Usize)
    (hp : p.val < (allParties t).length) (hb : (allParties t).length * (c.entry.val.length + 32) ≤ Usize.max) :
    c.private_in cr p ⦃ r => FormedAs r.val ((f.sources t (allParties t)[p.val]).map fun _ => f.pieceAt t (allParties t)[p.val]) ⦄ := by
  exact Loops.private_in_spec' gok hc hs ok hf p hp hb

theorem new_loop_spec {N : Usize} (e : Array wire.Vector N) (list : alloc.vec.Vec wire.Vector) (i : Usize)
    (hi : i.val ≤ N.val) (room : list.val.length + (N.val - i.val) ≤ Usize.max) :
    wire.Field.new_loop e list i ⦃ r => r.val = list.val ++ e.val.drop i.val ⦄ := by
  unfold wire.Field.new_loop
  refine loop.spec_decr_nat (fun s => N.val - s.2.val) (fun s => i.val ≤ s.2.val ∧ s.2.val ≤ N.val ∧
    s.1.val ++ e.val.drop s.2.val = list.val ++ e.val.drop i.val ∧ s.1.val.length + (N.val - s.2.val) ≤ Usize.max)
    _ _ _ ?_ ⟨le_rfl, hi, rfl, room⟩
  rintro ⟨l, k⟩ ⟨a1, a2, a3, a4⟩
  have hl : e.val.length = N.val := e.property
  unfold wire.Field.new_loop.body
  dsimp only at *
  split
  · rename_i hk
    have hk' : k.val < N.val := hk
    step*
    refine ⟨by omega, by omega, ?_, by rw [list1_post, List.length_append]; simp; omega, by omega⟩
    rw [← a3, List.drop_eq_getElem_cons (show k.val < e.val.length by omega), list1_post, i1_post, v_post]
    simp
  · rename_i hk
    have hk' : ¬ k.val < N.val := hk
    have e' : e.val.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [spec_ok]
    rw [← a3, e', List.append_nil]
@[step] theorem field_between_spec (c : wire.Field) (a b : Side) :
    wire.Field.between c a b ⦃ d => d = { c with «from» := a, «to» := b } ⦄ := by
  simp [wire.Field.between]
@[step] theorem field_with_other_entry_spec (c : wire.Field) (e : alloc.vec.Vec wire.Vector)
    (h : routeOf c = .Listed ∨ (∃ w, routeOf c = .Echo w) ∨ routeOf c = .Told) :
    wire.Field.with_other_entry c e ⦃ d => d = { c with other_entry := e } ⦄ := by
  unfold wire.Field.with_other_entry
  refine spec_bind (field_route_spec c) fun r hr => ?_
  subst hr
  rcases h with h | ⟨w, h⟩ | h <;> rw [h] <;> simp
@[step] theorem field_named_after_spec (c : wire.Field) (more : alloc.vec.Vec U8) (h : c.kind.val = 2) :
    c.named_after more ⦃ d => d = { c with named := more } ⦄ := by
  unfold wire.Field.named_after
  refine spec_bind (field_route_spec c) fun r hr => ?_
  rw [hr, routeOf_kind h (by norm_num)]; simp [routeOfNat]
@[step] theorem field_pack_spec (p : packed.routes.Packing) : wire.Field.pack p ⦃ c => c.kind.val = 9 ∧ c.from = .Old ∧ c.to = .Old ∧
    c.packing.val = p ∧ c.entry.val = [] ∧ c.other_entry.val = [] ∧ c.named.val = [] ⦄ := by
  simp only [wire.Field.pack, alloc.sync.Arc.new, bind_tc_ok]
  exact spec_bind (field_of_spec _ _) fun c ⟨a, _, _, e, f, g, h, i⟩ => (spec_ok _).2 ⟨a, g, h, rfl, e ▸ rfl, f ▸ rfl, i⟩
@[step] theorem field_give_spec (p : packed.routes.Packing) : wire.Field.give p ⦃ c => c.kind.val = 10 ∧ c.from = .Old ∧ c.to = .Old ∧
    c.packing.val = p ∧ c.entry.val = [] ∧ c.other_entry.val = [] ∧ c.named.val = [] ⦄ := by
  simp only [wire.Field.give, alloc.sync.Arc.new, bind_tc_ok]
  exact spec_bind (field_of_spec _ _) fun c ⟨a, _, _, e, f, g, h, i⟩ => (spec_ok _).2 ⟨a, g, h, rfl, e ▸ rfl, f ▸ rfl, i⟩
@[step] theorem field_values_spec (k : Usize) : wire.Field.values k ⦃ c => c.kind.val = 1 ∧ c.name = .Dealt ∧
    c._fill.val = 0 ∧ VecsAre c.entry [(false, k.val)] ∧ c.other_entry = c.entry ∧ c.from = .Old ∧ c.to = .Old ⦄ := by
  unfold wire.Field.values wire.Field.new
  refine spec_bind (vector_values_spec k) fun v hv => ?_
  refine spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun l hl => ?_
  refine spec_mono (field_of_spec _ _) fun c ⟨a, b, d, e, f, g, h, _⟩ => ⟨a, b, d, ?_, f.trans e.symm, g, h⟩
  rw [VecsAre, e]
  simp only [alloc.vec.Vec.with_capacity] at hl
  simp [hl, hv]
@[step] theorem field_shown_spec (k : Usize) : Field.revealed k ⦃ c => c.kind.val = 1 ∧ c.name = .Dealt ∧
    c._fill.val = 0 ∧ VecsAre c.entry [(false, k.val)] ∧ c.other_entry = c.entry ∧ c.from = .Dealers ∧ c.to = .Old ⦄ := by
  unfold Field.revealed
  refine spec_bind (field_values_spec k) fun c ⟨a, b, d, e, f, g, h⟩ => ?_
  simp only [wire.Field.impl.from, spec_ok]
  exact ⟨a, b, d, e, f, trivial, h⟩

theorem shown_fieldIs {c : wire.Field} {k : ℕ} (h : c.kind.val = 1 ∧ c.name = .Dealt ∧ c._fill.val = 0 ∧
    VecsAre c.entry [(false, k)] ∧ c.other_entry = c.entry ∧ c.from = .Dealers ∧ c.to = .Old) (n : ℕ) (kept : Bool) :
    FieldIs t n kept c (.sum t.dealers [(false, k)]) := by
  obtain ⟨a, -, -, d, e, f, g⟩ := h
  exact ⟨by rw [f]; rfl, fun _ => by simp [f, g], a, d, e⟩

@[step] theorem field_symbols_spec (hc : QuorumIs cr t) (hs : Small t) {w : String} {x : Bool × ℕ}
    (hf : FieldIs t n kept c (.batched w x)) : c.symbols cr ⦃ v => VecIs v (x.1, t.groups x.2) ⦄ := by
  exact Loops.symbols_spec' hc hs hf
@[step] theorem field_dealt_from_spec (gok : G.Ok) (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {b : Bool} (hf : FieldIs t n kept c (.deal b))
    (p : Usize) (hp : p.val < (allParties t).length) :
    c.dealt_from cr p ⦃ r => r.val = ((Field.deal b : MoulinMajority.Field G).sources t (allParties t)[p.val]).length ⦄ := by
  exact Loops.dealt_from_spec' gok hc hs ok hf p hp
@[step] theorem field_dealt_to_spec (gok : G.Ok) (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {b : Bool} (hf : FieldIs t n kept c (.deal b))
    (p : Usize) (hp : p.val < (allParties t).length) :
    c.dealt_to cr p ⦃ r => r.val = ((Field.deal b : MoulinMajority.Field G).targets t (allParties t)[p.val]).length ⦄ := by
  exact Loops.dealt_to_spec' gok hc hs ok hf p hp
@[step] theorem field_sent_in_spec (gok : G.Ok) (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) (hf : FieldIs t n kept c f)
    (hcaps : ∀ a b, f ≠ .ciphertexts a b) (l : Link G) (hl : l.task = t) (hn : l.n = n) (hoct : (∀ s, f ≠ .octets s) ∨ t.receivers = ∅)
    (hb : (allParties t).length * (c.entry.val.length + c.other_entry.val.length + 33) ≤ Usize.max)
    (p : Usize) (hp : p.val < (allParties t).length) :
    c.sent_in cr p ⦃ r => Shaped r.val (ByteBlame.sentForm l (allParties t)[p.val] f) ⦄ := by
  exact Loops.sent_in_spec' gok hc hs ok hf hcaps l hl hn hoct hb p hp
@[step] theorem wire_senders_spec (cs : Slice wire.Field) :
    wire.senders cs ⦃ s => s = sendersOf cs.val ⦄ := by
  exact Loops.senders_spec' cs
@[step] theorem field_tags_in_spec (hc : QuorumIs cr t) (hs : Small t) (hb : 32 * (allParties t).length ≤ Usize.max) (p : Usize) :
    c.tags_in cr p ⦃ r => r.val = if (∃ w, routeOf c = .Echo w ∨ routeOf c = .Spread w) ∧ inSide t c.from p.val then
      32 * ((targetParties t c.to).length - if inTarget t c.to p.val then 1 else 0) else 0 ⦄ :=
  Loops.tags_in_spec' hc hs hb c p
@[step] theorem field_sent_in_caps_spec (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {by' to' : List (Party G)}
    (hf : FieldIs t n kept c (.ciphertexts by' to')) (p : Usize) (hp : p.val < (allParties t).length) :
    c.sent_in cr p ⦃ r => FormsAre r.val (if inSide t c.from p.val then
      ((Field.ciphertexts by' to' : MoulinMajority.Field G).targets t (allParties t)[p.val]).map (fun _ => (([] : Form), 1568)) else []) ⦄ :=
  Loops.sent_in_caps_spec' hc hs ok hf p hp
end Refine.MoulinMajorityFull
