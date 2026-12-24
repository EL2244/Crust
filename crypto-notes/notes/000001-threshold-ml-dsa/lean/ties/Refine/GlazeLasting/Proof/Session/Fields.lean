import Refine.GlazeLasting.Proof.Session.Small
/-! # The fields of the steps, and the coordinator's part of Multiply -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open MoulinUnaided.Wire (Holding FieldsAre Parties Field Form fieldOf formOf formsOf Route)
open MoulinUnaided.Engine (push_val)

theorem filter_split (l : List ℕ) (p q r : ℕ → Bool) (h : ∀ i, (p i = (q i || r i)) ∧ ¬ (q i ∧ r i)) :
    (l.filter p).length = (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => rfl
  | cons a l ih => have := h a; cases c : q a <;> cases d : r a <;> simp_all [List.filter_cons] <;> omega
theorem samples_spec (p) : session.samples p ⦃ v => formOf v = ⟨(planOf p).n, 75, 0⟩ ⦄ := by
  unfold session.samples moulin_core.pack.Vector.integers
  step as ⟨b, hb⟩
  simp [formOf, hb, planOf, Plan.n]
theorem products_spec (p) (s : Usize) (h : 2 ≤ s.val) (h' : s.val ≤ 32) :
    session.products p s ⦃ v => formOf v = ⟨(planOf p).n, productBits s.val, 2 ^ productBits s.val⟩ ⦄ := by
  unfold session.products
  have := bits_small h h'
  step as ⟨b, hb⟩
  rw [← bits_eq h] at hb
  step as ⟨m, hm⟩
  have : 2 ^ productBits s.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  simpa [formOf, hb, planOf, Plan.n, hm, Nat.shiftLeft_eq, U64.size, U64.numBits] using this
variable [X : glaze_lasting.Ext]
theorem field_new {r : moulin_mpc.wire.Route} {R : Route} {v f} (hv : formOf v = f) (hr : r = .Summed ∧ R = .summed ∨ r = .Handed ∧ R = .handed) :
    moulin_mpc.wire.Field.new r (Array.to_slice (Array.make 1#usize [v])) ⦃ x => fieldOf x = Plan.field R f ∧ ∀ n, x.route ≠ .Echo n ⦄ := by
  refine spec_mono (MoulinUnaided.Wire.new_spec _ _) fun x ⟨a, b, c, d, e⟩ => ?_
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fieldOf, Plan.field, a, b, c, d, e, MoulinUnaided.Wire.sideOf, formsOf, hv]
theorem handed_spec (n : Usize) (h : n.val < 2 ^ 20) :
    session.handed n ⦃ x => fieldOf x = Plan.field .handed (.bytes (n.val + 32)) ∧ ∀ n, x.route ≠ .Echo n ⦄ := by
  unfold session.handed
  have : pairs.TAG.val = 32 := by simp [pairs.TAG]
  have := big_size
  step as ⟨i, hi⟩
  refine spec_bind (MoulinUnaided.Wire.vector_bytes i) fun v hv => ?_
  simp only [lift, bind_tc_ok]
  exact field_new (by rw [hv, hi, ‹pairs.TAG.val = 32›]) (.inr ⟨rfl, rfl⟩)
theorem fine_plain {R f} {ps : Parties} (hR : R = .summed ∨ R = .handed) (hf : f.Sane) : (Plan.field R f).Fine ps := by
  refine ⟨by simp [Plan.field], by simp [Plan.field], by simpa [Plan.field] using hf, fun _ => rfl, ?_⟩
  rcases hR with rfl | rfl <;> simp [Plan.field]
theorem fields_of {v : List moulin_mpc.wire.Field} {ps l} (e : v.map fieldOf = l) (few : l.length ≤ 2) (fine : ∀ f ∈ l, f.Fine ps)
    (h : ∀ x ∈ v, ∀ n, x.route ≠ .Echo n) : FieldsAre v ps l := ⟨e, by omega, fine, fun f hf n c => (h f hf _ c).elim⟩

variable [Arith.Laws] {p : session.Plan} (h : (planOf p).Fits) (s : Usize) (h2 : 2 ≤ s.val) (h32 : s.val ≤ 32)
include h h2 h32
theorem fields_spec (m) (ps : Parties) (hs : ps.signers.length = s.val) :
    session.fields m p s ⦃ v => FieldsAre v.val ps ((planOf p).fields s.val (moveOf m)) ⦄ := by
  have sm := h.small; have := big_size; have := columns_val; have n := h.2.2.1
  unfold session.fields
  cases m <;> simp only [moveOf, Plan.fields]
  · refine spec_bind (samples_spec p) fun v hv => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (field_new hv (.inl ⟨rfl, rfl⟩)) fun f ⟨hf, nf⟩ => spec_bind (rows_spec h) fun r hr => ?_
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩
    rw [‹params.COLUMNS.val = 31›] at ha
    refine spec_bind (handed_spec d (by omega)) fun g ⟨hg, ng⟩ => (spec_ok _).2 (fields_of ?_ (by simp) ?_ ?_)
    · simp [alloc.slice.Slice.into_vec, hf, hg, hd, hc, ha, hb, hr]
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨fine_plain (.inl rfl) (by simp [Form.Sane]; omega), fine_plain (.inr rfl) (by simp [Form.Sane, Form.bytes]; omega)⟩
    · simpa [alloc.slice.Slice.into_vec] using ⟨nf, ng⟩
  · unfold moulin_core.pack.Vector.integers
    simp only [lift, bind_tc_ok]
    refine spec_bind (field_new (f := ⟨48, 73, 0⟩) (by simp [formOf]) (.inl ⟨rfl, rfl⟩)) fun f ⟨hf, nf⟩ => (spec_ok _).2 (fields_of ?_ (by simp) ?_ ?_)
    · simp [alloc.slice.Slice.into_vec, hf]
    · simpa using fine_plain (.inl rfl) (by simp [Form.Sane])
    · simpa [alloc.slice.Slice.into_vec] using nf
  · step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩
    refine spec_bind (handed_spec c (by omega)) fun g ⟨hg, ng⟩ => ?_
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 (fields_of ?_ (by simp) ?_ ?_)
    · simp [alloc.slice.Slice.into_vec, hg, hc, hb, ha]
    · simpa using fine_plain (.inr rfl) (by simp [Form.Sane, Form.bytes])
    · simpa [alloc.slice.Slice.into_vec] using ng
  · let below (k : ℕ) := ((List.range (planOf p).n).filter fun i => !(planOf p).opened[i]! && decide (i % s.val < k)).length
    have small (k) : below k ≤ 16384 := (List.length_filter_le ..).trans (by simpa using n)
    have few (j) : ((planOf p).hidden j s.val).length ≤ 16384 := (List.length_filter_le ..).trans (by simpa using n)
    unfold session.fields_loop
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec Usize × Usize => nats r.1.val = (List.range s.val).map (fun j => ((planOf p).hidden j s.val).length) ∧
      r.2.val = below s.val) (index_loop _ (fun k (r : alloc.vec.Vec Usize × Usize) =>
        nats r.1.val = (List.range k).map (fun j => ((planOf p).hidden j s.val).length) ∧ r.2.val = below k) _ _ _ _ (by simp)
        (by simp [nats, below, alloc.vec.Vec.with_capacity]) ?_ ?_) ?_
    · rintro i it it' ⟨v, c⟩ hi e ⟨h1, h2⟩
      have lv : v.val.length = i.val := by simpa using nats_length h1
      simp only [session.fields_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (hidden_spec h i s (by omega)) fun x hx => spec_bind (push_val _ _ (by omega)) fun w hw => ?_
      have lx := nats_length hx
      step as ⟨y, hy⟩
      have ey : y.val = ((planOf p).hidden i.val s.val).length := by simp [hy, hw, ← lv, lx]
      have := small i.val; have := few i.val
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simp [hw, List.range_succ, ← h1, nats, lx], ?_⟩
      show z.val = _
      rw [hz, ey]; dsimp only at h2; rw [h2]
      refine (filter_split _ _ _ _ fun k => ?_).symm
      cases (planOf p).opened[k]! <;> simp
      refine ⟨?_, by omega⟩
      rw [← Bool.decide_or, decide_eq_decide]; omega
    · rintro it it' ⟨v, c⟩ e q
      simp only [session.fields_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
    rintro ⟨held, c⟩ ⟨h1, h3⟩
    have all : (planOf p).n = (planOf p).shown.length + below s.val := by
      have := filter_split (List.range (planOf p).n) (fun _ => true) ((planOf p).opened[·]!) (fun i => !(planOf p).opened[i]! && decide (i % s.val < s.val))
        fun k => by cases (planOf p).opened[k]! <;> simp [Nat.mod_lt _ (show 0 < s.val by omega)]
      rwa [List.filter_true, List.length_range] at this
    refine spec_bind (products_spec p s h2 h32) fun v hv => ?_
    have en : p.opened.val.length = (planOf p).n := rfl
    dsimp only at h1 h3
    step as ⟨o, ho⟩
    unfold moulin_mpc.wire.Field.products
    simp only [lift, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (MoulinUnaided.Wire.new_spec _ _) fun f ⟨a, b, c', d, e⟩ => (spec_ok _).2 (fields_of ?_ (by simp) ?_ ?_)
    · have : o.val = (planOf p).shown.length := by simp at ho; omega
      simp [alloc.slice.Slice.into_vec, fieldOf, Plan.field, a, b, c', d, e, MoulinUnaided.Wire.sideOf, formsOf, hv, h1, this]
    · have := bits_small h2 h32
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨by simp [Plan.field], by simp [Plan.field], by simp [Plan.field, Form.Sane]; omega, fun _ => rfl, ?_⟩
      rintro _ _ ⟨⟩
      refine ⟨rfl, by simp [hs], ?_, _, rfl, by simp [Form.summed]; omega⟩
      simp only [List.forall_mem_cons, List.forall_mem_map]
      exact ⟨by omega, fun j _ => (few j).trans (by norm_num)⟩
    · simp [alloc.slice.Slice.into_vec, a]

omit [Arith.Laws] in
theorem hand_out_spec [Ring.Slots] (x : Slice U64) :
    session.hand_out p s x ⦃ v => List.Forall₂ (fun a b => Holding a.val b) v.val ((planOf p).handOut s.val (nats x.val)) ⦄ := by
  have := big_size; have n := h.2.2.1; have bs := bits_small h2 h32
  have en : p.opened.val.length = (planOf p).n := rfl
  unfold session.hand_out Plan.handOut
  dsimp only
  split
  · next c =>
    rw [if_pos (by simp [nats]; scalar_tac)]
    exact (spec_ok _).2 .nil
  next c =>
  have lx : x.val.length = (planOf p).n := by scalar_tac
  rw [if_neg (by simp [nats, lx])]
  step as ⟨b, hb⟩
  rw [← bits_eq h2] at hb
  refine spec_bind (Ring.Slots.decode x b (by simpa [lx] using h.2.1) (by omega) (by omega)) fun y hy => ?_
  rw [hb] at hy
  generalize hV : Ring.decode (nats x.val) (productBits s.val) = V at hy ⊢
  have ly : y.val.length = (planOf p).n := by rw [hy.size_eq, ← hV]; simp [Ring.decode, Ring.slotsOf, Ring.each, nats, lx]
  step as ⟨m, hm⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_vec _ (fun _ => rfl) _)) fun o ⟨ho, _⟩ => ?_
  let dest (i : ℕ) := if (planOf p).opened[i]! then 0 else 1 + i % s.val
  unfold session.hand_out_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U64)) => o.val.length = s.val + 1 ∧ ∀ c ≤ s.val, o.val[c]!.val.length ≤ k ∧
    Holding o.val[c]!.val (((List.range k).filter (dest · = c)).map (V[·]!))) _ _ _ _ (by simp) ⟨by simp [ho, hm], fun c hc => ?_⟩ ?_ ?_
  · rw [ho, getElem!_pos _ c (by simp; omega)]; simp [Holding, nats]
  · rintro i it it' o hi e ⟨h1, h3⟩
    have hi : i.val < (planOf p).n := by simpa [ly] using hi
    simp only [session.hand_out_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨t, ht⟩
    have ht : (planOf p).opened[i.val]! = t := by rw [ht]; exact getElem!_pos p.opened.val i.val hi
    have lt := Nat.mod_lt i.val (show 0 < s.val by omega)
    refine spec_bind (Pₘ := fun j : Usize => j.val = dest i.val) ?_ fun j hj => ?_
    · simp only [dest, ht]; split
      · simp
      · step*
    have jl : j.val ≤ s.val := by rw [hj]; simp only [dest]; split <;> omega
    step as ⟨u, back, hu, hback⟩
    step as ⟨f, hf⟩
    have old := h3 _ jl
    rw [getElem!_pos _ _ (by omega), ← hu] at old
    refine spec_bind (push_val _ _ (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hback, h1], fun c hc => ?_⟩
    rw [List.range_succ, List.filter_append, List.map_append, hback]
    by_cases q : j.val = c
    · subst q
      have : f.val = V[i.val]!.val := by
        rw [hf, get_of_map (f := UScalar.val) hy (by omega)]; simp [show i.val < V.length by rw [← hy.size_eq]; omega]
      rw [getElem!_pos _ _ (by simp; omega)]
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self, hw]
      exact ⟨by simp; omega, MoulinUnaided.Wire.holding_append old.2 (by simp [← hj, Holding, nats, this])⟩
    · have : (o.set j w).val[c]! = o.val[c]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne q]
      rw [this]
      exact ⟨(h3 c hc).1.trans (by omega), by simpa [← hj, q] using (h3 c hc).2⟩
  · rintro it it' o e ⟨h1, h3⟩
    simp only [session.hand_out_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.forall₂_of_length_eq_of_get (by simp [h1]) fun c p1 p2 => ?_⟩
    have := (h3 c (by omega)).2
    rw [getElem!_pos o.val c p1, show y.len.val = (planOf p).n by simpa using ly] at this
    cases c with
    | zero => simpa [Plan.shown, dest] using this
    | succ c =>
      have e : ∀ i, decide (dest i = c + 1) = decide (!(planOf p).opened[i]! ∧ i % s.val = c) := fun i => by
        rw [decide_eq_decide]; simp only [dest]; split <;> simp_all; omega
      simpa [Plan.hidden, e] using this

end Refine.GlazeLasting.Session
