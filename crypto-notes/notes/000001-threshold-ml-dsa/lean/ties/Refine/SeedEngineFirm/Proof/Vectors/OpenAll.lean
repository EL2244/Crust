import Refine.SeedEngineFirm.Proof.Vectors.Open
import Refine.SeedEngine.Proof.Terms.Weight
import Refine.SeedEngineFirm.Proof.Vectors.TermWideLay
/-! # Replies to all places of a vector -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
variable {P : Plan} {r : ℕ} {l : Load} {a : program.firm.Load}

/-- The places of a vector exist, have its ring and lie within its points. -/
def Placed (P : Plan) (l : Load) : Prop := (l.places P).length < cap ∧ ∀ e ∈ l.places P, e.1 < P.steps.val.length ∧ (step P e.1).ring = l.ring ∧
  Sized (step P e.1) ∧ e.2.2 + (step P e.1).count.val ≤ if l.ring = .Bit ∨ ∃ n, l.ring = .Z n then deg P * l.count else l.count
/-- The reply to the place e. -/
def replyOf (P : Plan) (l : Load) (v : Vec) (e : ℕ × ℕ × ℕ) : Bytes :=
  encode (deg P) l.ring (unlaid (deg P) l.ring l.count e.2.2 (step P e.1).count.val v)
/-- The replies in slot s. -/
def inSlot (P : Plan) (l : Load) (y : List Vec) (s : ℕ) : List (ℕ × Bytes) :=
  ((l.places P).filter (·.2.1 = s)).map fun e => (e.1, replyOf P l (sumAt P l y s) e)
theorem opened_eq (y : List Vec) : openedOf P l y = (List.range P.terms.slots.val).flatMap (inSlot P l y) := rfl

theorem places_spec (ha : IsLoad a l) (hp : Placed P l) : bundle.firm.places P a ⦃ v => triples v.val = l.places P ⦄ := by
  have f := ha.fields.2.2.2.2.2
  have hp := hp.2
  unfold bundle.firm.places
  unfold Load.places at hp ⊢
  rw [← f] at hp ⊢
  generalize a.carry = c at hp ⊢
  cases c
  case Packed s => dsimp only; rw [vecClone_eq _ (fun _ => rfl) s]; exact (spec_ok _).2 rfl
  all_goals
    rename_i p
    step with step_at (P := P) p (hp (p.val, (step P p.val).slot.val, 0) (by simp [carryOf])).1 as ⟨t, e⟩
    simp [lift, alloc.slice.Slice.into_vec, Array.make, triples, carryOf, e]

theorem replies_spec (W : Words64) (ht : Valid P.terms) (hr : LaneRing l.ring) (hc : l.count < cap) (hp : Placed P l)
    (steps : Slice (Usize × Usize × Usize)) (hs : triples steps.val = l.places P) (s points : Usize) (e : points.val = l.count) (d v)
    (hd : IsPoints (deg P) l.ring l.count d v) (out : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) (ho : out.val.length < 2 ^ 40) :
    bundle.firm.replies P steps (s, points) d out ⦃ o => o.val.length ≤ out.val.length + steps.val.length ∧
      numbered o.val = numbered out.val ++ ((l.places P).filter (·.2.1 = s.val)).map fun e => (e.1, replyOf P l v e) ⦄ := by
  have M := umax W
  have ls : steps.val.length < 4294967296 := by rw [← triples_length, hs]; exact cap_eq ▸ hp.1
  unfold bundle.firm.replies bundle.firm.replies_loop
  rw [← hs]
  refine reply_loop steps s.val _ out _ (fun i it it' o hi en lo => ?_) fun it it' o en => by simp [bundle.firm.replies_loop.body, en]
  obtain ⟨⟨p, k, z⟩, ez⟩ : ∃ z, steps.val[i.val] = z := ⟨_, rfl⟩
  have get : Slice.index_usize steps i = ok (p, k, z) := by
    obtain ⟨z, e, hz⟩ := spec_imp_exists (Slice.index_usize_spec steps i hi)
    rw [e, hz, ez]
  obtain ⟨p1, p2, p3, p4⟩ := hp.2 ((triples steps.val)[i.val]'(by simpa using hi)) (by rw [← hs]; exact List.getElem_mem _)
  simp only [triples_get _ hi, ez] at p1 p2 p3 p4 ⊢
  simp only [bundle.firm.replies_loop.body, en, bind_tc_ok, get, uncurry_apply_pair]
  split <;> rename_i c
  · step with step_at (P := P) p p1 as ⟨t, et⟩
    subst et
    step with reply_spec W (degree_of ht).1 _ p3 (p2 ▸ hr) d v z points (e ▸ hc) (by rw [p2, e]; exact hd) (by
      rw [p2, e]; rcases hr with c | c | c <;> simpa [c, deg] using p4) as ⟨b, eb⟩
    step as ⟨o', eo⟩
    exact ⟨_, rfl, by rw [if_pos (by rw [c])]; exact ⟨b, eo, by rw [eb, p2, e]; rfl⟩⟩
  · exact (spec_ok _).2 ⟨_, rfl, if_neg (fun d => c (UScalar.eq_of_val_eq d)) ▸ rfl⟩

theorem narrow_spec (W : Words64) (ht : Valid P.terms) (ha : IsLoad a l) (hr : LaneRing l.ring) (hc : l.count < cap) (hp : Placed P l)
    (hU : l.senders < 2 ^ P.terms.n.val) (sent : Slice store.Data) {y} (hl : y.length = (listed l.senders).length)
    (hy : List.Forall₂ (IsPoints (deg P) l.ring l.count) sent.val y) :
    bundle.firm.narrow_open P a sent ⦃ o => numbered o.val = openedOf P l y ⦄ := by
  have sl : P.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := ht; omega
  unfold bundle.firm.narrow_open bundle.firm.narrow_open_loop
  simp only [Plan.impl.terms, bind_tc_ok]
  step with places_spec ha hp as ⟨steps, hs⟩
  have ls : steps.val.length < 4294967296 := by rw [← triples_length, hs]; exact cap_eq ▸ hp.1
  refine index_loop _ (fun k (o : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) => o.val.length ≤ k * 4294967296 ∧
    numbered o.val = (List.range k).flatMap (inSlot P l y)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro s it it' o hi en ⟨g1, g2⟩
    simp only [bundle.firm.narrow_open_loop.body, en, bind_tc_ok]
    step with in_slot_spec steps.deref s as ⟨b, hb⟩
    rw [deref_val, hs] at hb
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← g2]
    split <;> rename_i c
    · step with slot_sum_spec W ht ha hr hc hU sent hl hy s hi as ⟨d, hd⟩
      step with replies_spec W ht hr hc hp steps.deref (by rw [deref_val, hs]) s a.ask.count ha.fields.2.2.1 d _ hd o (by omega) as ⟨o', e1, e2⟩
      rw [deref_val] at e1
      exact ⟨_, rfl, by omega, e2⟩
    · have far : o.val.length ≤ (s.val + 1) * 4294967296 := g1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      refine (spec_ok _).2 ⟨o, rfl, far, ?_⟩
      rw [inSlot, List.filter_eq_nil_iff.2 fun e he d => c (hb.2 ⟨e, he, of_decide_eq_true d⟩)]
      simp
  · rintro it it' o en g
    simp only [bundle.firm.narrow_open_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.2⟩

theorem points_pt (m n c : ℕ) (x : List U64) : pointsZ m n m c x = (List.range c).map (Gr.pt m c (zetaL m n) x) :=
  List.map_congr_left fun i _ => by simp only [along, Gr.pt, Residue.nats_get]

theorem wide_sum_spec (W : Words64) (ht : Valid P.terms) (ha : IsLoad a l) {n : Usize} (hr : l.ring = .Z n) (n1 : 1 ≤ n.val) (n2 : n.val ≤ 41)
    (hc : l.count < cap) (hn : ¬ l.Plain) (hU : l.senders < 2 ^ P.terms.n.val) (sent : Slice store.Data) {y}
    (hl : y.length = (listed l.senders).length) (hy : List.Forall₂ (IsPoints (deg P) l.ring l.count) sent.val y) (s : Usize)
    (hs : s.val < P.terms.slots.val) : bundle.firm.wide_sum P.terms a sent s ⦃ v => v.val.length = deg P * l.count ∧
      sumAt P l y s.val = .two n.val (pointsZ (deg P) n.val (deg P) l.count v.val) ⦄ := by
  have M := umax W
  obtain ⟨D, hd⟩ := degree_of ht
  have h8 := D.bounds.2.1
  have n31 := ht.2.2.1
  obtain ⟨-, f2, f3, f4, -⟩ := ha.fields
  rw [cap_eq] at hc
  have b1 : degreeOf P.terms * l.count ≤ 8 * l.count := Nat.mul_le_mul_right _ h8
  have root : Gr.Root (deg P) (zetaL (deg P) n.val) := ⟨two_pow_L (by omega), (zetaL_spec D n1).1⟩
  unfold bundle.firm.wide_sum
  step as ⟨e, he⟩
  step as ⟨list, e1⟩
  rw [f4] at e1
  have ll : list.val.length = y.length := by rw [hl, ← e1, nats_length]
  rw [bits_eq (f2.trans hr), bind_tc_ok]
  refine spec_bind (Usize.mul_spec (x := e.m) (y := a.ask.count) (by rw [he.2.1, f3]; omega)) fun i hi => ?_
  rw [he.2.1, f3] at hi
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl i as ⟨z, hz⟩
  unfold bundle.firm.wide_sum_loop
  rw [hr] at hy
  refine spec_mono (index_loop _ (fun j (v : alloc.vec.Vec U64) => v.val.length = deg P * l.count ∧ ∀ t < l.count,
    Gr.pt (deg P) l.count (zetaL (deg P) n.val) v.val t = ∑ k ∈ range j, weightZ P.terms n.val l.senders (listed l.senders)[k]! s.val *
      ((y[k]!).ls n.val).getD t 0) (fun v => v.val.length = deg P * l.count ∧ ∀ t < l.count,
    Gr.pt (deg P) l.count (zetaL (deg P) n.val) v.val t = ∑ k ∈ range (listed l.senders).length,
      weightZ P.terms n.val l.senders (listed l.senders)[k]! s.val * ((y[k]!).ls n.val).getD t 0) _ _ _ (by simp)
    ⟨by simp [hz, hi, deg], fun t _ => pt_zero fun x hx => List.eq_of_mem_replicate (hz ▸ hx)⟩ ?_ ?_) fun v g => ⟨g.1, ?_⟩
  · rintro j it it' v hj en ⟨g1, g2⟩
    have hj : j.val < y.length := by simpa [ll] using hj
    obtain ⟨lt, x, ex, lx, ey⟩ := sent_at hy hj
    simp only [bundle.firm.wide_sum_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with cell_spec list j (by omega) as ⟨k, ek⟩
    have ek : k.val = (listed l.senders)[j.val]! := by rw [ek, ← e1, Residue.nats_get]
    have mem : k.val ∈ listed l.senders := by rw [ek, getElem!_pos _ _ (hl ▸ hj)]; exact List.getElem_mem _
    have kn := sender_lt hU mem
    step with Words.Rings.slot_val P.terms s ht hs as ⟨u, eu⟩
    refine spec_bind (Words.Rings.g_lagrange he a.senders k u (h := P.terms.n.val) (by omega) (f4 ▸ hU)
      (eu ▸ Words.Rings.slotNum_lt ht hs) kn (by omega)) fun g hg => ?_
    have eg : Gr.el (deg P) (zetaL (deg P) n.val) g.val = weightZ P.terms n.val l.senders k.val s.val := (Gr.along_el ..).symm.trans
      ((embedL_along D n1 _).symm.trans ((congrArg _ (hg n.val (by omega))).trans (eu ▸ f4 ▸ Terms.weight_slot ht n1 (f4 ▸ hU) kn s.val)))
    step as ⟨d, ed⟩
    rw [ed, ex]
    simp only [store.Data.wide, bind_tc_ok]
    refine spec_bind (Gr.add_scaled_spec root he l.count v.slice x.deref g n (fun c => two_pow_L c) g1 (by rw [deref_val, lx])) ?_
    rintro o ⟨lo, ho⟩
    refine (spec_ok _).2 ⟨_, rfl, lo, fun t ht' => (ho t ht').trans ?_⟩
    rw [Finset.sum_range_succ, ← g2 t ht', eg, ek, ey, Vec.ls_two, points_pt, deref_val]
    simp [List.getD_eq_getElem?_getD, ht']
    rfl
  · rintro it it' v en g
    simp only [bundle.firm.wide_sum_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, ll, hl] at g⟩
  · rw [sumAt, hr, points_pt]
    simp only [combine, if_neg hn]
    exact congrArg _ (List.map_congr_left fun t ht' => (g.2 t (List.mem_range.1 ht')).symm)

theorem wide_bytes {m n c a k : ℕ} {N : Usize} (hm : Degree m) (e : N.val = n) (n1 : 1 ≤ n) (x : List U64) (hx : x.length = m * c)
    (room : a + k ≤ m * c) : pack n ((nats ((x.drop a).take k)).map (· % 2 ^ n)) =
      encode m (.Z N) (unlaid m (.Z N) c a k (.two n (pointsZ m n m c x))) := by
  subst e
  have cast : ∀ l, numbersOf N.val l = .two N.val (l.map Nat.cast) := fun l => by simp [numbersOf, ← List.map_eq_flatMap]
  rw [unlaid, encode, cast, Vec.ls_two, Vec.ls_two]
  refine congrArg _ (List.ext_getElem (by simp; omega) fun i h1 h2 => ?_)
  have hi : i < k := by simpa using h2
  have pos : 0 < c := Nat.pos_of_ne_zero fun z => by rw [z] at room; omega
  have lt := Nat.mod_lt (a + i) pos
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
  rw [prZ_cast hm n1, pointsZ, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range,
    coordsZ_along hm n1 _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)), Nat.div_add_mod', Nat.mod_mod, Residue.nats_get,
    getElem!_pos x _ (by omega)]
  simp [nats]

theorem wide_replies_spec (W : Words64) (ht : Valid P.terms) {n : Usize} (hr : l.ring = .Z n) (n1 : 1 ≤ n.val) (n2 : n.val ≤ 41)
    (hp : Placed P l) (steps : Slice (Usize × Usize × Usize)) (hs : triples steps.val = l.places P) (s : Usize)
    (x : Slice U64) (hx : x.val.length = deg P * l.count) (out : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) (ho : out.val.length < 2 ^ 40) :
    bundle.firm.wide_replies P steps (s, n) x out ⦃ o => o.val.length ≤ out.val.length + steps.val.length ∧
      numbered o.val = numbered out.val ++ ((l.places P).filter (·.2.1 = s.val)).map fun e =>
        (e.1, replyOf P l (.two n.val (pointsZ (deg P) n.val (deg P) l.count x.val)) e) ⦄ := by
  have M := umax W
  have ls : steps.val.length < 4294967296 := by rw [← triples_length, hs]; exact cap_eq ▸ hp.1
  unfold bundle.firm.wide_replies bundle.firm.wide_replies_loop
  rw [← hs]
  refine reply_loop steps s.val _ out _ (fun i it it' o hi en lo => ?_) fun it it' o en => by simp [bundle.firm.wide_replies_loop.body, en]
  obtain ⟨⟨p, k, z⟩, ez⟩ : ∃ z, steps.val[i.val] = z := ⟨_, rfl⟩
  have get : Slice.index_usize steps i = ok (p, k, z) := by
    obtain ⟨z, e, hz⟩ := spec_imp_exists (Slice.index_usize_spec steps i hi)
    rw [e, hz, ez]
  obtain ⟨p1, p2, p3, p4⟩ := hp.2 ((triples steps.val)[i.val]'(by simpa using hi)) (by rw [← hs]; exact List.getElem_mem _)
  simp only [triples_get _ hi, ez] at p1 p2 p3 p4 ⊢
  rw [if_pos (.inr ⟨n, hr⟩)] at p4
  have small := p3.count
  rw [cap_eq] at small
  simp only [bundle.firm.wide_replies_loop.body, en, bind_tc_ok, get, uncurry_apply_pair]
  split <;> rename_i c
  · step as ⟨s1, e1, l1⟩
    step with step_at (P := P) p p1 as ⟨t, et⟩
    subst et
    have l1 : (step P p.val).count.val ≤ s1.val.length := by rw [e1, List.length_drop]; omega
    step as ⟨s3, e3, l3⟩
    have e3 : s3.val = (x.val.drop z.val).take (step P p.val).count.val := by rw [e3, e1]; simp
    step with put_wide_spec W (alloc.vec.Vec.new U8) s3 n (by simp) (by rw [e3, List.length_take]; omega) (by omega) as ⟨b, eb⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [if_pos (by rw [c])]
    exact ⟨b, eo, by rw [eb, e3, replyOf, hr, ← wide_bytes (m := deg P) (degree_of ht).1 rfl n1 x.val hx p4]; rfl⟩
  · exact (spec_ok _).2 ⟨_, rfl, if_neg (fun d => c (UScalar.eq_of_val_eq d)) ▸ rfl⟩

theorem wide_slots_spec (W : Words64) (ht : Valid P.terms) (ha : IsLoad a l) {S most} (hB : IsBundle P l S most) {n : Usize} (hr : l.ring = .Z n)
    (hc : l.count < cap) (hp : Placed P l) (hU : l.senders < 2 ^ P.terms.n.val) (sent : Slice store.Data) {y}
    (hl : y.length = (listed l.senders).length) (hy : List.Forall₂ (IsPoints (deg P) l.ring l.count) sent.val y) :
    bundle.firm.wide_slots P a a.ask.slots sent ⦃ o => numbered o.val = openedOf P l y ⦄ := by
  have M := umax W
  have sl : P.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := ht; omega
  obtain ⟨n1, n2⟩ : 1 ≤ n.val ∧ n.val ≤ 41 := by
    rcases hB.ring with c | ⟨k, c, d⟩
    · simp [hr, LaneRing] at c
    · cases hr.symm.trans c; exact d
  obtain ⟨-, f2, -, -, f5, -⟩ := ha.fields
  have top := hB.slots
  have none : ∀ s, s < l.slots.1 ∨ l.slots.1 + l.slots.2 ≤ s → inSlot P l y s = [] := fun s c => by
    rw [inSlot, List.filter_eq_nil_iff.2 fun e he d => ?_, List.map_nil]
    rw [Load.places, hB.carry] at he
    have := hB.places e he
    have := of_decide_eq_true d
    omega
  obtain ⟨⟨first, len⟩, e⟩ : ∃ z, a.ask.slots = z := ⟨_, rfl⟩
  rw [e] at f5 ⊢
  rw [← f5] at top none
  dsimp only at top none
  unfold bundle.firm.wide_slots bundle.firm.wide_slots_loop
  step with places_spec ha hp as ⟨steps, hs⟩
  have ls : steps.val.length < 4294967296 := by rw [← triples_length, hs]; exact cap_eq ▸ hp.1
  step as ⟨stop, es⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) => o.val.length ≤ k * 4294967296 ∧
    numbered o.val = (List.range k).flatMap (inSlot P l y)) _ _ _ _ (by omega)
    ⟨by simp, (List.flatMap_eq_nil_iff.2 fun s hs => none s (.inl (List.mem_range.1 hs))).symm⟩ ?_ ?_
  · rintro s it it' o hi en ⟨g1, g2⟩
    simp only [bundle.firm.wide_slots_loop.body, en, bind_tc_ok, bits_eq (f2.trans hr), Plan.impl.terms]
    step with wide_sum_spec W ht ha hr n1 n2 hc (fun ⟨_, c⟩ => by rw [hB.carry] at c; cases c) hU sent hl hy s (by omega) as ⟨v, lv, ev⟩
    step with wide_replies_spec W ht hr n1 n2 hp steps.deref (by rw [deref_val, hs]) s v.deref (by rw [deref_val, lv]) o (by omega)
      as ⟨o', e1, e2⟩
    rw [deref_val] at e1 e2
    exact ⟨_, rfl, by omega, by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← g2, inSlot, ev, e2]⟩
  · rintro it it' o en g
    simp only [bundle.firm.wide_slots_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    obtain ⟨k, ek⟩ := Nat.exists_eq_add_of_le (show stop.val ≤ P.terms.slots.val by omega)
    rw [opened_eq, ek, List.range_add, List.flatMap_append, g.2, (List.flatMap_eq_nil_iff (l := List.map _ _)).2 fun s hs => none s (.inr ?_),
      List.append_nil]
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs
    omega

theorem placed (h : Carried P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (hi : InPoints P l) :
    Placed P l ∧ l.senders < 2 ^ P.terms.n.val := by
  have hm : 0 < deg P := by have := h.framed.deg_bounds; omega
  have one : ∀ p, IsSingle P l p → (step P p).count.val ≤ (if l.ring = .Bit ∨ ∃ n, l.ring = .Z n then deg P * l.count else l.count) →
      Placed P l ∧ l.senders < 2 ^ P.terms.n.val := fun p c b => by
    obtain ⟨-, -, -, -, -, -, s, -⟩ := h.framed.steps p c.place.1
    refine ⟨⟨by rw [c.places, cap_eq]; simp, fun e he => ?_⟩, c.senders ▸ s ▸ Nat.and_le_right.trans_lt h.framed.preparers_lt⟩
    rw [c.places, List.mem_singleton] at he
    subst he
    exact ⟨c.place.1, c.ring.symm, h.framed.sized c.place.1, by simpa using b⟩
  rcases hi with c | ⟨p, c⟩ | ⟨c, run, b⟩
  · obtain ⟨s, most, B⟩ := packed_is (spaced h.laid) h1 h2 hl c
    have e : l.places P = s := by rw [Load.places, B.carry]
    refine ⟨⟨e ▸ B.length, fun x hx => ?_⟩, B.senders ▸ h.framed.preparers_lt⟩
    obtain ⟨p1, p2, -, -, -, p3⟩ := B.places x (e ▸ hx)
    have := (B.room hm).2
    exact ⟨p1, p2, h.framed.sized p1, by split_ifs at this ⊢ <;> omega⟩
  · obtain ⟨s, a, e, -⟩ := bare_is h h1 h2 hl c
    exact one p s (by rw [a, e]; simp)
  · obtain ⟨p, s, -, e, -⟩ := plain_is (spaced h.laid) h1 h2 hl c run b
    exact one p s (by rw [if_pos (.inl b), e]; exact (upto_le hm).1)

theorem open_spec (W : Words64) (h : Carried P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (ha : IsLoad a l) (hi : InPoints P l)
    (sent : Slice store.Data) (y) (ly : y.length = (listed l.senders).length) (hy : List.Forall₂ (IsPoints (deg P) l.ring l.count) sent.val y) :
    bundle.firm.open P a sent ⦃ o => numbered o.val = openedOf P l y ⦄ := by
  obtain ⟨hp, hU⟩ := placed h h1 h2 hl hi
  have pt := pointed h h1 h2 hl hi
  unfold bundle.firm.open
  rw [class_eq, ha.fields.1, bind_tc_ok]
  rcases pt.ring with c | ⟨n, c, -⟩
  · rw [if_neg (by rcases c with c | c | c <;> simp [c, classAt, classOf])]
    exact narrow_spec W h.framed.terms ha c pt.count hp hU sent ly hy
  · have packed : l.Packed := by
      rcases hi with d | ⟨p, d⟩ | ⟨-, -, d⟩
      · exact d
      · rw [(bare_is h h1 h2 hl d).2.1] at c; cases c
      · rw [d] at c; cases c
    obtain ⟨S, most, B⟩ := packed_is (spaced h.laid) h1 h2 hl packed
    have f := ha.fields.2.2.2.2.2.trans B.carry
    rw [if_pos (by simp [c, classAt, classOf])]
    unfold bundle.firm.wide_open
    obtain ⟨s, e⟩ : ∃ s, a.carry = .Packed s := by cases e : a.carry <;> simp [e, carryOf] at f ⊢
    simp only [e, bind_tc_ok, uncurry_apply_pair, if_true]
    rw [← e]
    exact wide_slots_spec W h.framed.terms ha B c pt.count hp hU sent ly hy

end Refine.SeedEngineFirm.Proof.Vectors
