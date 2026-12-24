import Refine.MoulinUnaided.Proof.GatherTake
import Refine.MoulinUnaided.Proof.GatherReply
import Refine.MoulinUnaided.Proof.Landed
/-! # src/gather.rs: closing a round -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

/-- The private parts P hold F j for each place j. -/
def Parts (ps : Parties) (P : List (alloc.vec.Vec U8)) (F : ℕ → Bytes) : Prop := owned P = (ps.places .all).map F
section Parts
variable {ps : Parties} {P : List (alloc.vec.Vec U8)} {F F' : ℕ → Bytes}
theorem Parts.length (h : Parts ps P F) : P.length = (ps.places .all).length := by simpa [owned] using congrArg List.length h
theorem Parts.get (h : Parts ps P F) {j} (hj : j < P.length) : bytes P[j].val = F j := by
  have := List.getElem_of_eq h (i := j) (by simpa [owned] using hj)
  simpa only [owned, List.getElem_map, all_getElem] using this
theorem Parts.congr (h : Parts ps P F) (e : ∀ j ∈ ps.places .all, F j = F' j) : Parts ps P F' :=
  h.trans (List.map_congr_left e)
theorem Parts.set (h : Parts ps P F) {j} {v : alloc.vec.Vec U8} (hv : bytes v.val = F' j) (e : ∀ k ≠ j, F k = F' k) :
    Parts ps (P.set j v) F' := by
  unfold Parts owned
  rw [List.map_set, ← owned, h, hv]
  refine List.ext_getElem (by simp) fun k _ _ => ?_
  rw [List.getElem_set, List.getElem_map, List.getElem_map, all_getElem]
  split
  · rename_i c; rw [c]
  · rename_i c; exact e k (Ne.symm c)
end Parts

variable [X : Ext] {G : gather.Gather} {g : Gather}
omit X in
theorem hand_inner {ps : Parties} {s : Side} {r : Span} (hr : r.start.val ≤ r.end.val)
    (hs : ps.places s = List.range' r.start.val (r.end.val - r.start.val)) {P : Slice (alloc.vec.Vec U8)} {F} (hP : Parts ps P.val F)
    (k : Usize) (x : alloc.vec.Vec U8) (each skip : Usize) (hx : skip.val + each.val * (ps.others s k).length ≤ x.val.length)
    (room : ∀ j, (F j).length + each.val ≤ Usize.max) :
    gather.Gather.hand_on_loop0_loop0 r P k x each skip ⦃ P' => Parts ps P'.val fun j => F j ++ if j ∈ ps.others s k then
      ((bytes x.val).drop (skip.val + each.val * (ps.others s k).idxOf j)).take each.val else [] ⦄ := by
  have mem := fun x => mem_range_iff hs hr (x := x)
  have sorted := others_sorted ps s k
  unfold gather.Gather.hand_on_loop0_loop0
  refine spec_mono (run_loop _ (fun m (p : Slice (alloc.vec.Vec U8) × Usize) =>
      p.2.val = skip.val + each.val * ((ps.others s k).filter (· < m)).length ∧ Parts ps p.1.val fun j => F j ++
        if j ∈ ps.others s k ∧ j < m then ((bytes x.val).drop (skip.val + each.val * (ps.others s k).idxOf j)).take each.val else [])
    (·.1) hr ⟨?_, hP.congr fun j _ => ?_⟩ (fun m it it' p h1 h2 e hp => ?_)
    fun it it' s e => by simp only [gather.Gather.hand_on_loop0_loop0.body, e, bind_tc_ok]; rfl) ?_
  · rw [filter_none fun y hy => ((mem y).1 (mem_others.1 hy).2).1]; simp
  · rw [if_neg fun c => by have := (mem j).1 (mem_others.1 c.1).2; omega, List.append_nil]
  · obtain ⟨Q, t⟩ := p
    obtain ⟨h3, h4⟩ := hp
    dsimp only at h3 h4
    have hm : m.val ∈ ps.places s := (mem m).2 ⟨h1, h2⟩
    have next := congrArg List.length (filter_succ sorted m)
    simp only [gather.Gather.hand_on_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i ne
      have mo : m.val ∈ ps.others s k := mem_others.2 ⟨by scalar_tac, hm⟩
      have ql : m.val < Q.val.length := h4.length ▸ places_all_iff.1 (places_all hm)
      rw [if_pos mo, List.length_append, List.length_singleton] at next
      have le : ((ps.others s k).filter (· < m.val + 1)).length ≤ (ps.others s k).length := List.length_filter_le ..
      have := Nat.mul_le_mul_left each.val le
      rw [next, mul_add, mul_one] at this
      have := x.property
      step as ⟨v, back, ev, hback⟩
      step as ⟨z, hz⟩
      refine spec_bind (vec_range x (by omega) (by omega)) fun c hc => ?_
      have old := h4.get ql
      rw [if_neg (by simp), List.append_nil, ← ev] at old
      have cl : c.val.length ≤ each.val := by rw [← bytes_length, hc]; exact (List.length_take_le ..).trans (by omega)
      refine spec_bind (extend_spec v c (by have := room m; rw [← bytes_length, old]; omega)) fun v1 hv1 => ?_
      step as ⟨z', hz'⟩
      refine ⟨_, rfl, by dsimp only; rw [next, mul_add]; omega, ?_⟩
      rw [hback, Slice.set_val_eq]
      refine h4.set ?_ fun j hj => by simp only [show j < m.val + 1 ↔ j < m.val by omega]
      rw [hv1, bytes_append, old, hc, if_pos ⟨mo, Nat.lt_succ_self _⟩, idxOf_sorted sorted mo, ← h3]
      congr 2; omega
    · rename_i eq
      have mo : m.val ∉ ps.others s k := fun c => (mem_others.1 c).1 (by scalar_tac)
      rw [if_neg mo, List.append_nil] at next
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [next]; exact h3, h4.congr fun j _ => ?_⟩
      by_cases c : j = m.val
      · simp [c, mo]
      · simp only [show j < m.val + 1 ↔ j < m.val by omega]
  · rintro _ ⟨⟨Q, t⟩, ⟨-, h4⟩, rfl⟩
    refine h4.congr fun j _ => ?_
    by_cases c : j ∈ ps.others s k
    · simp [c, ((mem j).1 (mem_others.1 c).2).2]
    · simp [c]

theorem hand_on_spec (w : Wide) (hw : g.Whole) (hf : FieldsAre G.fields.val g.parties g.fields) (hp : PartiesAre G.parties g.parties)
    {i : Usize} (hi : i.val < g.fields.length) (hE : i.val < G.entries.val.length) (hs : ¬ g.fields[i.val].Sums)
    (he : owned G.entries.val[i.val].val = (g.parties.places .all).map (g.piece i)) (C : alloc.vec.Vec U8)
    {P : Slice (alloc.vec.Vec U8)} {F} (hP : Parts g.parties P.val F) (hC : C.val.length ≤ 2 ^ 61) (hF : ∀ j, (F j).length ≤ 2 ^ 61)
    (handed) : gather.Gather.hand_on G i C P ⦃ r => r.1.fields = G.fields ∧ r.1.parties = G.parties ∧ r.1.sums = G.sums ∧
      (∃ e, r.1.entries.val = G.entries.val.set i e) ∧ bytes r.2.1.val = bytes C.val ++ g.common handed i g.fields[i.val] ∧
      Parts g.parties r.2.2.val fun j => F j ++ g.own handed j i g.fields[i.val] ⦄ := by
  have hi' : i.val < G.fields.val.length := hf.size ▸ hi
  have fine := hf.fine _ (List.getElem_mem hi)
  have fits := fun k => hw.fits (k := k) hi
  unfold gather.Gather.hand_on
  step as ⟨f, ef⟩
  have hfi : fieldOf f = g.fields[i.val] := ef ▸ hf.get hi'
  rw [← hfi] at hs fine fits ⊢
  refine spec_bind (places_spec hp f.from) ?_
  rintro ⟨a, b⟩ ⟨hab, -, hs'⟩
  have mem := fun x => mem_range_iff hs' hab (x := x)
  have src : sideOf f.from = (fieldOf f).src := rfl
  rw [src] at mem
  unfold gather.Gather.hand_on_loop0
  refine spec_bind (run_loop _ (fun m (p : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8)) × alloc.vec.Vec U8 × Slice (alloc.vec.Vec U8)) =>
      (∃ e : alloc.vec.Vec (alloc.vec.Vec U8), p.1.val = G.entries.val.set i e ∧
        Parts g.parties e.val fun k => if k < m ∧ k ∈ g.parties.places (fieldOf f).src then [] else g.piece i k) ∧
      bytes p.2.1.val = bytes C.val ++ ((g.parties.places (fieldOf f).src).filter (· < m)).flatMap
        (fun k => (g.piece i k).take ((fieldOf f).listed g.parties k)) ∧
      Parts g.parties p.2.2.val fun j => F j ++ if j ∈ g.parties.places (fieldOf f).dst then
        ((g.parties.others (fieldOf f).src j).filter (· < m)).flatMap (g.part i (fieldOf f) j) else [])
    id hab ⟨⟨_, (List.set_getElem_self hE).symm, Parts.congr he fun k _ => ?_⟩, ?_, hP.congr fun j _ => ?_⟩
    (fun m it it' p h1 h2 e hp' => ?_) fun it it' s e => by simp only [gather.Gather.hand_on_loop0.body, e, bind_tc_ok]; rfl) ?_
  · rw [if_neg fun c => by have := (mem k).1 c.2; dsimp only at this c; omega]
  · rw [filter_none fun y hy => ((mem y).1 hy).1]; simp
  · rw [filter_none fun y hy => ((mem y).1 (mem_others.1 hy).2).1]; simp
  · obtain ⟨V, D, Q⟩ := p
    obtain ⟨⟨E, h3, h4⟩, h5, h6⟩ := hp'
    dsimp only at h3 h5 h6
    have hm : m.val ∈ g.parties.places (fieldOf f).src := (mem m).2 ⟨h1, h2⟩
    have vl : i.val < V.val.length := by simpa [h3] using hE
    have ml : m.val < E.val.length := h4.length ▸ places_all_iff.1 (places_all hm)
    have sizes := fine.sizes m
    have long := (fits m hm).1
    rw [sent_len hs hm] at long
    simp only [gather.Gather.hand_on_loop0.body, e, bind_tc_ok]
    step as ⟨v2, back, ev2, hback⟩
    obtain rfl : v2 = E := by simp [ev2, h3]
    step as ⟨x, back1, ex, hback1⟩
    have hx : bytes x.val = g.piece i m := by rw [ex, h4.get ml, if_neg (by simp)]
    have xl : x.val.length = (g.piece i m).length := by rw [← hx, bytes_length]
    refine spec_bind (core.mem.take_spec _ x (alloc.vec.Vec.new U8) rfl) ?_
    rintro _ rfl
    step as ⟨f1, ef1⟩
    obtain rfl : f1 = f := ef1.trans ef.symm
    refine spec_bind (entry_of_spec hp) fun s hs1 => ?_
    refine spec_bind (len_ok w (fun v hv => sane_fine w ((fine.entrySize m).1 v (hs1 ▸ hv)))
      (by have := (fine.entrySize m).2; rw [hs1]; omega)) fun n hn => ?_
    rw [hs1] at hn
    step as ⟨f2, ef2⟩
    obtain rfl : f2 = f1 := ef2.trans ef.symm
    refine spec_bind lists_spec fun c hc => ?_
    refine spec_bind (Pₘ := fun (y : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8)) × Usize) =>
      y.1 = back (back1 (alloc.vec.Vec.new U8)) ∧ y.2.val = (fieldOf f2).listed g.parties m) ?_ ?_
    · split
      · rename_i y; exact (spec_ok _).2 ⟨rfl, by rw [Field.listed, if_pos (hc.1 y), hn]⟩
      · rename_i y; exact (spec_ok _).2 ⟨rfl, by rw [Field.listed, if_neg (mt hc.2 y)]; rfl⟩
    rintro ⟨_, listed⟩ ⟨rfl, hl⟩
    dsimp only at hl
    step as ⟨f3, ef3⟩
    obtain rfl : f3 = f2 := ef3.trans ef.symm
    refine spec_bind (Pₘ := fun (y : Usize) => y.val = (fieldOf f3).each g.parties m) ?_ fun each he' => ?_
    · unfold Field.each fieldOf at *
      cases er : f3.route <;> simp only [er] at hn ⊢ <;> refine (spec_ok _).2 ?_
      all_goals first | rfl | exact hn | (unfold wire.TAG; rfl)
    step as ⟨s1, hs2, _⟩
    have dl : D.val.length ≤ 2 ^ 61 + 256 * 2 ^ 42 := by
      have := flatMap_le (l := (g.parties.places (fieldOf f3).src).filter (· < m.val)) (B := 2 ^ 42)
        (F := fun k => (g.piece i k).take ((fieldOf f3).listed g.parties k)) fun k _ => (List.length_take_le ..).trans (fine.sizes k).1
      have h7 := (List.length_filter_le (· < m.val) _).trans (places_le hp.fine (fieldOf f3).src)
      rw [← bytes_length, h5, List.length_append, bytes_length]; omega
    refine spec_bind (extend_spec D s1 (by rw [hs2, w]; simp; omega)) fun D' hD => ?_
    step as ⟨f4, ef4⟩
    obtain rfl : f4 = f3 := ef4.trans ef.symm
    refine spec_bind (places_spec hp f4.to) fun r hr => ?_
    refine spec_bind (hand_inner hr.1 hr.2.2 h6 m x each listed (by rw [hl, he', xl, long]; rfl) fun j => ?_) fun Q' hQ => ?_
    · have := hF j
      have h8 := flatMap_le (l := (g.parties.others (fieldOf f4).src j).filter (· < m.val)) (B := 2 ^ 42)
        (F := g.part i (fieldOf f4) j) fun k _ => (List.length_take_le ..).trans (fine.sizes k).2
      have h7 := (List.length_filter_le (· < m.val) _).trans (others_le hp.fine (fieldOf f4).src j)
      rw [List.length_append, w]; split <;> (try simp only [List.length_nil]) <;> omega
    refine (spec_ok _).2 ⟨_, rfl, ⟨back1 (alloc.vec.Vec.new U8), by simp [hback, h3], ?_⟩, ?_, hQ.congr fun j _ => ?_⟩
    · rw [hback1, alloc.vec.Vec.set_val_eq]
      exact h4.set (by simp [hm]) fun k hk => by simp only [show k < m.val + 1 ↔ k < m.val by omega]
    · dsimp only
      rw [hD, bytes_append, h5, filter_succ (places_sorted ..), if_pos hm, List.flatMap_append, List.append_assoc, hs2,
        List.flatMap_singleton, ← hl, ← hx]
      simp [bytes_take, List.slice]
    · have dst : sideOf f4.to = (fieldOf f4).dst := rfl
      rw [dst, filter_succ (others_sorted ..), List.append_assoc, hx, hl, he']
      by_cases c : j ∈ g.parties.places (fieldOf f4).dst <;> by_cases d : j = m.val <;>
        simp [mem_others, c, d, hm, Ne.symm, Gather.part]
  · rintro _ ⟨⟨V, D, Q⟩, ⟨⟨E, h3, -⟩, h5, h6⟩, rfl⟩
    dsimp only at h3 h5 h6
    rw [filter_all fun y hy => ((mem y).1 hy).2] at h5
    refine (spec_ok _).2 ⟨rfl, rfl, rfl, ⟨E, h3⟩, by rw [Gather.common_eq hs]; exact h5, h6.congr fun j _ => ?_⟩
    rw [Gather.own_eq hs, filter_all fun y hy => ((mem y).1 (mem_others.1 hy).2).2]

theorem products_spec (h : GatherIs G g) : gather.Gather.products G ⦃ s => nats s.val = g.products ⦄ := by
  have fl := h.fields.size
  obtain ⟨el, kept⟩ := (kept_iff h.lengths).1 h.kept
  have pick : ∀ m (hm : m < G.fields.val.length), G.fields.val[m].route ≠ .Products →
      (fun x : Field × ℕ => match x.1.route, x.1.entry with
        | .products .., v :: _ => some (g.sum x.2 x.1 0 v) | _, _ => none) (g.fields.zipIdx[m]'(by simpa [fl] using hm)) = none := by
    intro m hm ne
    simp only [List.getElem_zipIdx, ← h.fields.get hm, fieldOf]
    cases e : G.fields.val[m].route <;> simp_all
  unfold gather.Gather.products gather.Gather.products_loop
  refine spec_bind (run_loop _ (fun k (a : Usize) => (∀ m (hm : m < G.fields.val.length), m < min a.val k →
      G.fields.val[m].route ≠ .Products) ∧ (a.val = G.fields.val.length ∨ ∃ h : a.val < G.fields.val.length,
        a.val < k ∧ G.fields.val[a.val].route = .Products)) id (by simp) ⟨by simp, .inl (by simp)⟩
    (fun i it it' a _ hi e ha => ?_) fun it it' s e => by simp only [gather.Gather.products_loop.body, e, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < G.fields.val.length := by simpa using hi
    simp only [gather.Gather.products_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    refine spec_bind (route_products _) fun b hb => ?_
    split
    · rename_i yes
      split
      · rename_i eq
        have : a.val = G.fields.val.length := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, fun m hm lt => ha.1 m hm (by omega), .inr ⟨hi', by omega, ef ▸ hb.1 yes⟩⟩
      · rename_i ne
        obtain ⟨c, d, e⟩ := ha.2.resolve_left (by scalar_tac)
        exact (spec_ok _).2 ⟨_, rfl, fun m hm lt => ha.1 m hm (by omega), .inr ⟨c, by omega, e⟩⟩
    · rename_i no
      refine (spec_ok _).2 ⟨_, rfl, fun m hm lt => ?_, ha.2.imp_right fun ⟨c, d, e⟩ => ⟨c, by omega, e⟩⟩
      by_cases em : m = i.val
      · subst em; exact ef ▸ mt hb.2 no
      · exact ha.1 m hm (by omega)
  · rintro a ⟨_, ⟨h1, h2⟩, rfl⟩
    dsimp only [id]
    split
    · rename_i lt
      obtain ⟨c, -, e⟩ := h2.resolve_left (by scalar_tac)
      have c' : a.val < g.fields.length := fl ▸ c
      have route : g.fields[a.val].route = .products G.fields.val[a.val].opened.val (nats G.fields.val[a.val].held.val) := by
        rw [← h.fields.get c, fieldOf, e]
      obtain ⟨-, -, -, v, hv, narrow⟩ := (h.fields.fine _ (List.getElem_mem c')).2.2.2.2 _ _ route
      have k := kept a (el ▸ c') (h.lengths ▸ el ▸ c') c'
      rw [FieldKept, if_pos (by simp [Field.Sums, route])] at k
      have sl : a.val < G.sums.val.length := h.lengths ▸ el ▸ c'
      have s1 : G.sums.val[a.val].val.length = 1 := by rw [k.2.1, hv]; rfl
      have k0 := k.2.2 0 (by omega) (by simp [hv])
      simp only [hv, List.getElem_cons_zero, SumIs, narrow, if_true, Prod.mk.injEq] at k0
      step as ⟨x, ex⟩
      step as ⟨s, es⟩
      rw [Gather.products, findSome_first (k := a.val) (b := g.sum a g.fields[a.val] 0 v) (by simpa using c')
        (fun m hm lt => pick m (by omega) (h1 m _ (by simp; omega))) (by simp [route, hv])]
      simpa [es, ex] using k0.1
    · rename_i ge
      have : a.val = G.fields.val.length := h2.resolve_right fun ⟨c, _⟩ => ge (by scalar_tac)
      rw [Gather.products, List.findSome?_eq_none_iff.2 fun x hx => ?_]
      · simp [h.none, nats]
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
        have hm' : m < G.fields.val.length := by simpa [fl] using hm
        exact pick m hm' (h1 m hm' (by simp; omega))

theorem hand_products (w : Wide) {ps : Parties} {v : alloc.vec.Vec (alloc.vec.Vec U64)} {handed : List (List Fp)}
    (hv : List.Forall₂ (fun x y => Holding x.val y) v.val handed) (short : ∀ y ∈ handed, y.length ≤ 2 ^ 28)
    (one : 1 ≤ handed.length) (few : handed.length ≤ (ps.places .all).length + 1) {P : alloc.vec.Vec (alloc.vec.Vec U8)} {F}
    (hP : Parts ps P.val F) (hF : ∀ j, (F j).length ≤ 2 ^ 61) :
    gather.Gather.close_loop1_loop0 ⟨1#usize, v.len⟩ v P ⦃ P' => Parts ps P'.val fun j =>
      F j ++ if j + 1 < handed.length then packMod (handed.getD (j + 1) []) else [] ⦄ := by
  have vl := hv.length_eq
  unfold gather.Gather.close_loop1_loop0
  refine spec_mono (run_loop _ (fun m (Q : alloc.vec.Vec (alloc.vec.Vec U8)) => Parts ps Q.val fun j =>
      F j ++ if j + 1 < m then packMod (handed.getD (j + 1) []) else []) id (by simp; omega) (hP.congr fun j _ => by simp)
    (fun m it it' Q h1 h2 e hQ => ?_)
    fun it it' s e => by simp only [gather.Gather.close_loop1_loop0.body, e, bind_tc_ok]; rfl) ?_
  · have h1' : 1 ≤ m.val := by simpa using h1
    have h2' : m.val < v.val.length := by simpa using h2
    have ql := hQ.length
    simp only [gather.Gather.close_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨x, back, ex, hback⟩
    step as ⟨y, ey⟩
    have hy : Holding y.deref.val handed[m.val] := by simpa [ey] using (List.forall₂_iff_get.1 hv).2 m h2' (by omega)
    have yl := short _ (List.getElem_mem (show m.val < handed.length by omega))
    refine spec_bind (write_values_p hy (by rw [w]; omega)) fun z hz => ?_
    have old := hQ.get (j := j.val) (by omega)
    rw [if_neg (by omega), List.append_nil, ← ex] at old
    have zl : z.val.length ≤ 2 ^ 40 := by rw [← bytes_length, hz, packMod, length_pack, List.length_map, bitsOf_P]; omega
    refine spec_bind (extend_spec x z.deref (by have := hF j; rw [← bytes_length, old, w, deref_val]; omega)) fun x' hx' => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine hQ.set ?_ fun k hk => by simp only [show k + 1 < m.val + 1 ↔ k + 1 < m.val by omega]
    rw [hx', bytes_append, old, deref_val, hz, if_pos (by omega), show j.val + 1 = m.val by omega, List.getD_eq_getElem]
  · rintro _ ⟨Q, hQ, rfl⟩
    simpa [vl] using hQ

theorem write_sums (w : Wide) (fine : g.parties.Fine) {i : Usize} {f : Field} (hf : f.Fine g.parties) (route : f.route = .summed)
    (hS : i.val < G.sums.val.length) {e} (hk : FieldKept g i f e G.sums.val[i.val]) {forms : alloc.vec.Vec moulin_core.pack.Vector}
    (hu : formsOf forms.val = f.common g.parties) (C : alloc.vec.Vec U8) (hC : C.val.length ≤ 2 ^ 61) (handed) :
    gather.Gather.close_loop1_loop1 ⟨0#usize, forms.len⟩ G.sums C i forms ⦃ r => bytes r.val = bytes C.val ++ g.common handed i f ⦄ := by
  rw [FieldKept, if_pos (by simp [Field.Sums, route])] at hk
  simp only [Field.common, route] at hu
  have ul : forms.val.length = f.entry.length := by simpa [formsOf] using congrArg List.length hu
  have n := places_le fine f.src
  have few := hf.1
  unfold gather.Gather.close_loop1_loop1
  refine spec_mono (run_loop _ (fun k (D : alloc.vec.Vec U8) => D.val.length ≤ 2 ^ 61 + k * 2 ^ 37 ∧ bytes D.val = bytes C.val ++
      (f.entry.zipIdx.take k).flatMap fun x => pack (x.1.summed (g.parties.places f.src).length).bits (g.sum i f x.2 x.1))
    id (by simp) ⟨by simpa, by simp⟩ (fun k it it' D _ h2 e hD => ?_)
    fun it it' s e => by simp only [gather.Gather.close_loop1_loop1.body, e, bind_tc_ok]; rfl) ?_
  · have h2' : k.val < f.entry.length := by simpa [ul] using h2
    have := hk.2.1
    simp only [gather.Gather.close_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨s, es⟩
    step as ⟨u, eu⟩
    have sane := hf.2.2.1 _ (List.mem_append_left _ (List.getElem_mem h2'))
    have hu' : formOf u = f.entry[k.val].summed (g.parties.places f.src).length := by
      simpa [formsOf, eu] using List.getElem_of_eq hu (i := k.val) (by simpa [formsOf, ul] using h2')
    have size : (f.entry[k.val].summed (g.parties.places f.src).length).len ≤ 2 ^ 37 := by
      have := Nat.mul_le_mul sane.1 (summed_bits sane n).2
      show (f.entry[k.val].count * _ + 7) / 8 ≤ _; omega
    have := hD.1
    refine spec_bind (sum_write hu' (summed_fine w sane n) (by simpa [es, ex] using hk.2.2 k (by omega) h2')
      (Gather.sum_length ..) (fun _ => Gather.sum_lt sane) D (by rw [w]; omega)) fun D' hD' => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [hD', hD.2, take_zipIdx_succ h2']; simp⟩
    rw [← bytes_length, hD', List.length_append, bytes_length, length_pack, Gather.sum_length]
    have : (f.entry[k.val].count * (f.entry[k.val].summed (g.parties.places f.src).length).bits + 7) / 8 ≤ 2 ^ 37 := size
    omega
  · rintro D ⟨_, hD, rfl⟩
    rw [hD.2, List.take_of_length_le (by simp [ul]), Gather.common, route]

omit X in
theorem GatherIs.whole (h : GatherIs G g) (all : g.owing = []) : g.Whole :=
  ⟨h.fine, h.fields.fine, fun j y e => (h.came j y e).2, all⟩
theorem close_spec (w : Wide) (h : GatherIs G g) (all : g.owing = []) {v : alloc.vec.Vec (alloc.vec.Vec U64)} {handed}
    (hv : List.Forall₂ (fun x y => Holding x.val y) v.val handed)
    (hh : ∀ f ∈ g.fields, ∀ opened held, f.route = .products opened held → handed.map List.length = opened :: held) :
    gather.Gather.close G v ⦃ r => LandedIs r.1 (g.landed handed) ∧ owned r.2.val =
      (g.parties.places .all).map fun j => g.fields.zipIdx.flatMap fun (f, i) => g.own handed j i f ⦄ := by
  have hw := h.whole all
  have fl := h.fields.size
  have few := h.fields.few
  have big := usize_big
  obtain ⟨el, kept⟩ := (kept_iff h.lengths).1 h.kept
  have mem : ∀ {k} {x : Field × ℕ}, x ∈ g.fields.zipIdx.take k → ∃ c : x.2 < g.fields.length, x.1 = g.fields[x.2] := fun hx => by
    have := List.mem_zipIdx' (List.mem_of_mem_take hx)
    exact ⟨this.1, this.2⟩
  have cut : ∀ k, (g.fields.zipIdx.take k).length ≤ 1024 := fun k => by simp; omega
  unfold gather.Gather.close
  refine spec_bind (count_spec h.are) fun n hn => ?_
  have := places_le h.fine .all
  unfold gather.Gather.close_loop0
  refine spec_bind (push_each (fun _ (s : alloc.vec.Vec U8) => s.val = []) _ (fun k it it' s hk e hs => ?_)
    fun it it' s e => by simp only [gather.Gather.close_loop0.body, e, bind_tc_ok]; rfl) fun P hP => ?_
  · simp only [gather.Gather.close_loop0.body, e, bind_tc_ok]
    step as ⟨s', hs'⟩
    exact ⟨_, _, rfl, hs', rfl⟩
  have hP' : Parts g.parties P.val fun _ => [] :=
    List.ext_getElem (by simp [owned, hP.1, hn]) fun k a _ => by simp [owned, hP.2 k (by simpa [owned] using a)]
  unfold gather.Gather.close_loop1
  refine spec_bind (run_loop _ (fun k (p : gather.Gather × alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8)) =>
      p.1.fields = G.fields ∧ p.1.parties = G.parties ∧ p.1.sums = G.sums ∧ p.1.entries.val.length = G.entries.val.length ∧
      (∀ i, k ≤ i → p.1.entries.val[i]? = G.entries.val[i]?) ∧
      bytes p.2.1.val = (g.fields.zipIdx.take k).flatMap (fun x => g.common handed x.2 x.1) ∧
      Parts g.parties p.2.2.val fun j => (g.fields.zipIdx.take k).flatMap fun x => g.own handed j x.2 x.1)
    id (by simp) ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, hP'⟩ (fun i it it' p _ hi e hp => ?_)
    fun it it' s e => by simp only [gather.Gather.close_loop1.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨H, C, Q⟩ := p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    have hi' : i.val < H.fields.val.length := by rw [h1]; simpa using hi
    have hi2 : i.val < g.fields.length := by rw [← fl]; simpa using hi
    have hf : FieldsAre H.fields.val g.parties g.fields := h1 ▸ h.fields
    have hp : PartiesAre H.parties g.parties := h2 ▸ h.are
    have fine := hf.fine _ (List.getElem_mem hi2)
    have cl : C.val.length ≤ 2 ^ 61 := by
      rw [← bytes_length, h6]
      refine (flatMap_le (B := 2 ^ 50) fun x hx => ?_).trans (by have := cut i; omega)
      obtain ⟨c, e⟩ := mem hx
      rw [e, (hw.common_fits hh c).1]
      exact (Field.Fine.forms w h.fine (hf.fine _ (List.getElem_mem c)) 0).2.2.1.le
    have ql : ∀ j, ((g.fields.zipIdx.take i).flatMap fun x => g.own handed j x.2 x.1).length ≤ 2 ^ 61 := fun j =>
      (flatMap_le (B := 2 ^ 50) fun x hx => hw.own_le hh ((mem hx).2 ▸ List.getElem_mem _) _ _).trans (by have := cut i; omega)
    have old := kept i (el ▸ hi2) (h.lengths ▸ el ▸ hi2) hi2
    simp only [gather.Gather.close_loop1.body, e, bind_tc_ok, take_zipIdx_succ hi2, List.flatMap_append, List.flatMap_singleton]
    step as ⟨f, ef⟩
    have hfi : fieldOf f = g.fields[i.val] := ef ▸ hf.get hi'
    refine spec_bind (route_products _) fun b hb => ?_
    split
    · rename_i yes
      have route : g.fields[i.val].route = .products f.opened.val (nats f.held.val) := by rw [← hfi, fieldOf, hb.1 yes]
      have lens := hh _ (List.getElem_mem hi2) _ _ route
      obtain ⟨-, held, small, -⟩ := fine.2.2.2.2 _ _ route
      have hl : handed.length = (nats f.held.val).length + 1 := by simpa using congrArg List.length lens
      have short : ∀ y ∈ handed, y.length ≤ 2 ^ 28 := fun y hy => small _ (lens ▸ List.mem_map_of_mem hy)
      have vl := hv.length_eq
      step as ⟨y, ey⟩
      have hy : Holding y.deref.val handed[0] := by simpa [ey] using (List.forall₂_iff_get.1 hv).2 0 (by omega) (by omega)
      have yl := short _ (List.getElem_mem (show 0 < handed.length by omega))
      refine spec_bind (write_values_p hy (by rw [w]; omega)) fun z hz => ?_
      have zl : z.val.length ≤ 2 ^ 40 := by rw [← bytes_length, hz, packMod, length_pack, List.length_map, bitsOf_P]; omega
      refine spec_bind (extend_spec C z.deref (by rw [w, deref_val]; omega)) fun C' hC' => ?_
      refine spec_bind (hand_products w hv short (by omega) (by simp only [Parties.places, List.length_range]; omega) h7 ql) fun Q' hQ' => ?_
      refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, fun k hk => h5 k (by omega), ?_, hQ'.congr fun j _ => by rw [Gather.own, route]⟩
      dsimp only
      rw [hC', bytes_append, h6, deref_val, hz, Gather.common, route, List.getD_eq_getElem]
    rename_i no
    step as ⟨f1, ef1⟩
    obtain rfl : f1 = f := ef1.trans ef.symm
    refine spec_bind (route_summed _) fun c hc => ?_
    split
    · rename_i yes
      have route : g.fields[i.val].route = .summed := by rw [← hfi, fieldOf, hc.1 yes]
      step as ⟨f2, ef2⟩
      obtain rfl : f2 = f1 := ef2.trans ef.symm
      refine spec_bind (common_in_spec hp (hfi ▸ fine)) fun forms hu => ?_
      rw [h3]
      refine spec_bind (write_sums w h.fine fine route _ old (hfi ▸ hu) C cl handed) fun C' hC' => ?_
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, fun k hk => h5 k (by omega), by rw [← h6]; exact hC',
        h7.congr fun j _ => by simp [Gather.own, route]⟩
    · rename_i no'
      have sums : ¬ g.fields[i.val].Sums := by
        have a := mt hb.2 no
        have b := mt hc.2 no'
        rw [← hfi]; unfold fieldOf Field.Sums; cases e : f1.route <;> simp_all
      rw [FieldKept, if_neg sums] at old
      have hE : i.val < H.entries.val.length := by omega
      have same : H.entries.val[i.val] = G.entries.val[i.val] := by
        have := h5 i le_rfl
        rwa [List.getElem?_eq_getElem hE, List.getElem?_eq_getElem (by omega), Option.some_inj] at this
      simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
      refine spec_bind (hand_on_spec w hw hf hp hi2 hE sums (same ▸ old.2) C (P := Q.slice) h7 cl ql handed) ?_
      rintro ⟨H', C', s'⟩ ⟨a1, a2, a3, ⟨e', a4⟩, a5, a6⟩
      refine (spec_ok _).2 ⟨_, rfl, a1.trans h1, a2.trans h2, a3.trans h3, by simpa [a4] using h4, fun k hk => ?_,
        by rw [← h6]; exact a5, by simpa using a6⟩
      dsimp only at a4 ⊢
      rw [a4, List.getElem?_set_ne (by omega)]; exact h5 k (by omega)
  · rintro _ ⟨⟨H, C, Q⟩, ⟨h1, h2, -, -, -, h6, h7⟩, rfl⟩
    dsimp only at h1 h2 h6 h7
    rw [List.take_of_length_le (by simp [fl])] at h6 h7
    refine spec_bind (whole_spec w (p := H.parties) (fs := H.fields) (h2 ▸ h.are) (h1 ▸ h.fields)
      (cs := g.fields.zipIdx.map fun x => g.common handed x.2 x.1) (by rw [← List.flatMap_def]; exact h6) ?_) fun L hL =>
        (spec_ok _).2 ⟨hL, h7⟩
    refine List.ext_getElem (by simp) fun k _ b => ?_
    simpa using (hw.common_fits hh (by simpa using b)).1
end Refine.MoulinUnaided.Wire
