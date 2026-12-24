import Refine.MoulinUnaided.Proof.GatherPure
/-! # src/gather.rs: opening a round and taking messages -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

/-- The list l has k places, and place i meets p i. -/
def Each {α : Type} (p : ℕ → α → Prop) (k : ℕ) (l : List α) : Prop := l.length = k ∧ ∀ i (h : i < l.length), p i l[i]
theorem Each.nil {α : Type} {p : ℕ → α → Prop} : Each p 0 [] := ⟨rfl, fun _ h => by simp at h⟩
theorem Each.push {α : Type} {p : ℕ → α → Prop} {k l} (h : Each p k l) {a} (ha : p k a) : Each p (k + 1) (l ++ [a]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases e : i < l.length
  · rw [List.getElem_append_left e]; exact h.2 i e
  · have : i = k := by have := h.1; simp at hi; omega
    subst this
    rw [List.getElem_append_right (by omega)]; simpa using ha
/-- A loop over 0..b that pushes one value a turn. -/
theorem push_each {α : Type} (p : ℕ → α → Prop)
    (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) {b : Usize}
    (hs : ∀ (i : Usize) it it' (s : alloc.vec.Vec α), i.val < b.val → nextOf it = ok (some i, it') → s.val.length = i.val →
      body (it, s) ⦃ r => ∃ s' a, r = cont (it', s') ∧ s'.val = s.val ++ [a] ∧ p i a ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, b⟩, alloc.vec.Vec.new α) ⦃ r => Each p b r.val ⦄ := by
  refine spec_mono (run_loop body (fun k s => Each p k s.val) id (by simp) Each.nil (fun i it it' s _ hi e h => ?_) hd) ?_
  · refine spec_mono (hs i it it' s hi e h.1) ?_
    rintro _ ⟨s', a, rfl, h1, h2⟩
    exact ⟨s', rfl, h1 ▸ h.push h2⟩
  · rintro r ⟨_, h, rfl⟩; exact h

theorem FieldsAre.size {fs ps l} (h : FieldsAre fs ps l) : fs.length = l.length := by rw [← h.eq, List.length_map]
theorem FieldsAre.get {fs ps l} (h : FieldsAre fs ps l) {i} (hi : i < fs.length) : fieldOf fs[i] = l[i]'(h.size ▸ hi) := by
  simp [← h.eq]
theorem GatherIs.are {G g} (h : GatherIs G g) : PartiesAre G.parties g.parties := ⟨h.parties, h.fine⟩
theorem len_ok (w : Wide) {l : Slice moulin_core.pack.Vector} (h : ∀ v ∈ formsOf l.val, v.Fine) (h' : len (formsOf l.val) ≤ 2 ^ 60) :
    moulin_core.pack.len l ⦃ r => r.val = len (formsOf l.val) ⦄ :=
  len_spec (fun v hv => by have := (h v hv).1; omega) (by rw [w]; omega)
theorem take_sum_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) (k : ℕ) : (l.take k).sum ≤ l.length * B :=
  (sum_take_le l k).trans (by simpa using List.sum_le_card_nsmul l B h)
theorem slice_range (s : Slice U8) {a b : Usize} (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨a, b⟩ ⦃ r =>
      bytes r.val = ((bytes s.val).drop a.val).take (b.val - a.val) ⦄ := by
  step as ⟨r, hr, _⟩
  rw [hr, ← bytes_drop, ← bytes_take]; rfl
theorem vec_range (s : alloc.vec.Vec U8) {a b : Usize} (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨a, b⟩ ⦃ r =>
      bytes r.val = ((bytes s.val).drop a.val).take (b.val - a.val) ⦄ := by
  step as ⟨r, hr, _⟩
  rw [hr, ← bytes_drop, ← bytes_take]; rfl

variable [X : Ext]
theorem route_summed (r : wire.Route) :
    wire.Route.Insts.CoreCmpPartialEqRoute.eq r .Summed ⦃ b => b = true ↔ r = .Summed ⦄ := by
  cases r <;> simp [wire.Route.Insts.CoreCmpPartialEqRoute.eq, read_discriminant, wire.Route.read_discriminant]
theorem route_products (r : wire.Route) :
    wire.Route.Insts.CoreCmpPartialEqRoute.eq r .Products ⦃ b => b = true ↔ r = .Products ⦄ := by
  cases r <;> simp [wire.Route.Insts.CoreCmpPartialEqRoute.eq, read_discriminant, wire.Route.read_discriminant]
theorem is_summed_spec (f : wire.Field) : gather.is_summed f ⦃ b => b = true ↔ (fieldOf f).Sums ⦄ := by
  unfold gather.is_summed
  refine spec_bind (route_summed _) fun b hb => ?_
  split
  · rename_i h; simp [fieldOf, Field.Sums, hb.1 h]
  · rename_i h
    refine spec_mono (route_products _) fun c hc => hc.trans ?_
    have := mt hb.2 h
    unfold fieldOf Field.Sums; cases e : f.route <;> simp_all

theorem opening_spec {fs : alloc.vec.Vec wire.Field} {p ps fl} (hp : PartiesAre p ps) (hf : FieldsAre fs.val ps fl) :
    gather.Gather.new fs p ⦃ G => GatherIs G ⟨fl, ps, fun _ => none⟩ ⦄ := by
  let g : Gather := ⟨fl, ps, fun _ => none⟩
  have few := hf.few
  have fl' := hf.size
  have big := usize_big
  unfold gather.Gather.new gather.Gather.new_loop0
  refine spec_bind (run_loop _ (fun k (x : alloc.vec.Vec _ × alloc.vec.Vec _) => x.1.val.length = k ∧ x.2.val.length = k ∧
      ∀ i (h : i < x.1.val.length) (h' : i < x.2.val.length) (h'' : i < fl.length), FieldKept g i fl[i] x.1.val[i] x.2.val[i])
    id (by simp) ⟨rfl, rfl, fun _ h => by simp at h⟩ (fun i it it' x _ hi e hx => ?_)
    fun it it' s e => by simp only [gather.Gather.new_loop0.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨E, S⟩ := x
    obtain ⟨h1, h2, h3⟩ := hx
    dsimp only at h1 h2 h3
    have hi' : i.val < fs.val.length := by simpa using hi
    have push : ∀ {e s} {E' : alloc.vec.Vec _} {S' : alloc.vec.Vec _}, E'.val = E.val ++ [e] → S'.val = S.val ++ [s] →
        FieldKept g i (fl[i.val]'(by omega)) e s → E'.val.length = i.val + 1 ∧ S'.val.length = i.val + 1 ∧
        ∀ k (h : k < E'.val.length) (h' : k < S'.val.length) (h'' : k < fl.length), FieldKept g k fl[k] E'.val[k] S'.val[k] := by
      intro e s E' S' hE hS hk
      refine ⟨by simp [hE, h1], by simp [hS, h2], fun k a b c => ?_⟩
      simp only [hE, hS]
      by_cases lt : k < i.val
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]; exact h3 k _ _ _
      · obtain rfl : k = i.val := by rw [hE] at a; simp at a; omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; simpa using hk
    simp only [gather.Gather.new_loop0.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    have hfi : fieldOf f = fl[i.val]'(by omega) := ef ▸ hf.get hi'
    have fine : (fieldOf f).Fine ps := hfi ▸ hf.fine _ (List.getElem_mem _)
    refine spec_bind (is_summed_spec f) fun b hb => ?_
    split
    · rename_i yes
      step as ⟨f1, ef1⟩
      obtain rfl : f1 = f := ef1.trans ef.symm
      have el : f1.entry.val.length ≤ 256 := by simpa [fieldOf, formsOf] using fine.1
      unfold gather.Gather.new_loop0_loop0
      refine spec_bind (push_each (fun k s => ∀ h : k < f1.entry.val.length, SumIs s (formOf f1.entry.val[k])
          (ps.places (fieldOf f1).src).length (List.replicate f1.entry.val[k].count.val 0)) _ (fun k it it' s hk e hs => ?_)
        fun it it' s e => by simp only [gather.Gather.new_loop0_loop0.body, e, bind_tc_ok]; rfl) fun summed hsum => ?_
      · have hk' : k.val < f1.entry.val.length := by simpa using hk
        simp only [gather.Gather.new_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨f2, ef2⟩
        obtain rfl : f2 = f1 := ef2.trans ef.symm
        step as ⟨v, ev⟩
        step as ⟨f3, ef3⟩
        obtain rfl : f3 = f2 := ef3.trans ef.symm
        refine spec_bind (size_spec hp _) fun n hn => ?_
        have sane : (formOf v).Sane := fine.2.2.1 _ (List.mem_append_left _ (List.mem_map_of_mem (ev ▸ List.getElem_mem hk')))
        refine spec_bind (sum_new sane (hn ▸ places_le hp.fine _)) fun a ha => ?_
        step as ⟨s', hs'⟩
        exact ⟨_, a, rfl, hs', fun _ => by rw [← ev]; rwa [hn] at ha⟩
      · step as ⟨E', hE⟩
        step as ⟨S', hS⟩
        refine ⟨_, rfl, push hE hS ?_⟩
        rw [← hfi, FieldKept, if_pos (hb.1 yes)]
        refine ⟨rfl, by simpa [fieldOf, formsOf] using hsum.1, fun k a b => ?_⟩
        rw [Gather.sum_empty fun _ => rfl]
        simpa [fieldOf, formsOf, formOf] using hsum.2 k a (by simpa [fieldOf, formsOf] using b)
    · rename_i no
      refine spec_bind (count_spec hp) fun n hn => ?_
      have := places_le hp.fine .all
      unfold gather.Gather.new_loop0_loop1
      refine spec_bind (push_each (fun _ (s : alloc.vec.Vec U8) => s.val = []) _ (fun k it it' s hk e hs => ?_)
        fun it it' s e => by simp only [gather.Gather.new_loop0_loop1.body, e, bind_tc_ok]; rfl) fun listed hl => ?_
      · simp only [gather.Gather.new_loop0_loop1.body, e, bind_tc_ok]
        step as ⟨s', hs'⟩
        exact ⟨_, _, rfl, hs', rfl⟩
      · step as ⟨E', hE⟩
        step as ⟨S', hS⟩
        refine ⟨_, rfl, push hE hS ?_⟩
        rw [← hfi, FieldKept, if_neg (mt hb.2 no)]
        refine ⟨rfl, List.ext_getElem (by simp [owned, hl.1, hn, g]) fun k a _ => ?_⟩
        simp [owned, hl.2 k (by simpa [owned] using a), Gather.piece_none (g := g) rfl]
  · rintro ⟨E, S⟩ ⟨_, ⟨h1, h2, h3⟩, rfl⟩
    dsimp only at h1 h2 h3 ⊢
    refine spec_bind (count_spec hp) fun n hn => ?_
    have := places_le hp.fine .all
    unfold gather.Gather.new_loop1
    refine spec_bind (push_each (fun k (b : Bool) => b = decide (k ∉ ps.places (senders fl))) _ (fun k it it' s hk e hs => ?_)
      fun it it' s e => by simp only [gather.Gather.new_loop1.body, e, bind_tc_ok]; rfl) fun taken ht => ?_
    · simp only [gather.Gather.new_loop1.body, e, bind_tc_ok]
      refine spec_bind (senders_spec (fs := fs.deref) (by simpa using hf)) fun s1 h1 => ?_
      refine spec_bind (holds_spec hp s1 k) fun b hb => ?_
      step as ⟨s', hs'⟩
      exact ⟨_, _, rfl, hs', by rw [← h1]; simp [hb]⟩
    · have e1 : E.val.length = S.val.length := h1.trans h2.symm
      refine (spec_ok _).2 ⟨hf, hp.eq, hp.fine, List.ext_getElem (by simp [ht.1, hn]) fun k a b => ?_, rfl, by simp,
        (kept_iff (g := g) e1).2 ⟨by simpa [h1] using fl', h3⟩, e1⟩
      rw [ht.2 k a, List.getElem_map, all_getElem]; simp [Gather.owing]

variable {G : gather.Gather} {g : Gather}
omit X in
theorem GatherIs.taken_get (h : GatherIs G g) {j} (hj : j < G.taken.val.length) : G.taken.val[j] = decide (j ∉ g.owing) := by
  simp only [h.taken, List.getElem_map, all_getElem]
omit X in
theorem GatherIs.taken_length (h : GatherIs G g) : G.taken.val.length = (g.parties.places .all).length := by simp [h.taken]
omit X in
theorem owing_eq (g : Gather) : g.owing = (List.range (g.parties.places .all).length).filter fun j => j ∈ g.owing := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => by omega) ?_ (List.pairwise_lt_range.filter _) ?_
  · refine List.Pairwise.filter _ ?_
    cases senders g.fields <;> simp [Parties.places, List.pairwise_lt_range, List.pairwise_lt_range']
  · refine (List.perm_ext_iff_of_nodup ((places_nodup _ _).filter _) (List.nodup_range.filter _)).2 fun a => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, ← places_all_iff]
    exact ⟨fun h => ⟨places_all h.1, List.mem_filter.2 ⟨h.1, by simpa using h.2⟩⟩, fun h => by simpa [Gather.owing] using h.2⟩
theorem owing_spec (h : GatherIs G g) : gather.Gather.owing G ⦃ l => nats l.val = g.owing ⦄ := by
  have := places_le h.fine .all
  have big := usize_big
  have tl := h.taken_length
  unfold gather.Gather.owing gather.Gather.owing_loop
  refine spec_mono (run_loop _ (fun k (l : alloc.vec.Vec Usize) => nats l.val = (List.range k).filter fun j => j ∈ g.owing) id
    (by simp) rfl (fun i it it' s _ hi e hs => ?_)
    fun it it' s e => by simp only [gather.Gather.owing_loop.body, e, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < G.taken.val.length := by simpa using hi
    have sl : s.val.length ≤ i.val := by
      have := congrArg List.length hs
      simp only [nats, List.length_map] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    simp only [gather.Gather.owing_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [h.taken_get] at hb
    split
    · rename_i yes
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, hs]; simpa [hb] using yes
    · rename_i no
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_⟩
      have : i.val ∈ g.owing := by simpa [hb] using no
      rw [List.range_succ, List.filter_append, ← hs, hs']; simp [nats, this]
  · rintro r ⟨_, hr, rfl⟩
    rw [owing_eq, ← tl]; simpa using hr
omit X in
theorem Fits.holds {fs : List Form} {y} (h : Fits fs y) {k} (hk : k < fs.length) :
    fs[k].Holds ((cut (fs.map Form.len) y).getD k []) := by
  have := (List.forall₂_iff_get.1 h.2).2 k hk (by simpa using hk)
  rwa [List.get_eq_getElem, List.get_eq_getElem, ← List.getD_eq_getElem _ []] at this

theorem add_spec (w : Wide) (hf : FieldsAre G.fields.val g.parties g.fields) (hp : PartiesAre G.parties g.parties) {i j : Usize}
    (hi : i.val < g.fields.length) (hE : i.val < G.entries.val.length) (hS : i.val < G.sums.val.length)
    (hj : j.val ∈ g.parties.places g.fields[i.val].src) (hc : g.came j = none) {y} {x : Slice U8}
    (hx : bytes x.val = (g.put j y).piece i j) (fits : Fits (g.fields[i.val].sent g.parties j) (bytes x.val))
    (hk : FieldKept g i g.fields[i.val] G.entries.val[i.val] G.sums.val[i.val]) :
    gather.Gather.add G i j x ⦃ G' => G'.fields = G.fields ∧ G'.parties = G.parties ∧ G'.taken = G.taken ∧ G'.none = G.none ∧
      ∃ e s, G'.entries.val = G.entries.val.set i e ∧ G'.sums.val = G.sums.val.set i s ∧
        FieldKept (g.put j y) i g.fields[i.val] e s ⦄ := by
  have hi' : i.val < G.fields.val.length := hf.size ▸ hi
  have fine := hf.fine _ (List.getElem_mem hi)
  unfold gather.Gather.add
  step as ⟨f, ef⟩
  have hfi : fieldOf f = g.fields[i.val] := ef ▸ hf.get hi'
  rw [← hfi] at hj fits hk fine ⊢
  refine spec_bind (is_summed_spec f) fun b hb => ?_
  split
  · rename_i yes
    have sums := hb.1 yes
    rw [sums.sent fine hj] at fits
    rw [FieldKept, if_pos sums] at hk
    obtain ⟨k1, k2, k3⟩ := hk
    have el : (fieldOf f).entry.length = f.entry.val.length := by simp [fieldOf, formsOf]
    step as ⟨v, ev⟩
    unfold gather.Gather.add_loop
    refine spec_bind (run_loop _ (fun k (p : alloc.vec.Vec (alloc.vec.Vec gather.Sum) × Usize) =>
        p.2.val = (((fieldOf f).entry.map Form.len).take k).sum ∧ ∃ s : alloc.vec.Vec gather.Sum,
          p.1.val = G.sums.val.set i s ∧ s.val.length = (fieldOf f).entry.length ∧
          ∀ m (h : m < s.val.length) (h' : m < (fieldOf f).entry.length), SumIs s.val[m] (fieldOf f).entry[m]
            (g.parties.places (fieldOf f).src).length ((if m < k then g.put j y else g).sum i (fieldOf f) m (fieldOf f).entry[m]))
      (·.1) (by simp) ⟨rfl, v, by simp [ev], ev ▸ k2, fun m a b => by simpa [ev] using k3 m (ev ▸ a) b⟩
      (fun k it it' p _ hk e hp => ?_) fun it it' s e => by simp only [gather.Gather.add_loop.body, e, bind_tc_ok]; rfl) ?_
    · obtain ⟨V, t⟩ := p
      obtain ⟨h1, s, h2, h3, h4⟩ := hp
      dsimp only at h1 h2
      have hk' : k.val < (fieldOf f).entry.length := by rw [← k2, ← ev]; simpa using hk
      have vl : i.val < V.val.length := by simpa [h2] using hS
      simp only [gather.Gather.add_loop.body, e, bind_tc_ok]
      step as ⟨f1, ef1⟩
      obtain rfl : f1 = f := ef1.trans ef.symm
      step as ⟨u, eu⟩
      have hu : formOf u = (fieldOf f1).entry[k.val] := by simp [eu, fieldOf, formsOf]
      have sane : (formOf u).Sane := hu ▸ fine.2.2.1 _ (List.mem_append_left _ (List.getElem_mem hk'))
      step as ⟨v2, back, ev2, hback⟩
      obtain rfl : v2 = s := by simp [ev2, h2]
      step as ⟨a, back1, ea, hback1⟩
      have ul := (sane_fine w sane).1
      have next := sum_take_succ ((fieldOf f1).entry.map Form.len) k
      have top := sum_take_le ((fieldOf f1).entry.map Form.len) (k + 1)
      have xl : x.val.length = ((fieldOf f1).entry.map Form.len).sum := by simpa [len] using fits.1
      have at_k : ((fieldOf f1).entry.map Form.len).getD k 0 = (formOf u).len := by
        rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, hu]
      have := x.property
      refine spec_bind (vector_len (by have : (formOf u).count * (formOf u).bits = u.count.val * u.bits.val := rfl; omega)) fun n hn => ?_
      step as ⟨z, hz⟩
      refine spec_bind (slice_range x (by omega) (by omega)) fun c hcut => ?_
      have ec : bytes c.val = (cut ((fieldOf f1).entry.map Form.len) (bytes x.val)).getD k [] := by
        rw [hcut, cut_getD, h1, at_k]; congr 1; omega
      have put := Gather.sum_put (y := y) (i := i) (k := k) (v := formOf u) hc hj
      rw [← hx, ← ec] at put
      have old := h4 k (h3 ▸ hk') hk'
      rw [if_neg (lt_irrefl _), ← ea, ← hu] at old
      refine spec_bind (sum_add w sane (places_le hp.fine _) old (Gather.sum_length ..) (fun _ => Gather.sum_mod)
        (by rw [ec, hu]; exact fits.holds hk') (by rw [← put]; exact fun _ => Gather.sum_lt (g := g.put j y) sane)) fun a' ha' => ?_
      refine spec_bind (vector_len (by have : (formOf u).count * (formOf u).bits = u.count.val * u.bits.val := rfl; omega)) fun n' hn' => ?_
      step as ⟨z', hz'⟩
      refine ⟨_, rfl, by dsimp only; omega, back1 a', by simp [hback, h2], by simp [hback1, h3], fun m c d => ?_⟩
      simp only [hback1, alloc.vec.Vec.set_val_eq, List.getElem_set]
      by_cases em : k.val = m
      · subst em; rw [if_pos rfl, if_pos (Nat.lt_succ_self _), ← hu, put]; exact ha'
      · rw [if_neg em]
        simpa only [show m < k.val + 1 ↔ m < k.val by omega] using h4 m (h3 ▸ d) d
    · rintro _ ⟨⟨V, t⟩, ⟨-, s, h2, h3, h4⟩, rfl⟩
      refine (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, _, s, (List.set_getElem_self hE).symm, h2, ?_⟩
      rw [FieldKept, if_pos sums]
      refine ⟨k1, h3, fun m a b => ?_⟩
      have := h4 m a b
      rwa [if_pos (by simpa [ev, k2] using b)] at this
  · rename_i no
    have sums := mt hb.2 no
    rw [FieldKept, if_neg sums] at hk
    have jl : j.val < G.entries.val[i.val].val.length := by
      have := congrArg List.length hk.2
      simp only [owned, List.length_map] at this
      exact this ▸ places_all_iff.1 (places_all hj)
    step as ⟨v, ev⟩
    step as ⟨v1, back, ev1, hback⟩
    step as ⟨_, back1, _, hback1⟩
    refine ⟨back1 v, _, by simp [hback], (List.set_getElem_self hS).symm, ?_⟩
    rw [FieldKept, if_neg sums]
    refine ⟨hk.1, ?_⟩
    rw [hback1, ev1, owned, alloc.vec.Vec.set_val_eq, List.map_set, ← owned, hk.2, ev, hx]
    refine List.ext_getElem (by simp [Gather.put]) fun m a b => ?_
    rw [List.getElem_set, List.getElem_map, List.getElem_map, all_getElem]
    erw [all_getElem]
    split
    · rename_i e; rw [e]
    · rename_i e; rw [Gather.piece_put (Ne.symm e)]

omit X in
theorem kept_unsent {j y i e s} (hi : i < g.fields.length) (hj : j ∉ g.parties.places g.fields[i].src)
    (h : FieldKept g i g.fields[i] e s) : FieldKept (g.put j y) i g.fields[i] e s := by
  unfold FieldKept at *
  split
  · rename_i yes
    rw [if_pos yes] at h
    exact ⟨h.1, h.2.1, fun k a b => by rw [Gather.sum_unsent hj]; exact h.2.2 k a b⟩
  · rename_i no
    rw [if_neg no] at h
    refine ⟨h.1, h.2.trans (List.map_congr_left fun k _ => ?_)⟩
    by_cases e : k = j
    · rw [e, Gather.piece_unsent hi hj, Gather.piece_unsent (g := g.put j y) hi hj]
    · rw [Gather.piece_put e]

theorem take_spec (w : Wide) (h : GatherIs G g) (j : Usize) (y : Slice U8) :
    gather.Gather.take G j y ⦃ r => match g.take j.val (bytes y.val) with
      | .ok g' => r.1 = .Ok () ∧ GatherIs r.2 g'
      | .error a => r.1 = .Err a ∧ r.2 = G ⦄ := by
  have refuse : ¬ (j.val ∈ g.owing ∧ Fits (g.fields.flatMap (·.sent g.parties j)) (bytes y.val)) →
      g.take j.val (bytes y.val) = .error .Message := fun n => by simp only [Gather.take, check, if_neg n]; rfl
  have tl := h.taken_length
  have fl := h.fields.size
  have few := h.fields.few
  have forms := fun f hf => Field.Fine.forms w h.fine (h.fields.fine f hf) j.val
  unfold gather.Gather.take
  dsimp only
  split
  · rename_i far
    rw [refuse fun c => by have := places_all_iff.1 (places_all (List.mem_filter.1 c.1).1); scalar_tac]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  have hj : j.val < G.taken.val.length := by scalar_tac
  step as ⟨b, hb⟩
  rw [h.taken_get] at hb
  split
  · rename_i yes
    rw [refuse fun c => by simp [hb, c.1] at yes]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  rename_i no
  have owes : j.val ∈ g.owing := by simpa [hb] using no
  have hc : g.came j = none := by simpa using (List.mem_filter.1 owes).2
  refine spec_bind (sent_by_spec h.are (fs := G.fields.deref) (by simpa using h.fields)) fun v hv => ?_
  have each : ∀ x ∈ g.fields.map fun f => len (f.sent g.parties j), x ≤ 2 ^ 50 := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    exact (forms f hf).2.1.le
  have total : (g.fields.map fun f => len (f.sent g.parties j)).sum ≤ 2 ^ 60 := by
    have := List.sum_le_card_nsmul _ _ each
    simp only [List.length_map, smul_eq_mul] at this; omega
  refine spec_bind (fits_spec (l := v.deref) (fun f hf => ?_) (by rw [deref_val, hv, len_flatMap, w]; omega) y) fun b1 hb1 => ?_
  · obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 (by simpa [hv] using hf)
    exact (forms a ha).1 f (by simp [hf])
  rw [deref_val, hv] at hb1
  split
  swap
  · rename_i bad
    rw [refuse fun c => bad (hb1.2 c.2)]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  rename_i good
  have fits := hb1.1 good
  have take : g.take j.val (bytes y.val) = .ok (g.put j (bytes y.val)) := by
    simp only [Gather.take, check, if_pos (And.intro owes fits)]; rfl
  rw [take]
  generalize hg : g.put j (bytes y.val) = g'
  have came : g'.came j = some (bytes y.val) := by simp [← hg, Gather.put]
  have yl : y.val.length = (g.fields.map fun f => len (f.sent g.parties j)).sum := by simpa [len_flatMap] using fits.1
  obtain ⟨el, kept⟩ := (kept_iff h.lengths).1 h.kept
  step as ⟨_, back, _, hback⟩
  unfold gather.Gather.take_loop
  refine spec_bind (run_loop _ (fun k (p : gather.Gather × Usize) =>
      p.2.val = ((g.fields.map fun f => len (f.sent g.parties j)).take k).sum ∧ p.1.fields = G.fields ∧ p.1.parties = G.parties ∧
        p.1.taken = back true ∧ p.1.none = G.none ∧ p.1.entries.val.length = g.fields.length ∧ p.1.sums.val.length = g.fields.length ∧
        ∀ i (a : i < p.1.entries.val.length) (b : i < p.1.sums.val.length) (c : i < g.fields.length),
          FieldKept (if i < k then g' else g) i g.fields[i] p.1.entries.val[i] p.1.sums.val[i])
    (·.1) (by simp) ⟨rfl, rfl, rfl, rfl, rfl, el, h.lengths ▸ el, fun i a b c => by simpa using kept i a b c⟩
    (fun i it it' p _ hi e hp => ?_) fun it it' s e => by simp only [gather.Gather.take_loop.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨H, t⟩ := p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
    have hi' : i.val < H.fields.val.length := by rw [h2]; simpa using hi
    have hi2 : i.val < g.fields.length := by rw [← fl]; simpa using hi
    have hf : FieldsAre H.fields.val g.parties g.fields := h2 ▸ h.fields
    have hp : PartiesAre H.parties g.parties := h3 ▸ h.are
    simp only [gather.Gather.take_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    have hfi : fieldOf f = g.fields[i.val] := ef ▸ hf.get hi'
    have mem := List.getElem_mem hi2
    refine spec_bind (sent_in_spec hp (hfi ▸ hf.fine _ mem)) fun u hu => ?_
    rw [hfi] at hu
    refine spec_bind (len_ok w (l := u.deref) (fun a ha => (forms _ mem).1 a (by rw [deref_val, hu] at ha; simp [ha]))
      (by have := (forms _ mem).2.1; rw [deref_val, hu]; omega)) fun n hn => ?_
    rw [deref_val, hu] at hn
    have next := sum_take_succ (g.fields.map fun f => len (f.sent g.parties j)) i
    have top := sum_take_le (g.fields.map fun f => len (f.sent g.parties j)) (i + 1)
    rw [List.getD_eq_getElem _ _ (by simpa using hi2), List.getElem_map] at next
    have := y.property
    step as ⟨z, hz⟩
    step as ⟨f1, ef1⟩
    obtain rfl : f1 = f := ef1.trans ef.symm
    refine spec_bind (sends_spec hp) fun c hcs => ?_
    rw [hfi] at hcs
    have old := h8 i (h6 ▸ hi2) (h7 ▸ hi2) hi2
    rw [if_neg (lt_irrefl _)] at old
    split
    · rename_i yes
      refine spec_bind (slice_range y (by omega) (by omega)) fun x hx => ?_
      have ex : bytes x.val = (g.put j (bytes y.val)).piece i j := by
        rw [Gather.piece_eq (g := g.put j _) (hg ▸ came) hi2, hx, h1]; simp only [Gather.put]; congr 1; omega
      refine spec_bind (add_spec w hf hp hi2 (h6 ▸ hi2) (h7 ▸ hi2) (hcs.1 yes) hc ex
        (ex ▸ Gather.piece_fits (g := g.put j _) (hg ▸ came) fits hi2) old) ?_
      rintro H' ⟨a1, a2, a3, a4, e', s', a5, a6, a7⟩
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, a1.trans h2, a2.trans h3, a3.trans h4, a4.trans h5,
        by simpa [a5] using h6, by simpa [a6] using h7, fun m a b c => ?_⟩
      simp only [a5, a6, List.getElem_set]
      by_cases em : i.val = m
      · subst em; simpa [hg] using a7
      · simpa only [if_neg em, show m < i.val + 1 ↔ m < i.val by omega] using h8 m (h6 ▸ c) (h7 ▸ c) c
    · rename_i no
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, h2, h3, h4, h5, h6, h7, fun m a b c => ?_⟩
      by_cases em : i.val = m
      · subst em; simpa [hg] using kept_unsent (y := bytes y.val) hi2 (mt hcs.2 no) old
      · simpa only [show m < i.val + 1 ↔ m < i.val by omega] using h8 m a b c
  · rintro _ ⟨⟨H, t⟩, ⟨-, h2, h3, h4, h5, h6, h7, h8⟩, rfl⟩
    dsimp only at h2 h3 h4 h5 h6 h7 h8
    subst hg
    refine (spec_ok _).2 ⟨rfl, h2 ▸ h.fields, h3 ▸ h.parties, h.fine, ?_, h5 ▸ h.none, fun k z hz => ?_,
      (kept_iff (g := g.put j _) (h6.trans h7.symm)).2 ⟨h6, fun i a b c => ?_⟩, h6.trans h7.symm⟩
    · rw [h4, hback, alloc.vec.Vec.set_val_eq]
      refine List.ext_getElem (by simp [tl, Gather.put]) fun k a b => ?_
      rw [List.getElem_set, List.getElem_map, h.taken_get]
      erw [all_getElem]
      by_cases e : j.val = k
      · subst e; simp [Gather.owing_put owes]
      · simp [Gather.owing_put owes, e, Ne.symm e]
    · by_cases e : k = j.val
      · subst e
        obtain rfl : bytes y.val = z := by simpa [Gather.put] using hz
        exact ⟨(List.mem_filter.1 owes).1, fits⟩
      · exact h.came k z (by simpa [Gather.put, e] using hz)
    · have := h8 i a b c
      rwa [if_pos (by simpa [fl, Gather.put] using c)] at this
end Refine.MoulinUnaided.Wire
