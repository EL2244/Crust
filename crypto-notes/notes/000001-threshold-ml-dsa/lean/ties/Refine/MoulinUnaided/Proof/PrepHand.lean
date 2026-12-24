import Refine.MoulinUnaided.Proof.PrepBase
/-! # src/prep.rs: tosses, and the values that the coordinator hands out -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {Ly} (B : Box I Ly En σ)
  {n : channel.Channel} {ch : Chan} {p : prep.Prep E} {s : Prep ε} {L : channel.Landed} {l : Landed} {fs : List Field}

theorem senders_count (h : LandedIs L l) {i : Usize} {f} (hf : l.fields[i.val]? = some f) :
    channel.Landed.senders L i ⦃ n => n.val = (l.parties.places f.src).length ⦄ := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  have lt' : i.val < L.fields.val.length := h.fields.size ▸ lt
  unfold channel.Landed.senders
  step as ⟨g, hg⟩
  rw [← h.fields.get lt', hg]
  exact size_spec ⟨h.parties, h.fine⟩ _
omit X in
theorem opening_length {t a k rnds x} (h : TossesIs ch t a k rnds x) {i} (hi : i < rnds.length) :
    (rnds.getD i []).length = len [.bytes 64] := by
  rw [List.getD_eq_getElem _ _ hi, h.2.2.2.1 _ (List.getElem_mem hi)]; rfl
theorem coin_spec (w : Wide) (hn : ChannelIs n ch) (hs : Seated ch σ) (hl : Heard ch fs L l) {t k}
    (ht : TossesIs ch t 1 k s.rnds s.listed) (kept : s.listed ≠ none) (ours : Ours s) {f} (h0 : fs[0]? = some f)
    (hf : f.Lists ∧ f.src ≠ .new ∧ f.entry = [.bytes 64]) {i : U8} (hi : 1 ≤ i.val ∧ i.val < 1 + k ∧ i.val ≤ 9) :
    toss.Tosses.open t n L i ⦃ r => Ends (fun x z => coinOf x = z) r (s.coin calls ch l i.val) ⦄ := by
  obtain ⟨⟨l₀, i₀⟩, e⟩ := Option.ne_none_iff_exists'.1 kept
  simp only [Prep.coin, e, due, ok_bind]
  refine tosses_open w hn (e ▸ ht) hl h0 hf.1 (fun _ => .inl hs.old.1) (fun f₀ h₀ j hj => ?_) hi
  rw [ours _ e f₀ h₀, Parties.places, List.mem_range] at hj
  refine ⟨?_, by rw [Field.entryOf, if_neg (show ¬ ch.parties.IsNew j from not_le.2 hj), hf.2.2]⟩
  have := hf.2.1
  cases c : f.src <;> simp_all [Parties.places]
  omega

omit X in
theorem range_at {v : alloc.vec.Vec (core.ops.range.Range Usize)} {k : Usize} (hk : k.val < v.val.length) : v.index_usize k = ok v.val[k.val] := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v k hk); exact e
/-- The shares after the first m handed values are added. -/
def added (held : List ℕ) (u x : List Fp) (m : ℕ) : List Fp :=
  ((held.zip u).take m).foldl (fun v (n, y) => v.set n (v.getD n 0 + y)) x
omit X in
theorem added_length (held u x m) : (added held u x m).length = x.length := by
  unfold added
  induction (held.zip u).take m generalizing x with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, List.length_set]
omit X in
theorem added_succ {held u x m} (h : m < held.length) (h' : m < u.length) : added held u x (m + 1) =
    (added held u x m).set (held.getD m 0) ((added held u x m).getD (held.getD m 0) 0 + u.getD m 0) := by
  rw [added, List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h']
  simp [added]
include B
theorem handed_in (lay : p.layout = Ly) {held : alloc.vec.Vec (core.ops.range.Range Usize)} {j m} (cov : Covers held.val B.nf (En.held j m))
    {u : alloc.vec.Vec U64} {y x : List Fp} (hu : Holding u.val y) (ly : y.length = (En.held j m).length)
    (most : (En.held j m).length ≤ 2 ^ 28) (hx : Holding p.products.val x) (lx : x.length = B.np) :
    prep.Prep.take_products_loop I ⟨0#usize, held.len⟩ p u held 0#usize ⦃ q => q = { p with products := q.products } ∧
      let z := ((En.held j m).zip y).foldl (fun v (n, y) => v.set n (v.getD n 0 + y)) x
      Holding q.products.val z ∧ z.length = B.np ⦄ := by
  have := B.places.2.1
  have := usize_big
  unfold prep.Prep.take_products_loop
  refine index_loop _ (fun k (q : prep.Prep E × Usize) => q.1 = { p with products := q.1.products } ∧
    q.2.val = ((held.val.take k).map fun x => x.end.val - x.start.val).sum ∧ Holding q.1.products.val (added (En.held j m) y x q.2.val))
    _ _ _ _ (by simp) ⟨rfl, rfl, hx⟩ ?_ ?_
  · rintro k it it' ⟨q, a⟩ hk e ⟨hq, ha, hv⟩
    have hk : k.val < held.val.length := by simpa using hk
    obtain ⟨c, -, room, le, hc, at'⟩ := cov.step hk
    rw [← hc] at ha
    dsimp only at hq ha hv
    simp only [prep.Prep.take_products_loop.body, e, bind_tc_ok, secret_deref, alloc.vec.Vec.index_slice_index]
    simp only [range_at hk, bind_tc_ok, Std.uncurry_apply_pair]
    have next : ((held.val.take (k.val + 1)).map fun x => x.end.val - x.start.val).sum = c + (held.val[k.val].end.val - held.val[k.val].start.val) := by
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, ← hc]; simp
    rw [next]
    generalize held.val[k.val] = r at room le at'
    unfold prep.Prep.add_handed prep.Prep.add_handed_loop
    rw [show q.layout = Ly by rw [hq]; exact lay, LawfulMonad.bind_assoc]
    refine spec_bind B.products fun pr hpr => ?_
    rw [LawfulMonad.bind_assoc]
    refine spec_bind (span_loop stepsSize _ (fun t (v : alloc.vec.Vec U64) => Holding v.val (added (En.held j m) y x (c + (t - r.start.val))))
      (fun v => Holding v.val (added (En.held j m) y x (c + (r.end.val - r.start.val)))) _ _ _ (by simpa [ha] using hv) ?_ ?_) fun v hv => ?_
    · intro t it it' v lo hi e hv
      have e1 := at' (t.val - r.start.val) (by omega)
      have lt : c + (t.val - r.start.val) < (En.held j m).length := by omega
      have inside : (En.held j m).getD (c + (t.val - r.start.val)) 0 < B.np := by
        rw [List.getD_eq_getElem _ _ lt]; exact B.places.2.2.2.2.2 j m _ (List.getElem_mem lt)
      have lv : v.val.length = B.np := by rw [hv.length, added_length, lx]
      have lu : u.val.length = (En.held j m).length := hu.length.trans ly
      simp only [prep.Prep.add_handed_loop.body, e, bind_tc_ok, secret_deref, alloc.vec.Vec.index_slice_index,
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.uncurry_apply_pair]
      step as ⟨i, hi⟩
      step as ⟨f, hf⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      have lu' : i2.val < u.deref.val.length := by simp; omega
      step as ⟨g, hg⟩
      have wf := hv.word (i := i.val) (by omega)
      have wg := hu.word (i := i2.val) (by omega)
      rw [getElem!_pos v.val i.val (by omega), ← hf] at wf
      rw [getElem!_pos u.val i2.val (by omega), show u.val[i2.val] = g by simp [hg]] at wg
      refine spec_bind (fp_add wf wg) fun z hz => ?_
      step as ⟨i3, h3⟩
      step as ⟨_, back, _, hb⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [show c + (t.val + 1 - r.start.val) = c + (t.val - r.start.val) + 1 by omega, added_succ lt (ly ▸ lt),
        show (En.held j m).getD (c + (t.val - r.start.val)) 0 = i.val by omega, show c + (t.val - r.start.val) = i2.val by omega, hb]
      rw [show c + (t.val - r.start.val) = i2.val by omega] at hv hz
      simpa [show i3.val = i.val by omega] using hv.set i.val hz
    · intro it it' v e hv
      simp only [prep.Prep.add_handed_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, by rwa [max_eq_right le] at hv⟩
    simp only [bind_tc_ok]
    step as ⟨d, hd⟩
    step as ⟨a', ha'⟩
    exact ⟨_, rfl, by rw [hq, ← lay], by simp only; omega, by simpa only [show a'.val = c + (r.end.val - r.start.val) by omega] using hv⟩
  · rintro it it' ⟨q, a⟩ e ⟨hq, ha, hv⟩
    simp only [prep.Prep.take_products_loop.body, e, bind_tc_ok]
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.take_length, cov.total] at ha
    have len := (added_length (En.held j m) y x a.val).trans lx
    rw [added, ha, List.take_of_length_le (by simp)] at len hv
    exact spec.ret ⟨_, rfl, hq, hv, len⟩
variable {slots : Slice U64} {x : List Fp} (lay : p.layout = Ly) (hx : Holding slots.val x) (np : slots.val.length = B.np)
include lay hx np in
theorem shown_spec : prep.Prep.shown I p slots ⦃ v => Holding v.val (En.shown.map (x.getD · 0)) ⦄ := by
  have := B.places.2.1
  have := usize_big
  unfold prep.Prep.shown prep.Prep.shown_loop
  rw [lay]
  refine spec_bind B.products fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
  dsimp only at ha hb
  refine span_loop stepsSize _ (fun t (v : alloc.vec.Vec U64) => v.val.length ≤ t - B.nf ∧
    Holding v.val (((List.range (t - B.nf)).filter (· ∈ En.shown)).map (x.getD · 0))) _ _ _ _ (by simp [ha, Holding, nats]) ?_ ?_
  · intro t it it' v lo hi e ⟨lv, hv⟩
    simp only [prep.Prep.shown_loop.body, e, bind_tc_ok]
    refine spec_bind (B.shown t (by omega) (by omega)) fun c hc => ?_
    rw [show t.val + 1 - B.nf = t.val - B.nf + 1 by omega, List.range_succ, List.filter_append, List.map_append]
    split
    · step as ⟨i, hi⟩
      step as ⟨f, hf⟩
      step as ⟨v', hv'⟩
      have wf := hx.word (i := i.val) (by omega)
      rw [getElem!_pos slots.val i.val (by omega), ← hf, show i.val = t.val - B.nf by omega] at wf
      refine .inl ⟨_, rfl, by simp [hv']; omega, hv' ▸ hv.append ?_⟩
      simpa [hc.1 ‹_›, Holding, nats, Word] using wf
    · exact spec.ret (.inl ⟨_, rfl, by omega, by simpa [mt hc.2 ‹_›] using hv⟩)
  · intro it it' v e ⟨_, hv⟩
    simp only [prep.Prep.shown_loop.body, e, bind_tc_ok]
    rw [show max a.val b.val - B.nf = B.np by omega, sorted_filter B.places.2.2.2.1 B.places.2.2.2.2.1] at hv
    exact spec.ret ⟨_, rfl, hv⟩
include lay hx np in
theorem handed_spec (j m : Usize) (pos : 0 < m.val) (most : (En.held j m).length ≤ 2 ^ 28) :
    prep.Prep.handed I p slots j m ⦃ v => Holding v.val ((En.held j m).map (x.getD · 0)) ⦄ := by
  unfold prep.Prep.handed prep.Prep.handed_loop
  rw [lay]
  have := usize_big
  refine spec_bind (B.held j m pos) fun held ⟨cov, inside⟩ => spec_bind B.products fun pr hpr => ?_
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => Holding v.val
    (((En.held j m).take ((held.val.take k).map fun x => x.end.val - x.start.val).sum).map (x.getD · 0))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' v hk e hv
    have hk : k.val < held.val.length := by simpa using hk
    obtain ⟨c, -, room, le, hc, at'⟩ := cov.step hk
    have ins := inside _ (List.getElem_mem hk)
    simp only [prep.Prep.handed_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    simp only [range_at hk, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, ← hc, List.map_singleton, List.sum_singleton]
    rw [← hc] at hv
    generalize held.val[k.val] = r at room le at' ins
    have lv : v.val.length ≤ c := by rw [hv.length]; simp
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu, lu⟩
    refine spec_bind (extend_spec' _ (fun _ => rfl) v u (by rw [show u.val.length = _ from lu]; omega)) fun v' hv' => spec.ret ⟨_, rfl, ?_⟩
    rw [hv', List.take_add, List.map_append]
    refine hv.append (List.ext_getElem (by simp [nats, hu, List.slice]; omega) fun i h1 h2 => ?_)
    have hi : i < r.end.val - r.start.val := by simp at h2; omega
    have e1 := at' i hi
    have wf := hx.word (i := a.val + i) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)] at e1
    rw [getElem!_pos slots.val _ (by omega)] at wf
    simp only [nats, hu, List.slice, List.getElem_map, List.getElem_take, List.getElem_drop]
    rw [show (En.held j m)[c + i] = a.val + i by omega]
    exact wf
  · intro it it' v e hv
    simp only [prep.Prep.handed_loop.body, e, bind_tc_ok]
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.take_length, cov.total] at hv
    exact spec.ret ⟨_, rfl, hv⟩
theorem hand_out_spec {g : Gather} {m : Usize} {x : Slice U64} (hp : p.layout = Ly) (hm : m.val = σ.signers.length) (pos : 0 < m.val)
    (few : m.val ≤ 128) (hx : nats x.val = g.products) (sole : ∀ f ∈ g.fields, ∀ a b, f.route = .products a b →
      (En.fields .multiply m)[0]? = some f) : Hands g (En.handOut m g.products) ∧
      prep.Prep.hand_out I p m x ⦃ v => List.Forall₂ (fun x y => Holding x.val y) v.val (En.handOut m g.products) ⦄ := by
  obtain ⟨f, b, f0, -, -, route, entry⟩ := B.first
  rw [← hm] at f0 route
  have sums : (g.products = [] ∧ ∀ f ∈ g.fields, ∀ a b, f.route ≠ .products a b) ∨ ∃ i, g.products = g.sum i f 0 ⟨B.np, b, 2 ^ b⟩ := by
    unfold Gather.products
    cases e : g.fields.zipIdx.findSome? _ with
    | none =>
      refine .inl ⟨rfl, fun f' hf a c r => ?_⟩
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
      have := List.findSome?_eq_none_iff.1 e (f', i) (List.mem_zipIdx_iff_getElem?.2 hi)
      obtain rfl : f = f' := Option.some.inj (f0.symm.trans (sole _ hf _ _ r))
      simp [r, entry] at this
    | some y =>
      obtain ⟨⟨f', i⟩, hf, e⟩ := List.exists_of_findSome?_eq_some e
      dsimp only at e
      split at e
      · rename_i r en
        obtain rfl : f = f' := Option.some.inj (f0.symm.trans (sole _ (List.fst_mem_of_mem_zipIdx hf) _ _ r))
        rw [entry] at en
        cases en; cases e
        exact .inr ⟨i, rfl⟩
      · cases e
  unfold prep.Prep.hand_out Engine.handOut
  rcases sums with ⟨none, no⟩ | ⟨i, e⟩
  · have : x.val = [] := by simpa [none, nats] using hx
    exact ⟨fun f hf a b r => absurd r (no f hf a b), by simp [none, core.slice.Slice.is_empty, this]⟩
  have len : g.products.length = B.np := by simp [e, Gather.sum]
  have np := B.places.1
  have lx : x.val.length = B.np := by rw [← len, ← hx]; simp [nats]
  have ne : g.products ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [if_neg ne]
  refine ⟨fun f' hf a c r => ?_, ?_⟩
  · obtain rfl : f = f' := Option.some.inj (f0.symm.trans (sole _ hf _ _ r))
    rw [route] at r
    cases r
    simp [Function.comp_def]
  obtain ⟨v, -, hv⟩ := spec_imp_exists (B.fields .Multiply m ⟨false, List.replicate m.val 0, 0⟩ hm (by simp) ⟨by simpa, by simp, by simp⟩)
  have most := (((hv.fine f (List.mem_of_getElem? f0)).2.2.2.2 _ _ route).2.2.1)
  have small (a : U64) (ha : a ∈ x.val) : a.val < 2 ^ b := by
    have : a.val ∈ g.products := hx ▸ List.mem_map_of_mem ha
    rw [e, Gather.sum, List.mem_ofFn] at this
    obtain ⟨_, c⟩ := this
    rw [← c, if_neg (by positivity)]
    exact Nat.mod_lt _ (by positivity)
  have empty : core.slice.Slice.is_empty x = ok false := by
    simp only [core.slice.Slice.is_empty]; congr 1; simp; exact List.ne_nil_of_length_pos (by omega)
  simp only [empty, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind (B.slots m x b f hm f0 entry lx small) fun slots ⟨hs, ls⟩ => ?_
  rw [hx] at hs
  have hs' : Holding slots.deref.val (En.slots m g.products) := by simpa using hs
  have ls' : slots.deref.val.length = B.np := by simpa using ls
  refine spec_bind (shown_spec B hp hs' ls') fun y hy => ?_
  simp only [Std.lift, bind_tc_ok]
  unfold prep.Prep.hand_out_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec (alloc.vec.Vec U64)) => List.Forall₂ (fun x y => Holding x.val y) out.val
    (En.shown.map ((En.slots m g.products).getD · 0) :: (List.range k).map fun i => (En.held i m).map ((En.slots m g.products).getD · 0)))
    _ _ _ _ (by simp) (by simpa [alloc.slice.Slice.into_vec] using hy) ?_ ?_
  · intro k it it' out hk e ho
    have lo := ho.length_eq
    simp only [List.length_cons, List.length_map, List.length_range] at lo
    simp only [prep.Prep.hand_out_loop.body, e, bind_tc_ok]
    refine spec_bind (handed_spec B hp hs' ls' k m pos (most _ (.tail _ (List.mem_map.2 ⟨_, List.mem_range.2 hk, rfl⟩))))
      fun u hu => ?_
    step as ⟨out', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, List.range_succ, List.map_append, ← List.cons_append]
    exact List.rel_append ho (.cons hu .nil)
  · intro it it' out e ho
    simp only [prep.Prep.hand_out_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, ho⟩
end Refine.MoulinUnaided.Wire
