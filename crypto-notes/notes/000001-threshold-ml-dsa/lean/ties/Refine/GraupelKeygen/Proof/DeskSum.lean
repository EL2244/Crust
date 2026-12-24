import Refine.GraupelKeygen.Proof.Rounds
import Refine.MoulinUnaided.Proof.Gather
/-! # The coordinator's sums of a field with many vectors -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open moulin_mpc
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Desk
omit X in
/-- A loop over 0..1. -/
theorem once_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (P : σ → Prop) (f : σ → β) {b : Usize}
    (hb : b.val = 1) {s : σ} (hs : ∀ (i : Usize) it it', i.val = 0 → nextOf it = ok (some i, it') → body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ P s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done (f s))) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => ∃ s', P s' ∧ r = f s' ⦄ := by
  refine spec_mono (run_loop body (fun k t => if k = 0 then t = s else P t) f (by simp) (by simp) (fun i it it' t _ hi e h => ?_) hd) ?_
  · have i0 : i.val = 0 := by omega
    rw [if_pos i0] at h
    subst h
    exact spec_mono (hs i it it' i0 e) fun r ⟨s', h1, h2⟩ => ⟨s', h1, by rwa [if_neg (by omega)]⟩
  · rintro r ⟨s', h, rfl⟩; exact ⟨s', by rwa [if_neg (by omega)] at h, rfl⟩
/-- Forms that a field of uploads may have. -/
def Many (fs : List Form) : Prop := fs.length ≤ 1397 ∧ len fs < 2 ^ 29 ∧ ∀ f ∈ fs, f.Sane ∧ f.bits ≤ 38
abbrev field (fs : List Form) : Field := plain .summed fs .signers .signers
omit X in theorem places_first (n : ℕ) (s : Side) (hs : s ≠ .new) : (first n).places s = List.range n := by
  cases s <;> simp_all [Parties.places, first]
omit X in theorem narrow {v : Form} (h : v.bits ≤ 38) {n} (hn : n ≤ 128) : (v.summed n).bits < 64 := by
  have : Nat.clog 2 n ≤ 7 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hn
  simp only [Form.summed]; split_ifs <;> omega
variable {f : wire.Field} {fs : List Form} {p : parties.Parties} {T : ℕ} (hf : fieldOf f = field fs)
include hf
omit X in theorem parts : f.route = .Summed ∧ formsOf f.entry.val = fs ∧ formsOf f.new_entry.val = fs ∧ sideOf f.from = .signers := by
  simp only [fieldOf, field, plain, Field.mk.injEq] at hf
  refine ⟨?_, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
  have := hf.1
  cases e : f.route <;> simp_all
variable (hp : PartiesAre p (first T))
include hp
theorem sent_one {j : Usize} (hj : j.val < T) : wire.Field.sent_in f p j ⦃ e => formsOf e.val = fs ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := parts hf
  unfold wire.Field.sent_in
  refine spec_bind (sends_spec hp) fun b hb => ?_
  have : b = true := hb.2 (by rw [hf]; simpa [field, plain, places_first] using hj)
  rw [if_pos this]
  refine spec_bind (entry_of_spec hp) fun e he => spec_bind (others_spec hp _ _) fun n _ => ?_
  have he' : formsOf e.val = fs := by rw [he, hf]; simp [Field.entryOf, field, plain]
  simp only [h1]
  exact spec_mono (to_vec_spec' moulin_core.pack.Vector.Insts.CoreCloneClone vclone e) fun r (hr : r.val = e.val) => hr ▸ he'
theorem common_one (m : Many fs) : wire.Field.common_in f p ⦃ e => formsOf e.val = fs.map (·.summed T) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := parts hf
  have T128 : T ≤ 128 := by simpa [first] using hp.fine.1
  unfold wire.Field.common_in
  refine spec_bind (places_spec hp _) fun ⟨a, b⟩ _ => ?_
  simp only [h1]
  unfold wire.Field.common_in_loop1
  have hl : f.entry.val.length ≤ 1397 := by have := m.1; rw [← h2] at this; simpa [formsOf] using this
  refine spec_mono (append_loop (formsOf ·.val) (fun i => [(formOf f.entry.val[i]!).summed T])
    1 (fun _ => True) _ (by simp) trivial (fun _ _ _ => le_rfl)
    (fun i it it' t _ hi e _ _ c => ?_) fun it it' t e => by simp only [wire.Field.common_in_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair])
    fun r hr => ?_
  · have hi : i.val < f.entry.val.length := by simpa using hi
    simp only [wire.Field.common_in_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ hi]
    refine spec_bind (size_spec hp _) fun n hn => ?_
    rw [h4, places_first _ _ (by simp), List.length_range] at hn
    refine spec_bind (summed_spec (m.2.2 _ ?_).1 (by omega)) fun x hx => ?_
    · rw [← h2]; exact List.mem_map.2 ⟨_, by simp [hi], rfl⟩
    refine spec_bind (push_form x (by simp [formsOf] at c ⊢; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, ?_⟩
    rw [hr, hx, hn]
  · rw [hr.2, ← h2]
    simpa [formsOf, List.flatMap_singleton', ← List.map_eq_flatMap, Function.comp_def] using
      flatMap_range f.entry.val fun v => [(formOf v).summed T]
omit hf hp

/-- Summing, with the field named and the sums read place by place. -/
def Holds (G : gather.Gather) (g : Gather) (fs : List Form) (T : ℕ) : Prop := ∃ f S, G.fields.val = [f] ∧ fieldOf f = field fs ∧
  g.fields = [field fs] ∧ g.parties = first T ∧ PartiesAre G.parties (first T) ∧
  G.taken.val = (List.range T).map (fun j => decide (j ∉ g.owing)) ∧ G.entries.val.map (·.val) = [[]] ∧ G.sums.val = [S] ∧
  S.val.length = fs.length ∧ ∀ k (h : k < S.val.length) (h' : k < fs.length), SumIs S.val[k] fs[k] T (g.sum 0 (field fs) k fs[k])
omit X in theorem holds_iff {G g} (m : Many fs) (hT : T ≤ 128) (h1 : g.fields = [field fs]) (h2 : g.parties = first T) :
    Summing G g fs ↔ Holds G g fs T := by
  have fine : (first T).Fine := ⟨by simpa [first] using hT, by simp [first], fun _ => rfl⟩
  have each (S : alloc.vec.Vec gather.Sum) : List.Forall₂ (fun (s : gather.Sum) (v : Form × ℕ) =>
      nats s.narrow.val = g.sum 0 (field fs) v.2 v.1 ∧ s.wide.val = []) S.val fs.zipIdx ↔ S.val.length = fs.length ∧
      ∀ k (h : k < S.val.length) (h' : k < fs.length), SumIs S.val[k] fs[k] T (g.sum 0 (field fs) k fs[k]) := by
    rw [List.forall₂_iff_get]
    simp only [List.length_zipIdx, List.get_eq_getElem, List.getElem_zipIdx, zero_add]
    refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun a => forall_congr' fun b => ?_
    rw [SumIs, if_pos (narrow (m.2.2 _ (List.getElem_mem b)).2 hT)]
    simp [nats]
  unfold Summing Holds
  rw [h1, h2, places_first _ _ (by simp)]
  constructor
  · rintro ⟨a, b, c, d, S, e, k⟩
    obtain ⟨f, ef, hf⟩ : ∃ f, G.fields.val = [f] ∧ fieldOf f = field fs := by
      rcases hl : G.fields.val with _ | ⟨f, _ | _⟩ <;> simp_all
    exact ⟨f, S, ef, hf, rfl, rfl, ⟨b, fine⟩, c, d, e, (each S).1 k⟩
  · rintro ⟨f, S, ef, hf, -, -, b, c, d, e, k⟩
    exact ⟨by simp [ef, hf], b.eq, c, d, S, e, (each S).2 k⟩

theorem new_one {v : alloc.vec.Vec wire.Field} (hv : v.val = [f]) (hf : fieldOf f = field fs) (hp : PartiesAre p (first T)) (m : Many fs) :
    gather.Gather.new v p ⦃ G => Holds G ⟨[field fs], first T, fun _ => none⟩ fs T ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := parts hf
  have T128 : T ≤ 128 := by simpa [first] using hp.fine.1
  have big := usize_big
  have hl : f.entry.val.length = fs.length := by rw [← h2]; simp [formsOf]
  have few := m.1
  unfold gather.Gather.new gather.Gather.new_loop0
  refine spec_bind (once_loop _ (fun (x : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8)) × alloc.vec.Vec (alloc.vec.Vec gather.Sum)) =>
      x.1.val.map (·.val) = [[]] ∧ ∃ S, x.2.val = [S] ∧ Each (fun k s => ∀ h : k < fs.length, SumIs s fs[k] T (List.replicate fs[k].count 0)) fs.length S.val)
    id (by simp [hv]) (fun i it it' i0 e => ?_) fun it it' s e => by simp only [gather.Gather.new_loop0.body, e, bind_tc_ok]; rfl) ?_
  · have at0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v i = ok f := by
      rw [vec_at _ (by simp [hv, i0])]; simp [hv, i0]
    simp only [gather.Gather.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, at0]
    refine spec_bind (is_summed_spec f) fun b hb => ?_
    rw [if_pos (hb.2 (by rw [hf]; simp [Field.Sums, field, plain]))]
    unfold gather.Gather.new_loop0_loop0
    refine spec_bind (push_each (fun k s => ∀ h : k < fs.length, SumIs s fs[k] T (List.replicate fs[k].count 0)) _ (fun k it it' s hk e hs => ?_)
      fun it it' s e => by simp only [gather.Gather.new_loop0_loop0.body, e, bind_tc_ok]; rfl) fun summed hsum => ?_
    · have hk' : k.val < f.entry.val.length := by simpa using hk
      simp only [gather.Gather.new_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, at0]
      step as ⟨u, eu⟩
      refine spec_bind (size_spec hp _) fun n hn => ?_
      rw [h4, places_first _ _ (by simp), List.length_range] at hn
      have hu : formOf u = fs[k.val]'(by omega) := by simp [eu, ← h2, formsOf]
      refine spec_bind (sum_new (hu ▸ (m.2.2 _ (List.getElem_mem _)).1) (by omega)) fun a ha => ?_
      step as ⟨s', hs'⟩
      exact ⟨_, a, rfl, hs', fun _ => by rw [← hu, ← hn]; exact ha⟩
    · step as ⟨E', hE⟩
      step as ⟨S', hS⟩
      exact ⟨_, rfl, by simp [hE], summed, by simp [hS], by simpa [hl] using hsum⟩
  · rintro ⟨E, S⟩ ⟨_, ⟨k1, S0, k2, k3⟩, rfl⟩
    dsimp only at k1 k2 ⊢
    refine spec_bind (count_spec hp) fun n hn => ?_
    rw [places_first _ _ (by simp), List.length_range] at hn
    unfold gather.Gather.new_loop1
    refine spec_bind (push_each (fun _ (b : Bool) => b = false) _ (fun k it it' s hk e hs => ?_)
      fun it it' s e => by simp only [gather.Gather.new_loop1.body, e, bind_tc_ok]; rfl) fun taken ht => ?_
    · simp only [gather.Gather.new_loop1.body, e, bind_tc_ok]
      have : wire.senders v.deref ⦃ s => s = f.from ⦄ := by
        have h0 : (0#usize).val < v.deref.val.length := by simp [hv]
        have ne : core.slice.Slice.is_empty v.deref = ok false := by simp [core.slice.Slice.is_empty, hv]
        unfold wire.senders wire.senders_loop
        simp only [ne, bind_tc_ok, Bool.false_eq_true, if_false, slice_at _ h0]
        refine spec_mono (run_loop _ (fun _ (s : parties.Side) => s = f.from) id (by simp [hv]) (by simp [hv]) (fun i _ _ _ a b => ?_)
          fun it it' s e => by simp only [wire.senders_loop.body, e, bind_tc_ok]; rfl) fun r ⟨_, h, e⟩ => e ▸ h
        simp [hv] at a b; omega
      refine spec_bind this fun s1 e1 => spec_bind (holds_spec hp s1 k) fun b hb => ?_
      have : b = true := hb.2 (by rw [e1, h4, places_first _ _ (by simp)]; simpa [← hn] using hk)
      step as ⟨s', hs'⟩
      exact ⟨_, _, rfl, hs', by simp [this]⟩
    · refine (spec_ok _).2 ⟨f, S0, hv, hf, rfl, rfl, hp, List.ext_getElem (by simp [ht.1, hn]) fun k a b => ?_, k1, k2, k3.1, fun k a b => ?_⟩
      · rw [ht.2 k a]
        simp only [List.getElem_map, List.getElem_range]
        simp [Gather.owing, senders, field, plain, places_first]
        simpa using b
      · rw [Gather.sum_empty fun _ => rfl]; exact k3.2 k a b

theorem take_one (w : Wide) {G g} (m : Many fs) (h : Holds G g fs T) (j : Usize) (y : Slice U8) (hj : j.val < T) (hc : g.came j = none)
    (fits : Fits fs (bytes y.val)) : gather.Gather.take G j y ⦃ r => r.1 = .Ok () ∧ Holds r.2 (g.put j (bytes y.val)) fs T ⦄ := by
  obtain ⟨f, S, hv, hf, g1, g2, hp, tk, en, su, sl, sums⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := parts hf
  have T128 : T ≤ 128 := by simpa [first] using hp.fine.1
  have big := usize_big
  have hl : f.entry.val.length = fs.length := by rw [← h2]; simp [formsOf]
  have few := m.1; have short := m.2.1
  have fine : ∀ v ∈ fs, v.Fine := fun v hv => sane_fine w (m.2.2 v hv).1
  have src : j.val ∈ g.parties.places (field fs).src := by rw [g2]; simpa [field, plain, places_first] using hj
  have owes : j.val ∈ g.owing := by
    simp only [Gather.owing, g1, senders, List.mem_filter, decide_eq_true_eq]; exact ⟨by simpa using src, hc⟩
  have tl : G.taken.val.length = T := by simp [tk]
  have yl : y.val.length = len fs := by simpa using fits.1
  have at0 (H : gather.Gather) (e : H.fields = G.fields) (i : Usize) (i0 : i.val = 0) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) H.fields i = ok f := by
    rw [e, vec_at _ (by simp [hv, i0])]; simp [hv, i0]
  unfold gather.Gather.take
  dsimp only
  rw [if_neg (by scalar_tac)]
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb, tk, owes])]
  have : wire.sent_by G.fields.deref G.parties j ⦃ e => formsOf e.val = fs ⦄ := by
    unfold wire.sent_by wire.sent_by_loop
    refine spec_mono (once_loop _ (fun (e : alloc.vec.Vec moulin_core.pack.Vector) => formsOf e.val = fs) id (by simp [hv]) (fun i it it' i0 e => ?_)
      fun it it' s e => by simp only [wire.sent_by_loop.body, e, bind_tc_ok]; rfl) fun r ⟨_, h, e⟩ => e ▸ h
    have hi : i.val < G.fields.deref.val.length := by simp [hv, i0]
    have e0 : G.fields.deref.val[i.val]! = f := by simp [hv, i0]
    simp only [wire.sent_by_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at _ hi, e0]
    refine spec_bind (sent_one hf hp hj) fun v hv' => spec_bind (extend_forms ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, by rw [hr, deref_val, hv']; rfl⟩
    rw [deref_val, hv']; simp [formsOf]; omega
  refine spec_bind this fun v hv' => spec_bind (fits_spec (l := v.deref) (by rw [deref_val, hv']; exact fine) (by rw [deref_val, hv']; omega) y) fun b1 hb1 => ?_
  rw [deref_val, hv'] at hb1
  rw [if_pos (hb1.2 fits)]
  step as ⟨_, back, _, hback⟩
  unfold gather.Gather.take_loop
  refine spec_bind (once_loop _ (fun (x : gather.Gather × Usize) => Holds x.1 (g.put j (bytes y.val)) fs T) (·.1) (by simp [hv])
    (fun i it it' i0 e => ?_) fun it it' s e => by simp only [gather.Gather.take_loop.body, e, bind_tc_ok]; rfl) ?_
  swap
  · rintro _ ⟨_, h, rfl⟩; exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [gather.Gather.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, at0 { G with taken := back true } rfl i i0]
  refine spec_bind (sent_one hf hp hj) fun u hu => ?_
  refine spec_bind (len_ok w (l := u.deref) (by rw [deref_val, hu]; exact fine) (by rw [deref_val, hu]; omega)) fun n hn => ?_
  rw [deref_val, hu] at hn
  step as ⟨z, hz⟩
  refine spec_bind (sends_spec hp) fun c hcs => ?_
  rw [if_pos (hcs.2 (by rw [hf, ← g2]; exact src))]
  refine spec_bind (slice_range y (by simp) (by omega)) fun x hx => ?_
  have ex : bytes x.val = bytes y.val := by rw [hx]; simp; omega
  have piece : bytes x.val = (g.put j (bytes y.val)).piece 0 j := by
    simp only [Gather.piece, Gather.put, g1, List.map_cons, List.map_nil, Function.update_self, Option.getD_some, cut, List.getD_cons_zero,
      Field.sent, if_pos src, ex]
    simp only [field, plain, Field.entryOf, ite_self]
    rw [List.take_of_length_le (by rw [fits.1])]
  unfold gather.Gather.add
  simp only [at0 { G with taken := back true } rfl i i0, bind_tc_ok]
  refine spec_bind ?_ fun H (hH : Holds H (g.put j (bytes y.val)) fs T) => (spec_ok _).2 ⟨_, rfl, hH⟩
  refine spec_bind (is_summed_spec f) fun b hb => ?_
  rw [if_pos (hb.2 (by rw [hf]; simp [Field.Sums, field, plain]))]
  have hS : i.val < G.sums.val.length := by simp [su, i0]
  step as ⟨v, ev⟩
  obtain rfl : v = S := by simp [ev, su, i0]
  unfold gather.Gather.add_loop
  refine spec_bind (run_loop _ (fun k (p : alloc.vec.Vec (alloc.vec.Vec gather.Sum) × Usize) =>
      p.2.val = ((fs.map Form.len).take k).sum ∧ ∃ s : alloc.vec.Vec gather.Sum, p.1.val = [s] ∧ s.val.length = fs.length ∧
        ∀ a (h : a < s.val.length) (h' : a < fs.length), SumIs s.val[a] fs[a] T
          ((if a < k then g.put j (bytes y.val) else g).sum 0 (field fs) a fs[a]))
    (·.1) (by simp) ⟨rfl, v, su, sl, fun a b c => by simpa using sums a b c⟩
    (fun k it it' q _ hk e hq => ?_) fun it it' s e => by simp only [gather.Gather.add_loop.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨V, t⟩ := q
    obtain ⟨k1, s, k2, k3, k4⟩ := hq
    dsimp only at k1 k2
    have hk' : k.val < fs.length := by rw [← sl]; simpa using hk
    have vl : i.val < V.val.length := by simp [k2, i0]
    simp only [gather.Gather.add_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, at0 G rfl i i0]
    step as ⟨u, eu⟩
    have hu : formOf u = fs[k.val] := by simp [eu, ← h2, formsOf]
    have sane : (formOf u).Sane := hu ▸ (m.2.2 _ (List.getElem_mem hk')).1
    step as ⟨v2, back2, ev2, hback2⟩
    obtain rfl : v2 = s := by simp [ev2, k2, i0]
    step as ⟨a, back1, ea, hback1⟩
    have ul := (sane_fine w sane).1
    have next := sum_take_succ (fs.map Form.len) k
    have top := sum_take_le (fs.map Form.len) (k + 1)
    have xl : x.val.length = (fs.map Form.len).sum := by rw [← bytes_length, ex, fits.1]; rfl
    have at_k : (fs.map Form.len).getD k 0 = (formOf u).len := by
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, hu]
    have := x.property
    refine spec_bind (vector_len (by have : (formOf u).count * (formOf u).bits = u.count.val * u.bits.val := rfl; omega)) fun n hn => ?_
    step as ⟨z, hz⟩
    refine spec_bind (slice_range x (by omega) (by omega)) fun c hcut => ?_
    have ec : bytes c.val = (cut (fs.map Form.len) (bytes x.val)).getD k [] := by
      rw [hcut, cut_getD, k1, at_k]; congr 1; omega
    have put := Gather.sum_put (y := bytes y.val) (i := 0) (k := k) (v := formOf u) hc src
    rw [← piece] at put
    erw [← ec] at put
    have old := k4 k (k3 ▸ hk') hk'
    rw [if_neg (lt_irrefl _), ← ea, ← hu] at old
    have cnt : (g.parties.places (field fs).src).length = T := by rw [g2]; simp [field, plain, places_first]
    refine spec_bind (sum_add w sane (by omega) old (Gather.sum_length ..) (fun _ => Gather.sum_mod)
      (by rw [ec, hu, ex]; exact fits.holds hk') (by
        rw [← put, ← cnt]; exact fun _ => Gather.sum_lt (g := g.put j (bytes y.val)) sane)) fun a' ha' => ?_
    refine spec_bind (vector_len (by have : (formOf u).count * (formOf u).bits = u.count.val * u.bits.val := rfl; omega)) fun n' hn' => ?_
    step as ⟨z', hz'⟩
    refine ⟨_, rfl, by dsimp only; omega, back1 a', by simp [hback2, k2, i0], by simp [hback1, k3], fun a c d => ?_⟩
    simp only [hback1, alloc.vec.Vec.set_val_eq, List.getElem_set]
    by_cases em : k.val = a
    · subst em; rw [if_pos rfl, if_pos (Nat.lt_succ_self _), ← hu, put]; exact ha'
    · rw [if_neg em]
      simpa only [show a < k.val + 1 ↔ a < k.val by omega] using k4 a (k3 ▸ d) d
  · rintro _ ⟨⟨V, t⟩, ⟨-, s, k2, k3, k4⟩, rfl⟩
    refine (spec_ok _).2 ⟨f, s, hv, hf, g1, g2, hp, ?_, en, k2, k3, fun a b c => ?_⟩
    · simp only [hback, alloc.vec.Vec.set_val_eq, tk]
      refine List.ext_getElem (by simp) fun a b c => ?_
      simp only [List.getElem_set, List.getElem_map, List.getElem_range, Gather.owing_put owes]
      split
      · rename_i e; simp [e]
      · rename_i e; simp [Ne.symm e]
    · have := k4 a b c
      rwa [if_pos (by simpa [sl] using c)] at this

theorem close_one (w : Wide) {G g} (m : Many fs) (h : Holds G g fs T) :
    gather.Gather.close G (alloc.vec.Vec.new _) ⦃ r => bytes r.1.common.val = (g.landed []).common.flatten ∧ r.1.common.val.length ≤ 2 ^ 48 ⦄ := by
  obtain ⟨f, S, hv, hf, g1, g2, hp, tk, en, su, sl, sums⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := parts hf
  have T128 : T ≤ 128 := by simpa [first] using hp.fine.1
  have big := usize_big
  have few := m.1
  have cnt : (g.parties.places (field fs).src).length = T := by rw [g2]; simp [field, plain, places_first]
  have size (v) (hv : v ∈ fs) : (v.summed T).len ≤ 2 ^ 37 := by
    have := Nat.mul_le_mul (m.2.2 v hv).1.1 (summed_bits (m.2.2 v hv).1 (show T ≤ 256 by omega)).2
    show (v.count * _ + 7) / 8 ≤ _; omega
  have at0 (i : Usize) (i0 : i.val = 0) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) G.fields i = ok f := by
    rw [vec_at _ (by simp [hv, i0])]; simp [hv, i0]
  unfold gather.Gather.close
  refine spec_bind (count_spec hp) fun n hn => ?_
  rw [places_first _ _ (by simp), List.length_range] at hn
  unfold gather.Gather.close_loop0
  refine spec_bind (push_each (fun _ (s : alloc.vec.Vec U8) => True) _ (fun k it it' s hk e hs => ?_)
    fun it it' s e => by simp only [gather.Gather.close_loop0.body, e, bind_tc_ok]; rfl) fun P _ => ?_
  · simp only [gather.Gather.close_loop0.body, e, bind_tc_ok]
    step as ⟨s', hs'⟩
    exact ⟨_, _, rfl, hs'⟩
  unfold gather.Gather.close_loop1
  refine spec_bind (once_loop _ (fun (x : gather.Gather × alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8)) => x.1 = G ∧
      bytes x.2.1.val = (g.landed []).common.flatten ∧ x.2.1.val.length ≤ 2 ^ 48) id (by simp [hv])
    (fun i it it' i0 e => ?_) fun it it' s e => by simp only [gather.Gather.close_loop1.body, e, bind_tc_ok]; rfl) ?_
  · simp only [gather.Gather.close_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, at0 i i0]
    refine spec_bind (route_products _) fun b hb => ?_
    rw [if_neg (by rw [hb, h1]; simp)]
    refine spec_bind (route_summed _) fun c hc => ?_
    rw [if_pos (hc.2 h1)]
    refine spec_bind (common_one hf hp m) fun forms hu => ?_
    have ul : forms.val.length = fs.length := by simpa [formsOf] using congrArg List.length hu
    unfold gather.Gather.close_loop1_loop1
    refine spec_bind (run_loop _ (fun k (D : alloc.vec.Vec U8) => D.val.length ≤ k * 2 ^ 37 ∧ bytes D.val =
        (fs.zipIdx.take k).flatMap fun x => Wire.pack (x.1.summed T).bits (g.sum 0 (field fs) x.2 x.1))
      id (by simp) ⟨by simp, by simp⟩ (fun k it it' D _ k2 e hD => ?_)
      fun it it' s e => by simp only [gather.Gather.close_loop1_loop1.body, e, bind_tc_ok]; rfl) ?_
    · have k2' : k.val < fs.length := by simpa [ul] using k2
      have hS : i.val < G.sums.val.length := by simp [su, i0]
      simp only [gather.Gather.close_loop1_loop1.body, e, bind_tc_ok]
      step as ⟨x, ex⟩
      obtain rfl : x = S := by simp [ex, su, i0]
      step as ⟨s, es⟩
      step as ⟨u, eu⟩
      have mem := List.getElem_mem k2'
      have sane := (m.2.2 _ mem).1
      have hu' : formOf u = fs[k.val].summed T := by
        simpa [formsOf, eu] using List.getElem_of_eq hu (i := k.val) (by simpa [formsOf, ul] using k2')
      have := hD.1; have := size _ mem
      refine spec_bind (sum_write hu' (summed_fine w sane (by omega)) (by rw [es]; exact sums k (by omega) k2')
        (Gather.sum_length ..) (fun _ h => cnt ▸ Gather.sum_lt sane h) D (by rw [w]; omega)) fun D' hD' => ?_
      refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [hD', hD.2, take_zipIdx_succ k2']; simp⟩
      rw [← bytes_length, hD', List.length_append, bytes_length, length_pack, Gather.sum_length]
      have : (fs[k.val].count * (fs[k.val].summed T).bits + 7) / 8 ≤ 2 ^ 37 := size _ mem
      omega
    · rintro D ⟨_, hD, rfl⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_⟩
      · show bytes _ = _
        rw [hD.2, List.take_of_length_le (by simp [ul])]
        simp only [Gather.landed, g1, List.zipIdx_singleton, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
          Gather.common, cnt]
        rfl
      · have := hD.1; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ul] at this ⊢; omega
  · rintro ⟨H, C, Q⟩ ⟨_, ⟨k0, k1, k2⟩, rfl⟩
    dsimp only at k0 k1 k2 ⊢
    rw [k0]
    have : channel.Landed.whole G.fields G.parties C ⦃ L => L.common = C ⦄ := by
      unfold channel.Landed.whole channel.Landed.whole_loop
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (once_loop _ (fun _ => True) id (by simp [hv]) (fun i it it' i0 e => ?_)
        fun it it' s e => by simp only [channel.Landed.whole_loop.body, e, bind_tc_ok]; rfl) ?_
      · simp only [channel.Landed.whole_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, at0 i i0]
        rw [vec_at _ (by simp [i0, alloc.slice.Slice.into_vec]), bind_tc_ok]
        refine spec_bind (common_one hf hp m) fun u hu => ?_
        have total : len (fs.map (·.summed T)) ≤ 2 ^ 48 := by
          have := List.sum_le_card_nsmul ((fs.map (·.summed T)).map Form.len) (2 ^ 37) fun x hx => by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv; exact size a ha
          simp only [List.length_map, smul_eq_mul] at this; unfold len; omega
        refine spec_bind (len_ok w (l := u.deref) (fun a ha => by
          rw [deref_val, hu] at ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha; exact summed_fine w (m.2.2 v hv).1 (by omega))
          (by rw [deref_val, hu]; omega)) fun n hn => ?_
        rw [deref_val, hu] at hn
        rw [Wide] at w
        refine spec_bind (Usize.add_spec (by simp [i0, alloc.slice.Slice.into_vec]; omega)) fun a _ => ?_
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.slice.Slice.into_vec]; omega)) fun A _ => ?_
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.slice.Slice.into_vec]; omega)) fun B _ => ?_
        exact (spec_ok _).2 ⟨_, rfl, trivial⟩
      · rintro ⟨A, B⟩ -
        refine spec_bind (Pₘ := fun _ => True) (by
          simp [moulin_core.secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]) fun _ _ => (spec_ok _).2 rfl
    exact spec_bind this fun L hL => (spec_ok _).2 (by rw [hL]; exact ⟨k1, k2⟩)
end Desk
end Refine.GraupelKeygen
