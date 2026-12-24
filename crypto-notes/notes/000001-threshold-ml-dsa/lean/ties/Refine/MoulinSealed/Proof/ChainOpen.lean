import Refine.MoulinSealed.Proof.ChainTags
import Refine.MoulinSealed.Proof.Whole
/-! # Opening the messages of a round -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G} {g : group.Group} {olds news : List (Party G)} {ms : Heard} {w : Party G → Option Bytes}
variable {L A : List (Party G)} {among : Slice Usize} {e : Finset (Party G)}

theorem map_set {β : Type} (nd : L.Nodup) {p : ℕ} {j} (h : L[p]? = some j) {f f' : Party G → β} {v x} (hv : v = L.map f) (hx : f' j = x) (same : ∀ i ≠ j, f' i = f i) :
    v.set p x = L.map f' := by
  subst v x
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  rw [List.getElem_set, List.getElem_map, List.getElem_map]
  split
  · subst n; rfl
  · exact (same _ fun c => ‹¬ _› ((nd.getElem_inj_iff.1 c).symm)).symm
theorem same_list : ∀ a b : List U8, core.cmp.listEq core.cmp.PartialEqU8 a b = ok (decide (a = b))
  | [], [] => by simp [core.cmp.listEq]
  | [], _ :: _ => by simp [core.cmp.listEq]
  | _ :: _, [] => by simp [core.cmp.listEq]
  | x :: a, y :: b => by
    by_cases c : x = y <;> simp [core.cmp.listEq, same_list a b, c]
theorem zeros_eq (s : Slice U8) : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s (Array.repeat 48#usize 0#u8) = ok (decide (bytes s.val = List.replicate 48 0)) := by
  have : bytes s.val = List.replicate 48 0 ↔ s.val = List.replicate 48 0#u8 := by rw [← bytes_inj]; rfl
  unfold Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.sameList
  rw [show (Array.repeat 48#usize 0#u8).val = List.replicate 48 0#u8 from by simp, same_list]
  split
  · simp only [this]
  · rw [decide_eq_false fun c => ‹¬ _› (by rw [this.1 c])]
theorem put_spec {T : Type} (v : alloc.vec.Vec T) (p : Usize) (h : p.val < v.val.length) :
    v.index_mut_usize p ⦃ r => ∀ x, (r.2 x).val = v.val.set p.val x ⦄ := by
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec v p h) fun ⟨a, b⟩ ⟨_, eb⟩ x => ?_
  simp [show b = _ from eb]
section
variable (R) (l : Label) (v : Dig) (A e w) (B : List (Party G))
def endsIn : List (Party G) := B.filter fun j => Shut R l v A e w j ∧ j ∈ e
def foundIn : Found := { cheaters := ((endsIn R w A e l v B).filter (missed R v A w · = [])).map G.point
                         disputes := (endsIn R w A e l v B).flatMap fun j => (missed R v A w j).map fun a => (G.point j, G.point a) }
/-- The state of the loop once it has read the messages of B. -/
structure Read (L : List (Party G)) (x : select.Findings × alloc.vec.Vec (Option Octets) × alloc.vec.Vec Octets × alloc.vec.Vec Octets × Bool) : Prop where
  found : FoundIs x.1 (foundIn R w A e l v B)
  room : x.1.disputes.val.length ≤ 256 * B.length ∧ x.1.cheaters.val.length ≤ B.length
  shown : Shows L x.2.1 fun j => if j ∈ B ∧ ¬ Shut R l v A e w j then some ((body R l v A e w j).drop 48) else none
  sums : owned x.2.2.1.val = L.map fun j => if j ∈ B ∧ ¬ Shut R l v A e w j then List.ofFn (sumFor A w j) else []
  hand : owned x.2.2.2.1.val = L.map fun j => if j ∈ B ∧ Shut R l v A e w j ∧ j ∉ e then (tagsFor A w j).flatten else []
  shut : x.2.2.2.2 = true ↔ ∃ j ∈ B, Shut R l v A e w j ∧ j ∉ e
end
theorem missed_length (v) (j) : (missed R v A w j).length ≤ A.length := by
  rw [missed, List.length_map]; exact (List.length_filter_le _ _).trans (by simpa using List.length_erase_le)
theorem read_spec (wide : Usize.max = 2 ^ 64 - 1) (h : Lists R g olds news) (hw : Hears (olds ++ news) ms w) (ha : At (olds ++ news) among.val A) (nd : A.Nodup) (few : A.length ≤ 256)
    {last : Slice Usize} (hl : Marks (olds ++ news) last e) {lab : Str} {l} (hb : Labels lab (coverLabel l)) (on) {hd lg : Usize} {least : alloc.vec.Vec Usize}
    (e1 : hd.val = 48 * (A.length - 1)) (e2 : lg.val = 112 * (A.length - 1)) (e3 : nats least.val = A.map (head A e · + 48))
    (full : ∀ j ∈ A, ∃ m, w j = some m ∧ head A e j + 48 ≤ m.length) {n : Usize} (hn : n.val = A.length) {x} (h0 : Read R w A e l (digest on) [] (olds ++ news) x) :
    sealed.chain.open_loop1 (X := R.X.ext) ⟨0#usize, n⟩ g among last lab on ms hd lg least x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ⦃ Read R w A e l (digest on) A (olds ++ news) ⦄ := by
  have la := ha.length; have big := usize_big; have zv := zeros_val
  have nL : (olds ++ news).Nodup := h.rising.imp ne_of_lt
  have f : Full A w := fun j hj => let ⟨m, a, b⟩ := full j hj; ⟨m, a, by unfold head at b; split at b <;> omega⟩
  have ll : least.val.length = A.length := by simpa using congrArg List.length e3
  unfold sealed.chain.open_loop1
  refine index_loop _ (fun k => Read R w A e l (digest on) (A.take k) (olds ++ news)) _ 0#usize n _ (by simp) h0 ?_ ?_
  · rintro r it it' ⟨fd, sh, sm, hn', st⟩ hr u ⟨i1, i2, i3, i4, i5, i6⟩
    dsimp only at i1 i2 i3 i4 i5 i6
    have hA : r.val < A.length := hn ▸ hr
    simp only [sealed.chain.open_loop1.body, u, bind_tc_ok]
    step as ⟨p, ep⟩
    have atp := ha.get (la ▸ hA : r.val < among.val.length)
    rw [← ep] at atp
    obtain ⟨m, em, lm⟩ := full _ (List.getElem_mem hA)
    have cap := (hw _ _ atp).2 m em
    obtain ⟨hp, msg, ev, rfl⟩ := hw.at atp em
    step as ⟨o, eo⟩
    rw [eo, ev]
    dsimp only
    step as ⟨p', ep'⟩
    obtain rfl : p' = p := ep'.trans ep.symm
    refine spec_bind (tags_for_spec hw ha nd few f hA) fun tags et => ?_
    step as ⟨lr, elr⟩
    have elr : lr.val = head A e A[r.val] + 48 := by
      have := congrArg (·[r.val]?) e3
      simpa [nats, List.getElem?_eq_getElem hA, List.getElem?_eq_getElem (ll ▸ hA), elr] using this
    rw [bytes_length] at lm cap
    step as ⟨i3', e3'⟩
    step as ⟨s, es, ls⟩
    step as ⟨bd, ebd⟩
    obtain ⟨t1, t2⟩ := f.tags (List.getElem_mem hA)
    refine spec_bind (summed_spec _ t2 (by omega) _ (by simpa using et)) fun sum esum => ?_
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (h.grouped.number_spec atp) fun a ea => ?_
    have lb : bd.val.length = msg.val.length - head A e A[r.val] := by rw [ebd, es]; simp; omega
    refine spec_bind (stream_whole wide R.X hb _ on a bd.slice (by show bd.val.length < _; omega)) fun z ez => ?_
    have bz : bytes z.val = body R l (digest on) A e w A[r.val] := by
      rw [ez, body, veil, digest_bytes, Array.val_to_slice, esum, ea, em, Option.getD_some, show bd.slice.val = bd.val from rfl, ebd, es, bytes_drop,
        show i3'.val = head A e A[r.val] by omega]; rfl
    have lz : z.val.length = bd.val.length := by have := congrArg List.length ez; simp only [bytes_length, List.length_mapIdx] at this; exact this
    have mem (j) : j ∈ A.take (r.val + 1) ↔ j ∈ A.take r.val ∨ j = A[r.val] := by rw [List.take_succ_eq_append_getElem hA, List.mem_append, List.mem_singleton]
    have new : A[r.val] ∉ A.take r.val := fun c => by
      obtain ⟨k, hk, ek⟩ := List.getElem_of_mem c
      rw [List.getElem_take] at ek; have := nd.getElem_inj_iff.1 ek; simp at hk; omega
    have lt : (A.take (r.val + 1)).length = (A.take r.val).length + 1 := by simp; omega
    have ends : endsIn R w A e l (digest on) (A.take (r.val + 1)) = endsIn R w A e l (digest on) (A.take r.val) ++
        if Shut R l (digest on) A e w A[r.val] ∧ A[r.val] ∈ e then [A[r.val]] else [] := by
      rw [endsIn, List.take_succ_eq_append_getElem hA, List.filter_append, List.filter_singleton]
      split
      · rw [decide_eq_true ‹_›]; rfl
      · rw [decide_eq_false ‹_›]; rfl
    have pl : p'.val < (olds ++ news).length := (List.getElem?_eq_some_iff.1 atp).1
    have l3 : sh.val.length = (olds ++ news).length := by simpa using congrArg List.length i3
    have l4 : sm.val.length = (olds ++ news).length := by simpa [owned] using congrArg List.length i4
    have l5 : hn'.val.length = (olds ++ news).length := by simpa [owned] using congrArg List.length i5
    have zl : (⟨z⟩ : Octets).val = z.val := rfl
    step as ⟨s5, e5, l5'⟩
    rw [zeros_eq, bind_tc_ok, show bytes s5.val = (body R l (digest on) A e w A[r.val]).take 48 by rw [e5, ← bz, zv, zl, List.slice, List.drop_zero, bytes_take]]
    split
    · have op : ¬ Shut R l (digest on) A e w A[r.val] := by rename_i c; simpa [Shut] using c
      step as ⟨s6, e6, _⟩
      step as ⟨v2, ev2⟩
      step as ⟨v3, ev3⟩
      refine spec_bind (put_spec sh p' (by omega)) fun ⟨_, b1⟩ eb1 => spec_bind (put_spec sm p' (by omega)) fun ⟨_, b2⟩ eb2 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [foundIn, ends, op] using i1
      · dsimp only; omega
      · rw [Shows, show (b1 _).val = _ from eb1 _, List.map_set]
        exact map_set nL atp i3 (by simp [mem, op, ev2, e6, ← bz, zv, zl, bytes_drop]) fun i hi => by simp only [mem, hi, or_false]
      · rw [show (b2 _).val = _ from eb2 _, owned, List.map_set]
        exact map_set nL atp i4 (by rw [if_pos ⟨(mem _).2 (.inr rfl), op⟩, ev3, Array.val_to_slice, esum]; rfl) fun i hi => by simp only [mem, hi, or_false]
      · refine i5.trans (List.map_congr_left fun j _ => ?_); by_cases c : j = A[r.val] <;> simp [mem, c, op]
      · rw [i6]; simp only [mem]; exact ⟨fun ⟨j, a, b⟩ => ⟨j, .inl a, b⟩, fun ⟨j, a, b⟩ => a.elim (⟨j, ·, b⟩) fun c => absurd (c ▸ b.1) op⟩
    · have sh' : Shut R l (digest on) A e w A[r.val] := by rename_i c; simpa [Shut] using c
      have k3 : Shows (olds ++ news) sh fun j => if j ∈ A.take (r.val + 1) ∧ ¬ Shut R l (digest on) A e w j then some ((body R l (digest on) A e w j).drop 48) else none :=
        i3.trans (List.map_congr_left fun j _ => by by_cases c : j = A[r.val] <;> simp [mem, c, sh'])
      have k4 : owned sm.val = (olds ++ news).map fun j => if j ∈ A.take (r.val + 1) ∧ ¬ Shut R l (digest on) A e w j then List.ofFn (sumFor A w j) else [] :=
        i4.trans (List.map_congr_left fun j _ => by by_cases c : j = A[r.val] <;> simp [mem, c, sh'])
      step as ⟨b, eb⟩
      rw [← hl _ _ atp] at eb
      split
      · have ie : A[r.val] ∈ e := eb.1 ‹_›
        have hh : head A e A[r.val] = 112 * (A.length - 1) := by rw [head, if_pos ie]
        step as ⟨s7, e7, l7⟩
        have : (A.take r.val).length ≤ 256 := by simp; omega
        refine spec_bind (misses_spec h ha nd few f hA on (tags := tags.deref) (hs := s7) (by simpa using et) (by scalar_tac)
          (by rw [e7, em, Option.getD_some, List.slice, bytes_take, bytes_drop, e1, e2]; congr 1; omega) fd (by omega) (by omega)) fun f' ⟨a1, a2, a3, a4⟩ => ?_
        have := missed_length (R := R) (A := A) (w := w) (digest on) A[r.val]
        have c1 := congrArg List.length a1; have c2 := congrArg List.length a2
        refine (spec_ok _).2 ⟨_, rfl, ⟨?_, ?_, a3 ▸ i1.2.2.1, a4 ▸ i1.2.2.2⟩, ?_, k3, k4, ?_, ?_⟩
        · rw [a2, i1.1]; simp only [foundIn, ends, sh', ie, and_self, if_true, List.filter_append, List.map_append, List.filter_singleton]; split <;> simp_all
        · rw [a1, i1.2.1]; simp [foundIn, ends, sh', ie]
        · simp only [List.length_map, List.length_append, nats_length] at c1 c2
          dsimp only; split at c2 <;> simp at c2 <;> omega
        · refine i5.trans (List.map_congr_left fun j _ => ?_); by_cases c : j = A[r.val] <;> simp [mem, c, ie]
        · rw [i6]; simp only [mem]; exact ⟨fun ⟨j, a, b⟩ => ⟨j, .inl a, b⟩, fun ⟨j, a, b⟩ => a.elim (⟨j, ·, b⟩) fun c => absurd (c ▸ ie) b.2⟩
      · have ie : A[r.val] ∉ e := mt eb.2 ‹_›
        refine spec_bind (put_spec hn' p' (by omega)) fun ⟨_, b1⟩ eb1 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, k3, k4, ?_, ?_⟩
        · simpa [foundIn, ends, ie] using i1
        · dsimp only; omega
        · rw [show (b1 _).val = _ from eb1 _, owned, List.map_set]
          exact map_set nL atp i5 (by simp [mem, sh', ie, et]) fun i hi => by simp only [mem, hi, or_false]
        · exact ⟨fun _ => ⟨_, (mem _).2 (.inr rfl), sh', ie⟩, fun _ => rfl⟩
  · rintro it it' ⟨fd, sh, sm, hn', st⟩ u hx
    simp only [sealed.chain.open_loop1.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hx⟩
/-- With no finding, no last message stays shut. -/
theorem shut_stays {l v} (d : foundIn R w A e l v A = {}) (j) (hj : j ∈ A) (s : Shut R l v A e w j) : j ∉ e := fun ie => by
  have m : j ∈ endsIn R w A e l v A := List.mem_filter.2 ⟨hj, by simp [s, ie]⟩
  have d1 := congrArg Found.cheaters d; have d2 := congrArg Found.disputes d
  simp only [foundIn, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.flatMap_eq_nil_iff, decide_eq_true_eq] at d1 d2
  exact d1 j m (d2 j m)
theorem open_spec (wide : Usize.max = 2 ^ 64 - 1) (h : Lists R g olds news) (hw : Hears (olds ++ news) ms w) (ha : At (olds ++ news) among.val A) (nd : A.Nodup) (few : A.length ≤ 256) (ne : A ≠ [])
    (set : Slice U8) {last : Slice Usize} (hl : Marks (olds ++ news) last e) {lab : Str} {l} (hb : Labels lab (coverLabel l)) (on) :
    sealed.chain.open (X := R.X.ext) g set among last lab on ms ⦃ r => Gives (olds ++ news) r (opening R l (digest on) (nats set.val) A e w) ⦄ := by
  have la := ha.length; have big := usize_big; have zv := zeros_val; have mv := mark_val; have hv := hash_val
  have pos := List.length_pos_iff.2 ne
  unfold sealed.chain.open sealed.chain.open_loop0
  step as ⟨i1, e1⟩
  step as ⟨hd, ehd⟩
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  rw [mv, hv] at e2
  step as ⟨lg, elg⟩
  have ehd : hd.val = 48 * (A.length - 1) := by rw [ehd, mv, e1]; simp [la]
  have elg : lg.val = 112 * (A.length - 1) := by rw [elg, e2, e4]; simp [la]
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (A.take k).map (head A e · + 48)) (fun v => nats v.val = A.map (head A e · + 48))
    0#usize among.len _ (by simp) rfl ?_ ?_) fun least e3 => ?_
  · intro r it it' v hr u iv
    have hr' : r.val < among.val.length := by simpa using hr
    have lv : v.val.length ≤ r.val := by have := congrArg List.length iv; simp at this; omega
    simp only [sealed.chain.open_loop0.body, u, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨b, eb⟩
    rw [ep, ← hl _ _ (ha.get hr')] at eb
    rw [List.take_succ_eq_append_getElem (la ▸ hr'), List.map_append, ← iv]
    split
    · step as ⟨x, ex⟩
      step as ⟨v', ev⟩
      exact ⟨_, rfl, by simp [ev, nats, ex, head, eb.1 ‹_›, elg, zv]⟩
    · step as ⟨x, ex⟩
      step as ⟨v', ev⟩
      exact ⟨_, rfl, by simp [ev, nats, ex, head, mt eb.2 ‹_›, ehd, zv]⟩
  · intro it it' v u iv
    simp only [sealed.chain.open_loop0.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la])] at iv⟩
  have ll : least.val.length = A.length := by simpa using congrArg List.length e3
  refine spec_bind (lacking_spec (n := (head A e · + 48)) h hw set ha few (least := least.deref) (by simpa using ll) fun r a b m _ => ?_) fun f ef => ?_
  · have := congrArg (·[r]?) e3
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem b, List.getElem?_eq_getElem (ll ▸ b), Option.map_some, Option.some.injEq] at this
    simp only [deref_val, this]
  refine spec_bind h.grouped.size_spec fun n1 en1 => ?_
  step with alloc.vec.from_elem_spec (core.option.Option.Insts.CoreCloneClone (core.clone.CloneallocvecVec core.clone.CloneU8)) (none : Option Octets) n1 rfl as ⟨v0, ev0, _⟩
  refine spec_bind h.grouped.size_spec fun n2 en2 => ?_
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) n2 (vec_clone _) as ⟨v1, ev1, _⟩
  refine spec_bind h.grouped.size_spec fun n3 en3 => ?_
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) n3 (vec_clone _) as ⟨v2, ev2, _⟩
  refine spec_bind (is_empty_spec ef) fun b eb => ?_
  unfold opening
  dsimp only
  by_cases c : lacks (nats set.val) A w (head A e · + 48) = {}
  · rw [if_pos (eb.2 c), bind_tc_ok, if_neg (not_not.2 c)]
    have c1 := congrArg Found.cheaters c; have c2 := congrArg Found.disputes c; have c3 := congrArg Found.silent c
    simp only [lacks, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff, decide_eq_true_eq] at c1 c2 c3
    have full (j) (hj : j ∈ A) : ∃ m, w j = some m ∧ head A e j + 48 ≤ m.length := by
      obtain ⟨m, em⟩ := Option.ne_none_iff_exists'.1 (c3 j hj)
      exact ⟨m, em, not_lt.1 fun x => c1 j hj ⟨m, em, by simpa [em] using c2 j hj, x⟩⟩
    refine spec_bind (read_spec (x := (f, v0, v1, v2, false)) wide h hw ha nd few hl hb on ehd elg e3 full (by simp [la]) ⟨by rw [c] at ef; exact ef, ?_, ?_, ?_, ?_, by simp⟩) ?_
    · rw [c] at ef; exact ⟨by simpa using congrArg List.length ef.2.1, by simpa using congrArg List.length ef.1⟩
    · simp [Shows, ev0, en1, List.map_const', -List.map_append]
    · simp [owned, ev1, en2, List.map_const', -List.map_append]
    · simp [owned, ev2, en3, List.map_const', -List.map_append]
    rintro ⟨fd, sh, sm, hn', st⟩ ⟨r1, -, r3, r4, r5, r6⟩
    dsimp only at r1 r3 r4 r5 r6
    simp only [uncurry_apply_pair]
    refine spec_bind (is_empty_spec r1) fun b1 eb1 => ?_
    by_cases d : foundIn R w A e l (digest on) A = {}
    · have out := shut_stays d
      rw [if_pos (eb1.2 d)]
      unfold foundIn endsIn at d
      rw [if_neg (not_not.2 d)]
      split
      · obtain ⟨j, a, s, _⟩ := r6.1 ‹_›
        rw [if_pos ⟨j, a, s⟩]
        exact (spec_ok _).2 ⟨_, rfl, r5.trans (List.map_congr_left fun j _ => if_congr ⟨fun x => ⟨x.1, x.2.1⟩, fun x => ⟨x.1, x.2, out j x.1 x.2⟩⟩ rfl rfl)⟩
      · have no (j) (a : j ∈ A) : ¬ Shut R l (digest on) A e w j := fun s => ‹¬ st = true› (r6.2 ⟨j, a, s, out j a s⟩)
        rw [if_neg fun ⟨j, a, s⟩ => no j a s]
        exact (spec_ok _).2 ⟨_, rfl, r3.trans (List.map_congr_left fun j _ => if_congr ⟨And.left, fun x => ⟨x, no j x⟩⟩ rfl rfl),
          r4.trans (List.map_congr_left fun j _ => if_congr ⟨And.left, fun x => ⟨x, no j x⟩⟩ rfl rfl)⟩
    · rw [if_neg (mt eb1.1 d)]
      unfold foundIn endsIn at d
      rw [if_pos d]; exact (spec_ok _).2 ⟨_, rfl, r1⟩
  · rw [if_neg (mt eb.1 c), bind_tc_ok, if_pos c]
    have : sealed.chain.open_loop1 (X := R.X.ext) ⟨0#usize, 0#usize⟩ g among last lab on ms hd lg least f v0 v1 v2 false ⦃ x => x.1 = f ⦄ := by
      unfold sealed.chain.open_loop1
      refine index_loop _ (fun _ x => x.1 = f) _ 0#usize 0#usize _ le_rfl rfl (fun _ _ _ _ a => absurd a (by simp)) ?_
      rintro it it' ⟨fd, sh, sm, hn', st⟩ u hx
      simp only [sealed.chain.open_loop1.body, u, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
    refine spec_bind this ?_
    rintro ⟨fd, sh, sm, hn', st⟩ rfl
    simp only [uncurry_apply_pair]
    refine spec_bind (is_empty_spec ef) fun b1 eb1 => ?_
    rw [if_neg (mt eb1.1 c)]; exact (spec_ok _).2 ⟨_, rfl, ef⟩
end Refine.MoulinSealed
