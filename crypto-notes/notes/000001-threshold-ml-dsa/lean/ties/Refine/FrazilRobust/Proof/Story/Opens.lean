import Refine.FrazilRobust.Proof.Story.Tags
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.ListsK
import Refine.SeedEngine.Proof.K.Bytes
/-! Open elements, their pads and weights. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Shelf (index_eq push_eq slice_index_eq)
open Refine.SeedEngine.Proof (oracle_spec drawK_spec encodeK_spec dotK_spec)
open Refine.SeedEngine.Large (P manyWide_cons manyWide_far)
open frazil_robust.story (Open Bunch)
open Refine.Mldsa (Gives)
open Common (Bytes)

@[simp] theorem both_k (a b : Both) : (a ++ b).k = a.k ++ b.k := rfl
@[simp] theorem both_p (a b : Both) : (a ++ b).p = a.p ++ b.p := rfl
theorem both_ext {a b : Both} (k : a.k = b.k) (p : a.p = b.p) : a = b := by cases a; cases b; simp_all
theorem both_nil (a : Both) : a ++ ⟨[], []⟩ = a := both_ext (by simp) (by simp)
theorem both_assoc (a b c : Both) : a ++ b ++ c = a ++ (b ++ c) := both_ext (by simp) (by simp)
theorem IsBoth.k {o y} (h : IsBoth o y) : elsK o.k.val = y.k := congrArg Both.k h.1
theorem IsBoth.p {o y} (h : IsBoth o y) : elsSix o.p.val = y.p := congrArg Both.p h.1
theorem IsBoth.lengths {o y} (h : IsBoth o y) : o.k.val.length = y.k.length ∧ o.p.val.length = y.p.length := by
  rw [← IsBoth.k h, ← IsBoth.p h]; simp [elsK, Large.elsSix]
theorem open_default : Open.Insts.CoreDefaultDefault.default ⦃ r => IsBoth r ⟨[], []⟩ ⦄ := by
  simp [Open.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, IsBoth, both, elsK, Large.elsSix, Large.RedSix]
theorem unsent_spec : story.unsent ⦃ r => ∀ o ∈ r.val, IsBoth o ⟨[], []⟩ ⦄ := by
  obtain ⟨o, e, h⟩ := spec_imp_exists open_default
  simp [story.unsent, e, h]
theorem push_k {o y} (h : IsBoth o y) {x w} (hw : w.val = o.k.val ++ [x]) : IsBoth { o with k := w } (y ++ ⟨[elK x], []⟩) :=
  ⟨both_ext (by simp [both, hw, elsK, ← IsBoth.k h]) (by simp [both, IsBoth.p h]), h.2⟩
theorem push_p {o y} (h : IsBoth o y) {x w v} (hw : w.val = o.p.val ++ [x]) (hx : IsSix x v) : IsBoth { o with p := w } (y ++ ⟨[], [v]⟩) :=
  ⟨both_ext (by simp [both, IsBoth.k h]) (by simp [both, hw, Large.elsSix, ← IsBoth.p h, hx.2]), fun a ha => by
    rcases List.mem_append.1 (hw ▸ ha) with c | c
    exacts [h.2 a c, List.mem_singleton.1 c ▸ hx.1]⟩

theorem countsOf_concat (l : List Sheaf) (b : Sheaf) :
    countsOf (l ++ [b]) = if OverP b.kind then ((countsOf l).1, (countsOf l).2 + b.count) else ((countsOf l).1 + b.count, (countsOf l).2) := by
  by_cases c : OverP b.kind <;> simp [countsOf, List.filter_append, c]
theorem countsOf_le (l : List Sheaf) : (countsOf l).1 + (countsOf l).2 + l.length = (l.map (·.count + 1)).sum := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih => rw [countsOf_concat, List.map_append, List.sum_append, ← ih]; split_ifs <;> simp <;> omega
theorem sum_take_le {α : Type} (f : α → ℕ) (l : List α) (k : ℕ) : ((l.take k).map f).sum ≤ (l.map f).sum :=
  ((List.take_sublist ..).map _).sum_le_sum (by simp)
theorem counts_spec (W : Words64) (l : Slice Bunch) (h : ((l.val.map sheaf).map (·.count + 1)).sum < 2 ^ 32) :
    story.counts l ⦃ r => nats r.val = [(countsOf (l.val.map sheaf)).1, (countsOf (l.val.map sheaf)).2] ⦄ := by
  have := size_max W
  unfold story.counts story.counts_loop
  refine index_loop _ (fun k (a : Array Usize 2#usize) => nats a.val = [(countsOf ((l.val.map sheaf).take k)).1, (countsOf ((l.val.map sheaf).take k)).2])
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' a hi e ha
    have hi : i.val < l.val.length := by simpa using hi
    have le := sum_take_le (·.count + 1) (l.val.map sheaf) (i.val + 1)
    rw [← countsOf_le] at le
    rw [List.take_succ_eq_append_getElem (by simpa using hi), countsOf_concat, List.getElem_map] at le ⊢
    obtain ⟨x, y, ea⟩ := List.length_eq_two.1 (show a.val.length = 2 from a.property)
    simp only [ea, nats, List.map, List.cons.injEq, and_true] at ha
    simp only [story.counts_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hi, over_eq, lift]
    by_cases c : OverP l.val[i.val].kind.val <;> simp only [sheaf, c, if_true, if_false, decide_true, decide_false] at le ⊢
    all_goals
      refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun u hu => ?_
      simp [ea] at hu
      subst hu
      step as ⟨v, hv⟩
      refine spec_bind (Array.update_spec _ _ _ (by simp)) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hw, ea, nats, hv, ha]⟩
  · intro it it' a e ha
    rw [List.take_of_length_le (by simp)] at ha
    simpa [story.counts_loop.body, e] using ha

theorem read_part (t : Tape) (i n a m : ℕ) (h : a + m ≤ n) : ((Mldsa.read t i n).drop a).take m = Mldsa.read t (i + a) m :=
  List.ext_getElem (by simp [Mldsa.read]; omega) fun j _ _ => by simp [Mldsa.read, Nat.add_assoc]
theorem elementsIn_read (t : Tape) (n : ℕ) : elementsIn (Mldsa.read t 0 (32 * n)) = (List.range n).map fun i => kOf (Mldsa.read t (32 * i) 32) := by
  rw [elementsIn, show (Mldsa.read t 0 (32 * n)).length / 32 = n by simp [Mldsa.read]]
  exact List.map_congr_left fun i hi => by rw [read_part _ _ _ _ _ (by have := List.mem_range.1 hi; omega), Nat.zero_add]
theorem many_split {t a b i l j} (e : manyBelowP t (a + b) i = some (l, j)) :
    ∃ k, manyBelowP t a i = some (l.take a, k) ∧ manyBelowP t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using e⟩
  | succ a ih =>
    rw [Nat.add_right_comm] at e
    obtain ⟨x, k, l', rfl, e1, e2⟩ := manyWide_cons e
    obtain ⟨k', e3, e4⟩ := ih e2
    exact ⟨k', by simp [Large.manyBelowP, e1, e3], e4⟩
theorem sixFrom_take (l : List ℕ) : sixFrom (l.take 6) = sixFrom l :=
  Finset.sum_congr rfl fun i hi => by simp [List.getElem!_eq_getElem?_getD, Finset.mem_range.1 hi]

/-- A loop of n draws, each of which appends f of its number. -/
theorem draw_loop {σ β : Type} (st : σ → mldsa.keccak.Stream) (op : σ → Open) (t : Tape) (At : ℕ → ℕ → Prop) (f : ℕ → Both) (n : Usize) (s : σ) (y : Both)
    (i : ℕ) (g : Gives (st s) t i) (a : At 0 i) (h : IsBoth (op s) y) (hf : ∀ k, (f k).k.length + (f k).p.length = 1)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (post : β → Prop)
    (hs : ∀ (k : Usize) it it' x z j, k.val < n.val → nextOf it = ok (some k, it') → Gives (st x) t j → At k.val j → IsBoth (op x) z →
      z.k.length + z.p.length = y.k.length + y.p.length + k.val →
      body (it, x) ⦃ r => ∃ x' j', r = cont (it', x') ∧ Gives (st x') t j' ∧ At (k.val + 1) j' ∧ IsBoth (op x') (z ++ f k.val) ⦄)
    (hd : ∀ it it' x j, nextOf it = ok (none, it') → Gives (st x) t j → At n.val j →
      IsBoth (op x) (y ++ ⟨(List.range n.val).flatMap (f · |>.k), (List.range n.val).flatMap (f · |>.p)⟩) → body (it, x) ⦃ r => ∃ u, r = done u ∧ post u ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ := by
  refine index_loop _ (fun k x => ∃ z j, Gives (st x) t j ∧ At k j ∧ IsBoth (op x) z ∧ z.k.length + z.p.length = y.k.length + y.p.length + k ∧
    z = y ++ ⟨(List.range k).flatMap (f · |>.k), (List.range k).flatMap (f · |>.p)⟩) _ _ _ _ (by simp) ⟨y, i, g, a, h, rfl, (both_nil y).symm⟩ ?_ ?_
  · rintro k it it' x hk e ⟨z, j, h1, h2, h3, h4, h5⟩
    refine spec_mono (hs k it it' x z j hk e h1 h2 h3 h4) ?_
    rintro _ ⟨x', j', rfl, k1, k2, k3⟩
    refine ⟨_, rfl, _, j', k1, k2, k3, by have := hf k.val; simp; omega, ?_⟩
    rw [h5, List.range_succ]
    exact both_ext (by simp) (by simp)
  · rintro it it' x e ⟨z, j, h1, h2, h3, -, rfl⟩
    exact hd it it' x j e h1 h2 h3
/-- The place before draw k among n draws of c residues, which give l. -/
def Before (t : Tape) (c n : ℕ) (l : List ℕ) (e : ℕ) (k j : ℕ) : Prop := manyBelowP t (c * (n - k)) j = some (l.drop (c * k), e)
theorem Before.next {t c n l e k j} (h : Before t c n l e k j) (hk : k < n) :
    ∃ j', manyBelowP t c j = some ((l.drop (c * k)).take c, j') ∧ Before t c n l e (k + 1) j' := by
  rw [Before, show n - k = n - (k + 1) + 1 by omega, Nat.mul_succ, Nat.add_comm] at h
  obtain ⟨j', a, b⟩ := many_split h
  exact ⟨j', a, by rwa [List.drop_drop, ← Nat.mul_succ] at b⟩

theorem flat_one {α : Type} (f : ℕ → α) (l : List ℕ) : l.flatMap (fun i => [f i]) = l.map f := by induction l <;> simp_all
theorem flat_nil {α : Type} (l : List ℕ) : l.flatMap (fun _ => ([] : List α)) = [] := by simp
theorem draw_two (o : Open) {kind : U8} (s) (h : kind.val = 2) : Open.draw o kind s = (do
    let (a, s) ← seed_engine.large.Six.draw s; let v ← alloc.vec.Vec.push o.p a; ok ({ o with p := v }, s)) := by
  obtain rfl : kind = 2#u8 := UScalar.eq_of_val_eq h
  rfl
theorem draw_four (o : Open) {kind : U8} (s) (h : kind.val = 4) : Open.draw o kind s = (do
    let (i, s) ← seed_engine.large.draw s; let a ← seed_engine.large.Six.embed i; let v ← alloc.vec.Vec.push o.p a; ok ({ o with p := v }, s)) := by
  obtain rfl : kind = 4#u8 := UScalar.eq_of_val_eq h
  rfl
theorem fill_spec (W : Words64) {o y t z} (b : Bunch) (s) (h : IsBoth o y) (g : Gives s t 0) (hl : y.k.length + y.p.length + b.count.val < 2 ^ 32)
    (e : drawnAs t b.kind.val b.count.val = some z) : Open.fill o b s ⦃ r => IsBoth r (y ++ z) ⦄ := by
  have := size_max W
  unfold Open.fill Open.fill_loop
  unfold drawnAs at e
  split_ifs at e with c2 c4
  · obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨⟨l, j⟩, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    refine draw_loop Prod.snd Prod.fst t (Before t 6 b.count.val l j) (fun n => ⟨[], [sixFrom (l.drop (6 * n))]⟩) _ _ y 0 g e2 h (fun _ => rfl) _ _ ?_ ?_
    · rintro k it it' ⟨x, s⟩ z j hk en g a h l
      obtain ⟨j', d, a⟩ := a.next hk
      obtain ⟨⟨v, s'⟩, ev, hv, g⟩ := spec_imp_exists (Large.drawSix s g d)
      obtain ⟨w, ew, hw⟩ := push_eq x.p v (by have := IsBoth.lengths h; dsimp only at this; omega)
      simp only [Open.fill_loop.body, en, bind_tc_ok, uncurry_apply_pair, draw_two _ _ c2, ev, ew, spec_ok]
      exact ⟨_, j', rfl, g, a, push_p h hw (sixFrom_take _ ▸ hv)⟩
    · rintro it it' ⟨x, s⟩ j en - - h
      simp only [Open.fill_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [flat_one, flat_nil] using h⟩
  · obtain ⟨⟨l, j⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    have ll := (manyWide_far e1).1
    refine draw_loop Prod.snd Prod.fst t (Before t 1 b.count.val l j) (fun n => ⟨[], [inSix (l[n]! : ℕ)]⟩) _ _ y 0 g (by simpa [Before] using e1) h
      (fun _ => rfl) _ _ ?_ ?_
    · rintro k it it' ⟨x, s⟩ z j hk en g a h l'
      obtain ⟨j', d, a⟩ := a.next hk
      obtain ⟨v, _, _, ev, d, d'⟩ := manyWide_cons d
      cases d'
      rw [Nat.one_mul, List.drop_eq_getElem_cons (by omega), ← getElem!_pos l _ (by omega)] at ev
      obtain ⟨⟨u, s'⟩, eu, hu, g⟩ := spec_imp_exists (Large.drawP_spec s g d)
      obtain ⟨v', ev', hv⟩ := spec_imp_exists (Large.embedSix_spec u (hu ▸ (Large.belowP_far d).1))
      obtain ⟨w, ew, hw⟩ := push_eq x.p v' (by have := IsBoth.lengths h; dsimp only at this; omega)
      simp only [Open.fill_loop.body, en, bind_tc_ok, uncurry_apply_pair, draw_four _ _ c4, eu, ev', ew, spec_ok]
      exact ⟨_, _, rfl, g, a, push_p h hw (by rwa [Large.resP, hu, ← (List.cons.inj ev).1] at hv)⟩
    · rintro it it' ⟨x, s⟩ j en - - h
      simp only [Open.fill_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      convert h using 2
      refine both_ext (by simp) ?_
      simp only [flat_one, List.bind_eq_flatMap, List.pure_def]
      exact List.ext_getElem (by simp [ll]) fun n h1 h2 => by simp [List.getElem?_eq_getElem (show n < l.length by simpa using h1)]
  · cases e
    refine draw_loop Prod.snd Prod.fst t (fun k j => j = 32 * k) (fun n => ⟨[kOf (Mldsa.read t (32 * n) 32)], []⟩) _ _ y 0 g rfl h (fun _ => rfl) _ _ ?_ ?_
    · rintro k it it' ⟨x, s⟩ z _ hk en g rfl h l
      obtain ⟨⟨v, s'⟩, ev, hv, g⟩ := spec_imp_exists (drawK_spec s g)
      obtain ⟨w, ew, hw⟩ := push_eq x.k v (by have := IsBoth.lengths h; dsimp only at this; omega)
      simp only [Open.fill_loop.body, en, bind_tc_ok, uncurry_apply_pair, Open.draw]
      split
      · exact absurd (congrArg UScalar.val ‹_›) c2
      · exact absurd (congrArg UScalar.val ‹_›) c4
      simp only [ev, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, _, rfl, g, rfl, hv ▸ push_k h hw⟩
    · rintro it it' ⟨x, s⟩ j en - - h
      simp only [Open.fill_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [flat_one, flat_nil, elementsIn_read] using h⟩
theorem drawnAs_length {t kind n z} (e : drawnAs t kind n = some z) : z.k.length = (if OverP kind then 0 else n) ∧ z.p.length = if OverP kind then n else 0 := by
  unfold drawnAs at e
  split_ifs at e with c2 c4
  · obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e1
    simp [OverP, c2]
  · obtain ⟨⟨l, j⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [OverP, c4, flat_one, (manyWide_far e1).1]
  · cases e; simp [OverP, c2, c4, elementsIn_read]
theorem padsOn_concat (layer kid : Bytes) (l : List Sheaf) (b : Sheaf) (j k : ℕ) : padsOn layer kid (l ++ [b]) j k =
    (padsOn layer kid l j k).bind fun y => (drawnAs (padsOf layer kid b.d b.kind b.position j k) b.kind b.count).map (y ++ ·) := by
  simp only [padsOn, List.mapM_append, List.mapM_cons, List.mapM_nil]
  cases List.mapM (m := Option) _ l <;> cases drawnAs _ _ _ <;> simp
theorem padsOn_length {layer kid l j k y} (e : padsOn layer kid l j k = some y) : (y.k.length, y.p.length) = countsOf l := by
  induction l using List.reverseRecOn generalizing y with
  | nil => cases e; rfl
  | append_singleton l b ih =>
    rw [padsOn_concat] at e
    obtain ⟨x, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    rw [countsOf_concat, ← ih e1]
    have := drawnAs_length e3
    split_ifs at this ⊢ <;> simp [this]
theorem padsOn_take {layer kid l j k y} (e : padsOn layer kid l j k = some y) (n : ℕ) : (padsOn layer kid (l.take n) j k).isSome := by
  induction l using List.reverseRecOn generalizing y with
  | nil => simp [e]
  | append_singleton l b ih =>
    by_cases c : n ≤ l.length
    · rw [padsOn_concat] at e
      obtain ⟨x, e, -⟩ := Option.bind_eq_some_iff.1 e
      rw [List.take_append_of_le_length c]; exact ih e
    · rw [List.take_of_length_le (by simp; omega), e]; rfl
theorem open_pads (W : Words64) (l : Slice Bunch) (h : ((l.val.map sheaf).map (·.count + 1)).sum < 2 ^ 32) (layer : Array U8 32#usize) (kid : Digest)
    (j k : Usize) (y) (e : padsOn (bytes layer.val) (bytes kid.val) (l.val.map sheaf) j.val k.val = some y) :
    Open.pads layer kid l j k ⦃ r => IsBoth r y ⦄ := by
  unfold Open.pads Open.pads_loop
  step with counts_spec W l h as ⟨a, ha⟩
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  refine index_loop _ (fun n (o : Open) => ∃ z, padsOn (bytes layer.val) (bytes kid.val) ((l.val.map sheaf).take n) j.val k.val = some z ∧ IsBoth o z)
    _ _ _ _ (by simp) ⟨⟨[], []⟩, rfl, rfl, nofun⟩ ?_ ?_
  · rintro i it it' o hi en ⟨z, ez, hz⟩
    have hi : i.val < l.val.length := by simpa using hi
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (padsOn_take e (i.val + 1))
    have le := sum_take_le (·.count + 1) (l.val.map sheaf) (i.val + 1)
    rw [← countsOf_le, ← padsOn_length ex] at le
    have ex' := ex
    rw [List.take_succ_eq_append_getElem (by simpa using hi), padsOn_concat, ez, Option.bind_some, List.getElem_map] at ex'
    obtain ⟨w, ew, rfl⟩ := Option.map_eq_some_iff.1 ex'
    have lw : w.k.length + w.p.length = l.val[i.val].count.val := by rw [(drawnAs_length ew).1, (drawnAs_length ew).2]; split_ifs <;> simp [sheaf]
    simp only [Open.pads_loop.body, en, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hi]
    refine spec_bind (pads_spec ..) fun s hs => spec_bind (fill_spec W _ s hz hs ?_ ew) fun r hr => (spec_ok _).2 ⟨_, rfl, _, ex, hr⟩
    simp only [both_k, both_p, List.length_append] at le
    omega
  · rintro it it' o en ⟨z, ez, hz⟩
    rw [List.take_of_length_le (by simp), e] at ez
    cases ez
    simpa [Open.pads_loop.body, en] using hz

theorem weights_spec (W : Words64) (x : story.Quarrel) (n : Array Usize 2#usize) (a b y) (hn : nats n.val = [a, b]) (h : a + b < 2 ^ 32)
    (e : (feud x).weights (a, b) = some y) : story.Quarrel.weights x n ⦃ r => IsBoth r y ⦄ := by
  have := size_max W
  obtain ⟨u, v, en⟩ := List.length_eq_two.1 (show n.val.length = 2 from n.property)
  simp only [en, nats, List.map, List.cons.injEq, and_true] at hn
  obtain ⟨rfl, rfl⟩ := hn
  obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨⟨l, j⟩, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  clear e e1
  unfold story.Quarrel.weights story.Quarrel.weights_loop0 story.Quarrel.weights_loop1
  simp only [lift, bind_tc_ok, show n.index_usize 0#usize = ok u by simp [Array.index_usize, en], show n.index_usize 1#usize = ok v by simp [Array.index_usize, en]]
  refine spec_bind (oracle_spec _ _ (by unfold Label; decide)) fun s g => spec_bind open_default fun o ho => ?_
  replace g : Gives s (oracle "frazil-robust/weights" (feud x).input) 0 := by rw [Feud.input, feud, low8]; simpa [joined, parts] using g
  generalize oracle _ _ = t at *
  refine spec_bind (draw_loop Prod.fst Prod.snd t (fun k j => j = 32 * k) (fun n => ⟨[kOf (Mldsa.read t (32 * n) 32)], []⟩) _ _ _ 0 g rfl ho (fun _ => rfl) _
    (fun r => Gives r.1 t (32 * u.val) ∧ IsBoth r.2 ⟨elementsIn (Mldsa.read t 0 (32 * u.val)), []⟩) ?_ ?_) ?_
  · rintro k it it' ⟨s, x⟩ z _ hk en g rfl h l
    obtain ⟨⟨v, s'⟩, ev, hv, g⟩ := spec_imp_exists (drawK_spec s g)
    obtain ⟨w, ew, hw⟩ := push_eq x.k v (by have := IsBoth.lengths h; dsimp only at this l; simp at l; omega)
    simp only [story.Quarrel.weights_loop0.body, en, ev, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, _, rfl, g, rfl, hv ▸ push_k h hw⟩
  · rintro it it' ⟨s, x⟩ j en g rfl h
    simp only [story.Quarrel.weights_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, g, by convert h using 1; exact both_ext (by simp [flat_one, elementsIn_read]) (by simp)⟩
  rintro ⟨s, o⟩ ⟨g, ho⟩
  refine draw_loop Prod.fst Prod.snd t (Before t 6 v.val l j) (fun n => ⟨[], [sixFrom (l.drop (6 * n))]⟩) _ _ _ _ g e2 ho (fun _ => rfl) _ _ ?_ ?_
  · rintro k it it' ⟨s, x⟩ z j hk en g a h l
    obtain ⟨j', d, a⟩ := a.next hk
    obtain ⟨⟨v, s'⟩, ev, hv, g⟩ := spec_imp_exists (Large.drawSix s g d)
    obtain ⟨w, ew, hw⟩ := push_eq x.p v (by have := IsBoth.lengths h; dsimp only at this l; simp [elementsIn_read] at l; omega)
    simp only [story.Quarrel.weights_loop1.body, en, bind_tc_ok, uncurry_apply_pair, ev, ew, spec_ok]
    exact ⟨_, j', rfl, g, a, push_p h hw (sixFrom_take _ ▸ hv)⟩
  · rintro it it' ⟨s, x⟩ j en - - h
    simp only [story.Quarrel.weights_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by convert h using 1; exact both_ext (by simp) (by simp [flat_one])⟩

end Refine.FrazilRobust.Proof
