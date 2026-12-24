import Refine.MoulinHelpedSealed.Layer.Statement.Party
import Refine.MoulinHelped.Proof.Channel.Base
/-! # The small calls of the layer -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {ch : channel.Channel} {olds news : List (Party G)}

theorem value_bind {Q : Type} {A : Q → Type} {α β : Type} (ans : (q : Q) → A q) (p : Prog Q A α) (f : α → Prog Q A β) :
    value ans (p >>= f) = value ans (f (value ans p)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact ih _
theorem value_mapM {Q : Type} {A : Q → Type} {α β : Type} (ans : (q : Q) → A q) (f : α → Prog Q A β) :
    ∀ l : List α, value ans (l.mapM f) = l.map fun a => value ans (f a)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, value_bind, value_bind, value_mapM ans f l]; rfl
theorem value_map {Q : Type} {A : Q → Type} {α β : Type} (ans : (q : Q) → A q) (f : α → β) (p : Prog Q A α) : value ans (f <$> p) = f (value ans p) :=
  value_bind ans p _
theorem label_draw' : Labels suite.SEALED_DRAW "sealed draw" := by unfold suite.SEALED_DRAW; exact names_toStr _ _
theorem label_nonce : Labels suite.SEALED_NONCE "sealed nonce" := by unfold suite.SEALED_NONCE; exact names_toStr _ _
theorem label_secret : Labels suite.SEALED_SECRET "sealed secret" := by unfold suite.SEALED_SECRET; exact names_toStr _ _
theorem label_seeds : Labels suite.SEALED_SEED "sealed seed" := by unfold suite.SEALED_SEED; exact names_toStr _ _
theorem label_private : Labels suite.PRIVATE "private" := by unfold suite.PRIVATE; exact names_toStr _ _
theorem label_tag_hash : Labels suite.TAG_HASH "sealed tag hash" := by unfold suite.TAG_HASH; exact names_toStr _ _
theorem label_view_tag : Labels suite.VIEW_TAG (markLabel .view) := by unfold suite.VIEW_TAG; exact names_toStr _ _
theorem label_failed_tag : Labels suite.FAILED_TAG (markLabel .failed) := by unfold suite.FAILED_TAG; exact names_toStr _ _
theorem label_view_stream : Labels suite.VIEW_STREAM (coverLabel .view) := by unfold suite.VIEW_STREAM; exact names_toStr _ _
theorem label_failed_stream : Labels suite.FAILED_STREAM (coverLabel .failed) := by unfold suite.FAILED_STREAM; exact names_toStr _ _
theorem mark_val : sealed.MARK.val = 48 := by unfold sealed.MARK; rfl
theorem hash_val : sealed.HASH.val = 64 := by unfold sealed.HASH; rfl
theorem zeros_val : sealed.ZEROS.val = 48 := by unfold sealed.ZEROS; rfl
theorem digest_bytes (a : Array U8 64#usize) : List.ofFn (digest a) = bytes a.val := ofFn_fixed 64 _ (by simp)

theorem read_zero (g : MoulinHelped.Stream) (n : ℕ) : g.read 0 n = List.ofFn fun k : Fin n => nth g k := by
  apply List.ext_getElem <;> simp [MoulinHelped.Stream.read]
/-- The first bytes of an opened stream. -/
theorem opened_bytes {s g} (h : Opens s g) (N : Usize) (hN : N.val ≤ 2 ^ 25) :
    hash.Stream.bytes N s ⦃ r => bytes r.1.val = List.ofFn fun k : Fin N.val => nth g k ⦄ := spec_mono (h.at.bytes N (by omega)) fun _ e => e.1.trans (read_zero ..)
theorem opened_fill {s g} (h : Opens s g) (out : Slice U8) (hN : out.val.length ≤ 2 ^ 25) :
    hash.Stream.fill s out ⦃ r => bytes r.2.val = List.ofFn fun k : Fin out.val.length => nth g k ⦄ := spec_mono (h.at.fill out (by omega)) fun _ e => e.1.trans (read_zero ..)
theorem byte_xor (x y : U8) : byte (x ^^^ y) = byte x ^^^ byte y := Fin.ext (by
  rw [Fin.xor_val_of_two_pow (w := 8)]; simp)
theorem add_spec (a b : Slice U8) (h : a.val.length ≤ b.val.length) :
    sealed.add a b ⦃ r => bytes r.val = (bytes a.val).mapIdx fun k x => x ^^^ (bytes b.val).getD k 0 ⦄ := by
  unfold sealed.add sealed.add_loop
  refine index_loop _ (fun k (r : Slice U8) => r.val.length = a.val.length ∧ ∀ j (hj : j < a.val.length), (bytes r.val).getD j 0 =
    if j < k then (bytes a.val).getD j 0 ^^^ (bytes b.val).getD j 0 else (bytes a.val).getD j 0) _ 0#usize a.len _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · intro k it it' s hk e ⟨h1, h2⟩
    have hk' : k.val < a.val.length := by simpa using hk
    simp only [sealed.add_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hz, h1], fun j hj => ?_⟩
    have u := h2 j hj
    by_cases c : j = k.val
    · subst c
      rw [if_neg (by omega)] at u
      rw [if_pos (by omega), ← u]
      simp only [hz, hx, hy, bytes, List.getD_eq_getElem?_getD, List.getElem?_map, Slice.set_val_eq, List.getElem?_set_self (h1 ▸ hj), List.getElem?_eq_getElem (h1 ▸ hj),
        List.getElem?_eq_getElem (hk'.trans_le h), Option.map_some, Option.getD_some]
      exact byte_xor _ _
    · rw [show (if j < k.val + 1 then _ else _) = if j < k.val then _ else _ from if_congr (by omega) rfl rfl, ← u]
      simp [hz, bytes, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
  · intro it it' s e ⟨h1, h2⟩
    simp only [sealed.add_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [h1]) fun j u v => ?_⟩
    have hj : j < a.val.length := by simpa using v
    have := h2 j hj
    rw [if_pos (by simpa using hj), List.getD_eq_getElem _ _ u, List.getD_eq_getElem _ _ (by simpa using hj)] at this
    rw [this, List.getElem_mapIdx]
theorem stream_spec (X : Tables) {l : Str} {w : String} (h : Labels l w) (sum : Slice U8) (on number) (y : Slice U8) (hy : y.val.length ≤ 2 ^ 25) :
    sealed.stream (X := X.ext) l sum on number y ⦃ r => bytes r.val = HelpedLayer.under (X.gOf w [bytes sum.val, bytes on.val, bytes number.val]) (bytes y.val) ⦄ := by
  unfold sealed.stream
  simp only [Std.lift, bind_tc_ok, secret_new]
  refine spec_bind (X.g_under_spec sum h _) fun src o => ?_
  have o : ReadsAt src (X.gOf w [bytes sum.val, bytes on.val, bytes number.val]) 0 := by simpa [parts] using o.at
  generalize X.gOf w _ = g at o ⊢
  unfold sealed.stream_loop
  refine loop.spec_decr_nat (fun x => y.val.length - x.2.2.2.val) (fun x => x.2.2.2.val ≤ y.val.length ∧ ReadsAt x.2.1 g x.2.2.2.val ∧
    bytes x.1.val = (HelpedLayer.under g (bytes y.val)).take x.2.2.2.val ++ (bytes y.val).drop x.2.2.2.val) _ _ _ ?_ ⟨by simp, o, by simp⟩
  rintro ⟨z, src, block, p⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have ul : (HelpedLayer.under g (bytes y.val)).length = y.val.length := by simp [HelpedLayer.under]
  have lz : z.val.length = y.val.length := by have := congrArg List.length h3; simp [ul] at this; omega
  have mx : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  simp only [sealed.stream_loop.body, secret_deref_mut, secret_deref, bind_tc_ok, uncurry_apply_pair]
  split
  · have hp : p.val < y.val.length := by scalar_tac
    step as ⟨q, hq⟩
    step as ⟨e, he⟩
    have ee : e.val = min y.val.length (p.val + 1088) := by scalar_tac
    step as ⟨n, hn⟩
    step as ⟨s, back, s1, s2, s3⟩
    refine spec_bind (h2.fill s (by scalar_tac)) ?_
    rintro ⟨src', s'⟩ ⟨f1, f2⟩
    have ls : s.val.length = n.val := by scalar_tac
    have ls' : s'.val.length = n.val := by have := congrArg List.length f1; simpa [MoulinHelped.Stream.read, ls] using this
    simp only [uncurry_apply_pair]
    step as ⟨t, back', t1, t2, t3⟩
    step as ⟨n', hn'⟩
    step as ⟨u, u1, u2⟩
    refine spec_bind (add_spec t u (by scalar_tac)) fun v hv => (spec_ok _).2 ?_
    dsimp only at f1 f2 ⊢
    refine ⟨by omega, by rw [show e.val = p.val + s.val.length by omega]; exact f2, ?_, by omega⟩
    have lv : v.val.length = n.val := by have := congrArg List.length hv; simp at this; scalar_tac
    have eu : u.val = s'.val := by
      rw [u1, Array.val_to_slice, s3, List.slice, List.setSlice!]; simp [hn', ← hn, ls']
      rw [min_eq_left (by omega), List.take_of_length_le ls'.le, List.take_left' ls']
    have ez : bytes (back' v).val = (bytes z.val).take p.val ++ bytes v.val ++ (bytes z.val).drop e.val := by
      rw [t3, Slice.setSlice!_val, List.setSlice!, bytes_append, bytes_append, bytes_take, bytes_drop, bytes_take,
        List.take_of_length_le (l := bytes v.val) (by simp; omega), show p.val + min v.val.length (z.val.length - p.val) = e.val by omega]
    have tp : ((HelpedLayer.under g (bytes y.val)).take p.val).length = p.val := by simp [ul]; omega
    rw [ez, hv, eu, f1, t1, bytes_slice, h3, List.take_left' tp, List.drop_left' tp, show e.val = p.val + n.val by omega, List.take_add, ← List.drop_drop, List.drop_left' tp,
      List.drop_drop]
    congr 2
    refine List.ext_getElem (by simp [ul]) fun k a b => ?_
    have : k < n.val := by simp at a; omega
    simp [HelpedLayer.under, MoulinHelped.Stream.read, ls, this]
  · refine (spec_ok _).2 ?_
    dsimp only
    rw [h3, show p.val = y.val.length by scalar_tac, List.take_of_length_le ul.le, List.drop_of_length_le (by simp), List.append_nil]
theorem private_spec (X : Tables) (y : Slice U8) :
    sealed.private_hash (X := X.ext) y ⦃ r => bytes r.val = List.ofFn (first 64 (X.gOf "private" [bytes y.val])) ⦄ := by
  unfold sealed.private_hash
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (X.g_spec label_private _) fun s o => spec_bind (opened_bytes o 64#usize (by simp)) ?_
  rintro ⟨a, _⟩ e
  exact (spec_ok _).2 (e.trans (by simp only [parts, Array.make, Array.to_slice, Slice.from_val, Array.from_val, List.map_cons, List.map_nil]; rfl))
theorem tag_hash_spec (X : Tables) (on a b) (y : Slice U8) : sealed.tag_hash (X := X.ext) on a b y ⦃ r =>
    bytes r.val = List.ofFn (first 64 (X.gOf "sealed tag hash" [bytes on.val, bytes a.val, bytes b.val, bytes y.val])) ⦄ := by
  unfold sealed.tag_hash
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (X.g_spec label_tag_hash _) fun s o => spec_bind (opened_bytes o 64#usize (by simp)) ?_
  rintro ⟨a, _⟩ e
  exact (spec_ok _).2 (e.trans (by simp only [parts, Array.make, Array.to_slice, Slice.from_val, Array.from_val, List.map_cons, List.map_nil]; rfl))
theorem chained_tail (X : Tables) (v : Array U8 64#usize) (c t : Slice U8) (ht : t.val ≠ []) :
    channel.chained (X := X.ext) v c t ⦃ r => digest r = X.hashOf "view" [bytes v.val, bytes c.val, bytes t.val] ⦄ := by
  unfold channel.chained
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb, ht])]
  simp only [Std.lift, bind_tc_ok]
  exact spec_mono (X.hash_spec label_view _) fun r e => by rw [e]; exact (fixed_arr 64#usize _).trans (by simp [parts]; rfl)

/-- The part of a seating that speaks of the group alone. -/
structure Grouped (R : Reading G) (g : group.Group) (olds news : List (Party G)) : Prop where
  rising : (olds ++ news).Pairwise (· < ·)
  few : (olds ++ news).length ≤ 256
  old : nats g.old.val = olds.map G.point
  new : g.new.val = news.length ∧ nats g.joining.val = news.map G.point
  number : (∀ j ∈ olds, R.number j = G.point j) ∧ ∀ j ∈ news, R.number j = G.point j + 128
theorem Seated.grouped (h : Seated R ch olds news i keys) : Grouped R ch.group olds news := ⟨h.rising, h.few, h.old, h.new, h.number⟩
namespace Grouped
variable {g : group.Group} (h : Grouped R g olds news)
include h
theorem lengths : g.old.val.length = olds.length ∧ g.joining.val.length = news.length ∧ olds.length + news.length ≤ 256 :=
  ⟨by simpa using congrArg List.length h.old, by simpa using congrArg List.length h.new.2, by simpa using h.few⟩
theorem size_spec : g.size ⦃ r => r.val = (olds ++ news).length ⦄ := by
  obtain ⟨a, b, c⟩ := h.lengths; have := h.new.1
  unfold group.Group.size
  step as ⟨r, e⟩
  simp; scalar_tac
theorem point_spec {p : Usize} {j} (e : (olds ++ news)[p.val]? = some j) : g.point p ⦃ r => r.val = G.point j ⦄ := by
  obtain ⟨a, b, c⟩ := h.lengths
  have lp := (List.getElem?_eq_some_iff.1 e).1
  unfold group.Group.point
  dsimp only
  split
  · have hp : p.val < g.old.val.length := by scalar_tac
    step as ⟨r, u⟩
    have := congrArg (·[p.val]?) h.old
    rw [List.getElem?_append_left (by omega)] at e
    simp only [nats_at hp, List.getElem?_map, e, Option.map_some, Option.some.injEq] at this
    rw [u, ← this]
  · have hp : g.old.val.length ≤ p.val := by scalar_tac
    refine spec_bind h.size_spec fun n hn => ?_
    rw [if_pos (by scalar_tac)]
    step as ⟨k, hk⟩
    have hq : k.val < g.joining.val.length := by simp at lp; scalar_tac
    step as ⟨r, u⟩
    have := congrArg (·[k.val]?) h.new.2
    rw [List.getElem?_append_right (by omega), show p.val - olds.length = k.val by scalar_tac] at e
    simp only [nats_at hq, List.getElem?_map, e, Option.map_some, Option.some.injEq] at this
    rw [u, ← this]
theorem number_spec {p : Usize} {j} (e : (olds ++ news)[p.val]? = some j) : g.number p ⦃ r => bytes r.val = R.num j ⦄ := by
  obtain ⟨a, b, c⟩ := h.lengths
  unfold group.Group.number
  refine spec_bind (h.point_spec e) fun x hx => ?_
  step as ⟨y, hy⟩
  by_cases c : p < alloc.vec.Vec.len g.old
  · simp only [c, if_true, bind_tc_ok]
    step as ⟨z, hz⟩
    rw [List.getElem?_append_left (by scalar_tac)] at e
    exact (Rust.u16_to_le z).trans (congrArg (Rust.le 2) (by rw [h.number.1 j (List.mem_of_getElem? e)]; scalar_tac))
  · simp only [c, if_false, bind_tc_ok]
    step as ⟨z, hz⟩
    rw [List.getElem?_append_right (by scalar_tac)] at e
    exact (Rust.u16_to_le z).trans (congrArg (Rust.le 2) (by rw [h.number.2 j (List.mem_of_getElem? e)]; scalar_tac))
end Grouped
/-- The places l are those of the parties of s, in rising order. -/
def Places (L : List (Party G)) (l : List Usize) (s : Finset (Party G)) : Prop := l.map (fun p => L[p.val]?) = (s.sort (· ≤ ·)).map some
theorem sort_rising {l : List (Party G)} (h : l.Pairwise (· < ·)) : l.toFinset.sort (· ≤ ·) = l :=
  List.toFinset_sort _ (h.imp ne_of_lt) |>.2 (h.imp le_of_lt)
theorem places_from {L : List (Party G)} {l : List Usize} {a : ℕ} (e : nats l = List.range' a (L.length - a)) :
    l.map (fun p => L[p.val]?) = (L.drop a).map some := by
  rw [show l.map (fun p => L[p.val]?) = (nats l).map (L[·]?) by simp [nats], e]
  refine List.ext_getElem (by simp) fun k u v => ?_
  simp only [List.getElem_map, List.getElem_range', List.getElem_drop, one_mul]
  exact List.getElem?_eq_getElem _
theorem Grouped.all {g} (h : Grouped R g olds news) {l : List Usize} (e : nats l = List.range' 0 ((olds ++ news).length - 0)) :
    Places (olds ++ news) l (olds ++ news).toFinset := by
  rw [Places, sort_rising h.rising]; exact places_from e
theorem taggers_spec (h : Seated R ch olds news i keys) : sealed.taggers ch.group ch.round ⦃ r => Places (olds ++ news) r.val (tagging ch olds news) ⦄ := by
  have g := h.grouped
  obtain ⟨a, b, c⟩ := g.lengths
  have all : (do let n ← ch.group.size; group.span 0#usize n) ⦃ r => Places (olds ++ news) r.val (olds ++ news).toFinset ⦄ :=
    spec_bind g.size_spec fun n hn => spec_mono (span_spec _ _ (by simp)) fun r e => g.all (by rw [e, hn]; rfl)
  unfold sealed.taggers tagging
  simp only [kind_eq, bind_tc_ok, decide_eq_true_eq]
  split
  · next k =>
    split
    · rw [if_pos ⟨k, by scalar_tac⟩]
      unfold group.Group.news
      refine spec_bind g.size_spec fun n hn => spec_mono (span_spec _ _ (by simp at hn; scalar_tac)) fun r e => ?_
      rw [Places, sort_rising (List.pairwise_append.1 h.rising).2.1, places_from (a := olds.length) (by rw [e, hn]; simp [a]), List.drop_left]
    · rw [if_neg fun u => by scalar_tac]; exact all
  · next k => rw [if_neg fun u => k u.1]; exact all
/-- The places without the own one are those of the other parties. -/
theorem Places.without (h : Seated R ch olds news i keys) {l : Slice Usize} {s} (p : Places (olds ++ news) l.val s) :
    group.without l ch.me ⦃ r => r.val.map (fun p => (olds ++ news)[p.val]?) = (others s i).map some ⦄ := by
  refine spec_mono (without_spec l ch.me) fun r e => ?_
  have nd : (olds ++ news).Nodup := h.rising.imp ne_of_lt
  have m (x : List Usize) : x.map (fun p => (olds ++ news)[p.val]?) = (nats x).map ((olds ++ news)[·]?) := by simp [nats]
  have so : others s i = (s.sort (· ≤ ·)).filter (· ≠ i) := List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (Finset.pairwise_sort _ _) ((Finset.pairwise_sort _ _).filter _) ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).filter _)).2 fun x => by simp [and_comm])
  rw [Places, m] at p
  rw [m, e, so, show ((s.sort (· ≤ ·)).filter (· ≠ i)).map some = ((s.sort (· ≤ ·)).map some).filter (· ≠ some i) by rw [List.filter_map]; congr 1; simp [Function.comp_def],
    ← p, List.filter_map]
  refine congrArg _ (List.filter_congr fun x hx => ?_)
  simp only [Function.comp, decide_eq_decide, ne_eq, not_iff_not]
  refine ⟨fun c => c ▸ h.me, fun c => ?_⟩
  obtain ⟨a, u⟩ := List.getElem?_eq_some_iff.1 c; obtain ⟨b, v⟩ := List.getElem?_eq_some_iff.1 h.me
  exact (nd.getElem_inj_iff).1 (u.trans v.symm)
theorem block_flat {α : Type} (f : α → Dig) : ∀ (L : List α) (p : ℕ) {j}, L[p]? = some j → blockAt 64 p (L.flatMap fun j => List.ofFn (f j)) = List.ofFn (f j)
  | a :: L, 0, j, e => by cases e; simp [blockAt]
  | a :: L, p + 1, j, e => by
    rw [← block_flat f L p e, blockAt, blockAt, List.flatMap_cons, show 64 * (p + 1) = (List.ofFn (f a)).length + 64 * p by simp; omega, List.drop_append]; simp
theorem tag_any (h : Seated R ch olds news i keys) {l : Str} {w : Label} (hl : Labels l (markLabel w)) (on) {p q o : Usize} {a b j}
    (ea : (olds ++ news)[p.val]? = some a) (eb : (olds ++ news)[q.val]? = some b) (eo : o = if p = ch.me then q else p) (ej : (olds ++ news)[o.val]? = some j) :
    sealed.tag (X := R.X.ext) ch l on p q ⦃ r => bytes (show Array U8 48#usize from r).val = List.ofFn (R.point (.keyed (keys j) (.mark w a b (digest on)))) ⦄ := by
  have kv := key_val; have lo := (List.getElem?_eq_some_iff.1 ej).1; have few := h.few
  have lk : (show Octets from ch.pair_keys).val.length = 64 * (olds ++ news).length := by
    have := congrArg List.length h.keys; simpa [List.length_flatMap, Function.comp_def, mul_comm, mul_add, add_mul] using this
  unfold sealed.tag
  rw [show (if p = ch.me then ok q else ok p : Result Usize) = ok o by rw [eo]; split <;> rfl]
  simp only [secret_deref, bind_tc_ok, Std.lift, secret_new]
  step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨z, hz⟩
  step as ⟨k, hk, lk'⟩
  have ek : bytes k.val = List.ofFn (keys j) := by rw [hk, hx, hz, hy, kv, blockAt_slice]; exact h.keys ▸ block_flat keys _ _ ej
  refine spec_bind (h.grouped.number_spec ea) fun na ha => spec_bind (h.grouped.number_spec eb) fun nb hb => ?_
  refine spec_bind (R.X.prf_spec k hl _) fun s u => spec_bind (opened_bytes u 48#usize (by simp)) ?_
  rintro ⟨r, _⟩ e
  refine (spec_ok _).2 (e.trans ?_)
  simp only [parts, Array.make, Array.to_slice, Slice.from_val, Array.from_val, List.map_cons, List.map_nil, ek, ha, hb, ← digest_bytes]
  rfl
theorem tag_from (h : Seated R ch olds news i keys) {l : Str} {w : Label} (hl : Labels l (markLabel w)) (on) {p : Usize} {j} (e : (olds ++ news)[p.val]? = some j) (ne : j ≠ i) :
    sealed.tag (X := R.X.ext) ch l on p ch.me ⦃ r => bytes (show Array U8 48#usize from r).val = List.ofFn (R.point (.keyed (keys j) (.mark w j i (digest on)))) ⦄ := by
  refine tag_any h hl on e h.me (o := p) (if_neg fun c => ne ?_).symm e
  exact Option.some.inj (e.symm.trans (c ▸ h.me))
theorem tag_to (h : Seated R ch olds news i keys) {l : Str} {w : Label} (hl : Labels l (markLabel w)) (on) {p : Usize} {j} (e : (olds ++ news)[p.val]? = some j) :
    sealed.tag (X := R.X.ext) ch l on ch.me p ⦃ r => bytes (show Array U8 48#usize from r).val = List.ofFn (R.point (.keyed (keys j) (.mark w i j (digest on)))) ⦄ := tag_any h hl on h.me e (if_pos rfl).symm e
end Refine.HelpedLayer
