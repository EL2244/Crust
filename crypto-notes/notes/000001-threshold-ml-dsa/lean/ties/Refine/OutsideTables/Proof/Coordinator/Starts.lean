import Refine.OutsideTables.Proof.Coordinator.Ends
/-! # The start of a list -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Frazil.Desk (shownBytes batchName)
variable {c c' : Coordinator} {b b' : Board} {p : Profile}

theorem pull_spec (W : Words64) (free : Std.Array (alloc.vec.Vec view.Name) 3#usize) (n : Usize) (out : alloc.vec.Vec U8) {A K N : List Item}
    (h : free.val.map items = [A, K, N]) (ha : n.val ≤ A.length) (hk : n.val ≤ K.length) (hn : n.val ≤ 16) (ho : out.val.length < 2 ^ 50) :
    coordinator.pull free n out ⦃ v fr o => Paired v.val ((A.zip K).take n.val) ∧ fr.val.map items = [A.drop n.val, K.drop n.val, N] ∧
      bytes o.val = bytes out.val ++ ((A.zip K).take n.val).flatMap fun y => y.1.short ++ y.2.short ⦄ := by
  have := umax W
  unfold coordinator.pull coordinator.pull_loop
  refine index_loop _ (fun j (x : Std.Array (alloc.vec.Vec view.Name) 3#usize × alloc.vec.Vec U8 × alloc.vec.Vec (Std.Array view.Name 2#usize)) =>
    Paired x.2.2.val ((A.zip K).take j) ∧ x.1.val.map items = [A.drop j, K.drop j, N] ∧ x.2.1.val.length = out.val.length + 20 * j ∧
    bytes x.2.1.val = bytes out.val ++ ((A.zip K).take j).flatMap fun y => y.1.short ++ y.2.short) _ _ _ _ (by simp) ⟨by simp [Paired], by simpa using h, by simp⟩ ?_ ?_
  · rintro j it it' ⟨fr, o, v⟩ hj e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    obtain ⟨a, k, c, ef⟩ := List.length_eq_three.1 (show fr.val.length = 3 from fr.property)
    simp only [ef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
    obtain ⟨ea, ek, ec⟩ := h2
    have la : a.val.length = A.length - j.val := by simpa [items] using congrArg List.length ea
    have lk : k.val.length = K.length - j.val := by simpa [items] using congrArg List.length ek
    have lv : v.val.length = j.val := by rw [h1.length]; simp; omega
    have head : ∀ (u : alloc.vec.Vec view.Name) (L : List Item) (hl : j.val < L.length) (h0 : 0 < u.val.length), items u = L.drop j.val →
        item u.val[0] = L[j.val] ∧ (u.val.eraseIdx 0).map item = L.drop (j.val + 1) := fun u L hl h0 e => by
      rw [List.drop_eq_getElem_cons hl] at e
      obtain ⟨y, t, hu⟩ := List.exists_cons_of_length_pos h0
      simp only [items, hu, List.map_cons, List.cons.injEq] at e
      simpa only [hu, List.getElem_cons_zero, List.eraseIdx_cons_zero] using e
    obtain ⟨a0, a1⟩ := head a A (by omega) (by omega) ea
    obtain ⟨k0, k1⟩ := head k K (by omega) (by omega) ek
    simp only [coordinator.pull_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, b0, hu, hb0⟩
    have eu : u = a := by simp [hu, ef]
    step with remove_spec _ u 0#usize (by rw [eu]; show 0 < _; omega) as ⟨x, u', hx, hu'⟩
    step as ⟨w, b1, hw, hb1⟩
    have ew : w = k := by simp [hw, hb0, ef]
    step with remove_spec _ w 0#usize (by rw [ew]; show 0 < _; omega) as ⟨y, w', hy, hw'⟩
    subst eu ew
    step as ⟨x', hx'⟩
    step with short_spec W x' as ⟨s, hs⟩
    step as ⟨t, ht⟩
    have : o.val.length + t.val.length ≤ Usize.max := by simp [ht]; omega
    step as ⟨o1, e1⟩
    step as ⟨y', hy'⟩
    step with short_spec W y' as ⟨s', hs'⟩
    step as ⟨t', ht'⟩
    have : o1.val.length + t'.val.length ≤ Usize.max := by simp [e1, ht, ht']; omega
    step as ⟨o2, e2⟩
    step as ⟨v', hv'⟩
    have lt : j.val < (A.zip K).length := by simp; omega
    have ex : item x' = A[j.val] := by simp [hx', Array.make, hx, a0]
    have ey : item y' = K[j.val] := by simp [hy', Array.make, hy, k0]
    refine ⟨_, rfl, ?_, ?_, by simp [e1, e2, ht, ht', h3]; omega, ?_⟩
    · rw [List.take_succ_eq_append_getElem lt]
      simp only [Paired] at h1 ⊢
      simp [hv', h1, Array.make, hx, hy, a0, k0]
    · simp only [items] at ec
      rw [← a1, ← k1, ← ec]; simp [hb1, hb0, ef, items, hu', hw']
    · rw [List.take_succ_eq_append_getElem lt, List.flatMap_append, ← List.append_assoc, ← h4, e2, e1]
      simp [ht, ht', hs, hs', ex, ey]
  · rintro it it' ⟨fr, o, v⟩ e ⟨h1, h2, -, h4⟩
    simp only [coordinator.pull_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, h1, h2, h4⟩

/-- The item lies in a held batch, whose sums have their numbers. -/
def Lies (b : Board) (x : Item) : Prop := ∃ s, b.batchOf x = some s ∧ x.index < count s.order x.kind ∧ s.handed.attempts.length = count s.order 0 ∧
  s.handed.kits.length = count s.order 1 ∧ s.handed.coins.length = count s.order 2 ∧ s.order.turn.val < 2 ^ 32 ∧ x.index < 512
theorem Frame.lies (hp : Row p) {U} (h : Frame p b U) {i x} (hx : (i, x) ∈ U) : Lies b x := by
  obtain ⟨s, a, u, v, -⟩ := h.ledger.items.2 _ hx
  obtain ⟨t, ht⟩ : ∃ t, b.batchOf x = some t := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨s, a, by simpa using u⟩)
  obtain rfl := same_batch h.ledger.batches.1 (List.mem_of_find?_eq_some ht) a (by rw [u]; simpa using List.find?_some ht)
  obtain ⟨f, -, -, l⟩ := h.ledger.batches.2 t a
  have := sizes hp
  refine ⟨t, ht, v, l.1, l.2.1, l.2.2, by have := f.2.2.2.2.2.1; omega, ?_⟩
  have := f.1; have := f.2.1; have := f.2.2.1
  have : count t.order x.kind ≤ 512 := by
    rcases k : x.kind with _ | _ | _ | k
    exacts [by show count _ 0 ≤ _; omega, by show count _ 1 ≤ _; omega, by show count _ 2 ≤ _; omega, by simp [count, nats, getElem!_neg]]
  dsimp only at v
  omega
theorem Out.lies (hp : Row p) {f} (h : Out p b f) {x} (hx : x ∈ Live.items f) : Lies b x :=
  h.frame.lies hp (List.mem_append_right _ (List.mem_map_of_mem hx))
theorem mem_items {f : Live} {x} (hx : x ∈ f.positions) : x.1 ∈ Live.items f ∧ x.2 ∈ Live.items f :=
  ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩), List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩)⟩
/-- The batch of an attempt, and what is kept of the attempt. -/
theorem attempt_at (W : Words64) (h : Core c b) (x : view.Name) (l : Lies b (item x)) (k : (item x).kind = 0) :
    ∃ s K, b.batchOf (item x) = some s ∧ b.kept (item x) = some K ∧ s.order.turn.val < 2 ^ 32 ∧ x.index.val < 512 ∧ Coordinator.of c x ⦃ r =>
      r.order = s.order ∧ ∃ lt : x.index.val < r.handed.attempts.val.length, IsKept c.record.profile r.handed.attempts.val[x.index.val] K ⦄ := by
  obtain ⟨s, e, lt, l0, -, -, t, i⟩ := l
  rw [k, ← l0] at lt
  have ek : s.handed.attempts[(item x).index]? = some s.handed.attempts[(item x).index] := List.getElem?_eq_getElem lt
  exact ⟨s, _, e, by rw [Board.kept, e, Option.bind_some, ek], t, i, spec_mono (of_spec W h x e) fun r hr => ⟨hr.2.1, forall₂_at hr.2.2.1.attempts ek⟩⟩
theorem kit_at (W : Words64) (h : Core c b) (x : view.Name) (l : Lies b (item x)) (k : (item x).kind = 1) :
    ∃ K, b.kit (item x) = some K ∧ Coordinator.of c x ⦃ r =>
      ∃ lt : x.index.val < r.handed.kits.val.length, HasKit c.record.profile r.handed.kits.val[x.index.val] K ⦄ := by
  obtain ⟨s, e, lt, -, l1, -⟩ := l
  rw [k, ← l1] at lt
  have ek : s.handed.kits[(item x).index]? = some s.handed.kits[(item x).index] := List.getElem?_eq_getElem lt
  exact ⟨_, by rw [Board.kit, e, Option.bind_some, ek], spec_mono (of_spec W h x e) fun r hr => forall₂_at hr.2.2.1.kits ek⟩
theorem first_spec (W : Words64) (h : Core c b) (S : U64) (μ : Digest) (coin : view.Name) (v : Slice (Std.Array view.Name 2#usize)) {l}
    (e : Paired v.val l) (hl : l.length ≤ 16) (hc : Lies b (item coin) ∧ (item coin).kind = 2) (ha : ∀ x ∈ l, Lies b x.1 ∧ x.1.kind = 0) :
    Coordinator.first c S μ coin v ⦃ r => bytes r.val = listDigest (bytes c.record.«name».val) S.val (bytes μ.val) (item coin)
      (((b.batchOf (item coin)).bind (·.handed.coins[(item coin).index]?)).getD [])
      (l.map fun y => (attemptDigest y.1 ((b.kept y.1).elim [] (shownBytes ·.w)), y.2)) ⦄ := by
  have := umax W
  have lv := e.length
  unfold Coordinator.first Coordinator.first_loop
  refine spec_bind (Pₘ := fun d : alloc.vec.Vec (Digest × view.Name) => d.val.map (fun x => (bytes x.1.val, item x.2)) =
    l.map fun y => (attemptDigest y.1 ((b.kept y.1).elim [] (shownBytes ·.w)), y.2)) ?_ fun d hd => ?_
  · refine index_loop _ (fun j (d : alloc.vec.Vec (Digest × view.Name)) => d.val.map (fun x => (bytes x.1.val, item x.2)) =
      (l.take j).map fun y => (attemptDigest y.1 ((b.kept y.1).elim [] (shownBytes ·.w)), y.2)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' d hj ei hd
      have hj : j.val < l.length := by simpa [lv] using hj
      obtain ⟨x, y, ev, ex, ey⟩ := e.at hj
      obtain ⟨s, K, -, eK, -, -, of⟩ := attempt_at W h x (ex ▸ (ha _ (List.getElem_mem hj)).1) (ex ▸ (ha _ (List.getElem_mem hj)).2)
      have ld : d.val.length ≤ 16 := by have := congrArg List.length hd; simp at this; omega
      simp only [Coordinator.first_loop.body, ei, bind_tc_ok]
      step as ⟨a, h1⟩
      step as ⟨n, h2⟩
      obtain rfl : n = x := by simp [h2, h1, ev]
      step with of as ⟨r, hr, lt, hK⟩
      step as ⟨a1, h3⟩
      step as ⟨n1, h4⟩
      obtain rfl : n1 = n := by simp [h4, h3, ev]
      step as ⟨k, hk⟩
      step with commitment_spec W k.w.deref (by rw [deref_val, hk]; exact hK.w) as ⟨w, hw⟩
      step as ⟨a2, h5⟩
      step as ⟨n2, h6⟩
      step with attempt_spec W n2 as ⟨g, hg⟩
      step as ⟨a3, h7⟩
      step as ⟨n3, h8⟩
      step as ⟨d', hd'⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hj, List.map_append, ← hd, hd']
      simp [hg, hw, h8, h7, h6, h5, ev, ← ex, ← ey, eK]
    · intro it it' d ei hd
      simp only [Coordinator.first_loop.body, ei, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lv])] at hd⟩
  obtain ⟨s, es, lt, -, -, l2, -⟩ := hc.1
  rw [hc.2, ← l2] at lt
  step with of_spec W h coin es as ⟨r, hr⟩
  have co := hr.2.2.1.coins.1
  have : coin.index.val < r.handed.coins.val.length := by have := congrArg List.length co; simp [owned] at this; exact this ▸ lt
  step as ⟨u, hu⟩
  have ld : d.val.length ≤ 16 := by have := congrArg List.length hd; simp at this; omega
  refine spec_mono (list_spec W _ S μ coin u.deref d.deref (by simp; omega)) fun y hy => ?_
  rw [hy, deref_val, deref_val, hd, es, Option.bind_some, ← co, owned, List.getElem?_map, show (item coin).index = coin.index.val from rfl,
    List.getElem?_eq_getElem this, hu]
  rfl

attribute [local irreducible] newest older in
theorem resume_spec (W : Words64) (h : At c b) (m : Room (2 ^ 36) b) : Coordinator.resume c ⦃ Gave next c (b.resume c.record) ⦄ := by
  have := umax W
  have row := h.core.row
  have fit := resume_fit row h.fit
  have hm := h.plain.2.2.2.2
  have hr := h.run
  unfold Coordinator.resume
  unfold Board.resume at fit ⊢
  rcases em : c.message with _ | ⟨i, μ⟩ <;> rw [em] at hm <;> simp only [hm, Option.map_none, Option.map_some] at fit ⊢
  · exact (spec_ok _).2 ⟨rfl, moved_refl h⟩
  rcases e : b.run with _ | f <;> rcases e' : c.run with _ | r <;> rw [e, e'] at hr <;> cases hr <;> simp only [e] at fit ⊢
  swap
  · exact (spec_ok _).2 ⟨rfl, moved_refl h⟩
  obtain ⟨x, hx⟩ : ∃ x, b.pools[i.val]? = some x := ⟨_, List.getElem?_eq_getElem (h.fit.message _ hm)⟩
  obtain ⟨lt, px⟩ := forall₂_at h.pools hx
  obtain ⟨fa, fk, fc, ef, ea, ek, ec⟩ := IsPool.free px
  have la : fa.val.length = x.attempts.length := by simp [← ea, items]
  have lk : fk.val.length = x.kits.length := by simp [← ek, items]
  have fr := h.fit.idle e
  obtain ⟨-, ow, k0, k1, k2⟩ := fr.pools.2 x (List.mem_of_getElem? hx)
  have lo := (m.2.2.2 x (List.mem_of_getElem? hx)).1
  have free : ∀ y ∈ Pool.items x, Lies b y := fun y hy => fr.lies row (i := i.val)
    (List.mem_flatMap.2 ⟨(x, i.val), List.mem_zipIdx_iff_getElem?.2 hx, List.mem_map_of_mem hy⟩)
  have s16 := h.fit.plain.1.2.2.1
  simp only [hx, Option.elim, uncurry_apply_pair] at fit ⊢
  step as ⟨q, back, hq, hb⟩
  have same : Moved c { c with pools := back q, message := some (i, μ), run := none } b := by
    rw [show back q = c.pools from alloc.vec.Vec.ext _ _ (by rw [hb, hq]; simp), ← em, ← e']; exact moved_refl h
  step as ⟨v, hv⟩
  step as ⟨i1, h1⟩
  step as ⟨v1, hv1⟩
  step as ⟨n, hn⟩
  have en : n.val = ((x.attempts.zip x.kits).take b.schedule.length.val).length := by
    simp [hn, h1, hv, hv1, hq, ef, la, lk, h.plain.1, min_assoc]
  have ps : (x.attempts.zip x.kits).take b.schedule.length.val = (x.attempts.zip x.kits).take n.val := by rw [en, List.length_take, ← List.take_take, List.take_length]
  rw [← en] at fit ⊢
  split
  · rw [Option.filter_eq_none_iff.2 fun _ _ => by rw [h.plain.1]; simpa using ‹_›]
    exact (spec_ok _).2 ⟨rfl, same⟩
  have least : b.schedule.least.val ≤ n.val := by rw [h.plain.1]; scalar_tac
  step as ⟨v2, hv2⟩
  step as ⟨em', hem⟩
  have ev2 : v2 = fc := by simp [hv2, hq, ef]
  split
  · rw [show x.coins = [] by rw [← ec, ← ev2, items]; simpa [hem] using ‹em' = true›]
    exact (spec_ok _).2 ⟨rfl, same⟩
  obtain ⟨coin, tl, et⟩ : ∃ coin tl, fc.val = coin :: tl := List.exists_cons_of_ne_nil (by rw [← ev2]; simpa [hem] using ‹¬ em' = true›)
  have ec' : x.coins = item coin :: tl.map item := by rw [← ec, items, et]; rfl
  simp only [ec', List.head?_cons, Option.filter_some, least, decide_true, if_true, ps] at fit ⊢
  have : 1 ≤ signer.MOST_ENTRIES.val := by simp [signer.MOST_ENTRIES]
  step as ⟨i3, h3⟩
  have h3 : i3.val = 255 := by simp [h3, signer.MOST_ENTRIES]
  step with newest_spec W row q.owed i3 (hq ▸ px.2.2.2) ow (by omega) (by omega) as ⟨od, rest, hod, hrest⟩
  rw [h3] at hod hrest
  have lod : od.val.length ≤ 301 * 255 := by
    rw [← bytes_length, hod]
    exact (owed_le row fun e he => ow e (mem_newest he)).trans (Nat.mul_le_mul_left _ (newest_le ..))
  step as ⟨v4, b1, hv4, hb1⟩
  have ev4 : v4.val = coin :: tl := by simp [hv4, hq, ef, et]
  step with remove_spec _ v4 0#usize (by simp [ev4]) as ⟨cn, v5, hcn, hv5⟩
  obtain rfl : cn = coin := by simp [hcn, ev4]
  rw [vec_clone, bind_tc_ok]
  step as ⟨i4, h4⟩
  step as ⟨s, hs⟩
  have : od.val.length + s.val.length ≤ Usize.max := by simp [hs]; omega
  step as ⟨o1, e1⟩
  step with short_spec W cn as ⟨a, ha⟩
  step as ⟨s1, hs1⟩
  have : o1.val.length + s1.val.length ≤ Usize.max := by simp [e1, hs, hs1]; omega
  step as ⟨o2, e2⟩
  have n1 : n.val ≤ x.attempts.length ∧ n.val ≤ x.kits.length ∧ n.val ≤ 16 := by rw [en]; simp; omega
  step with pull_spec W (b1 v5) n o2 (A := x.attempts) (K := x.kits) (N := tl.map item) (by simp [hb1, hq, ef, ea, ek, items, hv5, ev4]; exact ⟨ea, ek⟩)
    n1.1 n1.2.1 n1.2.2 (by simp [e2, e1, hs, hs1]; omega) as ⟨ps', a2, o3, hp, ha2, ho3⟩
  have c1 := h.core.pool hx (pulled n.val) (back { q with free := a2, owed := rest }) (y := { q with free := a2, owed := rest }) (by rw [hb]; simp)
    ⟨hq ▸ px.1, hq ▸ px.2.1, by simp [ha2, pulled, ec'], hrest⟩
  have c1 : Core { c with pools := back { q with free := a2, owed := rest }, message := some (i, μ), run := none } (b.inPool i.val (pulled n.val)) := by
    rw [← em, ← e']; exact c1
  refine spec_bind (first_spec W c1 q.signers μ cn ps'.deref (by rw [deref_val]; exact hp) (by simp; omega)
    ⟨free _ (by simp [Pool.items, ec']), k2 _ (by simp [ec'])⟩ fun y hy => ?_) fun d hd => ?_
  · have := (List.of_mem_zip (List.mem_of_mem_take hy)).1
    exact ⟨free _ (by simp [Pool.items, this]), k0 _ this⟩
  simp only [lift, bind_tc_ok]
  have cl : c.counts.lists.val < 2 ^ 63 := by have := m.1 b.counts.lists (by simp); rw [h.plain.2.1] at this; exact this.trans (by norm_num)
  step as ⟨i5, h5⟩
  have ⟨p1, p2, p3, p4, _⟩ := h.plain
  refine ⟨?_, ⟨h.fixed, ⟨p1, by simp [p2, tally, h5], p3, p4, hm⟩, c1.pools, h.batches, .some ⟨⟨rfl, rfl, hp⟩, ⟨?_, rfl, hod⟩, .nil,
    ⟨rfl, .nil, .none, rfl⟩, by simp [Array.repeat, nats], by simp [alloc.slice.Slice.into_vec, Array.make, view.LIST]⟩, fit⟩, Same.refl c⟩
  · simp only [Matches, next, Next.list.injEq]
    rw [ho3, e2, e1, hs1, hs]
    have : byte view.LIST :: [byte i4] = le 1 0 ++ le 1 n.val := by rw [h4, low_byte, view.LIST]; rfl
    simp only [bytes_append, hod, ha, Array.val_to_slice, Array.make, Array.from_val, bytes_cons, bytes_nil, this, List.append_assoc]
  · rw [hd, hq, px.1]; rfl
theorem begin_spec (W : Words64) (h : At c b) (s : Small b) (S : U64) (ctx M : Slice U8) :
    Coordinator.begin c S ctx M ⦃ Gave next c (b.begin c.record S.val (bytes ctx.val) (bytes M.val)) ⦄ := by
  have no : b.begin c.record S.val (bytes ctx.val) (bytes M.val) = (.error .Order, b) →
      ok (core.result.Result.Err Abort.Order, c) ⦃ Gave next c (b.begin c.record S.val (bytes ctx.val) (bytes M.val)) ⦄ :=
    fun e => e ▸ (spec_ok _).2 ⟨rfl, moved_refl h⟩
  unfold Coordinator.begin frazil.key.Group.impl.tr
  rw [bind_tc_ok]
  step with Mldsa.mu_spec c.record.group.tr ctx M as ⟨o, ho, ho'⟩
  rcases o with _ | μ
  · refine no ?_
    unfold Board.begin
    split
    · rw [if_pos (by by_contra k; simpa using ho.2 (by simpa using k))]
    · rfl
  have eμ : bytes μ.val = muOf c.record.group (bytes ctx.val) (bytes M.val) := by rw [muOf, bytes_length]; exact ho' μ rfl
  have hr := h.run
  rcases e : b.run with _ | f <;> rcases e' : c.run with _ | r <;> rw [e, e'] at hr <;> cases hr <;>
    simp only [core.option.Option.is_some, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true]
  swap
  · exact no (by unfold Board.begin; rw [e]; split <;> simp_all)
  refine spec_bind (pool_spec h.core h.fit.pools.1 S) fun r hr => ?_
  rcases ep : b.poolOf S.val with _ | i <;> rw [ep] at hr
  · subst hr
    simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      using no (by unfold Board.begin; rw [ep])
  obtain ⟨j, rfl, rfl⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Board.begin, ep, e]
  rw [if_neg (by have := ho.1 rfl; simp; omega), ← eμ]
  obtain ⟨x, hx, -⟩ := poolOf_some ep
  have ⟨p1, p2, p3, p4, _⟩ := h.plain
  have a : At { c with message := some (j, μ), run := none } { b with message := some (j.val, bytes μ.val), run := none } :=
    ⟨h.fixed, ⟨p1, p2, p3, p4, rfl⟩, h.pools, h.batches, .none, fit_idle
      ⟨h.fit.plain, h.fit.pools, (h.fit.idle e).ledger, by rintro _ ⟨⟩; exact (List.getElem?_eq_some_iff.1 hx).1⟩ rfl⟩
  exact spec_mono (resume_spec W a ((small_room s).mono (by norm_num))) fun _ k => gave_after (Same.refl c) k

end Refine.OutsideTables.Desk.Proof
