import Refine.Yedoma.Proof.Coordinator.Picks
/-! # The code plans the order of the books -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical Planning
open Refine.SeedEngine (Matches Words64)

theorem take_sum_succ (l : List ℕ) (k : ℕ) (h : k < l.length) : (l.take (k + 1)).sum = (l.take k).sum + l[k]! ∧ (l.take (k + 1)).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l (k + 1)
  rw [getElem!_pos l k h]
  exact ⟨List.sum_take_succ l k h, by omega⟩
theorem resize_val {α : Type} (l : List α) (n : ℕ) (x : α) : l.resize (l.length + n) x = l ++ .replicate n x := by
  simp [List.resize, List.take_of_length_le]
variable [Engine]

theorem classes_loop (c : coordinator.Coordinator) (n : Usize) (K F : alloc.vec.Vec (alloc.vec.Vec Usize)) (load kept fresh : alloc.vec.Vec Usize)
    (lead : Bool) (on' : U32) (p : Profile) (s : Shares) (hn : n.val = classes p) (hlead : lead = true ↔ 0 < p.leaders)
    (hk : placesIn K.val = (Books.of c).free p .Kept) (hf : placesIn F.val = (Books.of c).free p .Fresh)
    (h1 : nats load.val = s.load) (h2 : nats kept.val = s.kept) (h3 : nats fresh.val = s.fresh) (fair : Bounds p (placesIn K.val) (placesIn F.val) s) :
    coordinator.Coordinator.impl.parts_loop ⟨0#usize, n⟩ c (Array.make 2#usize [K, F]) load kept fresh lead
      ⟨on', .new _, .new _, .new _, 0#usize⟩ ⦃ o c' => let all := List.range (classes p)
      Locked c' c (all.flatMap fun a => (placesIn K.val)[a]!.take s.load[a]! ++ (placesIn F.val)[a]!.take s.load[a]!) ∧
      Order.of o = ⟨on', all.flatMap fun a => .replicate s.kept[a]! (inClass p a), all.flatMap fun a => .replicate s.fresh[a]! (inClass p a),
        all.flatMap fun a => (List.range s.load[a]!).map fun i =>
          ((Books.of c).pick (placesIn K.val) s.kept a i, (Books.of c).pick (placesIn F.val) s.fresh a i), 0⟩ ∧
      o.kept.val.length ≤ 64 ∧ o.fresh.val.length ≤ 64 ∧ o.attempts.val.length ≤ 64 ⦄ := by
  unfold coordinator.Coordinator.impl.parts_loop
  have big := usize_big
  obtain ⟨⟨l1, l2, l3⟩, ⟨s1, s2, s3⟩, -, -⟩ := fair
  have lk : K.val.length = classes p := by rw [← places_len, hk, free_length_code]
  have lf : F.val.length = classes p := by rw [← places_len, hf, free_length_code]
  have m1 : load.val.length = classes p := by rw [← nats_len, h1, l1]
  have m2 : kept.val.length = classes p := by rw [← nats_len, h2, l2]
  have m3 : fresh.val.length = classes p := by rw [← nats_len, h3, l3]
  refine index_loop _ (fun m (x : coordinator.Coordinator × items.Order) => let all := List.range m
      Locked x.1 c (all.flatMap fun a => (placesIn K.val)[a]!.take s.load[a]! ++ (placesIn F.val)[a]!.take s.load[a]!) ∧
      Order.of x.2 = ⟨on', all.flatMap fun a => .replicate s.kept[a]! (inClass p a), all.flatMap fun a => .replicate s.fresh[a]! (inClass p a),
        all.flatMap fun a => (List.range s.load[a]!).map fun i =>
          ((Books.of c).pick (placesIn K.val) s.kept a i, (Books.of c).pick (placesIn F.val) s.fresh a i), 0⟩ ∧
      x.2.kept.val.length = (s.kept.take m).sum ∧ x.2.fresh.val.length = (s.fresh.take m).sum ∧ x.2.attempts.val.length = (s.load.take m).sum)
    _ _ _ _ (by simp) ⟨⟨_, rfl, List.ext_getElem (by simp [lock, known]) (by simp [lock, known])⟩, by simp [Order.of], by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, o⟩ hi e ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    obtain ⟨a1, b1⟩ := take_sum_succ s.load i.val (by omega)
    obtain ⟨a2, b2⟩ := take_sum_succ s.kept i.val (by omega)
    obtain ⟨a3, b3⟩ := take_sum_succ s.fresh i.val (by omega)
    have e1 : s.load[i.val]! = (load.val[i.val]'(by omega)).val := by rw [← h1, nats_get]
    have e2 : s.kept[i.val]! = (kept.val[i.val]'(by omega)).val := by rw [← h2, nats_get]
    have e3 : s.fresh[i.val]! = (fresh.val[i.val]'(by omega)).val := by rw [← h3, nats_get]
    simp only [coordinator.Coordinator.impl.parts_loop.body, e, bind_tc_ok]
    refine bind_with (fun y : Usize × Usize => New.of ⟨y.1, y.2⟩ = inClass p i.val) ?_ ?_
    · simp only [inClass, ← hlead]; cases lead <;> exact (spec_ok _).2 rfl
    rintro ⟨j, j1⟩ hj
    step as ⟨i4, e4⟩
    obtain rfl : i4 = o.kept.len := by simpa using e4
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨v, hv⟩
    · rfl
    step as ⟨i7, e7⟩
    obtain rfl : i7 = o.fresh.len := by simpa using e7
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨v1, hv1⟩
    · rfl
    step as ⟨i10, e10⟩
    step as ⟨v2, hv2⟩
    obtain rfl : v2 = K := by simpa using hv2
    step as ⟨v3, hv3⟩
    step as ⟨v4, hv4⟩
    obtain rfl : v4 = F := by simpa using hv4
    step as ⟨v5, hv5⟩
    have k3 : nats v3.val = (placesIn v2.val)[i.val]! := by rw [places_get (by omega), hv3]
    have k5 : nats v5.val = (placesIn v4.val)[i.val]! := by rw [places_get (by omega), hv5]
    rw [e6, vec_len_val, resize_val, e5, ← e2] at hv
    rw [e9, vec_len_val, resize_val, e8, ← e3] at hv1
    have n10 : i10.val = s.load[i.val]! := by rw [e1, e10]
    refine bind_with _ (attempts_spec x c _ _ i10 _ _ _ _ g1 (by rw [deref_val, k3, hk]; exact (free_mem _ _ _).2)
      (by rw [deref_val, k5, hf]; exact (free_mem _ _ _).2) (by simp; omega) (by simp; omega) (by dsimp only; omega)) ?_
    rintro ⟨x1, _⟩ ⟨q1, w, rfl, q2⟩
    simp only [deref_val, k3, k5, n10, vec_len_val, g3, g4] at q1 q2
    have lw : w.val.length = o.attempts.val.length + s.load[i.val]! := by simpa using congrArg List.length q2
    simp only [Order.of, Order.mk.injEq] at g2
    obtain ⟨r1, r2, r3, r4, r5⟩ := g2
    refine (spec_ok _).2 ⟨_, rfl, by simpa only [List.range_succ, List.flatMap_append, List.flatMap_singleton] using q1, ?_,
      by simp only [hv, List.length_append, List.length_replicate]; omega,
      by simp only [hv1, List.length_append, List.length_replicate]; omega, by dsimp only; omega⟩
    simp only [Order.of, Order.mk.injEq, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← r2, ← r3, ← r4, hv, hv1,
      List.map_append, List.map_replicate]
    exact ⟨r1, by rw [← hj], by rw [← hj], q2, r5⟩
  · rintro it it' ⟨x, o⟩ e ⟨g1, g2, g3, g4, g5⟩
    simp only [coordinator.Coordinator.impl.parts_loop.body, e, bind_tc_ok]
    dsimp only at g3 g4 g5
    rw [hn] at g1 g2
    rw [List.take_of_length_le (by omega)] at g3 g4 g5
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, by omega, by omega, by omega⟩
theorem parts_spec (hw : Words64) (c : coordinator.Coordinator) (size : Usize) (hp : (prof c).Valid)
    (hs : ∀ x ∈ (Books.of c).parts, x.new.Fits (prof c)) (ht : c.turn.val ≤ 32) (hl : c.parts.val.length < 2 ^ 50) (hz : size.val ≤ 64) :
    coordinator.Coordinator.impl.parts c size ⦃ o c' => let x := (Books.of c).plan (prof c) size.val
      Order.of o = x.1 ∧ Books.of c' = x.2 ∧ (∃ t v, c' = { c with turn := t, parts := v }) ∧
      o.kept.val.length ≤ 64 ∧ o.fresh.val.length ≤ 64 ∧ o.attempts.val.length ≤ 64 ⦄ := by
  unfold coordinator.Coordinator.impl.parts
  have big := usize_big
  refine bind_with _ (free_spec hw c .Kept hp hs) fun K hk => ?_
  refine bind_with _ (free_spec hw c .Fresh hp hs) fun F hf => ?_
  have lk : K.val.length = classes (prof c) := by rw [← places_len, hk, free_length_code]
  have lf : F.val.length = classes (prof c) := by rw [← places_len, hf, free_length_code]
  have bound : ∀ k, ∀ f ∈ (Books.of c).free (prof c) k, f.length ≤ 2 ^ 50 := fun k f h => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have := (free_mem (p := prof c) (Books.of c) k i).1
    rw [getElem!_pos _ i hi] at this
    exact this.trans (by simpa [Books.of] using hl.le)
  have fair (ahead : Bool) (t : ℕ) (h : t ≤ 32) := shares_fair_code (ahead := ahead) hp ((places_len _).trans lk) ((places_len _).trans lf) hz h
  refine bind_with _ (shares_spec hw c size K F c.ahead hp lk lf (hk ▸ bound _) (hf ▸ bound _) hz ht) ?_
  rintro ⟨⟨a, b, d⟩, _⟩ ⟨h1, h2, h3, t1, rfl, h4⟩
  have f1 := fair c.ahead _ ht
  obtain ⟨s1, s2, s3⟩ := f1.sums
  have f2 := f1.turn
  dsimp only at h1 h2 h3 h4 ⊢
  rw [← h1] at s1
  rw [← h2] at s2
  rw [← h3] at s3
  step as ⟨i, hi⟩
  · simp only [deref_val]; omega
  step as ⟨i1, hi1⟩
  · simp only [deref_val]; omega
  simp only [deref_val] at hi hi1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  · simp only [deref_val]; omega
  simp only [deref_val] at hi3
  step as ⟨i4, hi4⟩
  generalize hfirst : shares (prof c) size.val (placesIn K.val) (placesIn F.val) c.ahead c.turn.val = first at *
  generalize hs' : (if first.load.sum + first.kept.sum + first.fresh.sum = 0 then
    shares (prof c) size.val (placesIn K.val) (placesIn F.val) false first.turn else first) = s
  refine bind_with (fun y : coordinator.Coordinator × alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec Usize =>
    nats y.2.1.val = s.load ∧ nats y.2.2.1.val = s.kept ∧ nats y.2.2.2.val = s.fresh ∧ Turned y.1 c s.turn ∧
      Bounds (prof c) (placesIn K.val) (placesIn F.val) s) ?_ ?_
  · rw [← h1, ← h2, ← h3] at hs'
    split
    · next z =>
      rw [if_pos (by scalar_tac)] at hs'
      refine bind_with _ (shares_spec hw { c with turn := t1 } size K F false hp lk lf (hk ▸ bound _) (hf ▸ bound _) hz (by dsimp only; omega)) ?_
      rintro ⟨y, _⟩ ⟨g1, g2, g3, t2, rfl, g4⟩
      rw [← hs', ← h4]
      exact (spec_ok _).2 ⟨g1, g2, g3, ⟨_, rfl, g4⟩, fair _ _ (by omega)⟩
    · next z =>
      rw [if_neg (by scalar_tac)] at hs'
      rw [← hs']
      exact (spec_ok _).2 ⟨h1, h2, h3, ⟨_, rfl, h4⟩, f1⟩
  rintro ⟨_, load, kept, fresh⟩ ⟨g1, g2, g3, ⟨t, rfl, g4⟩, g5⟩
  refine bind_with _ (classes_spec hw { c with turn := t } hp) ?_
  rintro ⟨n, lead⟩ ⟨hn, hlead⟩
  refine bind_with (fun y : coordinator.Coordinator × U32 => y = ({ c with turn := t },
    if (prof c).fixed ∧ (prof c).t < (prof c).m then c.online else 0#u32)) ?_ ?_
  · simp only [Profile.of, UScalar.lt_equiv]
    split
    · split <;> simp [*]
    · simp [*]
  rintro _ rfl
  refine spec_mono (classes_loop { c with turn := t } n K F load kept fresh lead _ (prof c) s hn hlead hk hf g1 g2 g3 g5) ?_
  rintro ⟨o, _⟩ ⟨⟨v, rfl, q1⟩, q2, q3⟩
  simp only [Books.plan, ← hk, ← hf]
  change _ = _ at hfirst
  have e0 : shares (prof c) size.val (placesIn K.val) (placesIn F.val) (Books.of c).ahead (Books.of c).turn = first := hfirst
  rw [e0, hs']
  refine ⟨q2, ?_, ⟨_, _, rfl⟩, q3⟩
  simp only [Books.of, q1, g4]
  rfl

theorem order_spec (hw : Words64) (c : coordinator.Coordinator) (attempts : Usize) (salts : Slice (alloc.vec.Vec U8))
    (hp : (prof c).Valid) (hs : (Books.of c).Sound (prof c)) (hl : Loose (.of c)) :
    coordinator.Coordinator.order c attempts salts ⦃ r c' =>
      let x := (Books.of c).order (prof c) c.work.isSome attempts.val (owned salts.val)
      Matches (fun a o => Order.of a.1 = o ∧ a.2 = x.2.call c.group.kid c.setup o (owned salts.val)) r x.1 ∧ Holds c' c x.2 ⦄ := by
  unfold coordinator.Coordinator.order
  have big := max64 hw
  have hsl := valid_slots hp
  have most : profile.MOST.val = 64 := by simp [profile.MOST]
  have e0 : (prof c).slots = c.group.profile.slots.val := rfl
  have er : (Books.of c).ready.length = c.ready.val.length := by simp [Books.of]
  have l1 : c.parts.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 _ (by simp : (Books.of c).parts.length ∈ _)
  have l2 : c.ready.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 _ (by simp : (Books.of c).ready.length ∈ _)
  have l3 : c.asked.val ≤ c.stale.val.length := by simpa [Books.of] using hs.numbers.1
  simp only [lift, bind_tc_ok]
  generalize hlack : core.num.Usize.saturating_sub attempts c.ready.len = lacking
  have el : lacking.val = attempts.val - (Books.of c).ready.length := by rw [← hlack, sat_val, er, vec_len_val]
  unfold Books.order
  simp only [← el]
  split
  · next h =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, core.option.Option.is_some] at h
    rw [if_pos (by rcases h with (h | h) | h; exacts [.inl h, .inr (.inl (by rw [h]; rfl)), .inr (.inr (.inl (by scalar_tac)))])]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  next h =>
  simp only [Bool.or_eq_true, decide_eq_true_eq, core.option.Option.is_some, not_or] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2' : attempts.val ≠ 0 := by scalar_tac
  have h3' : lacking.val ≤ 64 := by scalar_tac
  refine bind_with (fun y : Usize => y.val = max lacking.val 1) (by split <;> simp <;> scalar_tac) fun y hy => ?_
  refine bind_with _ (whole_spec y _ hsl.1 (by omega)) fun size hsize => ?_
  rw [hy, ← e0] at hsize
  rw [← hsize]
  split
  · next g =>
    rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  next g =>
  have g' : size.val ≤ 64 := by scalar_tac
  have held : party.MOST_HELD.val = 4096 := by simp [party.MOST_HELD]
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  split
  · rw [if_pos (by rw [er]; scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have room : c.ready.val.length + size.val ≤ 1024 := by scalar_tac
  rw [if_neg (show ¬ (c.work.isSome = true ∨ attempts.val = 0 ∨ 64 < lacking.val ∨ 64 < size.val ∨ 1024 < (Books.of c).ready.length + size.val) by
    rintro (h | h | h | h | h); exacts [h1 h, h2' h, by omega, by omega, by omega])]
  refine bind_with _ (take_salts_spec salts) ?_
  rintro (v | e) hr
  swap
  · obtain ⟨rfl, hr⟩ := hr
    rw [if_pos (show (∃ s ∈ owned salts.val, s.length ≠ 64) ∨ (owned salts.val).length ≠ (prof c).m from .inl hr)]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  obtain ⟨hr, hv⟩ := hr
  have lv : v.val.length = (owned salts.val).length := by simp [hv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  split
  · next k =>
    rw [if_pos (show (∃ s ∈ owned salts.val, s.length ≠ 64) ∨ (owned salts.val).length ≠ (prof c).m from
      .inr (by rw [← lv]; change _ ≠ c.group.profile.m.val; scalar_tac))]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  next k =>
  rw [if_neg (show ¬ ((∃ s ∈ owned salts.val, s.length ≠ 64) ∨ (owned salts.val).length ≠ (prof c).m) by
    rw [← lv]; push Not; exact ⟨hr, by change _ = c.group.profile.m.val; scalar_tac⟩)]
  step as ⟨s, hs1⟩
  step as ⟨w, hw1⟩
  · intros; rfl
  have ew : w.val = c.stale.val.drop c.asked.val := by rw [← hs1, hw1]; rfl
  have eb : Books.of { c with stale := w, asked := 0#usize } =
      { Books.of c with stale := (Books.of c).stale.drop (Books.of c).asked, asked := 0 } := by simp [Books.of, ew]
  refine bind_with _ (parts_spec hw { c with stale := w, asked := 0#usize } size hp (fun x hx => (hs.parts x hx).1) hs.numbers.2 l1 g') ?_
  rintro ⟨o, _⟩ ⟨q1, q2, ⟨t, u, rfl⟩, q3, q4, q5⟩
  rw [eb] at q1 q2
  generalize Books.plan _ _ _ = x at q1 q2 ⊢
  obtain ⟨x1, x2⟩ := x
  dsimp only at q1 q2 ⊢
  subst q1 q2
  step as ⟨all, hall⟩
  refine bind_with (fun y : Usize => y.val = if (prof c).flat ∧ ¬ (prof c).fixed then 3 else 4) ?_ fun share hshare => ?_
  · simp only [Profile.of]
    split
    · split <;> simp [*]
    · simp [*]
  have b1 : 3 ≤ share.val ∧ share.val ≤ 4 := by rw [hshare]; split <;> omega
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have b2 : i4.val ≤ all.val + share.val - 1 := h4 ▸ Nat.div_le_self _ _
  have b3 : i6.val ≤ all.val := h6 ▸ Nat.div_le_self _ _
  have b4 : all.val ≤ 2 ^ 50 + 64 := by simp only [vec_len_val] at hall; omega
  step as ⟨wanted, hwant⟩
  · omega
  step as ⟨i9, h9⟩
  refine bind_with _ (((onOrders hw).2.2 { o with gates := i9 } (by simp only [Order.Small, Order.of, List.length_map, lanes]; omega)).1)
    fun body hbody => ?_
  have eo : Order.of { o with gates := i9 } = { Order.of o with gates := i9.val } := rfl
  rw [← hshare]
  have eg : i9.val = min (upTo ((Books.of { c with stale := w, asked := 0#usize, turn := t, parts := u }).ready.length +
      (Order.of o).attempts.length) share.val + ((Books.of { c with stale := w, asked := 0#usize, turn := t, parts := u }).ready.length +
      (Order.of o).attempts.length) / (3 * share.val) - (Books.of { c with stale := w, asked := 0#usize, turn := t, parts := u }).gates.length) 64 := by
    simp [h9, sat_val, hwant, h4, h6, h5, hall, most, upTo, Books.of, Order.of]
  refine (spec_ok _).2 ⟨⟨by rw [eo, eg], ?_⟩, rfl, rfl⟩
  rw [← eg, ← eo, Books.call, ← hbody, unbytes_bytes, vec_of_val, ← hv, vec_of_val]
  rfl

end Refine.Yedoma.Proof.Coordinator
