import Refine.Ogive.Proof.Chain.Walk
import Refine.Ogive.Proof.Lists.Pick
/-! # The bodies of a Flags request -/
noncomputable section
namespace Refine.Ogive.Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Rime.Tie (slice_index array_index vec_index)
variable [X : ogive.Ext] {φ : Fns} (hX : Computes φ) {xg : group.Group} {g : Group} {xp : pool.Pool} {p : Pool} {y : list.List}
  {l : Listing} (hg : IsGroup xg g) (hp : IsPool g.τ xp p) (hl : Mid g.τ y l)

/-- The places from a to b - 1 that have a pick. -/
def picked (φ : Fns) (g : Group) (l : Listing) (a n : ℕ) : List (ℕ × Pick) :=
  (List.range' a n).filterMap fun k => (l.pick φ g k).map (k, ·)
def IsPicked (τ : Terms) (x : Usize × group.Pick) (z : ℕ × Pick) : Prop := x.1.val = z.1 ∧ IsPick τ x.2 z.2
omit X in
theorem picked_length (a n) : (picked φ g l a n).length ≤ n := (List.length_filterMap_le ..).trans (by simp)
omit X in
theorem picked_lt {a n z} (h : z ∈ picked φ g l a n) : z.1 < a + n := by
  obtain ⟨k, hk, e⟩ := List.mem_filterMap.1 h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (List.mem_range'_1.1 hk).2
omit X in
theorem walk_places (link s) (w : List ((ℕ × Pick) × ℕ)) (z : Walk) :
    ((w.foldl (walk φ g p link l s) z).places.map (·.k)) = z.places.map (·.k) ++ w.map (·.1.1) := by
  induction w generalizing z with
  | nil => simp
  | cons a w ih => rw [List.foldl_cons, ih]; simp [walk]
/-- The string of step 3 for s places. -/
def fill (φ : Fns) (p : Pool) (l : Listing) (s : ℕ) : Bytes := if l.slots = 0 then zeros ((s + 7) / 8 + 32 * s + 1600 * l.slots)
  else p.links[0]!.H φ "fill" [l.opened, le 2 p.i, p.taken] ((s + 7) / 8 + 32 * s + 1600 * l.slots)
def walked (φ : Fns) (g : Group) (p : Pool) (link : Bytes) (l : Listing) (w : List (ℕ × Pick)) : Walk :=
  w.zipIdx.foldl (walk φ g p link l w.length) ⟨fill φ p l w.length, 0, l.chain.ch, l.chain.places⟩
omit X in
theorem bodies_eq (link n) : bodies φ g p link l n = ({ l with done := l.done + n, chain :=
    ⟨(walked φ g p link l (picked φ g l l.done n)).ch, l.chain.far, (walked φ g p link l (picked φ g l l.done n)).places⟩ },
    trimBits (walked φ g p link l (picked φ g l l.done n)).out (picked φ g l l.done n).length) := rfl
omit X in
theorem trim_cases : ∀ (o : Fin 256) (j : Fin 8), o.val &&& (2 ^ j.val - 1) = o.val % 2 ^ j.val % 256 := by decide +kernel
include hX hg hl
theorem picks_loop (b : Usize) (hab : y.done.val ≤ b.val) (hb : b.val ≤ l.attempts.length) :
    chain.bodies_loop0 { start := y.done, «end» := b } xg.terms.form xg.terms.row xg.terms.t xg.terms.n xg.terms.team xg.terms.blocks xg.did xg.gid xg.sid xg.ids xg.images xg.a
      xg.pk xg.tr xg.public xg.steering xg.sampler xg.scale xg.trials
      y.name y.pool y.d1 y.mu y.slots y.attempts y.step y.coin y.opened y.done y.stage y.chain (alloc.vec.Vec.new _) ⦃ r =>
      List.Forall₂ (IsPicked g.τ) r.val (picked φ g l y.done.val (b.val - y.done.val)) ⦄ := by
  have h64 : l.attempts.length ≤ 64 := hl.attempts.2
  unfold chain.bodies_loop0
  refine span_loop stepsSize _ (fun k (r : alloc.vec.Vec (Usize × group.Pick)) =>
    List.Forall₂ (IsPicked g.τ) r.val (picked φ g l y.done.val (k - y.done.val))) _ _ _ _ (by simp [picked]) ?_ ?_
  · intro k it it' r h1 h2 e h
    unfold chain.bodies_loop0.body
    simp only [e, bind_tc_ok]
    have next : picked φ g l y.done.val (k.val + 1 - y.done.val) =
        picked φ g l y.done.val (k.val - y.done.val) ++ ((l.pick φ g k.val).map (k.val, ·)).toList := by
      rw [show k.val + 1 - y.done.val = k.val - y.done.val + 1 by omega, picked, List.range'_concat, List.filterMap_append,
        show y.done.val + 1 * (k.val - y.done.val) = k.val by omega]
      cases c : l.pick φ g k.val <;> simp [picked, c]
    refine spec_bind (list_pick_spec hX hg hl k (by show _ < l.attempts.length; omega)) fun o ho => ?_
    change Option.Rel _ o (l.pick φ g k.val) at ho
    rw [next]
    generalize l.pick φ g k.val = o' at ho ⊢
    cases ho with
    | none => exact (spec_ok _).2 (.inl ⟨_, rfl, by simpa using h⟩)
    | some c =>
      have := h.length_eq; have := picked_length (φ := φ) (g := g) (l := l) y.done.val (k.val - y.done.val); have := usize_big
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun r' hr' => (spec_ok _).2
        (.inl ⟨_, rfl, hr' ▸ List.rel_append h (.cons ⟨rfl, c⟩ .nil)⟩)
  · intro it it' r e h
    unfold chain.bodies_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [max_eq_right hab] at h⟩
include hp
theorem walk_loop (link : Array U8 32#usize) (h2 : l.chain.far.length = 2) (picks : alloc.vec.Vec (Usize × group.Pick))
    {w : List (ℕ × Pick)} (hw : List.Forall₂ (IsPicked g.τ) picks.val w) (hs : w.length ≤ 64) (hlt : ∀ z ∈ w, z.1 < l.attempts.length)
    (n keys slots : Usize) (hn : n.val = w.length) (hk : keys.val = (w.length + 7) / 8) (hsl : slots.val = (w.length + 7) / 8 + 32 * w.length)
    (out used) {z : Walk} (hz : IsWalk g.τ l w.length y.chain out used z) (few : z.places.length ≤ 64) :
    chain.bodies_loop1 xg xp { start := 0#usize, «end» := n } xg.terms.form xg.terms.row xg.terms.t xg.terms.n xg.terms.team xg.terms.blocks xg.did xg.gid xg.sid xg.ids xg.images xg.a
      xg.pk xg.tr xg.public xg.steering xg.sampler xg.scale xg.trials
      xp.gid xp.i xp.pid xp.set xp.places xp.at xp.toss xp.links xp.shares xp.attempts xp.next
      xp.common xp.kits xp.counter xp.link xp.taken
      link y.name y.pool y.d1 y.mu y.slots y.attempts y.step y.coin y.opened y.done y.stage y.chain picks keys slots out used ⦃ c out' => ∃ used',
      IsWalk g.τ l w.length c out' used' (w.zipIdx.foldl (walk φ g p (bytes link.val) l w.length) z) ⦄ := by
  unfold chain.bodies_loop1
  refine index_loop _ (fun m (s : chain.Chain × alloc.vec.Vec (Usize × group.Pick) × alloc.vec.Vec U8 × Array U8 1#usize) =>
    List.Forall₂ (IsPicked g.τ) s.2.1.val (w.drop m) ∧
    IsWalk g.τ l w.length s.1 s.2.2.1 s.2.2.2 ((w.zipIdx.take m).foldl (walk φ g p (bytes link.val) l w.length) z)) _ _ _ _ (by simp)
    ⟨hw, hz⟩ ?_ ?_
  · rintro m it it' ⟨c, pk, o, u⟩ hm e ⟨h1, h3⟩
    rw [hn] at hm
    rw [List.drop_eq_getElem_cons hm] at h1
    obtain ⟨⟨k, pick⟩, rest, ⟨hk1, hk2⟩, hrest, hpk⟩ := List.forall₂_cons_right_iff.1 h1
    have few' := congrArg List.length (walk_places (φ := φ) (g := g) (p := p) (l := l) (bytes link.val) w.length (w.zipIdx.take m.val) z)
    simp only [List.length_map, List.length_append, List.length_take, List.length_zipIdx] at few'
    refine spec_mono (walk_step hX hg hp link hl h2 hs keys slots hk hsl m hm it it' e c pk o u h3 (by omega) hpk
      (hk1 ▸ hlt _ (List.getElem_mem hm)) hk2) ?_
    rintro _ ⟨c', pk', o', u', rfl, e1, e2⟩
    refine ⟨_, rfl, e1 ▸ hrest, ?_⟩
    rw [List.take_add_one, List.foldl_append, List.getElem?_zipIdx, List.getElem?_eq_getElem hm]
    simpa [show k.val = w[m.val].1 from hk1] using e2
  · rintro it it' ⟨c, pk, o, u⟩ e ⟨-, h⟩
    unfold chain.bodies_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, u, by rwa [hn, List.take_of_length_le (by simp)] at h⟩
theorem bodies_spec (pairs : g.τ.form ≠ .three) (link : Array U8 32#usize) (n : Usize) (hn : l.done + n.val ≤ l.attempts.length) :
    chain.bodies xg xp link y n ⦃ out y' => Same out (bodies φ g p (bytes link.val) l n.val).2 ∧ out.val.length ≤ 2 ^ 20 ∧
      Mid g.τ y' (bodies φ g p (bytes link.val) l n.val).1 ⦄ := by
  have big := usize_big
  have w8 : y.slots.val = l.slots ∧ l.slots ≤ 8 := hl.slots
  have h64 : l.attempts.length ≤ 64 := hl.attempts.2
  have hd : bytes y.opened.val = l.opened := hl.names.2.2.2.2.2.1
  have ed : y.done.val = l.done := hl.done.1
  have h2 : l.chain.far.length = 2 := hl.far.2.1 pairs (by simp)
  have hc : IsChain g.τ y.chain l.chain := hl.chain.1
  have c1 : l.chain.places.length ≤ l.done := hl.chain.2.1
  have c2 : ∀ b ∈ l.chain.places, b.k < l.done := hl.chain.2.2
  rw [bodies_eq]
  unfold chain.bodies
  simp only [kept_eq, if_true, lift, bind_tc_ok, wiped_new, bind_assoc_eq]
  refine spec_bind (uadd _ _ (by omega)) fun b hb => spec_bind (picks_loop hX hg hl b (by omega) (by omega)) fun picks hw => ?_
  rw [hb, Nat.add_sub_cancel_left, ed] at hw
  have ls := picked_length (φ := φ) (g := g) (l := l) l.done n.val
  have hlt (z) (h : z ∈ picked φ g l l.done n.val) := picked_lt h
  generalize picked φ g l l.done n.val = w at hw ls hlt ⊢
  have es : picks.len.val = w.length := by rw [vec_len_val, hw.length_eq]
  have ceil : core.num.Usize.div_ceil picks.len 8#usize ⦃ r => r.val = (w.length + 7) / 8 ⦄ :=
    spec_mono (core.num.Usize.div_ceil_spec _ _ (by simp)) fun r hr => by simp only [es] at hr; simp at hr; omega
  refine spec_bind ceil fun keys hk => spec_bind ceil fun k' hk' => spec_bind (umul _ _ (by rw [es]; simp; omega)) fun i2 h2' =>
    spec_bind (uadd _ _ (by rw [h2', es]; simp; omega)) fun slots hsl =>
    spec_bind (index_rel _ hp.links.1 0#usize (by rw [hp.links.2.1, if_neg pairs]; decide)) fun own hG =>
    spec_bind (stream_lit hX hG "fill") fun _ h => spec_bind (part_spec hX h _) fun _ h => spec_bind (word_spec hX h _) fun _ h =>
    spec_bind (Chain.owned_spec _ (by simp)) fun t ht => spec_bind (part_spec hX h _) fun f h => ?_
  replace hsl : slots.val = (w.length + 7) / 8 + 32 * w.length := by rw [hsl, hk', h2', es]; rfl
  rw [ht, to_slice_val, to_slice_val, hd, hp.set.1, hp.names.2.2.2.2] at h
  refine spec_bind (Pₘ := fun i => i.val = if l.slots = 0 then 0 else (w.length + 7) / 8 + 32 * w.length + 1600 * l.slots) ?_ fun i3 h3 =>
    spec_bind (stream_spec hX h _) fun out hout => spec_bind (Pₘ := fun o => bytes o.val = fill φ p l w.length) ?_ fun o ho => ?_
  · split
    next c => exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
    next c =>
      rw [if_neg (by scalar_tac)]
      exact spec_bind part_len_spec fun a ha => spec_bind (umul _ _ (by rw [ha]; omega)) fun a' ha' =>
        spec_mono (uadd _ _ (by rw [ha', ha]; omega)) fun r hr => by rw [hr, ha', ha, hsl, w8.1]
  · split
    next c =>
      have c : l.slots = 0 := by scalar_tac
      refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => (spec_ok _).2 ?_
      rw [fill, if_pos c, hv.1, bytes_zeros, hsl, c]; rfl
    next c =>
      have c : ¬ l.slots = 0 := by scalar_tac
      rw [if_neg c] at h3
      exact (spec_ok _).2 (by rw [hout, h3, fill, if_neg c]; rfl)
  have lo : o.val.length = (w.length + 7) / 8 + 32 * w.length + 1600 * l.slots := by
    rw [← bytes_length, ho, fill]; split_ifs <;> simp
  refine spec_bind (walk_loop hX hg hp hl link h2 picks hw (by omega) (fun z hz => by have := hlt z hz; omega) _ keys slots es hk hsl o _
    (z := ⟨_, 0, l.chain.ch, l.chain.places⟩) ⟨hc, ⟨ho, lo⟩, rfl, Nat.zero_le _⟩ (by dsimp only; omega)) ?_
  rintro ⟨c, o2⟩ ⟨us, hz⟩
  have pl : (walked φ g p (bytes link.val) l w).places.map (·.k) = l.chain.places.map (·.k) ++ w.zipIdx.map (·.1.1) := walk_places ..
  change IsWalk g.τ l w.length c o2 us (walked φ g p (bytes link.val) l w) at hz
  generalize walked φ g p (bytes link.val) l w = z at hz pl ⊢
  refine spec_bind (urem8 _) fun j hj => spec_bind (Pₘ := fun o3 => bytes o3.val = trimBits z.out w.length ∧ o3.val.length = o2.val.length) ?_
    fun o3 ⟨h3, l3⟩ => spec_bind (uadd _ _ (by omega)) fun dn hdn => (spec_ok _).2 ⟨h3, by rw [l3, hz.out.2]; omega, ?_⟩
  · rw [es] at hj
    split
    next c =>
      have c : ¬ w.length % 8 = 0 := by rw [← hj]; scalar_tac
      refine spec_bind (urem8 _) fun j' hj' => spec_bind (shl8 _ _ (by omega) (by simp)) fun one hone => ?_
      rw [es] at hj'
      replace hone : one.val = 2 ^ (w.length % 8) := by rw [hone, hj']; simp
      have pos : 0 < 2 ^ (w.length % 8) := Nat.two_pow_pos _
      refine spec_bind (Pₘ := fun mk => mk.val = one.val - 1) (by step as ⟨mk, hmk⟩; simpa using hmk) fun mk hmk => spec_bind (udiv8 _) fun i hi => spec_bind (index_set _ _ (by rw [hi, es, hz.out.2]; omega)) ?_
      rintro ⟨x, back⟩ ⟨hx, hback⟩
      rw [es] at hi
      refine (spec_ok _).2 ⟨?_, by simp [hback]⟩
      rw [hback, trimBits, if_neg c, ← hz.out.1, hi]
      refine modify_bytes _ _ (by rw [hz.out.2]; omega) _ _ (Fin.ext ?_)
      rw [byte_val, UScalar.val_and, hmk, hone, hx, hi]
      exact trim_cases (byte _) ⟨_, Nat.mod_lt _ (by decide)⟩
    next c =>
      have c : w.length % 8 = 0 := by rw [← hj]; scalar_tac
      exact (spec_ok _).2 ⟨by rw [trimBits, if_pos c, hz.out.1], rfl⟩
  · have lz : z.places.length = l.chain.places.length + w.length := by simpa using congrArg List.length pl
    refine ⟨hl.names, hl.slots, hl.attempts, ⟨by dsimp only; omega, hn⟩, ⟨hl.stage.1, fun k hk => ?_, by simp⟩,
      ⟨hz.chain, by dsimp only; omega, fun b hb => ?_⟩, by simp, fun _ _ => h2, fun h => absurd h pairs⟩
    · have : k < l.done := hl.stage.2.1 k hk
      dsimp only; omega
    · have : b.k ∈ l.chain.places.map (·.k) ++ w.zipIdx.map (·.1.1) := pl ▸ List.mem_map_of_mem hb
      show b.k < l.done + n.val
      rcases List.mem_append.1 this with h | h
      · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
        have := c2 a ha; omega
      · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
        have := hlt a.1 (List.fst_mem_of_mem_zipIdx ha); omega
end Refine.Ogive.Chain
