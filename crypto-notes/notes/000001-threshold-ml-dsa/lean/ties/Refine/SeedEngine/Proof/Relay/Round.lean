import Refine.SeedEngine.Proof.Relay.Parts
import Refine.SeedEngine.Proof.Relay.Unseal
import Refine.SeedEngine.Proof.Relay.Toward
/-! # The coordinator: a round -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable {P : Plan}

/-- What a round has formed before place number i, with the answers l. -/
structure Mid (P : Plan) (r : ℕ) (M : List Bytes) (g : Bytes) (i : ℕ) (l : List Answer) (x : relay.Round) : Prop where
  offsets : Offsets P r i x.at.val
  opened : Opened P r M i x.opened.val
  chain : Chains x.chain r g (chainedApart l)
  replies : owned x.replies.val = (ranks P).map (seenTo P l)
  lengths : ∀ v ∈ ranks P, (seenTo P l v).length = (((places P r).take i).map fun p => seenBytes (step P p) (holder P v)).sum
  parts : x.parts.val.length = (unseenSets P r).length ∧ ∀ k (hk : k < x.parts.val.length), InPart x.parts.val[k] r g k (partBytes l k)
theorem replyTo_append (l l' : List Answer) (v : ℕ) : replyTo P (l ++ l') v = replyTo P l v ++ replyTo P l' v := by simp [replyTo]
theorem answers_eq {r n : ℕ} {M : List Bytes} {l : List Answer} (hf : Fits P r M) (e : (List.range n).mapM (answer P r M) = some l)
    (hn : n = (places P r).length ∨ (n < (places P r).length ∧ answer P r M n = none)) : answers P r M = l := by
  rw [mapM_some] at e
  have all : ∀ i ∈ List.range n, (answer P r M i).isSome := fun i hi => by
    have : answer P r M i ∈ l.map some := e ▸ List.mem_map_of_mem hi
    obtain ⟨a, -, ea⟩ := List.mem_map.1 this
    rw [← ea]; rfl
  have t : ((List.range (places P r).length).takeWhile fun i => (answer P r M i).isSome) = List.range n := by
    rcases hn with rfl | ⟨h1, h2⟩
    · exact List.takeWhile_eq_self_iff.2 all
    · obtain ⟨d, hd⟩ : ∃ d, (places P r).length = n + (d + 1) := ⟨(places P r).length - n - 1, by omega⟩
      rw [hd, List.range_add, List.takeWhile_append_of_pos all, List.range_succ_eq_map]
      simp [h2]
  rw [answers, if_pos hf, t, show answer P r M = id ∘ answer P r M from rfl, ← List.filterMap_map, e]
  simp
theorem sum_short {s : Step} (hs : Sized s) {a : Answer} {o : Option Vec} {m : ℕ} (ho : ∀ v ∈ o, v.Has s.ring s.count.val)
    (e : o.map (fun v => (⟨s, [], encode m s.ring v, if s.mask = none then put s.public v else id⟩ : Answer)) = some a) : a.sum.length < 2 ^ 46 := by
  obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  have := ringBytes_le hs.ring s.count.val
  have := hs.count
  rw [cap_eq] at this
  show (encode m s.ring v).length < _
  rw [(ho v rfl).encode_length hs.ring]; omega
theorem has_of_sumOf {ring : Ring} (hr : RingOk ring) {c : ℕ} {parts : List Bytes} : ∀ v ∈ sumOf ring c parts, v.Has ring c := by
  intro v hv
  obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 hv
  rw [mapM_some] at e
  have all : ∀ y ∈ l, y.Has ring c := fun y hy => by
    have : some y ∈ parts.map (decode ring c) := e ▸ List.mem_map_of_mem hy
    obtain ⟨b, -, eb⟩ := List.mem_map.1 this
    exact has_of_decode hr eb
  exact List.foldlRecOn l Vec.add (Vec.has_zero ring c) fun z hz y hy => hz.add (all y hy)
section
variable (W : Words64) (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h h1 h2
theorem answer_short {M : List Bytes} {i : ℕ} (hi : i < (places P r).length) {a : Answer} (e : answer P r M i = some a) : a.sum.length < 2 ^ 46 := by
  have lt := place_in h h1 h2 hi
  have hs := h.sized lt
  have whole : ∀ v ∈ (if (step P (places P r)[i]!).packed.isSome then some (unpacked P r M i) else sumOf (step P (places P r)[i]!).ring
      (step P (places P r)[i]!).count.val ((sendersOf P (step P (places P r)[i]!)).map (partIn P r M i))),
      v.Has (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val := by
    split
    · rename_i d
      rintro v ⟨⟩
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 d
      exact has_of_decode hs.ring (decode_unpacked h _ _ _ hs.ring ((h.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.2.2.1)
    · exact has_of_sumOf hs.ring
  simp only [answer] at e
  split at e
  · rename_i k hk
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨-, a, b⟩ := hs.cut k hk
    have := hs.count
    rw [cap_eq] at this
    have : (step P (places P r)[i]!).count.val * k.kept.val ≤ 4294967296 * 13 := Nat.mul_le_mul (by omega) (by omega)
    simp only [pack_length, List.length_map, List.length_range]
    omega
  · exact sum_short hs whole e
include W

theorem place_spec (hq : PartsOk P) (c : relay.Relay) (i : Usize) (m : Messages) (x : relay.Round) {g : Bytes} {l : List Answer} {y : ℕ → Vec}
    (hm : m.val.length = (allTargets P).length) (hf : Fits P r (owned m.val)) (hi : i.val < (places P r).length)
    (hp : c.plan = P) (ht : nats c.targets.val = allTargets P) (hn : c.next.val = r) (hy : Shows P c.publics.val y)
    (hx : Mid P r (owned m.val) g i.val l x) :
    relay.Relay.place c i m x ⦃ out c' x' => c' = { c with publics := c'.publics } ∧
      ((out = .Err .Malformed ∧ answer P r (owned m.val) i.val = none ∧ Shows P c'.publics.val y) ∨
      ∃ a, out = .Ok () ∧ answer P r (owned m.val) i.val = some a ∧ Shows P c'.publics.val (a.keep y) ∧
        Mid P r (owned m.val) g (i.val + 1) (l ++ [a]) x') ⦄ := by
  have lt := place_in h h1 h2 hi
  have old : ∀ v ∈ ranks P, (seenTo P l v).length < 2 ^ 44 := fun v hv =>
    hx.lengths v hv ▸ seen_lt h h1 h2 (holder P v) (List.take_sublist i.val _)
  unfold relay.Relay.place
  step with relay_reply_spec W h h1 h2 c i m x hm hf hi hp ht hn hy hx.offsets hx.opened hx.chain hx.replies
    (fun v hv => by have := old v hv; omega) as ⟨out, c1, x1, e1, e2⟩
  rcases e2 with ⟨rfl, o2, o3⟩ | ⟨a, b, rfl, o2, o3, o4, o5, o6, o9, o7, o8⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 ⟨e1, .inl ⟨rfl, o2, o3⟩⟩
  simp only [branch_ok, bind_tc_ok]
  have p1 : c1.plan = P := by rw [e1]; exact hp
  have p2 : c1.next.val = r := by rw [e1]; exact hn
  have p3 : nats c1.targets.val = allTargets P := by rw [e1]; exact ht
  have lb : b.val.length < 2 ^ 46 := by rw [← bytes_length, o3]; exact answer_short h h1 h2 hi o2
  have v0 : 0 ∈ ranks P := by
    have := h.preparers_card
    have e : (members (preparers P)).card ≤ (members (preparers P ||| P.parties.outsiders.val)).card :=
      Finset.card_le_card fun j hj => by simp only [mem_members, Nat.testBit_or] at hj ⊢; simp [hj.1, hj.2]
    rw [in_ranks, allTargets, listed_length]; omega
  have es := (answer_length h h1 h2 hf hi o2 v0).1
  have new : ∀ v ∈ ranks P, (seenTo P (l ++ [a]) v).length = (((places P r).take (i.val + 1)).map fun p => seenBytes (step P p) (holder P v)).sum :=
    fun v hv => by rw [seenTo_append, List.length_append, hx.lengths v hv, seen_length h h1 h2 hf hi o2 hv, take_next hi]; simp
  have mem : (places P r)[i.val]! ∈ places P r := by rw [getElem!_pos (places P r) i.val hi]; exact List.getElem_mem hi
  have inside (d : a.place.unseen.val ≠ 0) : a.lists = [] ∧ a.place.part.val < x1.parts.val.length := by
    rw [es] at d ⊢
    exact ⟨lists_none h h1 h2 hi o2 fun k c => Kind.noConfusion ((hq _ lt d).1.symm.trans c),
      by rw [o9, hx.parts.1]; exact (List.getElem?_eq_some_iff.1 (unseen_at h hq h1 h2 mem d)).1⟩
  have px := hx.parts
  rw [← o9] at px
  subst p1 p2
  refine place_at h c1.next i h1 h2 hi fun p ep lp _ => ?_
  rw [← getElem!_pos] at ep
  step with step_at p lp as ⟨s, e3⟩
  rw [ep, ← es] at e3
  subst e3
  have kind : (match a.place.kind with
      | .Input _ => ok (a.place.kind, false)
      | .Note _ => ok (a.place.kind, false)
      | .Kept => ok (Kind.Kept, false)
      | .Open => ok (Kind.Open, false)
      | .Loose _ => ok (a.place.kind, true)
      | .Sum => ok (Kind.Sum, false)
      | .Cut _ => ok (a.place.kind, false) : Result (Kind × Bool)) ⦃ k loose => k = a.place.kind ∧ (loose = true ↔ IsLoose a.place) ⦄ := by
    split <;> rename_i e <;> simp [IsLoose, e]
  refine spec_bind (Pₘ := fun z : relay.Round × Kind => z.2 = a.place.kind ∧ z.1.at = x1.at ∧ z.1.opened = x1.opened ∧ z.1.replies = x1.replies ∧
    Chains z.1.chain c1.next.val g (chainedApart (l ++ [a])) ∧ z.1.parts.val.length = (unseenSets c1.plan c1.next.val).length ∧
    ∀ k (hk : k < z.1.parts.val.length), InPart z.1.parts.val[k] c1.next.val g k (partBytes (l ++ [a]) k)) ?_ ?_
  · refine spec_ite (fun d => ?_) fun d => ?_
    · have d : a.place.unseen.val ≠ 0 := by simpa [UScalar.eq_equiv] using d
      obtain ⟨i1, i2⟩ := inside d
      step as ⟨z, back, z1, z2⟩
      refine spec_bind (InPart.absorb (z1 ▸ px.2 _ i2) b.deref) fun z' hz => (spec_ok _).2
        ⟨rfl, rfl, rfl, rfl, by simpa [chainedApart, d, i1] using o7, by simpa [z2] using px.1, fun k hk => ?_⟩
      have hk' : k < x1.parts.val.length := by simpa [z2] using hk
      by_cases e : a.place.part.val = k
      · subst e
        simpa [z2, partBytes, d, o3] using hz
      · simpa [z2, partBytes, e, List.getElem_set_ne e] using px.2 k hk'
    · have d : a.place.unseen.val = 0 := by simpa [UScalar.eq_equiv] using d
      have keep : ∀ k (hk : k < x1.parts.val.length), InPart x1.parts.val[k] c1.next.val g k (partBytes (l ++ [a]) k) := fun k hk => by
        simpa [partBytes, d] using px.2 k hk
      step with kind as ⟨k, loose, k1, k2⟩
      subst k1
      split
      · rename_i e
        simp only [bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, by simpa [chainedApart, k2.1 e] using o7, px.1, keep⟩
      · rename_i e
        simp only [bind_assoc, bind_tc_ok]
        refine spec_bind (Chains.absorb o7 b.deref) fun z hz => (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, ?_, px.1, keep⟩
        simpa [chainedApart, k2.not.1 e, d, o3] using hz
  rintro ⟨x2, k⟩ ⟨q0, q1, q2, q3, q4, q5⟩
  dsimp only at q0 q1 q2 q3 q4 q5
  subst q0
  simp only [uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (pass_sum_spec W a.place (es ▸ h.sized lt) c1.targets.deref b.deref x2.replies.slice (by simpa using p3)
    (q3 ▸ o8 : owned x2.replies.val = _) (fun v hv => ?_) (by simp; omega)) fun z hz =>
      (spec_ok _).2 ⟨e1, .inr ⟨a, rfl, o2, o4, q1 ▸ o5, q2 ▸ o6, q4, hz.trans (List.map_congr_left fun v hv => ?_), new, q5⟩⟩
  · have := seen_lt h h1 h2 (holder c1.plan v) (List.take_sublist (i.val + 1) _)
    rw [← new v hv, seenTo_append] at this
    simp only [seenTo, List.flatMap_singleton, List.length_append] at this ⊢
    omega
  · have : 0 < seenBytes a.place (holder c1.plan v) ↔ Gets a.place (holder c1.plan v) ∧ ¬ Hides a.place (holder c1.plan v) := es ▸ seen_pos h lt _
    simp only [seenTo_append, this, deref_val, o3, List.append_assoc]
    simp [seenTo]

theorem all_places_spec (hq : PartsOk P) (c : relay.Relay) (m : Messages) (x : relay.Round) {g : Bytes} {y : ℕ → Vec}
    (hm : m.val.length = (allTargets P).length) (hf : Fits P r (owned m.val))
    (hp : c.plan = P) (ht : nats c.targets.val = allTargets P) (hn : c.next.val = r) (hy : Shows P c.publics.val y)
    (hx : Mid P r (owned m.val) g 0 [] x) :
    relay.Relay.all_places c m x ⦃ out c' x' => c' = { c with publics := c'.publics } ∧
      Shows P c'.publics.val ((answers P r (owned m.val)).foldl (fun y a => a.keep y) y) ∧
      ((out = .Err .Malformed ∧ ¬ Passes P r (owned m.val)) ∨ out = .Ok () ∧
        (∀ i < (places P r).length, (answer P r (owned m.val) i).isSome) ∧
        Mid P r (owned m.val) g (places P r).length (answers P r (owned m.val)) x') ⦄ := by
  unfold relay.Relay.all_places
  step as ⟨j, hj⟩
  step with places_at (P := c.plan) j (r := r) (by omega) h1 (hp ▸ h2) as ⟨v, hv⟩
  have lv : v.len.val = (places P r).length := by rw [← hp, ← hv]; simp
  unfold relay.Relay.all_places_loop
  refine span_loop stepsSize _ (fun k (s : relay.Relay × relay.Round) => s.1 = { c with publics := s.1.publics } ∧
    ∃ l, (List.range k).mapM (answer P r (owned m.val)) = some l ∧ Shows P s.1.publics.val (l.foldl (fun y a => a.keep y) y) ∧
      Mid P r (owned m.val) g k l s.2) _ _ _ _ ⟨rfl, [], rfl, hy, hx⟩ ?_ ?_
  · rintro i it it' ⟨c1, x1⟩ - hi e ⟨g0, l, g1, g2, g3⟩
    dsimp only at g0 g2 g3
    rw [lv] at hi
    simp only [relay.Relay.all_places_loop.body, e, bind_tc_ok]
    step with place_spec W h h1 h2 hq c1 i m x1 hm hf hi (by rw [g0]; exact hp) (by rw [g0]; exact ht) (by rw [g0]; exact hn) g2 g3
      as ⟨out, c2, x2, e1, e2⟩
    have e0 : c2 = { c with publics := c2.publics } := by rw [e1, g0]
    rcases e2 with ⟨rfl, o2, o3⟩ | ⟨a, rfl, o2, o3, o4⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, e0, by rw [answers_eq hf g1 (.inr ⟨hi, o2⟩)]; exact o3, .inl ⟨rfl, fun d => ?_⟩⟩)
      have := d.2.1 _ hi
      simp [o2] at this
    · simp only [branch_ok, bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, e0, l ++ [a], ?_, by simpa using o3, o4⟩)
      rw [List.range_succ, List.mapM_append, g1]; simp [o2]
  · rintro it it' ⟨c1, x1⟩ e ⟨g0, l, g1, g2, g3⟩
    simp only [relay.Relay.all_places_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val v.len.val = (places P r).length by simp [← lv]] at g1 g3
    have el := answers_eq hf g1 (.inl rfl)
    refine (spec_ok _).2 ⟨_, rfl, g0, el ▸ g2, .inr ⟨rfl, fun i hi => ?_, el ▸ g3⟩⟩
    have : answer P r (owned m.val) i ∈ l.map some := mapM_some.1 g1 ▸ List.mem_map_of_mem (List.mem_range.2 hi)
    obtain ⟨a, -, ea⟩ := List.mem_map.1 this
    rw [← ea]; rfl

omit W in
theorem ring_pos (hb : ringBundles P r ≠ []) : 0 < ringBundled P (ringBundles P r) := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hb
  refine lt_of_lt_of_le ?_ (List.le_sum_of_mem (List.mem_map_of_mem hb))
  have d := h.deg_bounds
  obtain ⟨-, c, e⟩ := mem_bundles.1 hb
  have n : 1 ≤ b.1 := by
    rw [ringBundles_eq h h1 h2, Words.ringBundles] at hb
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
    exact (List.mem_range'_1.1 (List.mem_reverse.1 (List.mem_of_mem_filter hn))).1
  have : 0 < b.2 := e ▸ Nat.div_pos (by omega) (by omega)
  have := Nat.mul_pos (Nat.mul_pos (show 0 < deg P by omega) this) n
  omega
omit W in
theorem bundled_pos {i : ℕ} (hi : i < (places P r).length) (hp : (step P (places P r)[i]!).packed.isSome) : 0 < bundled P r := by
  have lt := place_in h h1 h2 hi
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hp
  have ok := h.steps _ lt
  obtain ⟨e1, -, -, -, e2, -⟩ := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk
  have pos := ok.2.1
  have sl : k.val < P.terms.slots.val := e1 ▸ ok.2.2.2.2.2.2.2.1
  have mem : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi
  have a := lanesIn_mono (P := P) (step P (places P r)[i]!).ring k.val (List.singleton_sublist.2 mem)
  have b := lanesIn_append (P := P) (step P (places P r)[i]!).ring k.val [] (places P r)[i]!
  rw [if_pos ⟨rfl, by rw [hk]; rfl⟩, List.nil_append] at b
  rw [bundled, bundledFirst]
  rcases e2 with e | e | ⟨n, e⟩ | e <;> rw [e] at a b
  pick_goal 3
  · have := ring_pos h h1 h2 (List.ne_nil_of_mem (has_bundle h h1 h2 hi hk e).2)
    omega
  · have c := h.lanes_le_bits (r := r) sl
    obtain ⟨d, hd⟩ := Framed.eight_dvd (P := P) (r := r)
    rw [hd] at c ⊢
    rw [Nat.mul_left_comm] at c ⊢
    omega
  · have c := Framed.lanes_le (P := P) (r := r) (ring := .Residue) (by simp) sl
    simp only [ringBytes]
    omega
  · have c := Framed.lanes_le (P := P) (r := r) (ring := .Short) (by simp) sl
    simp only [ringBytes]
    omega
end

variable (W : Words64) (h : Regular P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include W h h1 h2
theorem room_spec (hq : PartsOk P) (c : relay.Relay) (m : Messages) (hm : m.val.length = (allTargets P).length)
    (hp : c.plan = P) (ht : nats c.targets.val = allTargets P) (hn : c.next.val = r) :
    relay.Relay.room c m ⦃ out =>
      (out = .Err .Malformed ∧ ¬ Tagged P r (owned m.val)) ∨
      ∃ v, out = .Ok v ∧ Tagged P r (owned m.val) ∧ owned v.val = (ranks P).map fun _ => [] ⦄ := by
  have M := umax W
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  subst hp hn
  unfold relay.Relay.room relay.Relay.room_loop
  dsimp only
  have main : loop (fun (x : Span × Bool × alloc.vec.Vec (alloc.vec.Vec U8)) => relay.Relay.room_loop.body c c.plan c.targets m x.1 x.2.1 x.2.2)
      (⟨0#usize, c.targets.len⟩, true, alloc.vec.Vec.with_capacity _ c.targets.len) ⦃ good v =>
      (good = true ↔ Tagged c.plan c.next.val (owned m.val)) ∧
        owned v.val = (ranks c.plan).map fun _ => [] ⦄ := by
    refine index_loop _ (fun k (s : Bool × alloc.vec.Vec (alloc.vec.Vec U8)) =>
      (s.1 = true ↔ ∀ j < k, (owned m.val)[j]!.length = sentIn c.plan c.next.val (holder c.plan j) + tagBytes c.plan c.next.val (holder c.plan j)) ∧
        owned s.2.val = (List.range k).map fun _ => []) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
    · rintro j it it' ⟨good, v⟩ hj e ⟨g1, g2⟩
      dsimp only at g1 g2
      have hj : j.val < c.targets.val.length := by simpa using hj
      obtain ⟨t1, t2⟩ := target_at ht hj
      have lv : v.val.length = j.val := by simpa using congrArg List.length g2
      simp only [relay.Relay.room_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨u, hu⟩
      step with sent_spec W c.plan c.next u h h1 h2 (hu ▸ t2) as ⟨n, hn⟩
      step as ⟨u', hu'⟩
      step with seen_spec W c.plan c.next u' h (fun p hp d => (hq p hp d).2.2.1) h1 h2 (hu' ▸ t2) as ⟨n', hn'⟩
      refine spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, g1, Nat.forall_lt_succ_right, owned_at (show j.val < m.val.length by omega),
          bytes_length, ← t1, ← hu, ← hn, ← ha]
        simp [nums]
      · simp only [hz, owned, List.map_append, List.range_succ] at g2 ⊢
        rw [g2]; rfl
    · rintro it it' ⟨good, v⟩ e ⟨g1, g2⟩
      simp only [relay.Relay.room_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [Tagged, in_ranks, lt] using g1, by simpa [ranks, lt] using g2⟩
  step with main as ⟨good, v, g1, g2⟩
  split
  · exact (spec_ok _).2 (.inr ⟨v, rfl, g1.1 ‹_›, g2⟩)
  · exact (spec_ok _).2 (.inl ⟨rfl, g1.not.1 ‹_›⟩)

omit W in
/-- A round with a bundle has all holders as preparers. -/
theorem all_prepare (hb : 0 < bundled P r) : allTargets P = List.range P.terms.n.val ∧ ∀ j < P.terms.n.val, (preparers P).testBit j := by
  have hs : 1 < P.terms.slots.val := by
    by_contra c
    have one : P.terms.slots.val = 1 := by have := h.slots_bounds; omega
    simp [bundled, bundledFirst, ringBundles, ringBundled, h.bundle_one h1 h2 one, ringBytes] at hb
  have e := h.parties.2.2.2 hs h.kind.1
  have n := h.n_le
  have bits (j : ℕ) : (preparers P).testBit j = decide (j < P.terms.n.val) := by rw [e, Nat.testBit_two_pow_sub_one]
  refine ⟨List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ x y => by omega) (listed_sorted _) List.pairwise_lt_range ?_, fun j hj => by simp [bits, hj]⟩
  refine (List.perm_ext_iff_of_nodup (listed_nodup _) List.nodup_range).2 fun j => ⟨fun hj => List.mem_range.2 (h.target_lt hj), fun hj => ?_⟩
  have hj := List.mem_range.1 hj
  exact mem_listed.2 ⟨by omega, by simp [Nat.testBit_or, bits, hj]⟩

end Refine.SeedEngine.Batch.Proof.Relay
