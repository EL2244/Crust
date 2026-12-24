import Refine.SeedEngine.Proof.Relay.Sum
import Refine.SeedEngine.Proof.Relay.Cut
import Refine.SeedEngine.Proof.Relay.Open
import Refine.SeedEngine.Proof.Relay.Chain
/-! # The coordinator: one place -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable {P : Plan}

theorem ranks_length : (ranks P).length = (allTargets P).length := by simp [ranks]
theorem in_ranks {j : ℕ} : j ∈ ranks P ↔ j < (allTargets P).length := by simp [ranks]
theorem target_at {l : List Usize} (ht : nats l = allTargets P) {j : ℕ} (hj : j < l.length) : l[j].val = holder P j ∧ l[j].val < 32 := by
  have lt : j < (allTargets P).length := by rw [← ht]; simpa using hj
  have e : l[j].val = (allTargets P)[j] := by simp [← ht, nats]
  exact ⟨by rw [e, holder, getElem!_pos (allTargets P) j lt], e ▸ (mem_listed.1 (List.getElem_mem lt)).1⟩

theorem parts_spec (W : Words64) (s : Step) (hs : Sized s) (targets a : Slice Usize) (ht : nats targets.val = allTargets P)
    (la : a.val.length = targets.val.length) (hb : ∀ j < a.val.length, Sends s (holder P j) → (a.val[j]!).val < 2 ^ 46) :
    relay.parts s targets a ⦃ out a' => out.val.map (fun x => (x.1.val, x.2.val)) = (sendersOf P s).map (fun j => (j, (a.val[j]!).val)) ∧
      a'.val.length = a.val.length ∧ ∀ j < a.val.length, (a'.val[j]!).val = (a.val[j]!).val + if Sends s (holder P j) then sent s else 0 ⦄ := by
  have M := umax W
  have lt : targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  have sl := hs.sent_le
  have := hs.count
  rw [cap_eq] at this
  unfold relay.parts relay.parts_loop
  refine index_loop _ (fun k (x : Slice Usize × alloc.vec.Vec (Usize × Usize)) => x.2.val.length ≤ k ∧
    x.2.val.map (fun x => (x.1.val, x.2.val)) = ((List.range k).filter fun j => Sends s (holder P j)).map (fun j => (j, (a.val[j]!).val)) ∧
      x.1.val.length = a.val.length ∧ ∀ j < a.val.length, (x.1.val[j]!).val = (a.val[j]!).val +
        if j < k ∧ Sends s (holder P j) then sent s else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨x, out⟩ hj e ⟨g0, g1, g2, g3⟩
    dsimp only at g0 g1 g2 g3
    have hj : j.val < targets.val.length := by simpa using hj
    obtain ⟨t1, t2⟩ := target_at ht hj
    have xj := g3 j.val (by omega)
    rw [if_neg (by simp), getElem!_pos x.val _ (by omega)] at xj
    simp only [relay.parts_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1, _⟩
    step as ⟨i2, hi2, _⟩
    have b := bit_one hi1 hi2
    rw [hi, t1] at b
    split
    · rename_i c
      have c : Sends s (holder P j.val) := by
        have : i2.val = 1 := by rw [c]; rfl
        rw [b] at this; simpa [Sends] using this
      have := hb j.val (by omega) c
      step as ⟨i3, hi3⟩
      step as ⟨o, ho⟩
      step with stepSent_spec W s hs as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      subst hi3 hi5
      step as ⟨i6, hi6⟩
      refine spec_bind (Slice.update_spec x j _ (by show j.val < x.val.length; omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · simp [ho]; omega
      · simp [ho, g1, List.range_succ, List.filter_append, c, xj]
      · simp [hy, g2]
      · intro u hu
        by_cases d : u = j.val
        · subst d
          have : j.val < x.val.length := by omega
          simp [hy, List.getElem!_eq_getElem?_getD, List.getElem?_set_self this, hi6, hi4, xj, c]
        · have := g3 u hu
          simp only [show u < j.val + 1 ↔ u < j.val by omega, ← this, hy]
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
    · rename_i c
      have c : ¬ Sends s (holder P j.val) := fun d => c (UScalar.eq_of_val_eq (by rw [b, show (s.senders.val.testBit _) = true from d]; rfl))
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by simp [g1, List.range_succ, List.filter_append, c], g2, fun u hu => ?_⟩
      rw [g3 u hu]
      by_cases d : u = j.val
      · simp [d, c]
      · simp only [show u < j.val + 1 ↔ u < j.val by omega]
  · rintro it it' ⟨x, out⟩ e ⟨-, g1, g2, g3⟩
    simp only [relay.parts_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa [sendersOf, ranks, lt] using g1, g2, fun j hj => ?_⟩
    simpa [la ▸ hj] using g3 j hj

theorem pass_sum_spec (W : Words64) (s : Step) (hs : Sized s) (targets : Slice Usize) (reply : Slice U8) (replies : Messages) {R : ℕ → Bytes}
    (ht : nats targets.val = allTargets P) (hR : owned replies.val = (ranks P).map R) (hb : ∀ v ∈ ranks P, (R v).length < 2 ^ 62)
    (hl : reply.val.length < 2 ^ 62) : relay.pass_sum s targets reply replies
      ⦃ r => owned r.val = (ranks P).map fun v => R v ++ if 0 < seenBytes s (holder P v) then bytes reply.val else [] ⦄ := by
  have lt : targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  unfold relay.pass_sum relay.pass_sum_loop
  refine index_loop _ (fun k (x : Messages) => owned x.val = (ranks P).map fun v => R v ++
    if v < k ∧ 0 < seenBytes s (holder P v) then bytes reply.val else []) _ _ _ _ (by simp) (by simpa using hR) ?_ ?_
  · rintro v it it' x hv e I
    have hv : v.val < targets.val.length := by simpa using hv
    obtain ⟨t1, t2⟩ := target_at ht hv
    simp only [relay.pass_sum_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with stepSeen_spec W s i hs (hi ▸ t2) as ⟨n, hn⟩
    rw [hi, t1] at hn
    split
    · rename_i c
      have c : 0 < seenBytes s (holder P v.val) := by simpa [nums, hn] using c
      refine append_spec W x v reply I (lt ▸ hv) (by simpa using hb _ (in_ranks.2 (lt ▸ hv))) hl
        (f := fun y => ok (ControlFlow.cont (it', y))) fun y hy => (spec_ok _).2 ⟨_, rfl, hy.trans (List.map_congr_left fun u _ => ?_)⟩
      by_cases d : u = v.val
      · subst d; simp [c]
      · simp only [Function.update_of_ne d, show u < v.val + 1 ↔ u < v.val by omega]
    · rename_i c
      have c : ¬ 0 < seenBytes s (holder P v.val) := by simpa [nums, hn] using c
      refine (spec_ok _).2 ⟨_, rfl, I.trans (List.map_congr_left fun u _ => ?_)⟩
      by_cases d : u = v.val
      · subst d; simp [c]
      · simp only [show u < v.val + 1 ↔ u < v.val by omega]
  · rintro it it' x e I
    simp only [relay.pass_sum_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.trans (List.map_congr_left fun u hu => ?_)⟩
    simp [lt, in_ranks.1 hu]

theorem spec_ite {α : Type} {c : Prop} {inst : Decidable c} {a b : Result α} {post : α → Prop} (h1 : c → a ⦃ post ⦄) (h2 : ¬ c → b ⦃ post ⦄) :
    (@ite _ c inst a b) ⦃ post ⦄ := by
  split
  exacts [h1 ‹_›, h2 ‹_›]
theorem whole_reply_spec (W : Words64) (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) (hk : ∀ k, (step P p).kind ≠ .Cut k)
    (m : Messages) (parts : Slice (Usize × Usize)) (opened : alloc.vec.Vec U8) (publics : Slice store.Data) {x : ℕ → Vec} {u : Vec}
    (hl : Lie m parts.val (sent (step P p))) (hx : Shows P publics.val x)
    (ho : (step P p).packed.isSome → decode (step P p).ring (step P p).count.val (bytes opened.val) = some u) :
    let s := step P p
    let o := if s.packed.isSome then some u else sumOf s.ring s.count.val ((lifted m parts.val (sent s)).map (·.2))
    relay.whole_reply s m parts opened publics ⦃ out _ publics' => (out = .Err .Malformed ∧ o = none ∧ publics' = publics) ∨
      ∃ b v, out = .Ok b ∧ o = some v ∧ bytes b.val = encode (deg P) s.ring v ∧
        Shows P publics'.val ((if s.mask = none then put s.public v else id) x) ⦄ := by
  intro s o
  have hs : Sized s := h.sized hp
  have := hs.count
  rw [cap_eq] at this
  unfold relay.whole_reply
  have first : relay.opened_or_summed s m parts opened
      ⦃ r _ => Matches (fun a v => decode s.ring s.count.val (bytes a.val) = some v) r (orElse .Malformed o) ⦄ := by
    unfold relay.opened_or_summed
    dsimp only
    split
    · rename_i c
      have c : s.packed.isSome := by simpa using c
      simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
      exact (spec_ok _).2 (Take.accept (if_pos c) (ho c))
    · rename_i c
      have c : ¬ s.packed.isSome := by simpa using c
      refine spec_bind (summed_spec W s m parts hs ?_ hl) fun r hr => (spec_ok _).2 ?_
      · rw [sent, if_neg c, size]
        split
        · exact absurd ‹_› (hk _)
        · rfl
      · show Matches _ r (orElse .Malformed o)
        simpa only [o, if_neg c] using hr
  step with first as ⟨r, op, hr⟩
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨b, v, rfl, e, hv⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, e, rfl⟩)
  · simp only [branch_ok, bind_tc_ok]
    have eb := (encode_decode' h.degree hs.ring hv).1.symm
    refine spec_ite (fun c => ?_) fun c => ?_
    · have c : s.mask = none := by simpa using c
      refine spec_bind (decode_spec W (deg P) s.ring s.count b.deref hs.ring (by omega)) fun d hd => ?_
      rw [deref_val, hv] at hd
      rcases Take.cases hd with ⟨-, e'⟩ | ⟨d', v', rfl, e', hd'⟩
      · cases e'
      cases e'
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (keep_spec publics s.public d' hx (v := v) fun a ha => ?_) fun y hy => (spec_ok _).2 (.inr ⟨b, v, rfl, e, eb, ?_⟩)
      · obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha
        exact ⟨⟨a1, a4⟩, by rw [a2, a3]; exact hd'⟩
      · rwa [if_pos c]
    · have c : s.mask ≠ none := by simpa using c
      exact (spec_ok _).2 (.inr ⟨b, v, rfl, e, eb, by rwa [if_neg c]⟩)

/-- The first bytes of the parts for place number i. -/
def Offsets (P : Plan) (r i : ℕ) (a : List Usize) : Prop := a.length = (allTargets P).length ∧
  ∀ j < a.length, (preparers P).testBit (holder P j) → (a[j]!).val = sentBy P r (holder P j) ((places P r).take i)
/-- The replies to the packed places from number i on. -/
def Opened (P : Plan) (r : ℕ) (M : List Bytes) (i : ℕ) (o : List (alloc.vec.Vec U8)) : Prop := o.length = (places P r).length ∧
  ∀ k (hk : k < o.length), i ≤ k → (step P (places P r)[k]!).packed.isSome →
    bytes o[k].val = encode (deg P) (step P (places P r)[k]!).ring (unpacked P r M k)

theorem take_next {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, getElem!_pos l i hi]; rfl
variable (W : Words64) (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h h1 h2
theorem place_in {i : ℕ} (hi : i < (places P r).length) : (places P r)[i]! < P.steps.val.length :=
  ((h.mem_places h1 h2).1 (by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi)).1
include W
theorem parts_at (m : Messages) (hm : m.val.length = (allTargets P).length) (hf : Fits P r (owned m.val)) {i : ℕ} (hi : i < (places P r).length)
    (targets a : Slice Usize) (ht : nats targets.val = allTargets P) (ha : Offsets P r i a.val) :
    let s := step P (places P r)[i]!
    relay.parts s targets a ⦃ out a' => Lie m out.val (sent s) ∧ out.val.length = (members s.senders.val).card ∧
      lifted m out.val (sent s) = (sendersOf P s).map (fun j => (j, partIn P r (owned m.val) i j)) ∧ Offsets P r (i + 1) a'.val ⦄ := by
  intro s
  have hp := place_in h h1 h2 hi
  have old {j : ℕ} (hj : j < a.val.length) (c : Sends s (holder P j)) := ha.2 j hj (h.sender_prepares hp c)
  refine spec_mono (parts_spec W s (h.sized hp) targets a ht (by rw [ha.1, ← ht, nats_length]) fun j hj c => ?_) ?_
  · have := h.sentBy_lt h1 h2 (holder P j) (List.take_sublist i _)
    rw [old hj c]; omega
  rintro ⟨out, a'⟩ ⟨g1, g2, g3⟩
  have mem {j : ℕ} (hj : j ∈ sendersOf P s) : j < a.val.length ∧ Sends s (holder P j) := by
    simpa [sendersOf, in_ranks, ha.1] using hj
  refine ⟨fun x hx => ?_, ?_, ?_, g2.trans ha.1, fun j hj c => ?_⟩
  · have : (x.1.val, x.2.val) ∈ out.val.map fun x => (x.1.val, x.2.val) := List.mem_map_of_mem hx
    rw [g1] at this
    obtain ⟨j, hj, e⟩ := List.mem_map.1 this
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨m1, m2⟩ := mem hj
    have := sentBy_mono (P := P) r (holder P j) (List.take_sublist (i + 1) (places P r))
    rw [take_next hi, sentBy_append, if_pos m2] at this
    rw [← e1, ← e2, (hf j (in_ranks.2 (ha.1 ▸ m1))).1, old m1 m2, hm, ← ha.1]
    exact ⟨m1, this.trans (Nat.le_add_right ..)⟩
  · have := congrArg List.length g1
    have e := congrArg List.length (senders_holders h hp)
    simp only [List.length_map] at this e
    rw [this, e, listed_length]
  · have : lifted m out.val (sent s) = (out.val.map fun x => (x.1.val, x.2.val)).map fun x => (x.1, piece (owned m.val)[x.1]! x.2 (sent s)) := by
      simp [lifted]
    rw [this, g1, List.map_map]
    exact List.map_congr_left fun j hj => by simp only [Function.comp, partIn, old (mem hj).1 (mem hj).2, s]
  · rw [g3 j (g2 ▸ hj), ha.2 j (g2 ▸ hj) c, take_next hi, sentBy_append]

/-- The reply of place number i, after the bytes e in the chain and R in the replies. -/
theorem relay_reply_spec (c : relay.Relay) (i : Usize) (m : Messages) (x : relay.Round) {g e : Bytes} {R : ℕ → Bytes} {y : ℕ → Vec}
    (hm : m.val.length = (allTargets P).length) (hf : Fits P r (owned m.val)) (hi : i.val < (places P r).length)
    (hp : c.plan = P) (ht : nats c.targets.val = allTargets P) (hn : c.next.val = r) (hy : Shows P c.publics.val y)
    (ha : Offsets P r i.val x.at.val) (ho : Opened P r (owned m.val) i.val x.opened.val) (hc : Chains x.chain r g e)
    (hR : owned x.replies.val = (ranks P).map R) (hb : ∀ v ∈ ranks P, (R v).length < 2 ^ 46) :
    relay.Relay.reply c i m x ⦃ out c' x' => c' = { c with publics := c'.publics } ∧
      ((out = .Err .Malformed ∧ answer P r (owned m.val) i.val = none ∧ Shows P c'.publics.val y) ∨
      ∃ a b, out = .Ok b ∧ answer P r (owned m.val) i.val = some a ∧ bytes b.val = a.sum ∧ Shows P c'.publics.val (a.keep y) ∧
        Offsets P r (i.val + 1) x'.at.val ∧ Opened P r (owned m.val) (i.val + 1) x'.opened.val ∧ x'.parts = x.parts ∧
        Chains x'.chain r g (e ++ a.lists.flatMap (·.2)) ∧
        owned x'.replies.val = (ranks P).map fun v => R v ++ (a.lists.filter (·.1 ≠ v)).flatMap (·.2)) ⦄ := by
  have lt := place_in h h1 h2 hi
  unfold relay.Relay.reply
  subst hp hn
  refine place_at h c.next i h1 h2 hi fun p ep lp _ => ?_
  rw [← getElem!_pos] at ep
  step with step_at p lp as ⟨s, es⟩
  rw [ep] at es
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have := parts_at W h h1 h2 m hm hf hi c.targets.deref x.at.slice (by simpa using ht) ha
  rw [← es] at this
  step with this as ⟨parts, a', g1, g2, g3, g4⟩
  have later {o : List (alloc.vec.Vec U8)} (ho : Opened c.plan c.next.val (owned m.val) i.val o) :
      Opened c.plan c.next.val (owned m.val) (i.val + 1) o := ⟨ho.1, fun k hk d => ho.2 k hk (by omega)⟩
  by_cases cut : ∃ k, s.kind = .Cut k
  · obtain ⟨k, hk⟩ := cut
    simp only [hk]
    have ea : answer c.plan c.next.val (owned m.val) i.val = cutAnswer s k (lifted m parts.val (sent s)) := by
      simp only [answer, ← es, hk, g3]
    have := cut_reply_spec W h lt (es ▸ hk) m parts.deref { x with «at» := ⟨a'⟩ } c.publics.slice (t := (allTargets c.plan).length)
      (by rw [deref_val, ← es]; exact g1) (by rw [deref_val, ← es]; exact g2) hc hR (fun v hv => hb v (in_ranks.2 hv)) hy
    rw [← es, deref_val, ← ea] at this
    step with this as ⟨out, x', pub, hx⟩
    rcases hx with ⟨o1, o2, rfl⟩ | ⟨a, b, o1, o2, o3, o4, o5, o9, o6, o7, o8⟩
    · exact .inl ⟨o1, o2, hy⟩
    · exact .inr ⟨a, b, o1, o2, o3, o8, by rw [o4]; exact g4, by rw [o5]; exact later ho, o9, o6, o7⟩
  · have hk : ∀ k, s.kind ≠ .Cut k := fun k d => cut ⟨k, d⟩
    have li : i.val < x.opened.val.length := ho.1 ▸ hi
    have ea : answer c.plan c.next.val (owned m.val) i.val = (if s.packed.isSome then some (unpacked c.plan c.next.val (owned m.val) i.val) else
        sumOf s.ring s.count.val ((lifted m parts.val (sent s)).map (·.2))).map fun v =>
          ⟨s, [], encode (deg c.plan) s.ring v, if s.mask = none then put s.public v else id⟩ := by
      simp only [answer, ← es, g3, List.map_map, Function.comp_def]
    have whole : (do
        let (v1, index_mut_back) ← x.opened.index_mut_usize i
        let (r, v2, s5) ← relay.whole_reply s m parts.deref v1 c.publics.slice
        ok (r, ({ c with publics := ⟨s5⟩ } : relay.Relay), ({ x with «at» := ⟨a'⟩, opened := index_mut_back v2 } : relay.Round)))
        ⦃ out c' x' => c' = { c with publics := c'.publics } ∧
      ((out = .Err .Malformed ∧ answer c.plan c.next.val (owned m.val) i.val = none ∧ Shows c.plan c'.publics.val y) ∨
      ∃ a b, out = .Ok b ∧ answer c.plan c.next.val (owned m.val) i.val = some a ∧ bytes b.val = a.sum ∧ Shows c.plan c'.publics.val (a.keep y) ∧
        Offsets c.plan c.next.val (i.val + 1) x'.at.val ∧ Opened c.plan c.next.val (owned m.val) (i.val + 1) x'.opened.val ∧ x'.parts = x.parts ∧
        Chains x'.chain c.next.val g (e ++ a.lists.flatMap (·.2)) ∧
        owned x'.replies.val = (ranks c.plan).map fun v => R v ++ (a.lists.filter (·.1 ≠ v)).flatMap (·.2)) ⦄ := by
      step as ⟨op, back, e1, e2⟩
      have := whole_reply_spec W h lt (es ▸ hk) m parts.deref op c.publics.slice (u := unpacked c.plan c.next.val (owned m.val) i.val)
        (by rw [deref_val, ← es]; exact g1) hy fun d => by
          rw [e1, ho.2 _ li le_rfl d]
          obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 d
          exact decode_unpacked h _ _ _ (h.sized lt).ring ((h.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.2.2.1
      simp only [← es, deref_val] at this
      step with this as ⟨out, op', pub, hx⟩
      rcases hx with ⟨o1, o2, rfl⟩ | ⟨b, v, o1, o2, o3, o4⟩
      · exact .inl ⟨o1, by rw [ea, o2]; rfl, hy⟩
      · refine .inr ⟨⟨s, [], encode (deg c.plan) s.ring v, if s.mask = none then put s.public v else id⟩, b, o1, by rw [ea, o2]; rfl, o3, o4, g4, ⟨by simpa [e2] using ho.1, fun k hk d pk => ?_⟩, by simpa using hc, by simpa using hR⟩
        have hk' : k < x.opened.val.length := by simpa [e2] using hk
        have := ho.2 k hk' (by omega) pk
        simpa [e2, List.getElem_set_ne (show i.val ≠ k by omega)] using this
    clear this ea later g1 g2 g3 g4 hb hR hy ha ho hf
    split <;> first | exact absurd ‹_› (hk _) | exact whole

end Refine.SeedEngine.Batch.Proof.Relay
