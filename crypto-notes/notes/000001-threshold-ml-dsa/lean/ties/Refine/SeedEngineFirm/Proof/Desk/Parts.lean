import Refine.SeedEngineFirm.Proof.Desk.Base
import Refine.SeedEngineFirm.Proof.Desk.Chain
/-! # The desk: the parts of one vector -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {r i k : ℕ} {M : List Bytes}

theorem bind_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all
theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
/-- A malformed part leaves the sum as it is. -/
theorem add_keeps {s s' : relay.Sum} {ring count part e} (h : relay.Sum.add s ring count part = ok (.Err e, s')) : s' = s := by
  unfold relay.Sum.add at h
  cases ring <;> simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok] at h
  · obtain ⟨⟨r, a⟩, h1, h⟩ := bind_inv h
    cases ok_inj h
    unfold relay.add_bits at h1
    obtain ⟨b, -, h1⟩ := bind_inv h1
    split at h1
    · obtain ⟨_, -, h1⟩ := bind_inv h1; cases ok_inj h1
    iterate 4 obtain ⟨_, -, h1⟩ := bind_inv h1
    split at h1
    · cases ok_inj h1; rfl
    · obtain ⟨_, -, h1⟩ := bind_inv h1; cases ok_inj h1
  all_goals
    obtain ⟨r, -, h⟩ := bind_inv h
    first
    | (obtain ⟨cf, -, h⟩ := bind_inv h
       cases cf <;> obtain ⟨_, -, h⟩ := bind_inv h <;> cases ok_inj h
       rfl)
    | cases ok_inj h
theorem add_on (W : Words64) {ring : Batch.Ring} (hr : RingOk ring) (s : relay.Sum) (count : Usize) (part : Slice U8) {v : Vec} (hc : count.val < cap)
    (h : Adds ring count.val s v) (hl : part.val.length = ringBytes ring count.val) : relay.Sum.add s ring count part ⦃ e s' =>
      (e = .Err .Malformed ∧ decode ring count.val (bytes part.val) = none ∧ s' = s) ∨
      ∃ y, e = .Ok () ∧ decode ring count.val (bytes part.val) = some y ∧ Adds ring count.val s' (v.add y) ⦄ := by
  obtain ⟨⟨e, s'⟩, q, a⟩ := spec_imp_exists (adds_spec W hr s count part hc h hl)
  rw [q]
  refine (spec_ok _).2 (a.imp_left fun ⟨a, b⟩ => ⟨a, b, ?_⟩)
  subst a
  exact add_keeps q

/-! ## Offsets and parts -/
/-- The ranks under k stand after vector i, and the others before it. -/
def AtTo (P : Plan) (r i k : ℕ) (a : List Usize) : Prop := a.length = (allTargets P).length ∧
  ∀ u < a.length, (a[u]!).val = loadAt (loads P r) (if u < k then i + 1 else i) (holder P u)
variable {a : List Usize}
theorem AtTo.set (h : AtTo P r i k a) {z : Usize} (e : z.val = loadAt (loads P r) (i + 1) (holder P k)) : AtTo P r i (k + 1) (a.set k z) := by
  refine ⟨by simpa using h.1, fun u hu => ?_⟩
  have hu : u < a.length := by simpa using hu
  by_cases c : u = k
  · subst c; rw [getElem!_pos _ u (by simpa using hu), List.getElem_set_self, e, if_pos (Nat.lt_succ_self _)]
  · simpa [List.getElem?_set_ne (Ne.symm c), show u < k + 1 ↔ u < k by omega] using h.2 u hu
theorem AtTo.skip (h : AtTo P r i k a) (hi : i < (loads P r).length) (n : ¬ (loads P r)[i]!.senders.testBit (holder P k)) :
    AtTo P r i (k + 1) a := ⟨h.1, fun u hu => by
  by_cases c : u = k
  · subst c; rw [h.2 u hu, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), loadAt_succ hi, if_neg n, Nat.add_zero]
  · simpa only [show u < k + 1 ↔ u < k by omega] using h.2 u hu⟩
theorem AtTo.next (h : AtTo P r i (allTargets P).length a) : AtTo P r (i + 1) 0 a := ⟨h.1, fun u hu => by
  rw [h.2 u hu, if_pos (h.1 ▸ hu), if_neg (Nat.not_lt_zero _)]⟩
/-- The well-formed parts of vector i from the ranks under k, and the ranks with a malformed one. -/
def partsTo (P : Plan) (M : List Bytes) (r i k : ℕ) : List Vec :=
  ((List.range k).filter fun j => (loads P r)[i]!.senders.testBit (holder P j)).filterMap (partAt P M r i)
def Spoilt (P : Plan) (M : List Bytes) (r i j : ℕ) : Prop := j ∈ Desk.sendersAt P r i ∧ partAt P M r i j = none
theorem partsTo_skip (n : ¬ (loads P r)[i]!.senders.testBit (holder P k)) : partsTo P M r i (k + 1) = partsTo P M r i k := by
  simp only [partsTo, List.range_succ, List.filter_append, List.filter_cons, n, List.filter_nil, List.append_nil, Bool.false_eq_true, if_false]
theorem partsTo_add (n : (loads P r)[i]!.senders.testBit (holder P k)) :
    partsTo P M r i (k + 1) = partsTo P M r i k ++ (partAt P M r i k).toList := by
  simp only [partsTo, List.range_succ, List.filter_append, List.filter_cons, n, List.filter_nil, if_true, List.filterMap_append]
  cases e : partAt P M r i k <;> simp [e]
theorem partsTo_le : (partsTo P M r i k).length ≤ k :=
  (List.length_filterMap_le ..).trans ((List.length_filter_le ..).trans (by simp))
theorem spoilt_iff (hk : k < (allTargets P).length) (n : (loads P r)[i]!.senders.testBit (holder P k)) :
    Spoilt P M r i k ↔ partAt P M r i k = none := and_iff_right (mem_sendersAt.2 ⟨in_ranks.2 hk, n⟩)
theorem load_fields {a : program.firm.Load} {l : Load} (h : IsLoad a l) :
    a.ring = l.ring ∧ a.senders.val = l.senders ∧ a.bytes.val = l.bytes ∧ carryOf a.carry = l.carry := by
  rw [h.2]; exact ⟨rfl, rfl, rfl, rfl⟩
/-- The test whether the holder with rank j lies in a set. -/
theorem sends_test (targets : alloc.vec.Vec Usize) (ht : nats targets.val = allTargets P) (U : U32) (j : Usize)
    (hj : j.val < (allTargets P).length) {β : Type} {A B : Result β} {post : β → Prop}
    (hA : U.val.testBit (holder P j.val) → A ⦃ post ⦄) (hB : ¬ U.val.testBit (holder P j.val) → B ⦃ post ⦄) :
    (do let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) targets j
        let a ← U >>> i
        let b ← lift (a &&& 1#u32)
        if b = 1#u32 then A else B) ⦃ post ⦄ := by
  have hj' : j.val < targets.val.length := by rwa [← nats_length, ht]
  obtain ⟨t1, t2⟩ := target_at ht hj'
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2, _⟩
  have b := bit_one hi1 hi2
  rw [hi, t1] at b
  refine spec_ite (fun c => hA ?_) fun c => hB fun d => c (UScalar.eq_of_val_eq (by rw [b, d]; rfl))
  have : i2.val = 1 := by rw [c]; rfl
  rw [b] at this; simpa using this
/-- The part of rank j for vector i, and the first byte after it. -/
theorem part_spec (m : Messages) (a : Slice Usize) (j n : Usize) (hm : m.val.length = (allTargets P).length) (hi : i < (loads P r).length)
    (hj : j.val < (allTargets P).length) (fit : ¬ Missized P r (Rust.owned m.val) j.val) (ha : AtTo P r i j.val a.val)
    (hn : n.val = (loads P r)[i]!.bytes) (s : (loads P r)[i]!.senders.testBit (holder P j.val))
    {β : Type} {f : Slice U8 → Usize → Result β} {post : β → Prop}
    (hf : ∀ part z, bytes part.val = piece (Rust.owned m.val)[j.val]! (loadAt (loads P r) i (holder P j.val)) (loads P r)[i]!.bytes →
      part.val.length = n.val → z.val = loadAt (loads P r) (i + 1) (holder P j.val) → f part z ⦃ post ⦄) :
    (do let v ← Slice.index_usize m j
        let b ← Slice.index_usize a j
        let c ← Slice.index_usize a j
        let d ← c + n
        let part ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := b, «end» := d }
        let e ← Slice.index_usize a j
        let z ← e + n
        f part z) ⦃ post ⦄ := by
  have la : j.val < a.val.length := ha.1 ▸ hj
  have e := ha.2 _ la
  rw [if_neg (lt_irrefl _), getElem!_pos a.val _ la] at e
  have next := loadAt_succ hi (holder P j.val)
  have le := loadAt_le (all := loads P r) (i + 1) (holder P j.val)
  rw [if_pos s] at next
  have fit := not_not.1 fit
  rw [owned_at (hm ▸ hj), bytes_length, sentFirm] at fit
  step as ⟨v, hv⟩
  have := v.property
  rw [← hv] at fit
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  subst hb hc
  step as ⟨d, hd⟩
  step with range_spec v _ d (len := n.val) hd (by omega) as ⟨y, y1, y2⟩
  step as ⟨c, hc⟩
  subst hc
  step as ⟨z, hz⟩
  exact hf y z (by rw [y1, owned_at (hm ▸ hj), e, hn, hv]) y2 (by omega)

variable (W : Words64) (B : Below) (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (c : relay.Relay) (hp : c.plan = P)
  (ht : nats c.targets.val = allTargets P) (m : Messages) (hm : m.val.length = (allTargets P).length)
  (fit : ∀ j ∈ ranks P, ¬ Missized P r (Rust.owned m.val) j) (hi : i < (loads P r).length) {l : program.firm.Load} (hl : IsLoad l (loads P r)[i]!)
include W h h1 h2 ht hm fit hi hl
theorem summed_spec (n : ¬ InPoints P (loads P r)[i]!) (count : Usize) (hc : count = (step P (sole P (loads P r)[i]!)).count)
    (a : Slice Usize) (ha : AtTo P r i 0 a.val) : relay.firm.Relay.summed c l count m a ⦃ o a' =>
      repliesAt P (Rust.owned m.val) r i = [(sole P (loads P r)[i]!, bytes o.1.val)] ∧
      Marks P (allTargets P).length o.2.val (Spoilt P (Rust.owned m.val) r i) ∧ AtTo P r (i + 1) 0 a'.val ⦄ := by
  obtain ⟨s, -, eb⟩ := summed_single h.carried h1 h2 (load_mem hi) n
  obtain ⟨f1, f2, f3, -⟩ := load_fields hl
  have sz := h.toFramed.sized s.place.1
  have ro : RingOk l.ring := f1 ▸ s.ring ▸ sz.ring
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have small : count.val < cap := hc ▸ sz.count
  unfold relay.firm.Relay.summed relay.firm.Relay.summed_loop
  step with news_spec W ro count small as ⟨sum, h0⟩
  refine spec_bind (Pₘ := fun x => AtTo P r i (allTargets P).length x.1.val ∧
    Adds l.ring count.val x.2.1 ((partsTo P (Rust.owned m.val) r i (allTargets P).length).foldl Vec.add (.zero l.ring count.val)) ∧
    Marks P (allTargets P).length x.2.2.val (Spoilt P (Rust.owned m.val) r i)) ?_ ?_
  · refine index_loop _ (fun k (x : Slice Usize × relay.Sum × U32) => AtTo P r i k x.1.val ∧
      Adds l.ring count.val x.2.1 ((partsTo P (Rust.owned m.val) r i k).foldl Vec.add (.zero l.ring count.val)) ∧
      Marks P k x.2.2.val (Spoilt P (Rust.owned m.val) r i)) _ _ _ _ (by simp) ⟨ha, h0, .zero⟩ ?_ ?_
    · rintro j it it' ⟨x, y, U⟩ hj e ⟨g1, g2, g3⟩
      have hj : j.val < (allTargets P).length := by simpa [lt] using hj
      simp only [relay.firm.Relay.summed_loop.body, e, bind_tc_ok]
      refine sends_test _ ht _ j hj (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, g1.skip hi (f2 ▸ d), by rwa [partsTo_skip (f2 ▸ d)],
        g3.skip fun z => d (f2 ▸ (mem_sendersAt.1 z.1).2)⟩
      rw [f2] at d
      refine part_spec m x j l.bytes hm hi hj (fit _ (in_ranks.2 hj)) g1 f3 d fun part z p1 p2 p3 => ?_
      refine spec_bind (Slice.update_spec x j z (by show j.val < x.val.length; exact g1.1 ▸ hj)) fun x' hx => ?_
      have ep : partAt P (Rust.owned m.val) r i j.val = decode l.ring count.val (bytes part.val) := by rw [p1, f1, hc]; exact if_neg n
      have at' : AtTo P r i (j.val + 1) x'.val := by rw [hx, Slice.set_val_eq]; exact g1.set p3
      step with add_on W ro y count part small g2 (by rw [p2, f3, eb, f1, hc]) as ⟨o, y', q⟩
      rcases q with ⟨rfl, q, rfl⟩ | ⟨v, rfl, q, q'⟩
      all_goals
        simp only [core.result.Result.is_err, core.result.Result.is_ok, bind_tc_ok]
        refine mark_flag _ ht j hj _ U g3 ?_ fun V hV => (spec_ok _).2 ⟨_, rfl, at', ?_, hV⟩
        · rw [spoilt_iff hj d, ep, q]; simp
        rw [partsTo_add d, ep, q]
      · rwa [Option.toList_none, List.append_nil]
      · rwa [Option.toList_some, List.foldl_concat]
    · rintro it it' ⟨x, y, U⟩ e g
      simp only [relay.firm.Relay.summed_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lt] using g⟩
  · rintro ⟨x, y, U⟩ ⟨g1, g2, g3⟩
    step with encodes_spec W ro y small g2 as ⟨b, hb⟩
    refine ⟨?_, g3, g1.next⟩
    rw [← (encode_decode' h.toFramed.degree ro hb).1, f1, hc]
    exact if_neg n
include B hp
theorem elements_spec (n : InPoints P (loads P r)[i]!) (a : Slice Usize) (ha : AtTo P r i 0 a.val) :
    relay.firm.Relay.elements c l m a ⦃ o a' => List.Forall₂ (IsPoints (deg P) (loads P r)[i]!.ring (loads P r)[i]!.count) o.1.val
        (partsTo P (Rust.owned m.val) r i (allTargets P).length) ∧
      Marks P (allTargets P).length o.2.val (Spoilt P (Rust.owned m.val) r i) ∧ AtTo P r (i + 1) 0 a'.val ⦄ := by
  have M := umax W
  obtain ⟨-, f2, f3, -⟩ := load_fields hl
  have take := ((B.vectors W P h.carried r h1 h2).1 l _ (load_mem hi) hl n).2.2.2.1
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  unfold relay.firm.Relay.elements relay.firm.Relay.elements_loop
  refine spec_bind (Pₘ := fun x => AtTo P r i (allTargets P).length x.1.val ∧ List.Forall₂
    (IsPoints (deg P) (loads P r)[i]!.ring (loads P r)[i]!.count) x.2.1.val (partsTo P (Rust.owned m.val) r i (allTargets P).length) ∧
    Marks P (allTargets P).length x.2.2.val (Spoilt P (Rust.owned m.val) r i)) ?_ fun ⟨x, y, U⟩ ⟨g1, g2, g3⟩ => (spec_ok _).2 ⟨g2, g3, g1.next⟩
  refine index_loop _ (fun k (x : Slice Usize × alloc.vec.Vec store.Data × U32) => AtTo P r i k x.1.val ∧
    List.Forall₂ (IsPoints (deg P) (loads P r)[i]!.ring (loads P r)[i]!.count) x.2.1.val (partsTo P (Rust.owned m.val) r i k) ∧
    Marks P k x.2.2.val (Spoilt P (Rust.owned m.val) r i)) _ _ _ _ (by simp) ⟨ha, .nil, .zero⟩ ?_ ?_
  · rintro j it it' ⟨x, y, U⟩ hj e ⟨g1, g2, g3⟩
    have hj : j.val < (allTargets P).length := by simpa [lt] using hj
    simp only [relay.firm.Relay.elements_loop.body, e, bind_tc_ok]
    refine sends_test _ ht _ j hj (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, g1.skip hi (f2 ▸ d), by rwa [partsTo_skip (f2 ▸ d)],
      g3.skip fun z => d (f2 ▸ (mem_sendersAt.1 z.1).2)⟩
    rw [f2] at d
    refine part_spec m x j l.bytes hm hi hj (fit _ (in_ranks.2 hj)) g1 f3 d fun part z p1 p2 p3 => ?_
    have lx : j.val < x.val.length := g1.1 ▸ hj
    step as ⟨_, back, _, hb⟩
    have ep : partAt P (Rust.owned m.val) r i j.val = takeBundle (deg P) (loads P r)[i]! (bytes part.val) := by rw [p1]; exact if_pos n
    have at' : AtTo P r i (j.val + 1) (back z).val := by rw [hb, Slice.set_val_eq]; exact g1.set p3
    rw [hp]
    refine spec_bind (take part) fun o ho => ?_
    rcases Take.cases ho with ⟨rfl, q⟩ | ⟨u, v, rfl, q, q'⟩
    · exact mark_spec _ ht j hj _ U g3 (by rw [if_pos ((spoilt_iff hj d).2 (ep.trans q))]; rfl) fun V hV =>
        (spec_ok _).2 ⟨_, rfl, at', by rw [partsTo_add d, ep, q]; simpa using g2, hV⟩
    · have := g2.length_eq.trans_le partsTo_le
      refine spec_bind (alloc.vec.Vec.push_spec y u (by dsimp only at this; omega)) fun y' hy => (spec_ok _).2 ⟨_, rfl, at', ?_,
        g3.skip fun z => by cases (ep.trans q).symm.trans z.2⟩
      rw [hy, partsTo_add d, ep, q]
      exact List.rel_append g2 (.cons q' .nil)
  · rintro it it' ⟨x, y, U⟩ e g
    simp only [relay.firm.Relay.elements_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lt] using g⟩

end Refine.SeedEngineFirm.Proof.Desk
