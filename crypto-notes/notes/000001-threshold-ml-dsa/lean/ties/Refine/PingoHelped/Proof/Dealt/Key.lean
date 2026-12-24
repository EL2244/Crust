import Refine.PingoHelped.Proof.Dealt.Key.Groups
import Refine.Glaze.Main
import Refine.Pingo.Proof.Glue
import Refine.PingoHelped.Proof.Dealt.Key.Draw
import Refine.PingoHelped.Proof.Dealt.Key.Turn
import Refine.PingoHelped.Proof.Dealt.DeskSteers
import Refine.PingoHelped.Proof.Plans
/-! # The key for dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt.Ky
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range)
open Refine.Pingo.Sto St

theorem index_spec (hw : Words64) (l : Slice U32) (hl : (nats l.val).Pairwise (· < ·)) (g : U32) (m : ℕ) (hm : m < l.val.length) (e : (l.val[m]!).val = g.val)
    (sm : l.val.length ≤ 2 ^ 32) : key.dealt.index l g ⦃ y => y.val = m ⦄ := by
  have big := hw.max
  have mono {a b : ℕ} (hb : b < l.val.length) (h : a < b) : (l.val[a]!).val < (l.val[b]!).val := by
    have := List.pairwise_iff_getElem.1 hl a b (by simp; omega) (by simpa using hb) h
    rw [getElem!_pos l.val a (by omega), getElem!_pos l.val b hb]; simpa [nats] using this
  unfold key.dealt.index key.dealt.index_loop
  refine loop.spec_decr_nat (fun x => x.2.val - x.1.val) (fun (x : Usize × Usize) => x.1.val ≤ m ∧ m < x.2.val ∧ x.2.val ≤ l.val.length) _ _ _ ?_ ⟨by simp, hm, le_rfl⟩
  rintro ⟨lo, hi⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [key.dealt.index_loop.body]
  step as ⟨d, ed, _⟩
  split
  · next c =>
    have c : 1 < d.val := c
    step as ⟨s, es⟩
    step as ⟨mid, em⟩
    step with sget l mid (by omega) as ⟨x, ex⟩
    split
    · next b =>
      have b : x.val ≤ g.val := b
      have : mid.val ≤ m := by by_contra q; have := mono (a := m) (b := mid.val) (by omega) (by omega); rw [← ex] at this; omega
      exact (spec_ok _).2 ⟨this, h2, h3, by dsimp only; omega⟩
    · next b =>
      have b : ¬ x.val ≤ g.val := b
      have : m < mid.val := by
        by_contra q
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt q) with q | q
        · have := mono hm q; rw [← ex] at this; omega
        · rw [← q, ← ex] at e; omega
      exact (spec_ok _).2 ⟨h1, this, by dsimp only; omega, by dsimp only; omega⟩
  · next c =>
    have c : ¬ 1 < d.val := c
    exact (spec_ok _).2 (by omega)

theorem mem_groups {i a G : ℕ} : G ∈ groupsOf i a ↔ G < 2 ^ 25 ∧ G.testBit i ∧ size G ≤ a + 1 := by
  simp only [groupsOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
theorem groups_le (i a : ℕ) : (groupsOf i a).length ≤ 2 ^ 25 := (List.length_filter_le ..).trans (by rw [List.length_range])
theorem groups_rise (i a : ℕ) : (groupsOf i a).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem size_mono {G H : ℕ} (h : H &&& G = G) : size G ≤ size H := ((PingoHelped.members_nodup G).subperm fun p hp => by
  rw [PingoHelped.mem_members] at *; rw [← h, Nat.testBit_and, Bool.and_eq_true] at hp; exact ⟨hp.1, hp.2.1⟩).length_le
/-- G lies in H just if its other members lie among those of H. -/
theorem within_others {i G H : ℕ} (a : G.testBit i) (b : H.testBit i) : H &&& G = G ↔ (G ^^^ 2 ^ i) &&& (H ^^^ 2 ^ i) = G ^^^ 2 ^ i := by
  rw [Nat.eq_iff_testBit_eq, @Nat.eq_iff_testBit_eq ((G ^^^ 2 ^ i) &&& _)]
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
  refine forall_congr' fun q => ?_
  by_cases d : i = q
  · subst d; simp [a, b]
  · simp [d, Bool.and_comm]
theorem back {i G : ℕ} (a : G.testBit i) : (G ^^^ 2 ^ i) ||| 2 ^ i = G := Nat.eq_of_testBit_eq fun q => by
  by_cases d : i = q
  · subst d; simp [a]
  · simp [d]

variable (k : Keyed) (hw : Words64) (hi : k.i < 25) (a : ℕ) (l : Slice U32) {L : List ℕ} (hl : nats l.val = L) (rise : L.Pairwise (· < ·)) (few : L.length ≤ 2 ^ 25)
  (mem : ∀ {G}, G ∈ L ↔ G < 2 ^ 25 ∧ G.testBit k.i ∧ size G ≤ a + 1)
include hw hl rise few
/-- One seed goes to the root of the group g alone. -/
theorem feed (seed : Slice U8) (g : U32) (hg : g.val ∈ L) (X : Slice mldsa.keccak.Xof) (lX : X.val.length = l.val.length) (b : ℕ → Bytes)
    (hX : ∀ m < l.val.length, Rooted k X.val[m]! (l.val[m]!).val (b (l.val[m]!).val)) {β : Type} (f : Slice mldsa.keccak.Xof → Result β) (Q : β → Prop)
    (hf : ∀ Y : Slice mldsa.keccak.Xof, Y.val.length = l.val.length → (∀ m < l.val.length,
      Rooted k Y.val[m]! (l.val[m]!).val (b (l.val[m]!).val ++ if (l.val[m]!).val = g.val then bytes seed.val else [])) → f Y ⦃ Q ⦄) :
    (do let i ← key.dealt.index l g; let (x, back) ← Slice.index_mut_usize X i; let y ← mldsa.keccak.Xof.absorb x seed; f (back y)) ⦃ Q ⦄ := by
  obtain ⟨m, hm, em⟩ := List.getElem_of_mem hg
  have ll : l.val.length = L.length := by rw [← hl, nats_length]
  have at' (n : ℕ) (hn : n < l.val.length) : (l.val[n]!).val = L[n]'(ll ▸ hn) := Refine.Pingo.Sto.nats_at hl n _
  step with index_spec hw l (hl ▸ rise) g m (by omega) ((at' m (by omega)).trans em) (by omega) as ⟨i, ei⟩
  refine spec_bind (St.smut X i (by omega)) ?_
  rintro ⟨x, bk⟩ ⟨ex, eb⟩
  simp only [uncurry_apply_pair]
  rw [ei] at ex eb
  step with (ex ▸ hX m (by omega)).absorb k seed as ⟨y, hy⟩
  refine hf _ (by simp [eb, lX]) fun n hn => ?_
  rw [eb, bang_set _ _ _ _ (by omega)]
  split
  · subst n; rw [if_pos ((at' m hn).trans em)]; exact hy
  · next ne =>
    rw [if_neg, List.append_nil]; exact hX n hn
    intro q
    exact ne ((List.Nodup.getElem_inj_iff (rise.imp ne_of_lt)).1 ((at' n hn).symm.trans (q.trans em.symm)))
include mem
theorem spread_spec (seed : Slice U8) (H : ℕ) (h1 : H < 2 ^ 25) (h2 : H.testBit k.i) (h3 : size H ≤ a + 1) (others me : U32) (eo : others.val = H ^^^ 2 ^ k.i)
    (em : me.val = 2 ^ k.i) (X : Slice mldsa.keccak.Xof) (lX : X.val.length = l.val.length) (b : ℕ → Bytes)
    (hX : ∀ m < l.val.length, Rooted k X.val[m]! (l.val[m]!).val (b (l.val[m]!).val)) : key.dealt.spread seed others me l X ⦃ Y => Y.val.length = l.val.length ∧
      ∀ m < l.val.length, Rooted k Y.val[m]! (l.val[m]!).val (b (l.val[m]!).val ++ if H &&& (l.val[m]!).val = (l.val[m]!).val then bytes seed.val else []) ⦄ := by
  have own (m : ℕ) (hm : m < l.val.length) : (l.val[m]!).val.testBit k.i := by
    refine (mem.1 (hl ▸ ?_ : _ ∈ L)).2.1
    rw [getElem!_pos l.val m hm]; exact List.mem_map_of_mem (List.getElem_mem hm)
  let c (s G : ℕ) : Bytes := b G ++ if H &&& G = G ∧ s < G ^^^ 2 ^ k.i then bytes seed.val else []
  have walked : key.dealt.spread_loop seed others me l X others ⦃ Y => Y.val.length = l.val.length ∧
      ∀ m < l.val.length, Rooted k Y.val[m]! (l.val[m]!).val (c 0 (l.val[m]!).val) ⦄ := by
    unfold key.dealt.spread_loop
    refine loop.spec_decr_nat (fun x => x.2.val) (fun (x : Slice mldsa.keccak.Xof × U32) => x.2.val &&& others.val = x.2.val ∧ x.1.val.length = l.val.length ∧
      ∀ m < l.val.length, Rooted k x.1.val[m]! (l.val[m]!).val (c x.2.val (l.val[m]!).val)) _ _ _ ?_ ⟨Nat.and_self _, lX, fun m hm => ?_⟩
    · rintro ⟨Y, s⟩ ⟨q1, q2, q3⟩
      dsimp only at q1 q2 q3
      simp only [key.dealt.spread_loop.body, lift, bind_tc_ok]
      split
      · have s0 : 0 < s.val := by scalar_tac
        have off : ¬ s.val.testBit k.i := by rw [← q1, eo]; simp [h2]
        have vg : (s ||| me).val ^^^ 2 ^ k.i = s.val := by
          rw [UScalar.val_or, em]
          refine Nat.eq_of_testBit_eq fun q => ?_
          by_cases d : k.i = q
          · subst d; simp [off]
          · simp [d]
        have bit : (s ||| me).val.testBit k.i := by simp [em]
        have sub : H &&& (s ||| me).val = (s ||| me).val := (within_others bit h2).2 (by rw [vg, ← eo, q1])
        refine feed k hw l hl rise few seed (s ||| me) (mem.2 ⟨(sub ▸ Nat.and_le_left).trans_lt h1, bit, (size_mono sub).trans h3⟩) Y q2 (c s.val) q3
          (fun Z => do let u ← s - 1#u32; ok (ControlFlow.cont (Z, u &&& others))) _ fun Z z1 z2 => ?_
        step as ⟨u, eu, _⟩
        have le : u.val &&& others.val ≤ u.val := Nat.and_le_left
        refine ⟨by rw [UScalar.val_and, Nat.and_assoc, Nat.and_self], z1, fun m hm => ?_, by rw [UScalar.val_and]; omega⟩
        have z := z2 m hm
        by_cases d : (l.val[m]!).val = (s ||| me).val
        · simp only [c, d, vg, lt_self_iff_false, and_false, if_false, if_true, List.append_nil] at z ⊢
          rwa [if_pos ⟨sub, by rw [UScalar.val_and]; omega⟩]
        · rw [if_neg d, List.append_nil] at z
          have : (H &&& (l.val[m]!).val = (l.val[m]!).val ∧ (u &&& others).val < (l.val[m]!).val ^^^ 2 ^ k.i) ↔
              (H &&& (l.val[m]!).val = (l.val[m]!).val ∧ s.val < (l.val[m]!).val ^^^ 2 ^ k.i) := and_congr_right fun w => by
            have w := (within_others (own m hm) h2).1 w
            have ne : (l.val[m]!).val ^^^ 2 ^ k.i ≠ s.val := fun q => d (by rw [← back (own m hm), q, UScalar.val_or, em])
            have := Refine.Pingo.Sto.walk s.val others.val _ q1 (eo ▸ w)
            rw [UScalar.val_and, eu]; rw [eu] at le; omega
          simpa only [c, this] using z
      · have s0 : s.val = 0 := by scalar_tac
        exact (spec_ok _).2 ⟨q2, s0 ▸ q3⟩
    · simp only [c]
      rw [if_neg, List.append_nil]; exact hX m hm
      rintro ⟨w, q⟩
      have w := (within_others (own m hm) h2).1 w
      have : (l.val[m]!).val ^^^ 2 ^ k.i ≤ H ^^^ 2 ^ k.i := w ▸ Nat.and_le_right
      omega
  unfold key.dealt.spread
  refine spec_bind walked fun Y ⟨y1, y2⟩ => ?_
  have one : H &&& me.val = me.val := (within_others (by simp [em]) h2).2 (by simp [em])
  refine feed k hw l hl rise few seed me (mem.2 ⟨(one ▸ Nat.and_le_left).trans_lt h1, by simp [em], (size_mono one).trans h3⟩) Y y1 (c 0) y2 ok _ fun Z z1 z2 => ?_
  refine (spec_ok _).2 ⟨z1, fun m hm => ?_⟩
  have z := z2 m hm
  by_cases d : (l.val[m]!).val = me.val
  · simp only [c, d, em, Nat.xor_self, lt_self_iff_false, and_false, if_false, if_true, List.append_nil] at z ⊢
    rwa [if_pos (em ▸ one)]
  · have : 0 < (l.val[m]!).val ^^^ 2 ^ k.i := Nat.pos_of_ne_zero fun q => d (by rw [em]; exact Nat.xor_eq_zero_iff.1 q)
    simpa only [c, d, this, and_true, if_false, List.append_nil] using z

include hi in
theorem group_seeds_spec (s : key.Store) (y) (st : IsStore s y k) (hs : ∀ H ∈ k.held, H < 2 ^ 25 ∧ size H ≤ a + 1) :
    key.dealt.Store.group_seeds s l ⦃ r => ∃ v, r = .Ok v ∧ v.val.map (bytes ·.val) = L.map k.sigma ⦄ := by
  obtain ⟨⟨rc, sid, -, kid⟩, ⟨pi, -⟩, ⟨hh, hb, hz⟩, -⟩ := st
  have big := hw.max
  have sid' : bytes s.group.val.sid.val = k.sid := rc.names.1.trans sid.symm
  have ll : l.val.length = L.length := by rw [← hl, nats_length]
  have lh : s.held.val.length = k.held.length := by rw [← hh]; simp
  have wide (u : U32) : (UScalar.cast .U64 u).val = u.val := cast_small _ u.hBounds (.inr (.inl rfl))
  unfold key.dealt.Store.group_seeds
  simp only [Mem.space_eq, branch_ok, bind_tc_ok]
  step with one_shift s.party (by omega) as ⟨me, em⟩
  rw [pi] at em
  have one : key.dealt.Store.group_seeds_loop0 ⟨0#usize, l.len⟩ l s.group (alloc.vec.Vec.with_capacity _ l.len) ⦃ X =>
      X.val.length = l.val.length ∧ ∀ m < l.val.length, Rooted k X.val[m]! (l.val[m]!).val [] ⦄ := by
    unfold key.dealt.Store.group_seeds_loop0
    refine index_loop _ (fun n (X : Xofs) => X.val.length = n ∧ ∀ m < n, Rooted k X.val[m]! (l.val[m]!).val []) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
    · rintro m it it' X hm e ⟨q1, q2⟩
      have hm : m.val < l.val.length := hm
      simp only [key.dealt.Store.group_seeds_loop0.body, e, bind_tc_ok, lift, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
      step with sget l m hm as ⟨u, eu⟩
      step with Refine.Pingo.Rp.root_head s.group.val.sid (UScalar.cast .U64 u) as ⟨x, hx⟩
      step as ⟨X', eX⟩
      refine ⟨_, rfl, by simp [eX, q1], fun n hn => ?_⟩
      rw [eX, getElem!_pos _ _ (by simp; omega)]
      by_cases c : n = m.val
      · subst c; rw [List.getElem_append_right (by omega)]; simpa [St.Rooted, q1, sid', wide, eu] using hx
      · rw [List.getElem_append_left (by omega), ← getElem!_pos X.val n (by omega)]; exact q2 n (by omega)
    · rintro it it' X e q
      simp only [key.dealt.Store.group_seeds_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  step with one as ⟨X, lX, hX⟩
  have two : key.dealt.Store.group_seeds_loop1 ⟨0#usize, s.held.len⟩ s.held s.seeds l me X ⦃ X =>
      X.val.length = l.val.length ∧ ∀ m < l.val.length, Rooted k X.val[m]! (l.val[m]!).val (upTo k (l.val[m]!).val k.held.length) ⦄ := by
    unfold key.dealt.Store.group_seeds_loop1
    refine index_loop _ (fun n (Y : Xofs) => Y.val.length = l.val.length ∧ ∀ m < l.val.length, Rooted k Y.val[m]! (l.val[m]!).val (upTo k (l.val[m]!).val n)) _ _ _ _
      (by simp) ⟨lX, hX⟩ ?_ ?_
    · rintro m it it' Y hm e ⟨q1, q2⟩
      have mh : m.val < k.held.length := lh ▸ hm
      have lsd : s.seeds.val.length = 32 * k.held.length := by rw [← (Refine.Pingo.Rp.seed_at _ _ hz _ mh).1, ← hb, bytes_length]
      have := s.seeds.property
      have eH : (s.held.val[m.val]!).val = k.held[m.val] := Refine.Pingo.Sto.nats_at hh _ mh
      obtain ⟨b1, b2⟩ := hs _ (List.getElem_mem mh)
      simp only [key.dealt.Store.group_seeds_loop1.body, e, bind_tc_ok, lift, uncurry_apply_pair]
      step as ⟨p, ep⟩
      step as ⟨p', ep'⟩
      step as ⟨q, eq⟩
      refine spec_bind (Refine.Pingo.Rp.seed_slice _ _ hz s.seeds.slice hb m p q mh (by omega) (by omega)) fun sd esd => ?_
      step with uget s.held m hm as ⟨H, eH'⟩
      simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine spec_bind (spread_spec k hw a l hl rise few mem sd k.held[m.val] b1 (List.mem_filter.1 (List.getElem_mem mh)).2 b2 _ me
        (by rw [UScalar.val_xor, em, cast_small _ (by rw [eH', eH]; omega) (.inr (.inr rfl)), eH', eH]) em Y.slice q1 (upTo k · m.val) q2) fun Z z =>
        (spec_ok _).2 ⟨_, rfl, z.1, fun n hn => ?_⟩
      rw [upTo_succ k _ _ mh, ← esd]; exact z.2 n hn
    · rintro it it' Y e q
      simp only [key.dealt.Store.group_seeds_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lh] using q⟩
  step with two as ⟨X, lX, hX⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (Std.Array U8 32#usize) => v.val.map (bytes ·.val) = L.map k.sigma) ?_ fun v q => (spec_ok _).2 ⟨v, rfl, q⟩
  unfold key.dealt.Store.group_seeds_loop2
  refine index_loop _ (fun n (v : alloc.vec.Vec (Std.Array U8 32#usize)) => v.val.map (bytes ·.val) = (L.take n).map k.sigma) _ _ _ _ (by simp) rfl ?_ ?_
  · intro m it it' v hm e q
    have hm : m.val < l.val.length := hm
    have hm' : m.val < L.length := ll ▸ hm
    have lv : v.val.length = m.val := by simpa [hm'.le] using congrArg List.length q
    have eG : (l.val[m.val]!).val = L[m.val] := Refine.Pingo.Sto.nats_at hl _ hm'
    simp only [key.dealt.Store.group_seeds_loop2.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
    step with uget X m (by omega) as ⟨x, ex⟩
    obtain ⟨c1, c2⟩ := root_of k _ (eG ▸ (mem.1 (List.getElem_mem hm')).2.1) x (ex ▸ hX _ hm)
    rw [c1, bind_tc_ok]
    step with c2 as ⟨rt, ert⟩
    step with sget l m hm as ⟨u, eu⟩
    step with seed_of_spec s.group.val.kid (UScalar.cast .U64 u) rt as ⟨r, hr⟩
    step as ⟨v', ev⟩
    exact ⟨_, rfl, by rw [ev, List.take_succ_eq_append_getElem hm', List.map_append, List.map_append, q, List.map_singleton, hr, wide, eu, ert, ← kid, eG]; rfl⟩
  · intro it it' v e q
    simp only [key.dealt.Store.group_seeds_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← ll])] at q⟩

omit hw hl rise few mem
theorem line_facts : ∀ l ∈ dealtLines, l.dealt = true ∧ l.base.N = 25 ∧ l.base.active = 25 ∧ l.kind = 0 ∧ l.base.f = 12 ∧ l.stock = false ∧
    (l.cell = 10 ∨ l.cell = 11) ∧ l.base.dev2 < 2 ^ 17 := by decide +kernel
theorem record_group {g x y} (h : IsRecord g x y) (hd : x.Dealt) : IsGroup g (groupOf x (bytes g.kid.val) (Fips204.real.h y.pk 64)) := by
  obtain ⟨dl, eN, -, -, ef, -⟩ := line_facts _ hd.1
  have hp := h.plan.1
  have a := hd.2.2.2.2.1
  have b := hd.2.2.2.2.2.1
  rw [show x.row.f = 12 from ef] at a
  rw [show x.row.N = 25 from eN] at b
  exact ⟨⟨h.row.1, h.row.2.1.symm, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2.1.trans dl, _, hd.1, rfl, rfl⟩, ⟨hp.2.1, hp.2.2.2.2.1, hd.2.2.1, hd.2.2.2.1⟩,
    ⟨rfl, h.key.2.2.2.2.1⟩, a, b⟩
theorem low_range (r : Fq) : |(Fips204.power2Round r).2| < 2 ^ 40 := by
  have h : r.val < 8380417 := ZMod.val_lt r
  simp only [Fips204.power2Round, Common.modpm, Fips204.d]
  rw [abs_lt]; split_ifs <;> constructor <;> omega
theorem record_low {g x y} (h : IsRecord g x y) : 6 ≤ g.public.t0.length ∧ ∀ v ∈ g.public.t0.val, Glaze.Small 40 (Glaze.ip v) := by
  obtain ⟨n0, v0⟩ := Refine.Pingo.Gl.at_flat g.public.t0.val (ints ·.val) id (fun c => (y.high c).2) (fun a => by simp [ints]) (by simpa using h.key.2.2.2.2.2.1)
  refine ⟨n0.ge, fun v hv w hw => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hw
  have := v0 j (n0 ▸ hj) i hi
  rw [getElem!_pos g.public.t0.val j hj, id, getElem!_pos _ i (by simp [ints, hi])] at this
  have b := low_range ((y.t[256 * j + i]! : ℕ) : Fq)
  rw [Glaze.ip_get, getElem!_pos _ i (by simp [hi])]
  simp only [ints, List.getElem_map, Record.high] at this
  rw [this]; exact b
theorem glues' : Glues := fun hw g x y h hd => by
  refine ⟨record_group h hd, ?_, spec_mono (ownSteers g _ _ (record_group h hd) (h.key.1.trans (by simp [pingo.params.FORMAT])) h.key.2.1
    (record_low h).1 (record_low h).2) fun T ⟨s, q, _⟩ => ⟨s, q⟩⟩
  have lr : y.rho.length = 32 := by rw [← h.key.2.2.1]; simp [bytes]
  obtain ⟨n1, v1⟩ := Refine.Pingo.Gl.at_flat g.public.t1.val (nats ·.val) (Nat.cast : ℕ → ℤ) _ (fun a => by simp [nats]) h.key.2.2.2.2.2.2
  have nat (a : Mldsa.Poly) (i : ℕ) (hi : i < 256) : (nats a.val)[i]! = (a.val[i]! : U32).val := by
    rw [getElem!_pos _ i (by simp [nats, hi]), getElem!_pos a.val i (by simp [hi])]; simp [nats]
  obtain ⟨t1, t2⟩ := Fips204.pk_trip (p := Fips204.ml65) y.rho (.ofFn fun j => .ofFn fun i => (y.high (256 * j + i)).1) lr fun i j => by
    simpa [Record.high] using Refine.Pingo.Gl.high_range _
  refine ⟨h.key.1, ?_, h.key.2.1, ⟨⟨n1.ge, fun j hj i hi => ?_⟩, ?_⟩,
    by have := h.fraction.1; omega, ⟨by have := h.fraction.2.1.1; omega, fun j hj => h.fraction.2.1.2 j (by omega)⟩, rfl⟩
  · have := congrArg List.length h.key.2.2.2.1
    rw [Record.pk, t1] at this
    simpa [bytes] using this
  · have := v1 j hj i hi
    rw [nat _ _ hi] at this
    have b := (Refine.Pingo.Gl.high_range ((y.t[256 * j + i]! : ℕ) : Fq)).2
    have : ((((g.public.t1.val[j]!).val[i]!).val : ℕ) : ℤ) < 1024 := this ▸ b
    show _ < 8380417
    omega
  · rw [h.key.2.2.2.1, Record.pk, t2]
    refine Vector.ext fun j hj => Vector.ext fun i hi => ?_
    have := v1 j hj i hi
    rw [nat _ _ hi] at this
    simp only [Mldsa.vi, Mldsa.ri, Vector.getElem_ofFn]
    exact this

theorem stores : Stores := by
  intro _ hw s y k st
  have hp := st.group.1.plan
  refine ⟨fun h => ?_, fun hd => ?_⟩
  · simp [key.dealt.Store.dealt_key, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, rows.Plan.impl.row, hp.1.1.2.2.2.2.2.1, h]
  intro r x
  obtain ⟨dl, eN, eA, ek, -, ns, cell, dv⟩ := line_facts _ hd.1
  replace eN : k.x.row.N = 25 := eN
  replace eA : k.x.row.active = 25 := eA
  have grp := record_group st.group.1 hd
  have hi : k.i < 25 := eN ▸ st.party.2
  have en : s.group.val.d.row.n.val = 25 := eN ▸ st.group.1.row.1.N
  have ea : s.group.val.plan.receivers.val = k.x.receivers := hp.1.2.2.2.2.1
  have r1 := hd.2.2.1
  have r6 := hd.2.2.2.1
  have held : ∀ H ∈ k.held, H < 2 ^ 25 ∧ size H ≤ k.x.receivers + 1 := fun H hH => by
    have := (PingoHelped.mem_lex_iff (by omega) _ _).1 (List.mem_filter.1 hH).1
    rw [eN, Plan.level, Plan.widest, if_pos ek, if_pos dl, eN, eA] at this
    omega
  unfold key.dealt.Store.dealt_key
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, rows.Plan.impl.row, bind_tc_ok, hp.1.1.2.2.2.2.2.1, dl, if_true, lift]
  step with (PingoHelped.listed hw _ _ hp.1 hp.2).2.1 as ⟨w, ew⟩
  have one : nats (Array.to_slice (Array.make 1#usize [w])).val = [k.x.all] := by rw [← ew]; rfl
  have run := Pd.draw_runs hw hp.1 hp.2 hd.1 st.group.1.draws.2 (h := ⟨s.group.val.sid, s.group.val.salt, s.held.deref, s.seeds.deref⟩)
    ⟨st.group.1.names.1.trans st.group.2.1.symm, st.group.1.names.2.1.trans st.group.2.2.1.symm, by simpa only [Seeded, deref_val] using st.seeds⟩ s.party st.party.1 st.party.2
    (Array.to_slice (Array.make 1#usize [w])) (by
      rw [one]; rintro _ ⟨⟩
      · refine ⟨⟨Nat.and_self _, by rw [eA, Plan.all, eN]; decide +kernel, by simp [hd.2.2.2.2.2.2.1]⟩, (Rc.all_bit _ _).2 st.party.2⟩
      · contradiction)
  rw [if_pos (show k.Ends from fun c => by simp [ns] at c)] at run
  refine spec_bind run ?_
  rintro _ ⟨d, rfl, d1, d2, d3⟩
  simp only [branch_ok, bind_tc_ok]
  by_cases hg : k.Good
  swap
  · rw [if_neg hg, if_neg (mt d1.1 hg)]; exact (spec_ok _).2 rfl
  have lz : 0 < d.shares.val.length := by rw [show d.shares.val.length = 1 from d2]; omega
  obtain ⟨z1, z2, z3⟩ := (d3 hg).1 0 d.shares.val[0] k.x.all (List.getElem?_eq_getElem lz) (by rw [one]; rfl)
  rw [← getElem!_pos d.shares.val 0 lz] at z1 z2
  rw [if_pos hg, if_pos (d1.2 hg)]
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with uget d.shares 0#usize lz as ⟨z, e1⟩
  show (d.shares.index_usize 0#usize >>= _) ⦃ _ ⦄
  step with uget d.shares 0#usize lz as ⟨z', e2⟩
  obtain rfl : z = z' := e1.trans e2.symm
  show (key.Turn.new s.group.val z.val.1.deref z.val.2.deref >>= _) ⦃ _ ⦄
  refine spec_bind (Sd'.turn_spec hw k _ hp.1 hp.2 hd.1 k.x.all _ _ (by rw [deref_val, e1]; exact z1) (by rw [deref_val, e1]; exact z2) z3) fun t ht => ?_
  rcases hc : checked r 1024 x with e | κ <;> rw [hc] at ht
  · subst ht; simp [branch_err, residual_err, Except.toOption]
  obtain ⟨u, rfl, u1, u2, u3, u4, u5, u6⟩ := ht
  simp only [branch_ok, bind_tc_ok, rows.Plan.impl.receivers, Except.toOption]
  have big := hw.max
  have places : key.dealt.Store.dealt_key_loop ⟨0#usize, s.group.val.d.row.n⟩ (alloc.vec.Vec.new Usize) ⦃ v => nats v.val = range 25 ⦄ := by
    unfold key.dealt.Store.dealt_key_loop
    refine index_loop _ (fun n (v : alloc.vec.Vec Usize) => nats v.val = range n) _ _ _ _ (by simp) rfl ?_ ?_
    · intro p it it' v hp e q
      have : v.val.length = p.val := by simpa using congrArg List.length q
      simp only [key.dealt.Store.dealt_key_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨v', ev⟩
      exact ⟨_, rfl, by rw [ev, List.range_succ, ← q]; simp [nats]⟩
    · intro it it' v e q
      simp only [key.dealt.Store.dealt_key_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, en ▸ q⟩
  step with places as ⟨set, es⟩
  have ls : set.val.length = 25 := by simpa using congrArg List.length es
  refine spec_bind (list_spec hi hw s.group.val.d.row.n s.group.val.plan.receivers s.party en (by omega) st.party.1) ?_
  rintro _ ⟨v, rfl, ev⟩
  simp only [branch_ok, bind_tc_ok]
  rw [ea] at ev
  generalize hL : groupsOf k.i k.x.receivers = L at ev ⊢
  have mem {G} : G ∈ L ↔ G < 2 ^ 25 ∧ G.testBit k.i ∧ size G ≤ k.x.receivers + 1 := hL ▸ mem_groups
  refine spec_bind (group_seeds_spec k hw hi k.x.receivers v.deref (L := L) (by rw [deref_val, ev]) (hL ▸ groups_rise ..) (hL ▸ groups_le ..) (hL ▸ mem_groups) s y st held) ?_
  rintro _ ⟨sd, rfl, esd⟩
  simp only [branch_ok, bind_tc_ok]
  have made : dealt.groups.Groups.new set.deref s.party s.group.val.plan.receivers sd ⦃ o => ∃ c, o = .Ok c ∧ nats c.set.val = range 25 ∧ c.me = s.party ∧
      c.a = s.group.val.plan.receivers ∧ nats c.groups.val = L ∧ c.seeds = sd ⦄ := by
    have pi := st.party.1
    have len : (Slice.len set.deref).val = 25 := by simp [deref_val, ls]
    unfold dealt.groups.Groups.new
    step as ⟨c, ec⟩
    rw [if_neg (show ¬ 31#usize < _ by rw [UScalar.lt_equiv, len]; decide), if_neg (show ¬ _ ≤ s.party by rw [UScalar.le_equiv, len]; omega),
      if_neg (by rw [UScalar.eq_equiv, ea]; show ¬ _ = 0; omega), if_neg (show ¬ _ ≤ s.group.val.plan.receivers by rw [UScalar.le_equiv, len]; omega)]
    refine spec_bind (list_spec hi hw _ s.group.val.plan.receivers s.party len (by omega) st.party.1) ?_
    rintro _ ⟨v', rfl, ev'⟩
    simp only [branch_ok, bind_tc_ok]
    rw [ea, hL] at ev'
    rw [if_pos (UScalar.eq_of_val_eq (by
      have a := congrArg List.length ev'; have b := congrArg List.length esd
      simp only [nats_length, List.length_map] at a b; simp [a, b]))]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← es, ← deref_val set, ec]; rfl, rfl, rfl, ev', rfl⟩
  refine spec_bind made ?_
  rintro _ ⟨c, rfl, c1, c2, c3, c4, c5⟩
  simp only [branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreCloneClone.clone]
  have fm : s.group.val.public.format = .MlDsa65 := st.group.1.key.1.trans (by simp [pingo.params.FORMAT])
  obtain ⟨A, width, w1, w2, T, eT, eT'⟩ : ∃ A, ∃ width : I64, width.val = ((Common.q - 1) / 2 ^ k.x.line.cell : ℕ) ∧
      Glaze.TableIn s.group.val.public A s.group.val.d.row.dev2 width ∧ ∃ T, glaze.steer.Table.new s.group.val.public s.group.val.d.row.dev2 width = ok T ∧
      key.dealt.steering s.group.val = ok T := by
    have ed : s.group.val.d.row.dev2.val = k.x.line.base.dev2 := st.group.1.row.1.dev2
    have ec : s.group.val.plan.row.cell.val = k.x.line.cell := hp.1.1.2.2.2.2.1
    have eq : pingo.params.Q.val = 8380417 := by simp [pingo.params.Q]
    obtain ⟨u, e1, h1⟩ := spec_imp_exists (IScalar.sub_spec (x := pingo.params.Q) (y := 1#i64) (by scalar_tac) (by scalar_tac))
    obtain ⟨v, e2, h2, -⟩ := spec_imp_exists (IScalar.ShiftRight_spec u s.group.val.plan.row.cell (by simp; omega))
    have ev : v.val = ((Common.q - 1) / 2 ^ k.x.line.cell : ℕ) := by
      rw [h2, h1, eq, ec, Int.shiftRight_eq_div_pow, Mldsa.q_val]; rcases cell with c | c <;> rw [c] <;> rfl
    obtain ⟨A, hA⟩ : ∃ A, Glaze.TableIn s.group.val.public A s.group.val.d.row.dev2 v := by
      have a := st.group.1.key.2.1
      have b := record_low st.group.1
      generalize s.group.val.public = p at fm a b
      obtain ⟨f, rho, m, t1, t0, pk, tr⟩ := p
      dsimp only at fm a b
      subst fm
      exact ⟨_, a, b, by omega, by rw [ev, Mldsa.q_val]; rcases cell with c | c <;> rw [c] <;> decide⟩
    obtain ⟨T, hT, -⟩ := spec_imp_exists (Glaze.steering.1 _ A _ _ hA).1
    exact ⟨A, v, ev, hA, T, hT, by simp only [key.dealt.steering, rows.Plan.impl.row, bind_tc_ok, e1, e2, hT]⟩
  rw [eT', bind_tc_ok]
  obtain ⟨sh, e1', e2', e3'⟩ := spec_imp_exists (Far.shapings hw _ _ hd.1 hp.1.1).2
  refine (spec_ok _).2 ⟨_, rfl, rfl, ⟨by rw [← st.group.2.2.2] at grp; exact grp, ⟨c2 ▸ st.party.1, hi, c1⟩, ⟨c4 ▸ hL ▸ groups_rise .., fun q hq => ?_⟩, ⟨u1, u2, u3⟩, u4, u5⟩,
    ⟨⟨_, hd.1, rfl, rfl, _, _, ⟨⟨sh, _, e2', hp.1.1.2.2.2.2.1, e3' ▸ st.group.1.draws.1⟩, st.group.1.key.1, st.group.1.key.2.1⟩, u6⟩, A, width, w1, w2, eT⟩,
    u6, c3 ▸ ea, c4, c5 ▸ esd⟩
  have : 2 ^ k.i ||| 2 ^ q ∈ L := by
    refine mem.2 ⟨Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) hi) (Nat.pow_lt_pow_right (by norm_num) hq), by simp, ?_⟩
    have one : size (2 ^ k.i) = 1 := by simp [size, PingoHelped.members_pow (show k.i < 64 by omega)]
    by_cases c : q = k.i
    · rw [c, Nat.or_self]; omega
    · rw [size_add (by omega) (by simp [Ne.symm c])]; omega
  obtain ⟨m, hm, em⟩ := List.getElem_of_mem this
  exact ⟨m, by rw [c4, List.getElem?_eq_getElem hm, em]; rfl, by rw [c5, esd, List.getElem?_map, List.getElem?_eq_getElem hm, em]; rfl⟩

end Refine.PingoHelped.Dealt.Ky
