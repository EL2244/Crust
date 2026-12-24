import Refine.GlazeLasting.Proof.Setup.DeskParts
import Refine.MoulinUnaided.Proof.Gather
/-! # The coordinator of a set-up takes a message -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Finset (range)

theorem need_pos {α} {p : Prop} {e} {f : Unit → Except error.Abort α} (h : p) : need p e >>= f = f () := by rw [need, if_pos h]; rfl
theorem need_neg {α} {p : Prop} {e} {f : Unit → Except error.Abort α} (h : ¬ p) : need p e >>= f = .error e := by rw [need, if_neg h]; rfl
theorem need_three {α} {p q r : Prop} {e} {f : Unit → Except error.Abort α} (h : ¬ (p ∧ q ∧ r)) :
    (need p e >>= fun _ => need q e >>= fun _ => need r e >>= f) = .error e := by
  by_cases a : p
  · rw [need_pos a]; by_cases b : q
    · rw [need_pos b, need_neg fun c => h ⟨a, b, c⟩]
    · exact need_neg b
  · exact need_neg a
theorem from_engine' {T} (e) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T error.Abort.Insts.CoreConvertFromAbort (.Err e) =
    ok (.Err (.Engine e)) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, error.Abort.Insts.CoreConvertFromAbort.from]
theorem pair_set {α β} {R : α → β → Prop} {x v y u} (h : List.Forall₂ R x v) (h' : R y u) (i) : List.Forall₂ R (x.set i y) (v.set i u) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons a b ih => cases i with
    | zero => exact .cons h' b
    | succ i => exact .cons a (ih i)
theorem pair_get {α β} [Inhabited β] {R : α → β → Prop} {x v} (h : List.Forall₂ R x v) {i} (hi : i < x.length) : R x[i] v[i]! := by
  have := h.length_eq
  rw [getElem!_pos v i (by omega)]; exact h.get hi (by omega)
def each {α : Type} [Inhabited α] (i n : ℕ) (s : List α) (f : ℕ → α → α) := (List.range n).foldl (fun s k => s.set (partner i k) (f k s[partner i k]!)) s
theorem each_succ {α : Type} [Inhabited α] (i n : ℕ) (s : List α) (f) :
    each i (n + 1) s f = (each i n s f).set (partner i n) (f n (each i n s f)[partner i n]!) := by simp [each, List.range_succ]
theorem each_keeps {α : Type} [Inhabited α] {i n N : ℕ} {s : List α} {f} (Q : ℕ → α → Prop) (h : s.length = N ∧ ∀ h < N, Q h s[h]!)
    (hf : ∀ k < n, ∀ v, Q (partner i k) v → Q (partner i k) (f k v)) : (each i n s f).length = N ∧ ∀ h < N, Q h (each i n s f)[h]! := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨l, q⟩ := ih fun k hk => hf k (by omega)
    refine ⟨by simp [each_succ, l], fun j hj => ?_⟩
    rw [each_succ, getElem!_pos _ j (by simp; omega), List.getElem_set]
    split
    · next e => subst e; exact hf n (by omega) _ (q _ hj)
    · have := q j hj; rwa [getElem!_pos _ j (by omega)] at this

variable [X : glaze_lasting.Ext] [Arith.Laws] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {L} {c : setup.coordinator.Coordinator E} {d : Desk} (w : Wide)
def residues (m : ℕ) (x : Bytes) := unpackZ (if x = [] then 0 else m) x
include w in
theorem read_spec (hd : DeskIs En L c d) (h : Usize) (hh : h.val < d.ask.N) (y : Slice U8) (n : Usize) {m} (hm : m ≤ 143360)
    (hn : d.round ≠ 10 → y.val ≠ [] → n.val = m) : c.read I h y n ⦃ r =>
      (r.2 = true ↔ if d.round = 10 then Fits [.mod P (d.ask.handed h.val)] (bytes y.val) else (residues m (bytes y.val)).isSome) ∧
      (d.round ≠ 10 → AreZ r.1.val ((residues m (bytes y.val)).getD [])) ⦄ := by
  have := lift_val; have hr := hd.round.1
  unfold setup.coordinator.Coordinator.read
  split
  · have r10 : d.round = 10 := by scalar_tac
    have ls := hd.small.1.length_eq.trans hd.small.2.1
    step as ⟨v, hv⟩
    have lv : v.val.length = d.ask.handed h.val := by
      rw [hv, (pair_get hd.small.1 (i := h.val) (by omega)).size_eq, hd.small.2.2 _ hh, if_pos r10]
    have := handed_le hd.shape h.val
    refine spec_bind (vector_values _) fun u hu => ?_
    simp only [lift, bind_tc_ok]
    have e : formsOf (Array.make 1#usize [u]).to_slice.val = [.mod P (d.ask.handed h.val)] := by simp [formsOf, hu, lv]
    have sane := ((sane_small (n := d.ask.handed h.val) (by omega)).2.len (n := 0) (by simp))
    refine spec_bind (fits_spec (by rw [e]; simpa using (sane.2.2 w).1) (by rw [e]; unfold Wide at w; simp [len]; omega) y) fun b hb => (spec_ok _).2 ⟨?_, fun n => absurd r10 n⟩
    rw [if_pos r10, ← e]; exact hb
  · have r10 : d.round ≠ 10 := by scalar_tac
    rw [if_neg r10]
    have emp : core.slice.Slice.is_empty y = ok (decide (bytes y.val = [])) := by simp [core.slice.Slice.is_empty, bytes]
    simp only [emp, bind_tc_ok]
    refine spec_bind (Pₘ := fun z : Usize => z.val = if bytes y.val = [] then 0 else m) ?_ fun z hz => ?_
    · by_cases e : bytes y.val = [] <;> simp only [e, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, spec_ok]
      · rfl
      · exact hn r10 fun z => e (by simp [z, bytes])
    refine spec_bind (Arith.Laws.unpack y z (by unfold Wide at w; rw [hz]; split <;> omega)) fun o ho => ?_
    rw [hz] at ho; unfold residues
    generalize unpackZ _ _ = u at *
    cases ho with
    | none => exact (spec_ok _).2 ⟨by simp, fun _ => .nil⟩
    | some h => exact (spec_ok _).2 ⟨by simp, fun _ => h⟩
include w in
theorem add_spec {S : List (List Fp)} {T : List (List ZQ)} {V pos} (hr : c.round.val = d.round) (hS : List.Forall₂ (Holding ·.val ·) c.small.val S)
    (hT : List.Forall₂ (AreZ ·.val ·) c.large.val T) (h : Usize) (hh : h.val < S.length ∧ h.val < T.length) (y : Slice U8) (p : Slice U32) (v : Slice zq.Zq)
    (ten : d.round = 10 → y.val.length = (44 * S[h.val]!.length + 7) / 8 ∧ S[h.val]!.length ≤ 2 ^ 24)
    (other : d.round ≠ 10 → AreZ v.val V ∧ (V ≠ [] → nats p.val = pos ∧ V.length ≤ pos.length ∧ ∀ x ∈ pos, x < T[h.val]!.length)) :
    c.add I h y p v ⦃ r => r = { c with small := r.small, large := r.large } ∧
      List.Forall₂ (Holding ·.val ·) r.small.val (if d.round = 10 then S.set h.val (List.zipWith (· + ·) S[h.val]! (readMod P (bytes y.val))) else S) ∧
      List.Forall₂ (AreZ ·.val ·) r.large.val (if d.round = 10 then T else T.set h.val (addAt T[h.val]! pos V)) ⦄ := by
  have := lift_val; have := hS.length_eq; have := hT.length_eq
  unfold setup.coordinator.Coordinator.add
  split
  · have r10 : d.round = 10 := by scalar_tac
    simp only [if_pos r10]
    step as ⟨u, back, hu, hb⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_values_spec w _ y (by rw [vec_slice, hu]; exact pair_get hS (i := h.val) (by omega)) (ten r10).1 (ten r10).2) fun s hs => (spec_ok _).2 ⟨rfl, ?_, hT⟩
    rw [hb]; simpa using pair_set hS (by simpa using hs) h.val
  · have r10 : d.round ≠ 10 := by scalar_tac
    simp only [if_neg r10]
    step as ⟨u, back, hu, hb⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    obtain ⟨hv, some⟩ := other r10
    refine spec_bind (add_at_spec (pos := nats p.val) _ p v (by rw [vec_slice, hu]; exact pair_get hT (i := h.val) (by omega)) rfl hv fun n => (some n).1 ▸ (some n).2)
      fun s hs => (spec_ok _).2 ⟨rfl, hS, ?_⟩
    have e : addAt T[h.val]! (nats p.val) V = addAt T[h.val]! pos V := by
      by_cases n : V = []
      · rw [n, addAt_nil, addAt_nil]
      · rw [(some n).1]
    rw [hb, ← e]; simpa using pair_set hT (by simpa using hs) h.val

section
variable {i cut : Usize} {y : Slice U8} {st : alloc.vec.Vec Usize} (fits : d.ask.Fits)
  (hst : st.val.length = 2 * (d.ask.N - 1) + 1 ∧ ∀ k (hk : k < st.val.length), st.val[k].val = cut.val + ∑ j ∈ range k, d.size i.val j)
  (hy : y.val.length = cut.val + ∑ j ∈ range (2 * (d.ask.N - 1)), d.size i.val j)
include hst hy
omit X [Arith.Laws] in
theorem piece_length {k} (hk : k < 2 * (d.ask.N - 1)) : (d.piece i.val cut.val (bytes y.val) k).length = d.size i.val k := by
  have := Finset.sum_le_sum_of_subset (f := d.size i.val) (Finset.range_subset_range.2 (show k + 1 ≤ 2 * (d.ask.N - 1) from hk))
  rw [Finset.sum_range_succ] at this
  simp [Desk.piece, hy]; omega
omit X [Arith.Laws] in
theorem piece_spec {β} {Q : β → Prop} {k k' : Usize} (hk : k.val < 2 * (d.ask.N - 1)) (hk' : k'.val = k.val + 1) (a b : Usize) (ha : a = st.val[k.val]'(by omega))
    (hb : b = st.val[k'.val]'(by omega)) {f : Slice U8 → Result β} (h : ∀ s, bytes s.val = d.piece i.val cut.val (bytes y.val) k.val → f s ⦃ Q ⦄) :
    (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) y ⟨a, b⟩ >>= f) ⦃ Q ⦄ := by
  have := Finset.sum_le_sum_of_subset (f := d.size i.val) (Finset.range_subset_range.2 (show k.val + 1 ≤ 2 * (d.ask.N - 1) from hk))
  have e1 := ha ▸ hst.2 k.val (by omega); have e2 := hb ▸ hst.2 k'.val (by omega)
  rw [hk'] at e2; rw [Finset.sum_range_succ] at this e2
  exact spec_bind (slice_range y (by omega) (by omega)) fun s hs => h s (by rw [hs, Desk.piece, e1, e2]; congr 1; omega)
end

omit X [Arith.Laws] in
theorem sent_at (fits : d.ask.Fits) {i} (hi : i < d.ask.N) : (len ((d.ask.fields En 20).flatMap (·.sent d.ask.parties i)) ≥ 198) ∧
    (∃ f fs, d.ask.fields En 22 = f :: fs ∧ len (f.sent d.ask.parties i) = 81 + 32 * (d.ask.N - 1)) ∧
    len ((d.ask.fields En 22).flatMap (·.sent d.ask.parties i)) ≥ 81 + 32 * (d.ask.N - 1) + 380 := by
  have mem : i ∈ d.ask.parties.places .signers := by rw [(places_eq _).1]; simpa using hi
  have oth : (d.ask.parties.others .signers i).length = d.ask.N - 1 := by rw [Parties.others, (places_eq _).1]; exact others_length hi
  refine ⟨?_, ⟨_, _, by simp [Ask.fields]; exact ⟨rfl, rfl⟩, ?_⟩, ?_⟩ <;>
    simp [Ask.fields, Field.sent, Field.entryOf, plain, echo, mem, oth, len, Form.len, Form.bytes] <;> omega
omit X [Arith.Laws] in
theorem size_zero {i k} (hk : k < d.ask.N - 1) (h : d.round ≠ 10) (h' : d.round ≠ 11) : d.size i k = 0 := by
  simp [Desk.size, Desk.part, Ask.summed, hk, h, h']
section
variable (hd : DeskIs En L c d) {i cut : Usize} (hi : i.val < d.ask.N) {y : Slice U8} {st : alloc.vec.Vec Usize} {dealt : alloc.vec.Vec U32}
  (hdealt : d.round = 11 → nats dealt.val = d.ask.dealtBy i.val)
  (hst : st.val.length = 2 * (d.ask.N - 1) + 1 ∧ ∀ k (hk : k < st.val.length), st.val[k].val = cut.val + ∑ j ∈ range k, d.size i.val j)
  (hy : y.val.length = cut.val + ∑ j ∈ range (2 * (d.ask.N - 1)), d.size i.val j) {n : Usize} (hn : n.val = d.ask.N - 1)
include w hd hdealt hst hy hn
theorem read_loop : setup.coordinator.Coordinator.take_loop0 I ⟨0#usize, n⟩ c.shape.form c.shape.threshold c.shape.parties c.round c.channel.parties c.channel.place
    c.channel.is_party c.channel.sid c.channel.digest c.channel.crs_seed c.channel.keys c.channel.next c.channel.task c.channel.waiting c.channel.own c.prep c.gather
    c.small c.large c.links i y dealt st (alloc.vec.Vec.new _) true ⦃ r => r.1.val.length = d.ask.N - 1 ∧
      (d.round ≠ 10 → ∀ k (hk : k < r.1.val.length), AreZ r.1.val[k].val ((residues (d.ask.dealtBy i.val).length (d.piece i.val cut.val (bytes y.val) k)).getD [])) ∧
      (r.2 = true ↔ ∀ k < d.ask.N - 1, if d.round = 10 then Fits [.mod P (d.ask.handed (partner i.val k))] (d.piece i.val cut.val (bytes y.val) k)
        else (residues (d.ask.dealtBy i.val).length (d.piece i.val cut.val (bytes y.val) k)).isSome) ⦄ := by
  have h32 := hd.shape.2.2.2.2.2.2; have := big32
  unfold setup.coordinator.Coordinator.take_loop0
  refine index_loop _ (fun m (r : alloc.vec.Vec (alloc.vec.Vec zq.Zq) × Bool) => r.1.val.length = m ∧
      (d.round ≠ 10 → ∀ k (hk : k < r.1.val.length), AreZ r.1.val[k].val ((residues (d.ask.dealtBy i.val).length (d.piece i.val cut.val (bytes y.val) k)).getD [])) ∧
      (r.2 = true ↔ ∀ k < m, if d.round = 10 then Fits [.mod P (d.ask.handed (partner i.val k))] (d.piece i.val cut.val (bytes y.val) k)
        else (residues (d.ask.dealtBy i.val).length (d.piece i.val cut.val (bytes y.val) k)).isSome)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨v, b⟩ hk e ⟨lv, hv, hb⟩
    dsimp only at lv hv hb
    simp only [setup.coordinator.Coordinator.take_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have : k.val < 2 ^ 16 := by omega
    step as ⟨h, eh⟩; step as ⟨a, ea⟩; step as ⟨k', ek⟩; step as ⟨a', ea'⟩
    refine piece_spec hst hy (by omega) ek a a' ea ea' fun s hs => ?_
    refine spec_bind (read_spec w hd h (eh ▸ partner_lt (by omega)) s _ (dealtBy_length (a := d.ask) i.val) fun n10 ne => ?_) fun ⟨u, t⟩ ⟨ht, hu⟩ => ?_
    · by_cases r11 : d.round = 11
      · rw [← hdealt r11]; simp [nats]
      · have := piece_length hst hy (k := k.val) (by omega)
        rw [← hs, size_zero (by omega) n10 r11] at this
        exact absurd (by simpa using this) ne
    simp only [Std.uncurry_apply_pair]
    step as ⟨v', ev⟩
    refine ⟨(v', b && t), rfl, by simp [ev, lv], fun n10 m hm => ?_, ?_⟩
    · dsimp only at hm ⊢
      simp only [ev, List.getElem_append]
      split
      · exact hv n10 _ _
      · have : m = k.val := by simp [ev] at hm; omega
        subst this; simpa [← hs] using hu n10
    · rw [Bool.and_eq_true, hb, Nat.forall_lt_succ_right, ← hs, ← eh]; exact and_congr_right fun _ => ht
  · rintro it it' ⟨v, b⟩ e h
    simp only [setup.coordinator.Coordinator.take_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
include hi in
theorem add_loop {large : alloc.vec.Vec (alloc.vec.Vec zq.Zq)} (ll : large.val.length = d.ask.N - 1) (hl : d.round ≠ 10 → ∀ k (hk : k < large.val.length),
      AreZ large.val[k].val ((residues (d.ask.dealtBy i.val).length (d.piece i.val cut.val (bytes y.val) k)).getD [])) {G g}
    (hG : GatherIs G g ∧ g.parties = d.ch.parties ∧ g.fields = d.ask.fields En d.round) :
    setup.coordinator.Coordinator.take_loop1 I ⟨0#usize, n⟩ c.shape c.round c.channel c.prep (some G) c.small c.large c.links i y c.shape.parties dealt st large ⦃ r =>
      let x := d.piece i.val cut.val (bytes y.val); let m := d.ask.N - 1; let pos := d.ask.dealtBy i.val
      DeskIs En L ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2⟩ { d with
        gather := some g
        small := if d.round = 10 then each i.val m d.small fun k v => List.zipWith (· + ·) v (readMod P (x k)) else d.small
        large := if d.round = 10 then d.large else each i.val m d.large fun k v => addAt v pos ((residues pos.length (x k)).getD [])
        links := each i.val m d.links fun k v => v.set i.val (x (m + k)) } ⦄ := by
  have ⟨_, _, hN, _, _, h4, h32⟩ := hd.shape; have := big32
  set x := d.piece i.val cut.val (bytes y.val); set pos := d.ask.dealtBy i.val
  let S m := if d.round = 10 then each i.val m d.small fun k v => List.zipWith (· + ·) v (readMod P (x k)) else d.small
  let T m := if d.round = 10 then d.large else each i.val m d.large fun k v => addAt v pos ((residues pos.length (x k)).getD [])
  let U m := each i.val m d.links fun k v => v.set i.val (x (d.ask.N - 1 + k))
  have lx k (hk : k < d.ask.N - 1) (r10 : d.round = 10) : (x k).length = (44 * d.ask.handed (partner i.val k) + 7) / 8 := by
    rw [piece_length hst hy (by omega)]; simp [Desk.size, Desk.part, Ask.summed, hk, r10]
  have kS m (hm : m ≤ d.ask.N - 1) : (S m).length = d.ask.N ∧ ∀ h < d.ask.N, (S m)[h]!.length = if d.round = 10 then d.ask.handed h else 0 := by
    unfold S; split
    · next r10 =>
      refine each_keeps (fun h (v : List Fp) => v.length = d.ask.handed h) (by simpa [r10] using hd.small.2) fun k hk v hv => ?_
      have := lx k (by omega) r10
      simp [readMod, unpack, show bitsOf P = 44 from clog_p, hv, this]; omega
    · next r10 => simpa [r10] using hd.small.2
  have kT m : (T m).length = d.ask.N ∧ ∀ h < d.ask.N, (T m)[h]!.length = if d.round = 11 then d.ask.sums else 0 := by
    unfold T; split
    · exact hd.large.2
    · exact each_keeps (fun _ (v : List ZQ) => v.length = if d.round = 11 then d.ask.sums else 0) hd.large.2 fun k _ v hv => by rw [addAt_length, hv]
  have kU m (hm : m ≤ d.ask.N - 1) : (U m).length = d.ask.N ∧ ∀ h < d.ask.N, (U m)[h]!.length = d.ask.N ∧ ∀ z ∈ (U m)[h]!, z.length < 2 ^ 20 :=
    each_keeps (fun _ (v : List Bytes) => v.length = d.ask.N ∧ ∀ z ∈ v, z.length < 2 ^ 20) hd.links.2 fun k hk v hv => ⟨by simp [hv.1], fun z hz => by
      rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      · exact hv.2 z hz
      · rw [piece_length hst hy (by omega), Desk.size, if_neg (by omega)]; exact (linked_le ..).trans_lt (by norm_num)⟩
  unfold setup.coordinator.Coordinator.take_loop1
  refine index_loop _ (fun m r => r = (c.shape, c.round, c.channel, c.prep, some G, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2) ∧
    List.Forall₂ (Holding ·.val ·) r.2.2.2.2.2.1.val (S m) ∧ List.Forall₂ (AreZ ·.val ·) r.2.2.2.2.2.2.1.val (T m) ∧
    List.Forall₂ (owned ·.val = ·) r.2.2.2.2.2.2.2.val (U m)) _ _ _ _ (by simp)
    ⟨rfl, by simpa [S, each] using hd.small.1, by simpa [T, each] using hd.large.1, by simpa [U, each] using hd.links.1⟩ ?_ ?_
  · rintro k it it' ⟨s, ro, ch, p, o, v, v1, v2⟩ hk e ⟨e', hS, hT, hU⟩
    cases e'
    dsimp only at hS hT hU
    simp only [setup.coordinator.Coordinator.take_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨h, eh⟩; step as ⟨a, ea⟩; step as ⟨k', ek⟩; step as ⟨a', ea'⟩
    have hh : h.val < d.ask.N := eh ▸ partner_lt (by omega)
    obtain ⟨s1, s2⟩ := kS k.val (by omega); obtain ⟨t1, t2⟩ := kT k.val; obtain ⟨u1, u2⟩ := kU k.val (by omega)
    refine piece_spec hst hy (by omega) ek a a' ea ea' fun s hs => ?_
    step as ⟨z, ez⟩
    refine spec_bind (add_spec w (d := d) (c := ⟨c.shape, c.round, c.channel, c.prep, some G, v, v1, v2⟩) (pos := pos) (V := (residues pos.length (x k.val)).getD [])
      hd.round.1 hS hT h ⟨by omega, by omega⟩ s _ _ (fun r10 => ?_) fun r10 => ⟨by simpa [ez] using hl r10 k.val (by omega), fun ne => ?_⟩) fun c' ⟨e1, e2, e3⟩ => ?_
    · have := handed_le hd.shape h.val
      rw [s2 _ hh, if_pos r10, ← bytes_length, hs, eh]; exact ⟨lx _ (by omega) r10, by rw [← eh]; omega⟩
    · have nx : x k.val ≠ [] := fun z => ne (by
        cases q : residues pos.length (x k.val) with
        | none => rfl
        | some u => simpa [z] using (unpackZ_length (show u ∈ unpackZ _ _ from q)).1)
      have sz : d.size i.val k.val ≠ 0 := fun z => nx (List.eq_nil_of_length_eq_zero ((piece_length hst hy (by omega)).trans z))
      have r11 : d.round = 11 := by by_contra r11; exact sz (size_zero (by omega) r10 r11)
      have far : ¬ d.ask.Near i.val (partner i.val k.val) := fun nr => sz (by simp [Desk.size, Desk.part, r11, nr, show k.val < d.ask.N - 1 by omega])
      have lt : d.ask.T < d.ask.N := by
        by_contra ge; exact far ((Nat.mod_lt _ (by omega)).trans_le (by omega))
      refine ⟨by simpa using hdealt r11, ?_, fun p hp => by rw [t2 _ hh, if_pos r11, Ask.sums, if_pos lt]; exact dealtBy_lt hp⟩
      cases q : residues pos.length (x k.val) with
      | none => simp
      | some u => simpa [nx] using (unpackZ_length (show u ∈ unpackZ _ _ from q)).1.le
    step as ⟨j3, f3⟩; step as ⟨j4, f4⟩; step as ⟨j5, f5⟩; step as ⟨j6, f6⟩; step as ⟨j7, f7⟩
    refine piece_spec hst hy (k := j4) (k' := j6) (by omega) (by omega) j5 j7 f5 f7 fun s4 hs4 => ?_
    have el : c'.links = v2 := by rw [e1]
    have lv2 := hU.length_eq
    have row := pair_get hU (i := h.val) (by omega)
    have lr : v2.val[h.val].val.length = d.ask.N := by rw [← (u2 _ hh).1, ← row, owned, List.length_map]
    rw [el]
    step as ⟨v4, f8⟩; step as ⟨v5, back, f9, f10⟩; step as ⟨_, back1, _, f11⟩
    refine ⟨_, rfl, by rw [e1], ?_, ?_, ?_⟩
    · by_cases r10 : d.round = 10 <;> simp only [S, r10, if_true, if_false] at e2 ⊢
      · rw [each_succ, ← eh]; rw [hs] at e2; exact e2
      · exact e2
    · by_cases r10 : d.round = 10 <;> simp only [T, r10, if_true, if_false] at e3 ⊢
      · exact e3
      · rw [each_succ, ← eh]; exact e3
    · unfold U at *
      dsimp only
      rw [each_succ, ← eh, f10, f11, alloc.vec.Vec.set_val_eq]
      refine pair_set hU ?_ h.val
      rw [← row, show d.ask.N - 1 + k.val = j4.val by omega]; unfold x; rw [← hs4, ← f9]; simp [owned, List.map_set, f8]
  · rintro it it' ⟨s, ro, ch, p, o, v, v1, v2⟩ e ⟨e', hS, hT, hU⟩
    cases e'
    simp only [setup.coordinator.Coordinator.take_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hn] at hS hT hU
    exact (spec_ok _).2 ⟨_, rfl, hd.shape, hd.round, hd.layout, hd.channel, .some hG, ⟨hS, kS _ le_rfl⟩, ⟨hT, kT _⟩, ⟨hU, kU _ le_rfl⟩⟩
end
include w in
theorem take_spec {σ} (B : Box I L En σ) (sg : σ.signers = d.ask.indices) (hd : DeskIs En L c d) (i : Usize) (y : Slice U8) :
    c.take I i y ⦃ r => match d.take i.val (bytes y.val) with
      | .ok d' => r.1 = .Ok () ∧ DeskIs En L r.2 d' | .error e => r.1 = .Err e ∧ r.2 = c ⦄ := by
  have ⟨_, _, hN, fits⟩ := hd.shape
  have ⟨_, _, h4, h32⟩ := fits
  have hr := hd.round.1; have big := w; unfold Wide at big
  have := deal_val; have := last_val; have := toss_val
  have rel := hd.gather
  unfold setup.coordinator.Coordinator.take Desk.take
  generalize eG : c.gather = oG at rel; generalize eg : d.gather = og at rel
  cases rel with
  | none => by_cases hi : i < c.shape.parties <;> simp [hi, check_eq, branch_err, residual_err, core.option.Option.is_some, throw, throwThe, MonadExceptOf.throw]
  | @some G g rel =>
  obtain ⟨hG, gp, gf⟩ := rel
  dsimp only
  by_cases hi : i.val < d.ask.N
  swap
  · rw [need_neg hi, if_neg (by scalar_tac)]; simp [check_eq, branch_err, residual_err]
  rw [need_pos hi, if_pos (by scalar_tac)]
  simp only [core.option.Option.is_some, Option.isSome_some, check_eq, if_true, branch_ok, bind_tc_ok, moulin_mpc.prep.Prep.impl.layout, hd.layout]
  have ep : g.parties = d.ask.parties := gp.trans hd.channel.2.2.1
  have hp : PartiesAre c.channel.parties g.parties := ⟨gp ▸ hd.channel.1.parties, hG.fine⟩
  refine spec_bind (fields_spec w B sg hd.shape c.round) fun fs hfs => ?_
  rw [hr, ← gf, ← ep] at hfs
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => d.round = 11 → nats v.val = d.ask.dealtBy i.val) ?_ fun dealt hdealt => ?_
  · split
    · exact spec_mono (dealt_by_spec hd.shape i (by omega)) fun _ h _ => h
    · exact (spec_ok _).2 fun e => by scalar_tac
  have ld : d.round = 11 → (alloc.vec.Vec.len dealt).val = (d.ask.dealtBy i.val).length := fun e => by rw [← hdealt e]; simp [nats]
  refine spec_bind (sent_by_spec hp (fs := fs.deref) (by simpa using hfs)) fun v hv => ?_
  have forms := fun f hf => Field.Fine.forms w hG.fine (hG.fields.fine f hf) i.val
  have lc : len (g.fields.flatMap (·.sent g.parties i.val)) ≤ 2 ^ 60 := by
    have few := hG.fields.few
    have : ∀ l : List Field, (∀ f ∈ l, len (f.sent g.parties i.val) < 2 ^ 50) → len (l.flatMap (·.sent g.parties i.val)) ≤ l.length * 2 ^ 50 := fun l h => by
      induction l with
      | nil => simp [len]
      | cons f l ih => have := h f (by simp); have := ih fun f hf => h f (by simp [hf]); simp [len] at *; omega
    have := this _ fun f hf => (forms f hf).2.1; omega
  refine spec_bind (len_spec (l := v.deref) (fun f hf => ?_) (by simp only [alloc.vec.Vec.deref] at *; simp [hv]; omega)) fun cut hcut => ?_
  · obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 (show f ∈ g.fields.flatMap (·.sent g.parties i.val) by rw [← hv]; simpa using hf)
    have := ((forms x hx).1 f (by simp [hf])).1; omega
  have ec : len (g.fields.flatMap (·.sent g.parties i.val)) = cut.val := by rw [hcut, ← hv]; simp
  rw [ec] at lc ⊢
  refine spec_bind (starts_spec w hd.shape hr ld cut (by omega)) fun st hst => ?_
  step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
  have e4' : i4.val = cut.val + ∑ j ∈ range (2 * (d.ask.N - 1)), d.size i.val j := by rw [e4, hst.2, e3, e2, hN]
  by_cases hy : y.val.length = cut.val + ∑ j ∈ range (2 * (d.ask.N - 1)), d.size i.val j
  swap
  · rw [need_neg (by simpa using hy), decide_eq_false (by scalar_tac)]; simp [branch_err, residual_err]
  rw [need_pos (by simpa using hy), decide_eq_true (by scalar_tac)]
  simp only [if_true, branch_ok, bind_tc_ok]
  step as ⟨i5, e5⟩
  rw [← eG]
  refine spec_bind (read_loop w hd hdealt hst hy (by omega)) fun ⟨large, fit⟩ ⟨ll, hl, hfit⟩ => ?_
  dsimp only at ll hl hfit
  simp only [Std.uncurry_apply_pair]
  obtain ⟨c20, ⟨f0, fs0, e0, l0⟩, c22⟩ := sent_at (En := En) fits hi
  step as ⟨i6, e6⟩
  refine spec_bind (Pₘ := fun z : Usize × Usize => if d.round = 22 then z.1.val = 81 + 32 * (d.ask.N - 1) ∧ z.2.val = 23 else z.1.val = 0 ∧ z.2.val = 12) ?_ fun ⟨a, m⟩ ha => ?_
  · split
    · have r22 : d.round = 22 := by scalar_tac
      have ef : fs.val.map fieldOf = f0 :: fs0 := by rw [hfs.eq, gf, r22, e0]
      have l1 : 0 < fs.val.length := by have := congrArg List.length ef; simp at this; omega
      step as ⟨f, hf⟩
      have e1 : fieldOf f = f0 := by have := List.getElem_of_eq ef (i := 0) (by simpa using l1); simpa [hf] using this
      have m0 : f0 ∈ g.fields := by rw [gf, r22, e0]; simp
      refine spec_bind (sent_in_spec hp (e1 ▸ hfs.fine _ m0)) fun u hu => spec_bind (len_spec (l := u.deref) (fun x hx => ?_) ?_) fun t ht => ?_
      · have := ((forms f0 m0).1 x (by rw [← e1, ← hu]; simp at hx; simp [hx])).1; omega
      · have := (forms f0 m0).2.1; rw [vec_deref, hu, e1]; omega
      step as ⟨o, ho⟩
      rw [if_pos r22]; exact ⟨by rw [ht, vec_deref, hu, e1, ep, l0], ho⟩
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; simp)
  dsimp only at ha
  simp only [Std.uncurry_apply_pair]
  step as ⟨i7, e7⟩
  have part (room : a.val + (132 * m.val + 7) / 8 ≤ cut.val) (few : m.val ≤ 23) : (do
      let i8 ← zq.bytes m; let i9 ← a + i8
      let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) y ⟨a, i9⟩
      let o ← zq.unpack s2 m
      ok (fit && o.isSome)) ⦃ b => b = true ↔ fit = true ∧ (unpackZ m.val (((bytes y.val).drop a.val).take ((132 * m.val + 7) / 8))).isSome ⦄ := by
    step as ⟨i8, e8⟩; step as ⟨i9, e9⟩
    refine spec_bind (slice_range y (by omega) (by omega)) fun s hs => spec_bind (Arith.Laws.unpack s m (by omega)) fun o ho => (spec_ok _).2 ?_
    rw [hs, e9, Nat.add_sub_cancel_left, e8] at ho
    generalize unpackZ _ _ = u at *
    cases ho <;> simp
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ fit = true ∧ (d.round = 20 → (unpackZ 12 ((bytes y.val).take 198)).isSome) ∧
    (d.round = 22 → (unpackZ 23 (((bytes y.val).drop (81 + 32 * (d.ask.N - 1))).take 380)).isSome)) ?_ fun b hb => ?_
  · split
    · have r20 : d.round = 20 := by scalar_tac
      rw [if_neg (by omega)] at ha
      rw [← r20, ← gf, ← ep, ec] at c20
      exact spec_mono (part (by omega) (by omega)) fun b hb => by simp [hb, ha.1, ha.2, r20]
    · step as ⟨i8, e8⟩
      split
      · have r22 : d.round = 22 := by scalar_tac
        rw [if_pos r22] at ha
        rw [← r22, ← gf, ← ep, ec] at c22
        exact spec_mono (part (by omega) (by omega)) fun b hb => by simp [hb, ha.1, ha.2, r22]
      · exact (spec_ok _).2 (by simp [show d.round ≠ 20 by scalar_tac, show d.round ≠ 22 by scalar_tac])
  rw [hfit] at hb; unfold residues at hb
  cases b
  · simp only [Bool.false_eq_true, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    rw [need_three (mt hb.2 (by simp))]; exact ⟨rfl, trivial⟩
  obtain ⟨t1, t2, t3⟩ := hb.1 rfl
  rw [need_pos t1, need_pos t2, need_pos t3]
  simp only [if_true, branch_ok, bind_tc_ok, eG]
  step as ⟨s2, hs2⟩
  have e2 : bytes s2.val = (bytes y.val).take cut.val := by simp [hs2, bytes, List.map_take]
  refine spec_bind (gather_take w hG i s2) fun ⟨r3, G'⟩ h3 => ?_
  rw [e2] at h3
  cases eg' : g.take i.val ((bytes y.val).take cut.val) with
  | error x =>
    rw [eg'] at h3; obtain ⟨rfl, rfl⟩ := h3
    simp only [Std.uncurry_apply_pair, branch_err, bind_tc_ok, from_engine', spec_ok]
    exact ⟨rfl, by rw [← eG]⟩
  | ok g' =>
    rw [eg'] at h3; obtain ⟨rfl, hG'⟩ := h3
    have same : g'.parties = g.parties ∧ g'.fields = g.fields := by
      unfold Gather.take Wire.check at eg'; split at eg' <;> cases eg'; exact ⟨rfl, rfl⟩
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨i8, e8⟩
    refine spec_bind (add_loop w hd hi hdealt hst hy (hN ▸ e8) ll hl ⟨hG', same.1.trans gp, same.2.trans gf⟩) fun ⟨_, _, _, _, _, _, _, _⟩ h => ?_
    exact (spec_ok _).2 ⟨rfl, h⟩
end Refine.GlazeLasting.Setup
