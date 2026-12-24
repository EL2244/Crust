import Refine.GlazeSamples.Proof.Setup.DeskParts
/-! # The coordinator of a set-up takes a message -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup.Board
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open _root_.Refine.MoulinUnaided _root_.Refine.MoulinUnaided.Wire
open GlazeLasting (ZQ AreZ Arith.Laws need packZ unpackZ isZ_zero unpackZ_length packZ_length)
open GlazeLasting.Setup (Ask Desk addAt partner big32 size_spec offset_le dealtBy_length dealtBy_lt partner_lt places_eq others_length parties_fine need_pos need_neg
  from_engine' pair_set pair_get each each_succ each_keeps residues addAt_nil addAt_length word_at holding_of_get mem_ite pair_replicate wide_of)
open Shape.Own (handed_spec sums_spec near_spec dealt_by_spec places_spec common_spec linked_le fields_spec four_wide)
open glaze_lasting (error.Abort zq.Zq)

theorem need_four {α} {p q r t : Prop} {e} {f : Unit → Except error.Abort α} (h : ¬ (p ∧ q ∧ r ∧ t)) :
    (need p e >>= fun _ => need q e >>= fun _ => need r e >>= fun _ => need t e >>= f) = .error e := by
  by_cases a : p
  · rw [need_pos a]; exact GlazeLasting.Setup.need_three fun c => h ⟨a, c⟩
  · exact need_neg a
def piece (s : List ℕ) (last : ℕ) (y : Bytes) (k : ℕ) : Bytes := (y.take (s ++ [last])[k + 1]!).drop s[k]!
/-- The code holds the places of the parts, which fill the message. -/
def Laid (d : Desk) (i c : ℕ) (y : Slice U8) (st : alloc.vec.Vec Usize) (s : List ℕ) (last : ℕ) : Prop :=
  Rising d i c (2 * (d.ask.N - 1)) (s ++ [last]) ∧ nats st.val = s ++ [last] ∧ y.val.length = (s ++ [last])[2 * (d.ask.N - 1)]!
section
variable {d : Desk} {i c : ℕ} {y : Slice U8} {st : alloc.vec.Vec Usize} {s last} (h : Laid d i c y st s last)
include h
theorem Laid.size : st.val.length = 2 * (d.ask.N - 1) + 1 := by rw [← h.1.1, ← h.2.1]; simp [nats]
theorem Laid.early {k} (hk : k < 2 * (d.ask.N - 1)) : s[k]! = (s ++ [last])[k]! := by
  have : s.length = 2 * (d.ask.N - 1) := by simpa using h.1.1
  rw [getElem!_pos s k (by omega), getElem!_pos _ k (by simp; omega), List.getElem_append_left]
theorem piece_length {k} (hk : k < 2 * (d.ask.N - 1)) : (piece s last (bytes y.val) k).length = (s ++ [last])[k + 1]! - (s ++ [last])[k]! := by
  have := (h.1.le (m := k + 1) hk).2
  rw [piece, List.length_drop, List.length_take, bytes_length, h.2.2, min_eq_left this, h.early hk]
theorem piece_part {k} (hk : k < d.ask.N - 1) : (piece s last (bytes y.val) k).length = d.part i (partner i k) := by
  have := (h.1.2.2.2 k (by omega)).2
  rw [if_pos hk] at this
  rw [piece_length h (by omega), this, Nat.add_sub_cancel_left]
theorem piece_link {k} (hk : d.ask.N - 1 ≤ k) (hk' : k < 2 * (d.ask.N - 1)) : (piece s last (bytes y.val) k).length < 2 ^ 20 := by
  have := (h.1.2.2.2 k hk').2
  rw [if_neg (by omega)] at this
  rw [piece_length h hk']; omega
theorem piece_spec {β} {Q : β → Prop} {k k' : Usize} (hk : k.val < 2 * (d.ask.N - 1)) (hk' : k'.val = k.val + 1) (a b : Usize)
    (ha : a = st.val[k.val]'(by have := h.size; omega)) (hb : b = st.val[k'.val]'(by have := h.size; omega)) {f : Slice U8 → Result β}
    (g : ∀ q, bytes q.val = piece s last (bytes y.val) k.val → f q ⦃ Q ⦄) :
    (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) y ⟨a, b⟩ >>= f) ⦃ Q ⦄ := by
  have := h.size
  have e1 : a.val = (s ++ [last])[k.val]! := by rw [← h.2.1, ha, getElem!_pos _ _ (by simp [nats]; omega)]; simp [nats]
  have e2 : b.val = (s ++ [last])[k.val + 1]! := by rw [← h.2.1, hb, getElem!_pos _ _ (by simp [nats]; omega)]; simp [nats, hk']
  have r1 := (h.1.2.2.2 k.val hk).1; have r2 := (h.1.le (m := k.val + 1) hk).2; have r3 := h.2.2
  exact spec_bind (slice_range y (by omega) (by omega)) fun q hq => g q (by rw [hq, piece, h.early hk, ← e1, ← e2, List.drop_take])
end
theorem part_zero {d : Desk} {i j} (h : d.round ≠ 10) (h' : d.round ≠ 11) : d.part i j = 0 := by simp [Desk.part, Ask.summed, h, h']

variable [X : Ext] [Arith.Laws] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {L} {c : setup.coordinator.Coordinator E} {d : Desk} (w : Wide)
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
    have := handed_le hd.shape.2.2.2 h.val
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
    refine spec_bind (Share.Own.add_at_spec (pos := nats p.val) _ p v (by rw [vec_slice, hu]; exact pair_get hT (i := h.val) (by omega)) rfl hv fun n => (some n).1 ▸ (some n).2)
      fun s hs => (spec_ok _).2 ⟨rfl, hS, ?_⟩
    have e : addAt T[h.val]! (nats p.val) V = addAt T[h.val]! pos V := by
      by_cases n : V = []
      · rw [n, addAt_nil, addAt_nil]
      · rw [(some n).1]
    rw [hb, ← e]; simpa using pair_set hT (by simpa using hs) h.val

omit X [Arith.Laws] in
theorem sent_at {i} (hi : i < d.ask.N) : (len ((Shape.fields d.ask En 20).flatMap (·.sent d.ask.parties i)) ≥ 121) ∧
    (∃ f fs, Shape.fields d.ask En 22 = f :: fs ∧ len (f.sent d.ask.parties i) = 81 + 32 * (d.ask.N - 1)) ∧
    len ((Shape.fields d.ask En 22).flatMap (·.sent d.ask.parties i)) ≥ 81 + 32 * (d.ask.N - 1) + 17 := by
  have mem : i ∈ d.ask.parties.places .signers := by rw [(places_eq _).1]; simpa using hi
  have oth : (d.ask.parties.others .signers i).length = d.ask.N - 1 := by rw [Parties.others, (places_eq _).1]; exact others_length hi
  refine ⟨?_, ⟨_, _, by simp [Shape.fields]; exact ⟨rfl, rfl⟩, ?_⟩, ?_⟩ <;>
    simp [Shape.fields, Field.sent, Field.entryOf, plain, echo, mem, oth, len, Form.len, Form.bytes] <;> omega
section
variable (hd : DeskIs En L c d) {i cut : Usize} (hi : i.val < d.ask.N) {y : Slice U8} {st : alloc.vec.Vec Usize} {dealt : alloc.vec.Vec U32}
  (hdealt : d.round = 11 → nats dealt.val = d.ask.dealtBy i.val) {s last} (hst : Laid d i.val cut.val y st s last) {n : Usize} (hn : n.val = d.ask.N - 1)
include w hd hdealt hst hn
theorem read_loop : setup.coordinator.Coordinator.take_loop0 I ⟨0#usize, n⟩ c.shape.form c.shape.threshold c.shape.parties c.round c.channel.parties c.channel.place
    c.channel.is_party c.channel.sid c.channel.digest c.channel.crs_seed c.channel.keys c.channel.next c.channel.task c.channel.waiting c.channel.own c.prep c.gather
    c.small c.large c.links i y dealt st (alloc.vec.Vec.new _) true ⦃ r => r.1.val.length = d.ask.N - 1 ∧
      (d.round ≠ 10 → ∀ k (hk : k < r.1.val.length), AreZ r.1.val[k].val ((residues (d.ask.dealtBy i.val).length (piece s last (bytes y.val) k)).getD [])) ∧
      (r.2 = true ↔ ∀ k < d.ask.N - 1, if d.round = 10 then Fits [.mod P (d.ask.handed (partner i.val k))] (piece s last (bytes y.val) k)
        else (residues (d.ask.dealtBy i.val).length (piece s last (bytes y.val) k)).isSome) ⦄ := by
  have h32 := hd.shape.2.2.2.2.2.2; have := big32; have := hst.size
  unfold setup.coordinator.Coordinator.take_loop0
  refine index_loop _ (fun m (r : alloc.vec.Vec (alloc.vec.Vec zq.Zq) × Bool) => r.1.val.length = m ∧
      (d.round ≠ 10 → ∀ k (hk : k < r.1.val.length), AreZ r.1.val[k].val ((residues (d.ask.dealtBy i.val).length (piece s last (bytes y.val) k)).getD [])) ∧
      (r.2 = true ↔ ∀ k < m, if d.round = 10 then Fits [.mod P (d.ask.handed (partner i.val k))] (piece s last (bytes y.val) k)
        else (residues (d.ask.dealtBy i.val).length (piece s last (bytes y.val) k)).isSome)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨v, b⟩ hk e ⟨lv, hv, hb⟩
    dsimp only at lv hv hb
    simp only [setup.coordinator.Coordinator.take_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have : k.val < 2 ^ 16 := by omega
    refine spec_bind (partner_spec i k this) fun h eh => ?_
    step as ⟨a, ea⟩; step as ⟨k', ek⟩; step as ⟨a', ea'⟩
    refine piece_spec hst (by omega) ek a a' ea ea' fun q hs => ?_
    refine spec_bind (read_spec w hd h (eh ▸ partner_lt (by omega)) q _ (dealtBy_length (a := d.ask) i.val) fun n10 ne => ?_) fun ⟨u, t⟩ ⟨ht, hu⟩ => ?_
    · by_cases r11 : d.round = 11
      · rw [← hdealt r11]; simp [nats]
      · have := piece_part hst (k := k.val) (by omega)
        rw [← hs, part_zero n10 r11] at this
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
      AreZ large.val[k].val ((residues (d.ask.dealtBy i.val).length (piece s last (bytes y.val) k)).getD [])) {G g}
    (hG : GatherIs G g ∧ g.parties = d.ch.parties ∧ g.fields = Shape.fields d.ask En d.round) :
    setup.coordinator.Coordinator.take_loop1 I ⟨0#usize, n⟩ c.shape c.round c.channel c.prep (some G) c.small c.large c.links i y c.shape.parties dealt st large ⦃ r =>
      let x := piece s last (bytes y.val); let m := d.ask.N - 1; let pos := d.ask.dealtBy i.val
      DeskIs En L ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2⟩ { d with
        gather := some g
        small := if d.round = 10 then each i.val m d.small fun k v => List.zipWith (· + ·) v (readMod P (x k)) else d.small
        large := if d.round = 10 then d.large else each i.val m d.large fun k v => addAt v pos ((residues pos.length (x k)).getD [])
        links := each i.val m d.links fun k v => v.set i.val (x (m + k)) } ⦄ := by
  have ⟨_, _, hN, _, _, h4, h32⟩ := hd.shape; have := big32; have := hst.size
  set x := piece s last (bytes y.val); set pos := d.ask.dealtBy i.val
  let S m := if d.round = 10 then each i.val m d.small fun k v => List.zipWith (· + ·) v (readMod P (x k)) else d.small
  let T m := if d.round = 10 then d.large else each i.val m d.large fun k v => addAt v pos ((residues pos.length (x k)).getD [])
  let U m := each i.val m d.links fun k v => v.set i.val (x (d.ask.N - 1 + k))
  have lx k (hk : k < d.ask.N - 1) (r10 : d.round = 10) : (x k).length = (44 * d.ask.handed (partner i.val k) + 7) / 8 := by
    rw [piece_part hst hk]; simp [Desk.part, Ask.summed, r10]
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
      · exact piece_link hst (by omega) (by omega)⟩
  unfold setup.coordinator.Coordinator.take_loop1
  refine index_loop _ (fun m r => r = (c.shape, c.round, c.channel, c.prep, some G, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2) ∧
    List.Forall₂ (Holding ·.val ·) r.2.2.2.2.2.1.val (S m) ∧ List.Forall₂ (AreZ ·.val ·) r.2.2.2.2.2.2.1.val (T m) ∧
    List.Forall₂ (owned ·.val = ·) r.2.2.2.2.2.2.2.val (U m)) _ _ _ _ (by simp)
    ⟨rfl, by simpa [S, each] using hd.small.1, by simpa [T, each] using hd.large.1, by simpa [U, each] using hd.links.1⟩ ?_ ?_
  · rintro k it it' ⟨sh, ro, ch, p, o, v, v1, v2⟩ hk e ⟨e', hS, hT, hU⟩
    cases e'
    dsimp only at hS hT hU
    simp only [setup.coordinator.Coordinator.take_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (partner_spec i k (by omega)) fun h eh => ?_
    step as ⟨a, ea⟩; step as ⟨k', ek⟩; step as ⟨a', ea'⟩
    have hh : h.val < d.ask.N := eh ▸ partner_lt (by omega)
    obtain ⟨s1, s2⟩ := kS k.val (by omega); obtain ⟨t1, t2⟩ := kT k.val; obtain ⟨u1, u2⟩ := kU k.val (by omega)
    refine piece_spec hst (by omega) ek a a' ea ea' fun q hs => ?_
    step as ⟨z, ez⟩
    refine spec_bind (add_spec w (d := d) (c := ⟨c.shape, c.round, c.channel, c.prep, some G, v, v1, v2⟩) (pos := pos) (V := (residues pos.length (x k.val)).getD [])
      hd.round.1 hS hT h ⟨by omega, by omega⟩ q _ _ (fun r10 => ?_) fun r10 => ⟨by simpa [ez] using hl r10 k.val (by omega), fun ne => ?_⟩) fun c' ⟨e1, e2, e3⟩ => ?_
    · have := handed_le hd.shape.2.2.2 h.val
      rw [s2 _ hh, if_pos r10, ← bytes_length, hs, eh]; exact ⟨lx _ (by omega) r10, by rw [← eh]; omega⟩
    · have nx : x k.val ≠ [] := fun z => ne (by
        cases q : residues pos.length (x k.val) with
        | none => rfl
        | some u => simpa [z] using (unpackZ_length (show u ∈ unpackZ _ _ from q)).1)
      have sz : d.part i.val (partner i.val k.val) ≠ 0 := fun z => nx (List.eq_nil_of_length_eq_zero ((piece_part hst (by omega)).trans z))
      have r11 : d.round = 11 := by by_contra r11; exact sz (part_zero r10 r11)
      have far : ¬ d.ask.Near i.val (partner i.val k.val) := fun nr => sz (by simp [Desk.part, r11, nr])
      have lt : d.ask.T < d.ask.N := by
        by_contra ge; exact far ((Nat.mod_lt _ (by omega)).trans_le (by omega))
      refine ⟨by simpa using hdealt r11, ?_, fun p hp => by rw [t2 _ hh, if_pos r11, Ask.sums, if_pos lt]; exact dealtBy_lt hp⟩
      cases q : residues pos.length (x k.val) with
      | none => simp
      | some u => simpa [nx] using (unpackZ_length (show u ∈ unpackZ _ _ from q)).1.le
    step as ⟨j3, f3⟩; step as ⟨j4, f4⟩; step as ⟨j5, f5⟩; step as ⟨j6, f6⟩; step as ⟨j7, f7⟩
    refine piece_spec hst (k := j4) (k' := j6) (by omega) (by omega) j5 j7 f5 f7 fun s4 hs4 => ?_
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
  · rintro it it' ⟨sh, ro, ch, p, o, v, v1, v2⟩ e ⟨e', hS, hT, hU⟩
    cases e'
    simp only [setup.coordinator.Coordinator.take_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hn] at hS hT hU
    exact (spec_ok _).2 ⟨_, rfl, hd.shape, hd.round, hd.layout, hd.channel, .some hG, ⟨hS, kS _ le_rfl⟩, ⟨hT, kT _⟩, ⟨hU, kU _ le_rfl⟩⟩
end
variable [Wide.Laws] [Packed.Laws] [Tie.Tests]
include w in
theorem take_spec {σ} (B : Box I L En σ) (sg : σ.signers = d.ask.indices) (hd : DeskIs En L c d) (i : Usize) (y : Slice U8) :
    c.take I i y ⦃ r => match take d i.val (bytes y.val) with
      | .ok d' => r.1 = .Ok () ∧ DeskIs En L r.2 d' | .error e => r.1 = .Err e ∧ r.2 = c ⦄ := by
  have ⟨_, _, hN, fits⟩ := hd.shape
  have ⟨_, _, h4, h32⟩ := fits
  have hr := hd.round.1; have big := w; unfold Wide at big
  have := deal_val; have := lists_val; have := claims_val; have := tied_val
  have rel := hd.gather
  unfold setup.coordinator.Coordinator.take take
  generalize eG : c.gather = oG at rel; generalize eg : d.gather = og at rel
  cases rel with
  | none => by_cases hi : i < c.shape.parties <;> simp [hi, GlazeLasting.check_eq, branch_err, residual_err, core.option.Option.is_some, throw, throwThe, MonadExceptOf.throw]
  | @some G g rel =>
  obtain ⟨hG, gp, gf⟩ := rel
  dsimp only
  by_cases hi : i.val < d.ask.N
  swap
  · rw [need_neg hi, if_neg (by scalar_tac)]; simp [GlazeLasting.check_eq, branch_err, residual_err]
  rw [need_pos hi, if_pos (by scalar_tac)]
  simp only [core.option.Option.is_some, Option.isSome_some, GlazeLasting.check_eq, if_true, branch_ok, bind_tc_ok, moulin_mpc.prep.Prep.impl.layout, hd.layout]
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
  refine spec_bind (starts_spec w hd.shape hr ld y cut (by omega)) fun o ho => ?_
  cases ez : cuts d i.val cut.val (bytes y.val) (2 * (d.ask.N - 1)) with
  | none => rw [ez] at ho; subst ho; simp [branch_err, residual_err, throw, throwThe, MonadExceptOf.throw]
  | some z =>
  obtain ⟨s, last⟩ := z
  rw [ez] at ho
  obtain ⟨st, rfl, hv⟩ := ho
  have up := cuts_rising fits _ _ _ ez
  have ls : st.val.length = 2 * (d.ask.N - 1) + 1 := by rw [← up.1, ← hv]; simp [nats]
  simp only [branch_ok, bind_tc_ok]
  step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
  have lt : (s ++ [last])[2 * (d.ask.N - 1)]! = last := by rw [show 2 * (d.ask.N - 1) = s.length by simpa using up.1.symm]; simp
  have e4' : i4.val = last := by rw [← lt, ← hv, e4, getElem!_pos _ _ (by simp [nats]; omega)]; simp [nats, e3, e2, hN]
  by_cases hy : y.val.length = last
  swap
  · rw [need_neg (by simpa using hy), decide_eq_false (by scalar_tac)]; simp [branch_err, residual_err]
  rw [need_pos (by simpa using hy), decide_eq_true (by scalar_tac)]
  have hst : Laid d i.val cut.val y st s last := ⟨up, hv, hy.trans lt.symm⟩
  have room : cut.val ≤ y.val.length := by rw [hy, ← lt]; exact (up.le le_rfl).1
  simp only [if_true, branch_ok, bind_tc_ok]
  step as ⟨i5, e5⟩
  rw [← eG]
  refine spec_bind (read_loop w hd hdealt hst (by omega)) fun ⟨large, fit⟩ ⟨ll, hl, hfit⟩ => ?_
  dsimp only at ll hl hfit
  simp only [Std.uncurry_apply_pair]
  obtain ⟨c20, ⟨f0, fs0, e0, l0⟩, c22⟩ := sent_at (En := En) hi
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ fit = true ∧ (d.round = 12 → (Packed.readSamples 148 8207 ((bytes y.val).take cut.val)).isSome) ∧
    (d.round = 20 → (Tie.opened ((bytes y.val).take 121)).isSome) ∧
    (d.round = 22 → (unpackZ 1 (((bytes y.val).drop (81 + 32 * (d.ask.N - 1))).take 17)).isSome)) ?_ fun b hb => ?_
  · split
    · have r12 : d.round = 12 := by scalar_tac
      step as ⟨u, hu⟩
      have eu : bytes u.val = (bytes y.val).take cut.val := by simp [hu, bytes, List.map_take]
      have := Wide.Laws.onQ
      refine spec_bind (places_spec hd.shape) fun m hm => spec_bind (Packed.Laws.unpack modQ onQ GlazeLasting.IsZ u m (by omega)) fun o ho => (spec_ok _).2 ?_
      rw [eu, hm, show onQ.bits = 148 from rfl] at ho
      generalize Packed.readSamples _ _ _ = q at *
      cases ho <;> simp [r12]
    split
    · have r20 : d.round = 20 := by scalar_tac
      rw [← r20, ← gf, ← ep, ec] at c20
      refine spec_bind (Pₘ := fun m : Usize => m.val = 121) ?_ fun m hm => ?_
      · unfold setup.shape.OPENED params.TOSSED
        refine spec_bind four_wide fun x hx => spec_bind (size_spec _ (by simp)) fun y hy => ?_
        step; simp_all
      step as ⟨u, hu, lu⟩
      have eu : bytes u.val = (bytes y.val).take 121 := by simp [hu, hm, bytes, List.map_take]
      refine spec_bind (Tie.Tests.read u (by simp only [Slice.length] at *; omega)) fun o ho => (spec_ok _).2 ?_
      rw [eu] at ho
      generalize Tie.opened _ = q at *
      cases ho <;> simp [r20]
    split
    · have r22 : d.round = 22 := by scalar_tac
      rw [← r22, ← gf, ← ep, ec] at c22
      have ef : fs.val.map fieldOf = f0 :: fs0 := by rw [hfs.eq, gf, r22, e0]
      have l1 : 0 < fs.val.length := by have := congrArg List.length ef; simp at this; omega
      step as ⟨f, hf⟩
      have e1 : fieldOf f = f0 := by have := List.getElem_of_eq ef (i := 0) (by simpa using l1); simpa [hf] using this
      have m0 : f0 ∈ g.fields := by rw [gf, r22, e0]; simp
      refine spec_bind (sent_in_spec hp (e1 ▸ hfs.fine _ m0)) fun u hu => spec_bind (len_spec (l := u.deref) (fun x hx => ?_) ?_) fun t ht => ?_
      · have := ((forms f0 m0).1 x (by rw [← e1, ← hu]; simp at hx; simp [hx])).1; omega
      · have := (forms f0 m0).2.1; rw [vec_deref, hu, e1]; omega
      rw [vec_deref, hu, e1, ep, l0] at ht
      refine spec_bind (size_spec _ (by simp)) fun m hm => ?_
      have hm : m.val = 17 := hm
      step as ⟨i9, e9⟩
      refine spec_bind (slice_range y (by omega) (by omega)) fun q hq => spec_bind (Arith.Laws.unpack q 1#usize (by simp; omega)) fun o ho => (spec_ok _).2 ?_
      rw [hq, e9, Nat.add_sub_cancel_left, hm, ht, show (1#usize).val = 1 from rfl] at ho
      generalize unpackZ _ _ = u at *
      cases ho <;> simp [r22]
    · exact (spec_ok _).2 (by simp [show d.round ≠ 12 by scalar_tac, show d.round ≠ 20 by scalar_tac, show d.round ≠ 22 by scalar_tac])
  rw [hfit] at hb; unfold residues piece at hb
  cases b
  · simp only [Bool.false_eq_true, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    rw [need_four (mt hb.2 (by simp))]; exact ⟨rfl, trivial⟩
  obtain ⟨t1, t2, t3, t4⟩ := hb.1 rfl
  rw [need_pos t1, need_pos t2, need_pos t3, need_pos t4]
  simp only [if_true, branch_ok, bind_tc_ok]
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
    refine spec_bind (add_loop w hd hi hdealt hst (hN ▸ e8) ll hl ⟨hG', same.1.trans gp, same.2.trans gf⟩) fun ⟨_, _, _, _, _, _, _, _⟩ h => ?_
    exact (spec_ok _).2 ⟨rfl, h⟩
end Refine.GlazeSamples.Setup.Board
