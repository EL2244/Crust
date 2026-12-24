import Refine.MoulinMajority.Proof.Packed.DealCovers
import Refine.MoulinMajority.Proof.Packed.DealModel
import Refine.MoulinMajority.Proof.Packed.State
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
/-! # dealing.rs: the deal of a packed batch -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Audit (Tab Is tab_iff vec_range')
variable {G : Setup} {X : Tables} {role : Role} {skew : ℕ} {ch : channel.Channel} {H : Here G} {l : packed.layout.Layout} {o : PartyState G}

theorem range_rows (count : ℕ) : ∀ m, List.range (m * count) = (List.range m).flatMap fun j => (List.range count).map (count * j + ·)
  | 0 => by simp
  | m + 1 => by rw [Nat.succ_mul, List.range_add, range_rows count m, List.range_succ, List.flatMap_append, List.flatMap_singleton, Nat.mul_comm]
theorem fps_of_tab {l : List U64} {n f} (h : Tab (Is fpLaws) l n f) : Fps l n f :=
  ⟨h.1, fun i hi => by rw [getElem!_pos l i (h.1 ▸ hi)]; exact h.2 i (h.1 ▸ hi)⟩
/-- The values that the dealer tells, in the order of its rows, are its entries in the order of the model. -/
theorem told_values {h : Bool} [Fact (modulus h).Prime] (b : Bool) {n count : ℕ} (hn : n = if h then (Packed.count H.l.task b).2 else (Packed.count H.l.task b).1)
    (hc : count = ceilDiv n (Packed.width H.l.task)) {P : ℕ → Bool} (hP : ∀ e, P e ↔ tells (pos H.l.task b H.l.party) (e / count) (e % count) (holders H.l.task b).length (opens H.l.task b)) :
    ((List.range ((holders H.l.task b).length * count)).filter P).map (dealtRow (drawnAt H (.point b) true (holders H.l.task b) count h) count
      (pos H.l.task b H.l.party) (holders H.l.task b).length (opens H.l.task b) ((holders H.l.task b).map G.point)) =
      (toldAt H.l.task H.l.party (b, h, n)).map fun y => half h (Packed.entry H.l.task H.l.party H.own b y.1 y.2) := by
  have e : holders H.l.task b = (List.range (holders H.l.task b).length).map ((holders H.l.task b).getD · H.l.party) :=
    List.ext_getElem (by simp) fun k h1 _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [range_rows, List.filter_flatMap, List.map_flatMap, toldAt, List.map_flatMap]
  conv_rhs => rw [e, List.flatMap_map]
  refine List.flatMap_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  have pj : pos H.l.task b (holders H.l.task b)[j] = j := (Packed.seats_nodup b).idxOf_getElem _ _
  have at' (g) (hg : g < count) : (count * j + g) / count = j ∧ (count * j + g) % count = g :=
    ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hg]⟩
  rw [List.getD_eq_getElem _ _ hj, List.filter_map, List.map_map, List.map_map, ← hc]
  have f : (List.range count).filter (P ∘ (count * j + ·)) = (List.range count).filter (fun g => (holders H.l.task b)[j] ∈ toldParties H.l.task b H.l.party g) :=
    List.filter_congr fun g hg => by
      have := at' g (List.mem_range.1 hg)
      rw [Bool.eq_iff_iff, Function.comp, hP, this.1, this.2, decide_eq_true_iff, mem_told H.l.task (List.getElem_mem hj), pj]
  rw [f]
  refine List.map_congr_left fun g hg => ?_
  obtain ⟨g1, g2⟩ := List.mem_filter.1 hg
  have tl := (mem_told H.l.task (List.getElem_mem hj) g).1 (of_decide_eq_true g2)
  rw [pj] at tl
  simp only [Function.comp]
  rw [dealtRow_eq H.l.task H.l.party H.own b rfl rfl rfl count (hn ▸ hc) hj (List.mem_range.1 g1), if_neg fun c => tl.2.1 (by rw [← c, pj]), if_pos tl]
/-- deal: the entries of vector v, which holds n values of deal b in the half h, the party's own points, and the values of the first
dealings at the points ats. -/
theorem deal_spec {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] {L : Laws I (modulus h)} (S : Side L h)
    (hc : ChannelIs role true skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (hl : LayoutIs l H.l.task) (v : Usize) (hv : v.val < 3) {b : Bool}
    (hb : b = decide (v.val ≠ 0)) {n : ℕ} (hn : n = if h then (Packed.count H.l.task b).2 else (Packed.count H.l.task b).1) (hcv : (nats l.counts.val)[v.val]? = some n)
    (n0 : 0 < n) (n1 : n ≤ 2 ^ 21) {at' : Slice F} {ats : List ℕ} (hat : Tab (Is L) at'.val ats.length fun k => (ats.getD k 0 : ℕ)) (ha : ats.length ≤ 256)
    (first : Usize) (hf : Packed.width H.l.task * first.val ≤ n) (entry : alloc.vec.Vec U8) (he : entry.val.length ≤ 2 ^ 39) :
    packed.dealing.deal (X := X.ext) I ch l v at' first entry ⦃ r => let t := H.l.task; let i := H.l.party; let T := toldAt t i (b, h, n)
      bytes (show alloc.vec.Vec U8 from r.2).val = bytes entry.val ++ MoulinMajority.pack [(h, T.length)] (fun e => T[e]?.elim 0 fun y => Packed.entry t i H.own b y.1 y.2) ∧
      (show alloc.vec.Vec U8 from r.2).val.length ≤ entry.val.length + 2 ^ 30 ∧
      (if i ∈ holders t b then Tab (Is L) (show alloc.vec.Vec F from r.1.1).val n (fun e => half h (ownPart t i H.own b e))
        else (show alloc.vec.Vec F from r.1.1).val = []) ∧
      Tab (Is L) (show alloc.vec.Vec F from r.1.2).val (ats.length * first.val)
        fun e => half h (Packed.poly t i H.own b (ats.getD (e % ats.length) 0) (e / ats.length)) ⦄ := by
  have F' := hl.facts; have mx := hl.max; have w := F'.width_le; have sz := side_size F' b; have hg := hc.group; have la := hat.1
  have old : H.l.party ∈ H.l.task.parties := (mem_partiesOf.1 hc.member).resolve_right (by rw [F'.new]; simp)
  have up : n ≤ Packed.width H.l.task * ceilDiv n (Packed.width H.l.task) := by
    have := Nat.div_add_mod (n + Packed.width H.l.task - 1) (Packed.width H.l.task); have := Nat.mod_lt (n + Packed.width H.l.task - 1) w.1; unfold ceilDiv; omega
  have dn := per_le_self n (Packed.width H.l.task) w.1
  unfold packed.dealing.deal packed.dealing.dealt
  refine spec_bind (hl.side_spec hg v) ?_
  rintro ⟨side, o⟩ ⟨es, eo⟩
  rw [← hb] at es eo
  dsimp only at es eo
  have l3 : l.counts.val.length = 3 := l.counts.property
  step as ⟨c, ec⟩
  have ec : c.val = n := by simpa [nats, ec, l3, hv] using hcv
  refine spec_bind (per_spec c l.width (by rw [hl.width]; omega)) fun count en => ?_
  rw [ec, hl.width] at en
  have c0 : 0 < count.val := Nat.pos_of_ne_zero fun z => by rw [← en, z] at up; omega
  have fc : first.val ≤ count.val := Nat.le_of_mul_le_mul_left (hf.trans (en ▸ up)) w.1
  refine spec_bind (hl.at_spec hg es ch.me hc.member (hc.me_eq hr)) fun me ⟨m1, m2, m3, m4⟩ =>
    spec_bind (hg.points_spec (parties_sub _ b) (by rw [deref_val]; exact es)) fun all ea => ?_
  rw [show decide (v > 0#usize) = b by rw [hb, decide_eq_decide]; scalar_tac]
  refine spec_bind (streams_spec S hc hr hN (by have := F'.k2; omega) (.inl ⟨rfl, label_point⟩) (by rw [deref_val]; exact es) (parties_sub _ b)
    (Packed.seats_nodup b) count (by omega) true) fun rows hrows => ?_
  have b1 : ats.length * first.val ≤ 256 * 2 ^ 21 := Nat.mul_le_mul ha (by omega)
  have b2 : count.val * (holders H.l.task b).length ≤ 2 ^ 21 * 128 := Nat.mul_le_mul (by omega) sz.2
  have ls : side.len.val = (holders H.l.task b).length := by simpa using m2
  refine spec_bind (Usize.mul_spec (x := at'.len) (y := first) (by simp [la]; omega)) fun i2 e2 => spec_bind L.zero fun z hz => ?_
  replace e2 : i2.val = at'.val.length * first.val := by simpa using e2
  step with alloc.vec.from_elem_spec _ z i2 (L.clone z) as ⟨ex, eex, _⟩
  erw [secret_new, bind_tc_ok]
  have lall : all.val.length = side.len.val := by simpa [nats, ls] using congrArg List.length ea
  refine spec_bind (classes_spec (L := L) at' first o count side.len me all rows ex (X := fun _ => 0) (atv := fun k => (ats.getD k 0 : ℕ)) (by omega) lall
    (by omega) c0 (by omega) fc (ls ▸ hrows) (by rw [eex, e2]; exact Tab.replicate fun _ _ => hz) (la ▸ hat) (by rw [ls]; omega) (by rw [la]; omega)
    (by omega) (by omega)) ?_
  rintro ⟨rows1, extra⟩ ⟨h1, h2⟩
  rw [ea, ls, m1, eo] at h1 h2
  rw [la] at h2
  try simp only [uncurry_apply_pair]
  erw [secret_new, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (x := side.len) (y := count) (by rw [ls, Nat.mul_comm]; omega)) fun top et =>
    spec_bind (told_spec (L := L) o count side.len me top et rows1 (ls ▸ h1) (by omega) c0 (by omega) (by omega) (by rw [ls, Nat.mul_comm]; omega))
      fun told ⟨gt, vt⟩ => ?_
  rw [ls, told_values b hn en fun e => by rw [decide_eq_true_iff, m1, eo]] at vt
  have tl := toldAt_le F' H.l.party (b, h, n)
  dsimp only at tl
  erw [secret_deref, bind_tc_ok]
  refine spec_bind (S.write_spec (n := (toldAt H.l.task H.l.party (b, h, n)).length)
    (z := fun e => (toldAt H.l.task H.l.party (b, h, n))[e]?.elim 0 fun y => Packed.entry H.l.task H.l.party H.own b y.1 y.2)
    (holdsIn_iff.2 ⟨by rw [deref_val]; exact gt, by rw [deref_val, vt]; exact List.ext_getElem (by simp) fun k k1 _ => by simp at k1; simp [k1]⟩)
    (by omega)) fun y ey => ?_
  have ly : y.val.length ≤ 2 ^ 30 := by
    have := size_le_six [(h, (toldAt H.l.task H.l.party (b, h, n)).length)]
    rw [← bytes_length, ey, Byte.pack_length]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  refine spec_bind (secret_extend _ (fun _ => rfl) entry y.deref (by rw [deref_val]; omega)) fun entry1 ee => ?_
  rw [deref_val] at ee
  have x1 := (congrArg bytes ee).trans ((bytes_append ..).trans (congrArg _ ey))
  have x2 : (show alloc.vec.Vec U8 from entry1).val.length ≤ entry.val.length + 2 ^ 30 := by rw [ee, List.length_append]; omega
  have x4 := h2.congr (g := fun e => half h (Packed.poly H.l.task H.l.party H.own b (ats.getD (e % ats.length) 0) (e / ats.length))) fun e he =>
    polyAt_poly H.l.task H.l.party H.own b rfl rfl rfl _ _ _ (lt_of_lt_of_le (Nat.div_lt_of_lt_mul he) fc)
  split
  · have out : H.l.party ∉ holders H.l.task b := fun c => by have := m3.2 c; have : me.val = side.len.val := congrArg _ ‹me = side.len›; omega
    erw [bind_tc_ok]
    exact (spec_ok _).2 ⟨x1, x2, by rw [if_neg out]; rfl, x4⟩
  have lt : me.val < (holders H.l.task b).length := by
    have : me.val ≠ side.len.val := fun c => ‹¬ me = side.len› (UScalar.eq_of_val_eq c)
    omega
  have mem : H.l.party ∈ holders H.l.task b := m3.1 (by omega)
  have b3 : count.val * (me.val + 1) ≤ count.val * (holders H.l.task b).length := Nat.mul_le_mul_left _ lt
  have b4 : count.val * (me.val + 1) = count.val * me.val + count.val := Nat.mul_succ ..
  erw [secret_deref, bind_tc_ok]
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (vec_range' h1 i4 i6 count.val (by rw [e6, e5, e4, b4]) (by rw [e6, e5]; exact b3)) fun own ho => ?_
  replace ho := ho.congr (g := fun g => half h (Packed.poly H.l.task H.l.party H.own b (G.point H.l.party) g)) fun g hg' => by
    rw [e4, dealtRow_eq H.l.task H.l.party H.own b rfl rfl rfl count.val (hn ▸ en) lt hg', if_pos (by simp only [m1]; exact List.getElem_idxOf _)]
  step as ⟨c', ec'⟩
  have ec' : c'.val = n := by simpa [nats, ec', l3, hv] using hcv
  refine spec_bind (outputs_spec S hc hr hN hl (.inl ⟨rfl, label_point⟩) old ho (by omega) c' (by rw [ec', en]; exact up)) fun pts hp =>
    (spec_ok _).2 ⟨x1, x2, ?_, x4⟩
  rw [if_pos mem, ← ec']
  refine hp.congr fun e _ => ?_
  simp only [ownPart, outputs, map_sum, map_mul, map_pow, map_natCast]
  exact sum_congr rfl fun j _ => by split <;> rfl
theorem unmix_congr {f g : ℕ → Fp} {n p : ℕ} (hn : 256 ≤ n) (hp : p < n) (e : ∀ v < n, f v = g v) : unmix f p = unmix g p := by
  unfold unmix mix
  split
  · exact congrArg _ (sum_congr rfl fun v hv => by rw [e v (by have := mem_range.1 hv; omega)])
  · exact e p hp
/-- The body of a party's message in round 2. -/
def dealBody (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : MoulinMajority.Message G := { deal := fun b => Packed.entry t i o b, toCoordinator := toldCovers t i o }
/-- A party's entry in the deal, and its points before the coordinator's sums join them. -/
theorem send_spec (hc : ChannelIs role true skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (h : LayoutIs l H.l.task)
    (ho : o.streams = H.own.streams) : let t := H.l.task; let i := H.l.party
    packed.dealing.send (X := X.ext) ch l ⦃ z =>
      bytes z.1.val = (packing t i 2 (dealBody t i o)).flatMap (fun x => MoulinMajority.pack [x.1] x.2) ∧
      Fps z.2.1.val (Packed.count t false).1 (fun e => (ownPart t i o false e).1) ∧
      Fps z.2.2.1.val (Packed.width t * coverDealings t) (covers t i o) ∧
      if i ∈ t.signers then Fps z.2.2.2.1.val (Packed.count t true).1 (fun e => (ownPart t i o true e).1) ∧
        HoldsQ z.2.2.2.2.val (Packed.count t true).2 (ownPart t i o true)
      else z.2.2.2.1.val = [] ∧ z.2.2.2.2.val = [] ⦄ := by
  dsimp only
  have e1 : Packed.poly H.l.task H.l.party o = Packed.poly H.l.task H.l.party H.own := by funext b x g; simp only [Packed.poly, ho]
  have e2 : cover H.l.task H.l.party o = cover H.l.task H.l.party H.own := by funext j; simp only [cover, tie, e1, ho]
  have e3 : dealBody H.l.task H.l.party o = dealBody H.l.task H.l.party H.own := by
    unfold dealBody Packed.entry toldCovers tie; simp only [e1, e2, ho]
  have e4 : ownPart H.l.task H.l.party o = ownPart H.l.task H.l.party H.own := by funext b; simp only [ownPart, e1, ho]
  have e5 : covers H.l.task H.l.party o = covers H.l.task H.l.party H.own := by funext n; simp only [covers, e2, ho]
  rw [e3, e4, e5]
  have F := h.facts; have mx := h.max; have k2 := F.k2; have k63 := F.k63; have ck := F.c_k.1; have c0 := F.c_pos
  obtain ⟨-, c1, c2, c3, c4, -⟩ := F.counts
  obtain ⟨-, -, -, -, -, -, s1, s2, -⟩ := h.small
  have old : H.l.party ∈ H.l.task.parties := (mem_partiesOf.1 hc.member).resolve_right (by rw [F.new]; simp)
  have ek := h.k; have et := h.tied
  unfold packed.dealing.send
  erw [secret_new, bind_tc_ok]
  refine spec_bind (slots_spec fpLaws 0#usize l.k (by simp) (by omega)) fun sl ⟨g0, v0⟩ => ?_
  have t0 : Tab (Is fpLaws) sl.deref.val ((List.range H.l.task.slots).map slotAt).length fun k => (((List.range H.l.task.slots).map slotAt).getD k 0 : ℕ) := by
    have ls : sl.val.length = H.l.task.slots := by simpa [ek] using congrArg List.length v0
    rw [deref_val]
    refine tab_of g0 (by simp [ls]) fun k hk => ?_
    have hk : k < H.l.task.slots := by simpa using hk
    rw [v0]; simp [List.getD_eq_getElem?_getD, ek, hk]
  refine spec_bind (deal_spec (h := false) side_p hc hr hN h 0#usize (by simp) (b := false) (by simp) (n := (Packed.count H.l.task false).1) rfl (by rw [h.counts]; rfl)
    (by simp [Packed.count]) c4 t0 (by simp; omega) l.mixing (by rw [h.mixing]; simp only [Packed.count, rest, Bool.false_eq_true, if_false]; omega)
    (alloc.vec.Vec.new U8) (by simp)) ?_
  rintro ⟨⟨plain, atS⟩, en1⟩ ⟨a1, a2, a3, a4⟩
  simp only [Std.lift, bind_tc_ok, uncurry_apply_pair]
  have kt : H.l.task.slots * tied H.l.task ≤ 63 * 2 ^ 25 := Nat.mul_le_mul k63 s2.le
  refine spec_bind (Usize.mul_spec (x := l.k) (y := l.tied) (by rw [ek, et]; exact kt.trans (by omega))) fun kt ekt => ?_
  rw [ek, et] at ekt
  have t1 : Tab (Is fpLaws) (Array.make 1#usize [field.Fp.ZERO]).to_slice.val [0].length fun k => (([0] : List ℕ).getD k 0 : ℕ) :=
    ⟨rfl, fun k hk => by
      obtain rfl : k = 0 := by simpa [Array.make] using hk
      unfold field.Fp.ZERO; exact ⟨by show (0 : ℕ) < Moulin.P; decide, by simp [Array.make, fpLaws, fpOf]⟩⟩
  refine spec_bind (deal_spec (h := false) side_p hc hr hN h 1#usize (by simp) (b := true) (by simp) (n := (Packed.count H.l.task true).1) rfl (by rw [h.counts]; rfl)
    (by simp [Packed.count]) c1 t1 (by simp) kt (by rw [ekt]; simp only [Packed.count, rest, if_true]; omega) en1 (by simp at a2; omega)) ?_
  rintro ⟨⟨kept, atZ⟩, en2⟩ ⟨b1, b2, b3, b4⟩
  try simp only [uncurry_apply_pair]
  refine spec_bind (deal_spec (h := true) side_q hc hr hN h 2#usize (by simp) (b := true) (by simp) (n := (Packed.count H.l.task true).2) rfl (by rw [h.counts]; rfl)
    (by simp [Packed.count]) (by omega) (ats := []) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩ (by simp) 0#usize (by simp) en2 (by simp at a2 b2; omega)) ?_
  rintro ⟨⟨keptq, _⟩, en3⟩ ⟨d1, d2, d3, -⟩
  try simp only [uncurry_apply_pair]
  erw [secret_deref, bind_tc_ok, secret_deref, bind_tc_ok]
  simp only [List.length_map, List.length_range, h.mixing] at a4
  simp only [List.length_singleton, one_mul, ekt, Nat.mod_one, Nat.div_one] at b4
  refine spec_bind (ties_spec h _ _ a4.deref b4.deref) fun ties hties => ?_
  erw [secret_deref, bind_tc_ok]
  refine spec_bind (covers_spec hc hr hN h old (hties.deref.congr fun n hn => ?_) en3 (by simp at a2 b2 d2; omega)) ?_
  · have lo : n < H.l.task.slots * mixing H.l.task ↔ n / H.l.task.slots < mixing H.l.task := by rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
    have hi : n / H.l.task.slots < mixing H.l.task + tied H.l.task := Nat.div_lt_of_lt_mul hn
    have sk := Nat.mod_lt n (show 0 < H.l.task.slots by omega)
    unfold tie
    by_cases c : n / H.l.task.slots < mixing H.l.task
    · refine (if_pos (lo.2 c)).trans (.trans ?_ (if_pos c).symm)
      have r := Nat.mod_lt (n / H.l.task.slots) (show 0 < polysPerUnit H.l.task by omega)
      have : polysPerUnit H.l.task * (n % H.l.task.slots + 1) ≤ polysPerUnit H.l.task * H.l.task.slots := Nat.mul_le_mul_left _ sk
      refine unmix_congr ck (by rw [Nat.mul_succ] at this; omega) fun p hp => ?_
      have q : p / polysPerUnit H.l.task < H.l.task.slots := Nat.div_lt_of_lt_mul hp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt q, add_zero, List.getD_eq_getElem _ _ (by simpa using q)]
      simp only [List.getElem_map, List.getElem_range]; rfl
    · refine (if_neg (mt lo.1 c)).trans (.trans ?_ ((if_neg c).trans (if_pos hi)).symm)
      rw [show n - H.l.task.slots * mixing H.l.task = H.l.task.slots * (n / H.l.task.slots - mixing H.l.task) + n % H.l.task.slots by
        have := Nat.div_add_mod n H.l.task.slots; have := mt lo.1 c; have := Nat.mul_le_mul_left H.l.task.slots (not_lt.1 c); rw [Nat.mul_sub]; omega]
      rfl
  rintro ⟨cov, en4⟩ ⟨f1, f2⟩
  refine (spec_ok _).2 ⟨?_, ?_, f2, ?_⟩
  · dsimp only at a1 b1 d1 f1 ⊢
    rw [f1, d1, b1, a1]
    simp [packing, vectors, dealBody, gives]
  · rw [if_pos (mem_plain.2 old)] at a3; exact fps_of_tab a3
  · by_cases c : H.l.party ∈ H.l.task.signers
    · rw [if_pos (mem_kept.2 c)] at b3 d3
      rw [if_pos c]
      exact ⟨fps_of_tab b3, holdsIn_q.1 ((tab_iff (h := true)).1 d3)⟩
    · rw [if_neg (mt mem_kept.1 c)] at b3 d3
      rw [if_neg c]
      exact ⟨b3, d3⟩
end Refine.Moulin.Packed
