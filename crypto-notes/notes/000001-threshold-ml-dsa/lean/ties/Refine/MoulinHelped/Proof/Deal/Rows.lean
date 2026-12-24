import Refine.MoulinHelped.Proof.Channel.Draw
import Refine.MoulinHelped.Proof.Deal.Math
import Refine.MoulinHelped.Proof.Deal.Parties
open Refine.Moulin MoulinHelped
/-! # A dealer's rows -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinHelped.Task G} {g : group.Group} {d : deal.Deal} {b : Bool} {i : Party G}
  {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] {L : Laws I (modulus h)}
  {X : Tables} {role : Role} {skew : ℕ} {ch : channel.Channel} {H : Here G}

theorem small_u8 {m : ℕ} (L : Laws I m) (x : U8) : I.small (UScalar.hcast .I64 x) ⦃ r => L.good r ∧ L.val r = (x.val : ZMod m) ⦄ := by
  refine spec_mono (L.small _) fun r ⟨a, e⟩ => ⟨a, ?_⟩
  have hb : (x.val : ℤ).bmod 18446744073709551616 = x.val := by
    have : x.val < 256 := by scalar_tac
    simp only [Int.bmod]; split <;> omega
  rw [e]; simp [hb]
/-- Where blocks of count places start at count * row k for distinct rows, place g of row r lies in block k alone, if row k = r. -/
theorem blocks_sum {K : Type} [AddCommMonoid K] {n count r g : ℕ} (hg : g < count) (st row : ℕ → ℕ) (hst : ∀ k < n, st k = count * row k)
    (V : ℕ → ℕ → K) : (∑ k ∈ range n, if st k ≤ count * r + g ∧ count * r + g < st k + count then V k (count * r + g - st k) else 0) =
      ∑ k ∈ range n, if row k = r then V k g else 0 := by
  refine sum_congr rfl fun k hk => ?_
  rw [hst k (mem_range.1 hk)]
  rcases lt_trichotomy (row k) r with a | a | a
  · have := Nat.mul_le_mul_left count (show row k + 1 ≤ r from a)
    rw [if_neg (by rw [Nat.mul_succ] at this; omega), if_neg a.ne]
  · rw [a, if_pos (by omega), if_pos rfl, Nat.add_sub_cancel_left]
  · have := Nat.mul_le_mul_left count (show r + 1 ≤ row k from a)
    rw [if_neg (by rw [Nat.mul_succ] at this; omega), if_neg a.ne']
theorem streams_spec (me : Usize) {ls : List (Party G)} («to» : Slice Usize) (e : me.val = placeOf t i) (ht : nats «to».val = placesOf t ls)
    (count first : Usize) (hb : count.val * (first.val + ls.length) ≤ Usize.max) (hf : first.val + ls.length ≤ Usize.max) :
    deal.streams me «to» count first ⦃ r => List.Forall₂ (fun (a : Array Usize 2#usize) (p : Party G × Party G) =>
      nats a.val = [placeOf t p.1, placeOf t p.2]) r.1.val (ls.map (i, ·)) ∧ r.2.val.length = ls.length ∧
      ∀ k < ls.length, r.2.val[k]!.val = count.val * (first.val + k) ⦄ := by
  have tl : «to».val.length = ls.length := by simpa [placesOf] using congrArg List.length ht
  unfold deal.streams deal.streams_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec (Array Usize 2#usize) × alloc.vec.Vec Usize) =>
    List.Forall₂ (fun (a : Array Usize 2#usize) (p : Party G × Party G) => nats a.val = [placeOf t p.1, placeOf t p.2]) s.1.val ((ls.take k).map (i, ·)) ∧
    s.2.val.length = k ∧ ∀ j < k, s.2.val[j]!.val = count.val * (first.val + j)) _ _ _ _ (by simp) ⟨.nil, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨ps, st⟩ hk en ⟨I0, I1, I2⟩
    have hk : k.val < «to».val.length := by simpa using hk
    have hk' : k.val < ls.length := tl ▸ hk
    have pl : ps.val.length = k.val := by simpa [hk'.le] using I0.length_eq
    dsimp only at I1 I2
    have : count.val * (first.val + k.val) ≤ count.val * (first.val + ls.length) := Nat.mul_le_mul_left _ (by omega)
    simp only [deal.streams_loop.body, en, bind_tc_ok]
    step as ⟨y, ey⟩
    step as ⟨ps', ep⟩
    step as ⟨a, ea⟩
    step as ⟨c, ec⟩
    step as ⟨st', es⟩
    refine ⟨_, rfl, ?_, by simp [es, I1], fun j hj => ?_⟩
    · rw [ep, List.take_succ_eq_append_getElem hk', List.map_append]
      refine List.rel_append I0 (.cons ?_ .nil)
      have := congrArg (·[k.val]?) ht
      simp only [nats, placesOf, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
        Option.some.injEq] at this
      simp [nats, e, ey, this]
    · dsimp only
      rw [es]
      by_cases u : j < k.val
      · rw [← I2 j u]; simp [List.getElem?_append_left (I1 ▸ u)]
      · obtain rfl : j = k.val := by omega
        simp [← I1, ec, ea]
  · rintro it it' ⟨ps, st⟩ en ⟨I0, I1, I2⟩
    simp only [deal.streams_loop.body, en, bind_tc_ok]
    have : «to».len.val = ls.length := by simpa using tl
    rw [this] at I0 I1 I2
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I0, I1, I2⟩
theorem deal_weights_spec {m : ℕ} [Fact m.Prime] (L : Laws I m) (nodes : Slice F) (hn : Goods L nodes.val) (own : U8) (points : Slice U8)
    (hp : points.val.length < Usize.max) : deal.weights I nodes own points ⦃ r => (∀ w ∈ r.val, Goods L w.val) ∧
      r.val.map (fun w => w.val.map L.val) = (own.val :: nats points.val).map fun e : ℕ => lagrL (nodes.val.map L.val) (e : ZMod m) ⦄ := by
  unfold deal.weights deal.weights_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (small_u8 L own) fun x ⟨gx, ex⟩ => spec_bind (points_lagrange_spec L nodes hn x gx) fun v ⟨testVal, ev⟩ => ?_
  step as ⟨w0, e0⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec F)) => (∀ w ∈ r.val, Goods L w.val) ∧
    r.val.map (fun w => w.val.map L.val) = (own.val :: nats (points.val.take k)).map fun e : ℕ => lagrL (nodes.val.map L.val) (e : ZMod m))
    _ _ _ _ (by simp) ⟨by simpa [e0] using testVal, by simp [e0, ev, ex, nats]⟩ ?_ ?_
  · intro k it it' r hk en ⟨I0, I1⟩
    have hk : k.val < points.val.length := by simpa using hk
    have rl : r.val.length = k.val + 1 := by simpa [hk.le] using congrArg List.length I1
    simp only [deal.weights_loop.body, en, bind_tc_ok]
    step as ⟨y, ey⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (small_u8 L y) fun x ⟨gx, ex⟩ => spec_bind (points_lagrange_spec L nodes hn x gx) fun v ⟨testVal, ev⟩ => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, fun w hw => ?_, ?_⟩
    · rw [er] at hw
      exact (List.mem_append.1 hw).elim (I0 w) fun a => by rw [List.mem_singleton.1 a]; exact testVal
    · rw [er, List.map_append, I1, List.take_succ_eq_append_getElem hk, nats_append, ← List.cons_append, List.map_append]
      simp [nats, ev, ex, ey]
  · intro it it' r en I0
    simp only [deal.weights_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0.1, by rw [I0.2, List.take_of_length_le (by simp)]⟩
omit [Fact (modulus h).Prime] in
theorem zeros_spec {m : ℕ} (L : Laws I m) {z : F} (hz : L.good z ∧ L.val z = 0) (n : Usize) :
    alloc.vec.from_elem I.coremarkerCopyInst.cloneInst z n ⦃ v => v.val.length = n.val ∧ Goods L v.val ∧ v.val.map L.val = List.replicate n.val 0 ⦄ := by
  step as ⟨v, e⟩
  case h => exact L.clone z
  refine ⟨by simp [e], fun x hx => ?_, by simp [e, hz.2]⟩
  rw [e] at hx; rw [List.eq_of_mem_replicate hx]; exact hz.1
theorem partner_of_dealer (hi : i ∈ t.dealers) {j : Party G} (hj : j ∈ partyList t) (hn : j ≠ i) : j ∈ t.partners i := by
  rw [Task.partners, if_pos (.inl hi)]; exact (List.mem_erase_of_ne hn).2 hj
theorem dealer_partner {j : Party G} (hj : j ∈ t.dealers) (hn : j ≠ i) : j ∈ t.partners i := by
  unfold Task.partners
  split_ifs
  exacts [(List.mem_erase_of_ne hn).2 (dealers_sub hj), (List.mem_erase_of_ne hn).2 hj]
theorem Here.Named.out (hN : H.Named X) {j : Party G} (hj : j ∈ partyList H.l.task) (hn : j ≠ H.l.party) (u : Use) :
    H.arcAt X j H.l.party j u = (H.own.streams j).1 u ∧ H.arcAt X j j H.l.party u = (H.own.streams j).2 u :=
  have := hN j ((List.mem_erase_of_ne hn).2 hj) u
  ⟨funext fun n => (this n).1.symm, funext fun n => (this n).2.symm⟩
theorem mixApart_cols (length all : ℕ) : MixApart length all 1 length := by
  intro g r g' r' hg _ hg' _ e
  simp only [one_mul] at e
  have a := congrArg (· % length) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hg'] at a
  subst a
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (show 0 < length by omega) (by omega)⟩
/-- Row 0 is the dealer's own row, and row k + 1 is the padded point for the k-th receiver. -/
def rowAt (H : Here G) (b : Bool) : ℕ → MoulinMajority.Vals
  | 0 => ownRow H b
  | k + 1 => ((Field.deal b).targets H.l.task H.l.party)[k]?.elim 0 fun j =>
      H.own.curve H.l.task H.l.party b (G.point j) + nth ((H.own.streams j).1 (.deal b))
theorem targets_facts (s : Sound t) : (Field.deal b).targets t i ⊆ t.dealtTo b ∧ ((Field.deal b).targets t i).length ≤ 256 ∧
    ∀ j ∈ (Field.deal b).targets t i, j ≠ i := by
  refine ⟨fun j hj => List.mem_of_mem_filter hj, ?_, fun j hj => (of_decide_eq_true (List.mem_filter.1 hj).2).2.2.1⟩
  have := (List.subperm_of_subset (seats_nodup t b) (parties_sub b)).length_le
  have := s.size_le
  exact (List.length_filter_le ..).trans (by omega)
theorem deal_rows_spec (S : Side L h) (hc : ChannelIs role true skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (hd : DealIs d H.l.task b)
    (hi : H.l.party ∈ H.l.task.dealers) : deal.Deal.rows (X := X.ext) I d ch ⦃ r =>
      let count := side h (dealings H.l.task b); let n := ((Field.deal b).targets H.l.task H.l.party).length
      (show alloc.vec.Vec F from r).val.length = count * (n + 1) ∧ Goods L (show alloc.vec.Vec F from r).val ∧
      ∀ k < n + 1, ∀ e < count, ((show alloc.vec.Vec F from r).val.map L.val).getD (count * k + e) 0 = half h (rowAt H b k e) ⦄ := by
  have hg := hc.group; have so := hg.sound; have me := hc.me_eq hr; have mx := so.max
  obtain ⟨t1, t2, t3⟩ := targets_facts (b := b) (i := H.l.party) so
  have s1 : H.l.task.seeded b H.l.party ⊆ partyList H.l.task := fun j hj => parties_sub b (seeded_sub so hi hj)
  have s2 := seeded_nodup so.setup so.task b hi
  have s3 : (H.l.task.seeded b H.l.party).length ≤ 256 := (List.subperm_of_subset s2 s1).length_le.trans so.size_le
  have s4 : ∀ j ∈ H.l.task.seeded b H.l.party, j ≠ H.l.party := fun j hj e => not_mem_seeded so.setup so.task b hd.real hi (e ▸ hj)
  obtain ⟨ρ, hρ, -⟩ := seats_roster so.setup so.task b hd.real
  have small := hd.small h
  generalize hsent : (Field.deal b).targets H.l.task H.l.party = sent at *
  generalize hsee : H.l.task.seeded b H.l.party = seeded at *
  unfold deal.Deal.rows
  refine spec_bind (dealings_spec S hd hg) fun count hcount => ?_
  rw [← hcount] at small ⊢
  have b1 : count.val * seeded.length ≤ 2 ^ 21 * 256 := Nat.mul_le_mul small s3
  have b2 : count.val * (sent.length + 1) ≤ 2 ^ 21 * 257 := Nat.mul_le_mul small (by omega)
  refine spec_bind (deal_name_spec _) fun nm hnm => ?_
  rw [hd.kept] at hnm
  refine spec_bind (deal_seeded_spec hd hg hi me) fun sd hsd => spec_bind (unseeded_spec hd hg hi me) fun st hst => ?_
  rw [hsee] at hsd; rw [hsent] at hst
  have sdl : sd.val.length = seeded.length := by simpa [placesOf] using congrArg List.length hsd
  refine spec_bind (streams_spec (ls := seeded) ch.me sd.deref me (by rwa [deref_val]) count 0#usize (by simpa using by omega) (by simpa using by omega))
    fun ⟨pairs, starts⟩ ⟨p1, p2, p3⟩ => ?_
  dsimp only at p1 p2 p3
  simp only [uncurry_apply_pair]
  step as ⟨i1, e1⟩
  replace e1 : i1.val = count.val * seeded.length := by rw [e1, ← sdl]; simp
  refine spec_bind L.zero fun z hz => spec_bind (zeros_spec L hz i1) fun v ⟨v1, v2, v3⟩ => ?_
  simp only [secret_new, secret_deref_mut, secret_deref, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have other (j) (hj : j ≠ H.l.party) : otherOf H (H.l.party, j) = j := if_pos rfl
  refine spec_bind (hc.draw_spec (X := X) hr S (d := b) (u := .point b) (.inl ⟨rfl, label_point⟩) (by rwa [deref_val]) (ps := seeded.map (H.l.party, ·))
    (by rwa [deref_val]) (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      exact ⟨.inl rfl, by rw [other j (s4 j hj)]; exact partner_of_dealer hi (s1 hj) (s4 j hj)⟩) (by simp; omega) true small v2
    (by simp [p2]) fun k hk => by
      have hk : k < seeded.length := by simpa using hk
      have := Nat.mul_le_mul_left count.val (show k + 1 ≤ seeded.length from hk)
      rw [deref_val, p3 k hk]; show _ ≤ v.val.length; rw [v1, e1]; simp only [Nat.mul_succ] at this; simpa using this) fun fixed ⟨f1, f2, f3⟩ => ?_
  replace f1 : fixed.val.length = count.val * seeded.length := by rw [f1, ← e1, ← v1]; rfl
  have col : ∀ e < count.val, colL (fixed.val.map L.val) count.val e = seeded.map fun j => half h (nth ((H.own.streams j).1 (.point b)) e) := by
    intro e he
    refine List.ext_getElem (by simp [colL, f1, Nat.mul_div_cancel_left _ (show 0 < count.val by omega)]) fun k h1 h2 => ?_
    have hk : k < seeded.length := by simpa using h2
    have := Nat.mul_le_mul_left count.val (show k + 1 ≤ seeded.length from hk)
    simp only [colL, List.getElem_map, List.getElem_range]
    rw [f3 _ (by show _ < v.val.length; rw [v1, e1]; rw [Nat.mul_succ] at this; omega), List.length_map,
      blocks_sum he (fun k => starts.deref.val[k]!.val) id (fun k hk => by rw [deref_val, p3 k hk]; simp)
        fun k e => (if true then 1 else -1) * (seeded.map (H.l.party, ·))[k]?.elim 0 fun p => half h (nth (H.arcAt X (otherOf H p) p.1 p.2 (.point b)) e)]
    have : (List.map L.val v.slice.val).getD (count.val * k + e) 0 = 0 := by
      show (v.val.map L.val).getD _ 0 = 0
      rw [v3]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    have m := List.getElem_mem hk
    simp only [this, zero_add, id, sum_ite_eq', mem_range, hk, if_true, one_mul, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.elim_some, other _ (s4 _ m), (hN.out (s1 m) (s4 _ m) _).1]
  refine spec_bind (hg.points_spec s1 (ps := sd.deref) (by rwa [deref_val])) fun v2 e2 => ?_
  refine spec_bind (points_numbers_spec L v2.deref) fun nodes ⟨n1, n2⟩ => ?_
  rw [deref_val, show v2.val.map (·.val) = seeded.map G.point from e2] at n2
  refine spec_bind (receivers_spec hd hg) fun v3' e3 => spec_bind (hc.among (parties_sub b) (ps := v3'.deref) (by rwa [deref_val])) fun q hq => ?_
  refine spec_bind (Pₘ := fun p : alloc.vec.Vec F × U8 => p.1.val = fixed.val ∧ p.2.val = if H.l.party ∈ H.l.task.dealtTo b then G.point H.l.party else 0) ?_
    fun ⟨fixed1, own⟩ ⟨o1, o2⟩ => ?_
  · by_cases a : H.l.party ∈ H.l.task.dealtTo b
    · rw [if_pos (by simp [hq, hr, a]), if_pos a]
      exact spec_bind (hg.point_party hc.member me) fun r e => (spec_ok _).2 ⟨rfl, e⟩
    · rw [if_neg (by simp [hq, a]), if_neg a]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  dsimp only at o1 o2
  simp only [uncurry_apply_pair]
  have t1' : sent ⊆ partyList H.l.task := fun j hj => parties_sub b (t1 hj)
  refine spec_bind (hg.points_spec t1' (ps := st.deref) (by rwa [deref_val])) fun v4 e4 => ?_
  have l4 : v4.val.length = sent.length := by simpa using congrArg List.length e4
  refine spec_bind (deal_weights_spec L nodes.deref (by rwa [deref_val]) own v4.deref (by rw [deref_val]; omega)) fun ws ⟨w1, w2⟩ => ?_
  rw [deref_val, deref_val, n2, e4] at w2
  have wl : ws.val.length = sent.length + 1 := by simpa using congrArg List.length w2
  refine spec_bind (streams_spec (ls := sent) ch.me st.deref me (by rwa [deref_val]) count 1#usize (by simp [Nat.add_comm]; omega) (by simp; omega))
    fun ⟨pairs', starts'⟩ ⟨q1, q2, q3⟩ => ?_
  dsimp only at q1 q2 q3
  simp only [uncurry_apply_pair]
  step as ⟨i3, e5⟩
  replace e5 : i3.val = count.val * (sent.length + 1) := by rw [e5, ← wl]; simp
  refine spec_bind L.zero fun z hz => spec_bind (zeros_spec L hz i3) fun u ⟨u1, u2, u3⟩ => ?_
  have dv : fixed1.deref.val.length / count.val ≤ 256 := by
    rw [deref_val, o1, f1]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_left _ s3)
  refine spec_bind (points_mix_spec (X := X.core) L fixed1.deref count ws.deref u.slice _ (by rwa [deref_val, o1]) (by rwa [deref_val]) u2 (by omega) (by omega)
    fun e he r hr' => by
      have := Nat.mul_le_mul_left count.val (show r + 1 ≤ sent.length + 1 by rw [deref_val, wl] at hr'; omega)
      simp; rw [Nat.mul_succ] at this; omega) fun mixed ⟨m1, m2, m3⟩ => ?_
  replace m1 : mixed.val.length = count.val * (sent.length + 1) := by rw [m1, ← e5, ← u1]; rfl
  rw [deref_val, deref_val, o1, w2] at m3
  refine spec_bind (hc.draw_spec (X := X) hr S (d := b) (u := .deal b) (.inr ⟨rfl, label_deal⟩) (by rwa [deref_val]) (ps := sent.map (H.l.party, ·))
    (by rwa [deref_val]) (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      exact ⟨.inl rfl, by rw [other j (t3 j hj)]; exact partner_of_dealer hi (t1' hj) (t3 j hj)⟩) (by simp; omega) true small m2
    (by simp [q2]) fun k hk => by
      have hk : k < sent.length := by simpa using hk
      have := Nat.mul_le_mul_left count.val (show 1 + k + 1 ≤ sent.length + 1 by omega)
      rw [deref_val, q3 k hk]; show _ ≤ mixed.val.length; rw [m1]; simp only [Nat.mul_succ] at this ⊢; simpa using this) fun out ⟨r1, r2, r3⟩ => ?_
  refine (spec_ok _).2 ⟨r1.trans m1, r2, fun k hk e he => ?_⟩
  have := Nat.mul_le_mul_left count.val (show k + 1 ≤ sent.length + 1 from hk)
  show (out.val.map L.val).getD _ 0 = _
  rw [r3 _ (by show _ < mixed.val.length; rw [m1]; rw [Nat.mul_succ] at this; omega), List.length_map,
    blocks_sum he (fun k => starts'.deref.val[k]!.val) (1 + ·) (fun k hk => by rw [deref_val, q3 k hk]; simp)
      fun k e => (if true then 1 else -1) * (sent.map (H.l.party, ·))[k]?.elim 0 fun p => half h (nth (H.arcAt X (otherOf H p) p.1 p.2 (.deal b)) e)]
  have mix : (mixed.val.map L.val).getD (count.val * k + e) 0 =
      half h (H.own.curve H.l.task H.l.party b ((own.val :: sent.map G.point).getD k 0) e) := by
    have := mixL_getD_at (fixed.val.map L.val) count.val ((own.val :: sent.map G.point).map fun e : ℕ =>
      lagrL (numL (seeded.map G.point)) (e : ZMod (modulus h))) (u.val.map L.val) 1 count.val (mixApart_cols _ _) he (r := k) (by simpa using hk)
      (by rw [List.length_map, u1, e5]; rw [Nat.mul_succ] at this; omega)
    rw [one_mul, Nat.add_comm] at this
    rw [m3]
    refine Eq.trans this ?_
    rw [col e he, PartyState.curve, hsee, ← through_half so.setup s2 (ρ := ρ) fun j hj => hρ (by simpa using seeded_sub so hi (hsee ▸ hj))]
    congr 1
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  refine (congrArg (· + _) mix).trans ?_
  rcases k with _ | k
  · simp [rowAt, ownRow, o2]
  · have hk : k < sent.length := by omega
    have m := List.getElem_mem hk
    simp only [Nat.add_comm 1, Nat.add_right_cancel_iff, sum_ite_eq', mem_range, hk, if_true, one_mul, List.getElem?_map, List.getElem?_eq_getElem hk,
      Option.map_some, Option.elim_some, other _ (t3 _ m), (hN.out (t1' m) (t3 _ m) _).1, rowAt, hsent, Pi.add_apply, map_add]
    simp [List.getD_eq_getElem?_getD, hk]
end Refine.Helped
