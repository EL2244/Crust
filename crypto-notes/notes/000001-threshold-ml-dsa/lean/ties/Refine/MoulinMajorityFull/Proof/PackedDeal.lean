import Refine.MoulinMajorityFull.Proof.PackedDealBase
import Refine.MoulinMajorityFull.Proof.PackedDealFits
import Refine.MoulinMajorityFull.Proof.PackedProgBase
open MoulinMajority.Packed
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

omit X in
@[step] theorem deals_new_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) (seats keepers : Slice U8) (hs : seats.val.map (·.val) = sPts t)
    (hw : keepers.val.map (·.val) = wPts t) (f k tries : Usize) (hf : f.val = t.f) (hk : k.val = t.slots)
    (htr : tries.val = t.attempts) (sizes : packed.sizes.PackedSizes) (hz : SizesIs sizes t) (cands : Usize)
    (hc : cands.val = t.candidates) :
    packed.deal.PackedDeals.new seats keepers f k tries sizes cands ⦃ x => DealsIs x t ⦄ := by
  have hb := bounds ht
  have hcnt := counts_le ht
  have hmx := mixing_le ht
  have htd := tied_le ht
  have hpr := products_le ht
  have hca := cands_le ht
  have hk1 := k1_le (plan t)
  have hk2 := k2_le ht
  have hlen : seats.val.length = #t.parties := by
    have := congrArg List.length hs; simp only [List.length_map, sPts, seats_length] at this; simpa using this
  have hsz : Check.Sized (plan t) := ⟨by simp only [plan]; apply lt_max_of_lt_right; omega, by omega⟩
  have hB : polysPerVector t ≤ 11 * 128 * 32 := by
    show 11 * polysPerUnit t * t.attempts ≤ 11 * 128 * 32
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.2.2.2.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2.2.1
  have hwd : #t.parties - t.f = MoulinMajority.Packed.width t := rfl
  unfold packed.deal.PackedDeals.new
  have hsl : seats.len.val = #t.parties := by simp [hlen]
  have hkl : keepers.val.length = #t.signers := by
    have := congrArg List.length hw; simp only [List.length_map, wPts, seats_length, if_true] at this; exact this
  obtain ⟨zc, zg, zp, zx, zs, zm, zpr⟩ := hz
  have hT := hb.2.2.2.2.2.2.2.2.2.2.2
  have hcc : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.2.2.2.2.2.2.2.1) hca
  step with Check.pieces_spec sizes.products zpr hsz as ⟨a, k1', k2', ha, hk1', hk2'⟩
  step as ⟨k1, hk1e⟩
  step as ⟨k2, hk2e⟩
  have e1 : k1.val = (plan t).k1 := by simp [hk1e, ha, hk1']
  have e2 : k2.val = (plan t).k2 := by simp [hk2e, ha, hk2']
  step as ⟨width, hwd1, hwd2⟩
  have ew : width.val = MoulinMajority.Packed.width t := by rw [hwd1, hsl, hf]; rfl
  step as ⟨i1, hi1⟩
  step with deal_per_spec i1 width (by omega) as ⟨i2, hi2⟩
  have emix : sizes.c.val * i2.val = MoulinMajority.Packed.mixing t := by rw [zc, hi2, hi1, ew, htr]; rfl
  have bmix : sizes.c.val * i2.val ≤ 2 ^ 20 := by rw [emix]; omega
  step as ⟨mixing, hmixing⟩
  have bg : 242 * sizes.groups.val ≤ 2 ^ 20 := by rw [zg]; omega
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with deal_per_spec i4 width (by omega) as ⟨tied, htied⟩
  have etied : tied.val = MoulinMajority.Packed.tied t := by rw [htied, hi4, hi3, zx, zg, ew]; rfl
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have bwm : width.val * mixing.val ≤ 2 ^ 28 := by
    rw [ew, hmixing, emix]; exact (Nat.mul_le_mul hb.2.1 hmx).trans (by norm_num)
  step as ⟨i7, hi7⟩
  have ecp := count_plain t
  have hroots : roots t = 22 * polysPerVector t + 764 * attemptGroups t := rfl
  have bpl : (count t false).1 ≤ 2 ^ 26 := hcnt.1
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  have e10 : i10.val = (count t false).1 := by
    rw [hi10, hi9, hi8, hi7, ew, hmixing, emix, zs, zm, ecp, hroots]
  have e6 : i6.val = deg t := by rw [hi6, hi5, hf, hk]; rfl
  have hsp : seats.val.map (·.val) = (holders t false).map G.point := hs
  have hsc := seat_counts ht
  have hne : seats.val ≠ [] := fun e => by
    have h := hlen; rw [e, List.length_nil] at h; have := hsc.2.2.2.1; omega
  have hkne : keepers.val ≠ [] := fun e => by
    have h := hkl; rw [e, List.length_nil] at h; have := hsc.2.2.2.2.2.1; omega
  have hfd : f.val ≤ 255 := by rw [hf]; omega
  have hwp : keepers.val.map (·.val) = (holders t true).map G.point := hw
  step with layout_new_spec hw64 seats seats i6 width i10 (by rw [hsp, ew, e10]; exact fits_of ht false hcnt.1) (by omega) (by rw [e6]; show t.f + t.slots - 1 ≤ 255; omega) hne
    as ⟨plain, hplain⟩
  have eck := count_kept t
  have bkt : width.val * k.val * tied.val ≤ 2 ^ 26 := by
    rw [ew, hk, etied]; have := hcnt.2.1; rw [eck] at this; rw [Nat.mul_assoc]; omega
  have bwk : width.val * k.val ≤ 128 * 63 := by rw [ew, hk]; exact Nat.mul_le_mul hb.2.1 hb.2.2.2.2.2.1
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  step as ⟨rest, hrest⟩
  step as ⟨i16, hi16⟩
  have bi16 : i16.val * tied.val ≤ 2 ^ 26 := by rw [hi16]; exact bkt
  step as ⟨i17, hi17⟩
  step as ⟨i18, hi18⟩
  have e18 : i18.val = (count t true).1 := by
    rw [hi18, hi17, hi16, hrest, hi15, hi14, hi13, hi12, hi11, ew, hk, etied, e1, e2, htr, eck, Nat.mul_assoc]
  step with layout_new_spec hw64 seats keepers f width i18 (by rw [hsp, hwp, ew, e18]; exact fits_of ht true hcnt.2.1) (by omega) hfd hkne
    as ⟨kept, hkept⟩
  step as ⟨i19, hi19⟩
  step as ⟨i20, hi20⟩
  have e20 : i20.val = (count t true).2 := by rw [hi20, hi19, hc, count_kept_q]
  step with layout_new_spec hw64 seats keepers f width i20 (by rw [hsp, hwp, ew, e20]; exact fits_of ht true hcnt.2.2.1) (by omega) hfd hkne
    as ⟨kept_q, hkq⟩
  have ecov := start_twelve t
  have bw21 : width.val * (mixing.val + tied.val) ≤ 2 ^ 26 := by
    rw [ew, hmixing, emix, etied]; have := hcnt.2.2.2; unfold coverCount at this; omega
  step as ⟨i21, hi21⟩
  step as ⟨i22, hi22⟩
  step as ⟨i23, hi23⟩
  step as ⟨i24, hi24⟩
  step as ⟨i25, hi25⟩
  step as ⟨covered, hcovered⟩
  have ecv : covered.val = coverCount t := by
    rw [hcovered, hi25, hi24, hi23, hi22, hi21, ew, hmixing, emix, etied, zs, zm, zg, hroots]
    unfold coverCount; rw [ecov]; ring
  step as ⟨i27, hi27⟩
  have e27 : i27.val = #t.parties - 1 := by rw [hi27, hsl]
  step with layout_new_spec hw64 seats seats i27 width covered (by rw [hsp, ew, ecv]; exact fits_of ht false hcnt.2.2.2) (by omega) (by rw [e27]; omega) hne
    as ⟨covers, hcovers⟩
  step with pk_to_vec_u8 seats as ⟨v, hv⟩
  rw [hsp, e6, ew, e10] at hplain
  rw [hsp, hwp, ew, e18, hf] at hkept
  rw [hsp, hwp, ew, e20, hf] at hkq
  rw [hsp, ew, ecv, e27] at hcovers
  exact ⟨by show List.map (fun x => x.val) v.val = sPts t; rw [hv]; exact hs, hplain, hkept, hkq, hcovers, hk, ew, by rw [hmixing, emix], etied, zx, zs, htr⟩

omit X in
@[step] theorem deal_of_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {c : quorum.Quorum} (hc : QuorumIs c t) (tries : Usize) (htr : tries.val = t.attempts) :
    packed.deal.of c tries ⦃ x => DealsIs x t ⦄ := by
  have hb := bounds ht
  have hnew : t.receivers = ∅ := Task.new_packed ht.packed
  have hnp : NewPoints t := fun k hk => by simp [Task.receiverList, hnew] at hk
  have hsm : Small t := by
    unfold Small; have := hb.2.2.1; have := seat_counts ht
    simp only [Task.receiverList, hnew, Finset.sort_empty, List.append_nil, Task.partyList, Finset.length_sort]; scalar_tac
  have hck : c.k.val = t.slots := by rw [hc.k, if_neg ht.packed]
  have hkind : c.kind = .Packed := by rw [hc.kind]; exact kindOf_packed.2 ht.packed
  unfold packed.deal.of
  step with quorum_points_spec ht.setup hnp hc hsm .Old as ⟨seats, hs⟩
  step with quorum_points_spec ht.setup hnp hc hsm .Signers as ⟨keepers, hk⟩
  step with sizes_new_spec ht tries c.k htr hck as ⟨sz, hsz⟩
  rw [hkind]
  step with candidates_packed_spec tries (by rw [htr]; exact hb.2.2.2.2.2.2.2.2.2.2.1) as ⟨cands, hcands⟩
  have hcd : cands.val = t.candidates := by
    rw [hcands, htr, Task.candidates, Task.audits, if_neg ht.packed, max_comm]
  exact deals_new_spec hw64 ht _ _ (by simpa [alloc.vec.Vec.deref, sPts, nats, sideParties, holders, Task.partyList] using hs)
    (by simpa [alloc.vec.Vec.deref, wPts, nats, sideParties] using hk) c.f c.k tries hc.f hck htr sz hsz cands hcd

omit X in
@[step] theorem program_layout_spec {x : packed.deal.PackedDeals} (hx : DealsIs x t) :
    x.program_layout ⦃ L => LayoutIs L t ⦄ := by
  unfold packed.deal.PackedDeals.program_layout packed.sums.Layout.impl.count
  simp only [bind_tc_ok, spec_ok]
  exact ⟨hx.k, hx.attempts, hx.width, hx.mixing, hx.tied, hx.cx, hx.covers.count, hx.plain.count, hx.kept.count, hx.signs⟩

omit X in
@[step] theorem mixing_at_spec (ht : Ok t) (width c p : Usize) (hw : width.val = MoulinMajority.Packed.width t) (hc : c.val = polysPerUnit t)
    (hp : p.val < polysPerUnit t * 11 * t.attempts) :
    packed.deal.mixing_at width c p ⦃ r => r.val = mixAt t p.val ⦄ := by
  obtain ⟨hw0, hw1, -, -, -, -, hc0, hc1, -, -, htr, -⟩ := bounds ht
  have hp' : p.val < 45056 := lt_of_lt_of_le hp (Nat.mul_le_mul (Nat.mul_le_mul_right 11 hc1) htr)
  have e2 : polysPerUnit t * (p.val / polysPerUnit t / MoulinMajority.Packed.width t) ≤ p.val :=
    (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans (Nat.mul_div_le _ _)
  have e3 : p.val % polysPerUnit t < polysPerUnit t := Nat.mod_lt _ (by omega)
  have e4 : p.val / polysPerUnit t % MoulinMajority.Packed.width t < MoulinMajority.Packed.width t := Nat.mod_lt _ hw0
  have b1 : polysPerUnit t * (p.val / polysPerUnit t / MoulinMajority.Packed.width t) + p.val % polysPerUnit t ≤ 2 ^ 20 := by omega
  have b2 : MoulinMajority.Packed.width t * (polysPerUnit t * (p.val / polysPerUnit t / MoulinMajority.Packed.width t) + p.val % polysPerUnit t) ≤ 2 ^ 27 :=
    (Nat.mul_le_mul hw1 b1).trans (by norm_num)
  have b3 : MoulinMajority.Packed.width t * (polysPerUnit t * (p.val / polysPerUnit t / MoulinMajority.Packed.width t) + p.val % polysPerUnit t) +
      p.val / polysPerUnit t % MoulinMajority.Packed.width t ≤ 2 ^ 28 := by omega
  unfold packed.deal.mixing_at
  step*
  all_goals first | (rw [mixAt_eq]; simp_all) | (simp_all; scalar_tac)

omit X in
@[step] theorem hidden_place_spec (ht : Ok t) (width k mixing cover s : Usize) (hw : width.val = MoulinMajority.Packed.width t)
    (hk : k.val = t.slots) (hm : mixing.val = MoulinMajority.Packed.mixing t) (hcv : MoulinMajority.Packed.width t * MoulinMajority.Packed.mixing t ≤ cover.val)
    (hcu : cover.val < MoulinMajority.Packed.width t * (MoulinMajority.Packed.mixing t + tied t)) (hs : s.val < t.slots) :
    packed.deal.hidden_place width k mixing cover s ⦃ r => r.val = tieAt t (cover.val - MoulinMajority.Packed.width t * MoulinMajority.Packed.mixing t) s.val ⦄ := by
  obtain ⟨hw0, hw1, -, -, -, hk1, -⟩ := bounds ht
  have hq : cover.val / width.val < MoulinMajority.Packed.mixing t + tied t := by
    rw [hw]; exact Nat.div_lt_of_lt_mul hcu
  have hq' : MoulinMajority.Packed.mixing t ≤ cover.val / width.val := by rw [hw]; exact (Nat.le_div_iff_mul_le hw0).2 (by rw [Nat.mul_comm]; exact hcv)
  have hr : cover.val % width.val < width.val := Nat.mod_lt _ (by omega)
  have e : cover.val - MoulinMajority.Packed.width t * MoulinMajority.Packed.mixing t = MoulinMajority.Packed.width t * (cover.val / MoulinMajority.Packed.width t - MoulinMajority.Packed.mixing t) + cover.val % MoulinMajority.Packed.width t := by
    have := Nat.div_add_mod cover.val (MoulinMajority.Packed.width t)
    rw [Nat.mul_sub]
    have : MoulinMajority.Packed.width t * MoulinMajority.Packed.mixing t ≤ MoulinMajority.Packed.width t * (cover.val / MoulinMajority.Packed.width t) := Nat.mul_le_mul_left _ (by rwa [hw] at hq')
    omega
  have hg1 : cover.val / MoulinMajority.Packed.width t - MoulinMajority.Packed.mixing t < tied t := by rw [← hw]; omega
  have ht2 := tied_le ht
  have b1 : t.slots * (cover.val / MoulinMajority.Packed.width t - MoulinMajority.Packed.mixing t) + s.val ≤ 63 * 2 ^ 16 + 63 := by
    have := Nat.mul_le_mul hk1 (show cover.val / MoulinMajority.Packed.width t - MoulinMajority.Packed.mixing t ≤ 2 ^ 16 by omega); omega
  have b2 : MoulinMajority.Packed.width t * (t.slots * (cover.val / MoulinMajority.Packed.width t - MoulinMajority.Packed.mixing t) + s.val) ≤ 128 * (63 * 2 ^ 16 + 63) :=
    Nat.mul_le_mul hw1 b1
  have b3 : MoulinMajority.Packed.width t * (t.slots * (cover.val / MoulinMajority.Packed.width t - MoulinMajority.Packed.mixing t) + s.val) + cover.val % MoulinMajority.Packed.width t ≤ 2 ^ 30 := by
    have := Nat.mod_lt cover.val hw0; omega
  unfold packed.deal.hidden_place
  step*
  rw [e, tieAt_of t (by rw [← hw]; exact hr)]
  simp_all

end Refine.MoulinMajorityFull.Packed
