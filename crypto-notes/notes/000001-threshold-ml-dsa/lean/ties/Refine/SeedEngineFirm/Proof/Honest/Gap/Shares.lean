import Refine.SeedEngineFirm.Statement.HonestGap
import Refine.SeedEngineFirm.Proof.Honest.Round
import Refine.SeedEngineFirm.Proof.Honest.Batch.Traced
import Refine.SeedEngine.Proof.Honest.Local
import Refine.SeedEngine.Proof.Honest.Shares
/-! # Replies and local operations keep sharing -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Round (Lens lensK lensQ lensS lensF lensP lensZ values_of told_bit told_z placed_ok)
open HonestLocal (Lanes bits eq_k fills_replicate)
variable {P : Plan} {ring : Batch.Ring} {c s S d w : ℕ} {y : ℕ → Vec} {v e : Vec}

/-! ## Bits and elements of K -/
theorem fills (hr : ring = .Bit ∨ ring = .K) (h : Values ring c v) : v.Fills (deg P) 1 ring c := by
  rcases hr with rfl | rfl
  · exact told_bit (Round.Values.told h okBit)
  · rcases Round.Values.told (m := deg P) h okK with ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩
    exacts [a, by simp [WideRing] at a, by simp [ShortRing] at a]
theorem to_shares (hr : ring = .Bit ∨ ring = .K) (hc : 0 < c) (h : Shared P ring c s S d y v) : Batch.Shares P ring c s S d y v := by
  have sh : (readE P).Shares c s S d y (v.ks.getD · 0) := by rcases hr with rfl | rfl <;> exact h.2.2
  have fv := fills (P := P) hr h.1
  have k (j) (hj : j ∈ members S) : y j = .k (y j).ks := by
    have : (y j).ks.length = c := sh.1 j hj
    cases q : y j <;> first | rfl | (rw [q] at this; exact absurd this (by simp [Vec.ks]; omega))
  have kv : v = .k v.ks ∧ v.ks.length = c := by rcases hr with rfl | rfl <;> cases v <;> first | exact ⟨rfl, fv.1⟩ | exact fv.elim | cases fv.2
  refine ⟨fv, fun j hj => k j hj ▸ ⟨sh.1 j hj, hr.symm.imp_right fun r => ⟨r, by subst r; exact h.2.1 j hj⟩⟩, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact Later.each_lane (A := readE P) (V := v.ks) (kv.2 ▸ sh) i
  · exact (OnCurve.zero ..).congr (fun j hj => by rw [k j hj]; rfl) (by rw [kv.1]; rfl)
  · exact (OnCurve.zero ..).congr (fun j hj => by rw [k j hj]; rfl) (by rw [kv.1]; rfl)
theorem of_shares (hm : Degree (deg P)) (hr : ring = .Bit ∨ ring = .K) (h : Batch.Shares P ring c s S d y v) : Shared P ring c s S d y v := by
  have len (j) (hj : j ∈ members S) : (y j).ks.length = c ∧ (ring = .Bit → ∀ a ∈ (y j).ks, Lies (deg P) a) := by
    have := h.2.1 j hj
    rcases hr with rfl | rfl <;> cases q : y j <;> rw [q] at this <;> first
      | exact this.elim | exact ⟨this.1, fun _ => (bits this).2⟩ | exact ⟨this.1, nofun⟩ | cases this.2
  refine ⟨values_of hm (.inl ⟨hr.imp_right (.inr <| .inl ·), h.1⟩), fun j hj => ?_, ?_⟩ <;> rcases hr with rfl | rfl
  exacts [(len j hj).2 rfl, trivial, ⟨fun j hj => (len j hj).1, fun i _ => (h.2.2 i).1⟩, ⟨fun j hj => (len j hj).1, fun i _ => (h.2.2 i).1⟩]

/-! ## A reply -/
theorem plus_reply (h : Valid P.terms) (hr : Pair.Placed ring) (nz : ∀ n, ring ≠ .Z n) (hc : 0 < c) (a : Shared P ring c s S d y v)
    (he : Values ring c e) : Shared P ring c s S d (fun j => (y j).add e) (v.add e) := by
  have hm : Degree (deg P) := (degree_of h).1
  have tv := Round.Values.told (m := deg P) a.1 (placed_ok hr)
  have te := Round.Values.told (m := deg P) he (placed_ok hr)
  have one {R : Type} [CommRing R] (L : Lens P ring R) : (∀ j ∈ members S, (L.val ((y j).add e)).length = c) ∧ ∀ i < c,
      Batch.OnCurve L.pt (L.sl s) S d (fun j => L.at' ((y j).add e) i) (L.at' (v.add e) i) :=
    have has := fun j => L.points_have (j := j) nz hc a
    ⟨fun j hj => ((L.has ..).1 ((has j hj).add (te.has hm))).2, fun i hi => (((L.shared _ _ _ _ _ _ a).2 i hi).add (.const ..)).congr
      (fun j hj => (L.at_add (has j hj) (te.has hm) i).symm) (L.at_add (tv.has hm) (te.has hm) i).symm⟩
  rcases hr with (rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, p, -⟩) | rfl | ⟨n, rfl, -⟩
  · exact ⟨values_of hm (tv.add hm te), fun _ _ => trivial, one (lensQ h)⟩
  · exact ⟨values_of hm (tv.add hm te), fun _ _ => trivial, one (lensK h (.inl rfl))⟩
  · exact ⟨values_of hm (tv.add hm te), fun _ _ => trivial, one (lensF h)⟩
  · exact ⟨values_of hm (tv.add hm te), fun _ _ => trivial, one (lensS h)⟩
  · exact ⟨values_of hm (tv.add hm te), fun _ _ => trivial, one (lensP h)⟩
  · refine ⟨values_of hm (tv.add hm te), fun j hj => ?_, one (lensZ h p (.inr rfl))⟩
    have := a.2.1 j hj
    rw [(te.has hm).1]
    revert this
    dsimp only
    rcases y j with _ | _ | _ | _ | ⟨w, l⟩ | _ <;> exact id
  · exact of_shares hm (.inl rfl) ((to_shares (.inl rfl) hc a).add hm (.const hm (fills (.inl rfl) he) ..))
  · exact absurd rfl (nz n)

/-! ## Local operations -/
theorem lies_along {m : ℕ} (hm : Degree m) (f : ℕ → ℕ) : Lies m (along (zeta m) m f) :=
  .sum fun i _ => .mul hm (by
    rw [← cast_mod_pow (R := K) (n := 1) (by simpa using CharTwo.two_eq_zero)]
    rcases Nat.mod_two_eq_zero_or_one (f i) with e | e <;> simp only [pow_one, e, Nat.cast_zero, Nat.cast_one]
    exacts [.zero, .one hm]) ((Lies.zeta hm).pow hm _)
theorem low_bits (h : Valid P.terms) {n : Usize} (p : 1 ≤ n.val) (top : n.val ≤ 41) (a : Shared P (.Z n) c s S d y v) :
    ∃ u, Batch.Shares P .Bit c s S d (fun j => .k (y j).lows) u := by
  have hm : Degree (deg P) := (degree_of h).1
  obtain ⟨l, ll, rfl⟩ := told_z (Round.Values.told (m := deg P) a.1 (okZ p top))
  have lows (j) (hj : j ∈ members S) : (y j).lows = (Vec.two n.val ((y j).ls n.val)).lows := by
    have b := (a.2.1 j hj).1
    rcases q : y j with _ | _ | _ | _ | ⟨w, l⟩ | _ <;> rw [q] at b <;> first | exact b.elim | skip
    replace b : n.val ≤ w := b
    simp only [Vec.lows, Vec.ls, List.map_map, Function.comp_def, ← down_eq b, red_down, funext (readAt_gen p), funext (readAt_gen (p.trans b))]
  have low := Wide.lowWide_holds P n.val c s S d (fun j => (y j).ls n.val) (l.getD · 0) h p
    ⟨fun j hj => (congrArg List.length (Vec.ls_two _)).trans (a.2.2.1 j hj), fun i hi => (a.2.2.2 i hi).congr
      (fun j _ => by simp only [readZ, Vec.ls_two]) (by
        show ((numbersOf n.val l).ls n.val).getD i 0 = _
        rw [Codes.numbersOf_eq, Vec.ls_two, getD_map0 _ Nat.cast_zero])⟩
  refine ⟨_, Lanes.make (v := (List.range c).map fun i => bitK ((l.getD i 0).testBit 0)) ⟨by simp, fun z hz => ?_⟩
    (fun j hj => ⟨lows j hj ▸ low.1 j hj, fun z hz => ?_⟩) fun i => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    exact plane_one.2 ⟨_, rfl⟩
  · rw [lows j hj] at hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨f, rfl⟩ := (a.2.1 j hj).2 u hu
    rw [readAt_low hm p]
    exact lies_along hm f
  · by_cases hi : i < c
    · exact (low.2 i hi).congr (fun j hj => by rw [lows j hj]; rfl) (by rw [Bridge.getD_range _ hi])
    · exact (OnCurve.zero ..).congr (fun j hj => (List.getD_eq_default _ _ (by rw [lows j hj]; exact (low.1 j hj).trans_le (not_lt.1 hi))).symm)
        (List.getD_eq_default _ _ (by simpa using hi)).symm
/-- The values of a set of at most f holders. -/
theorem set_shared (F : Framed P) (hw : w < P.nodes.val.length) {U} (ho : (node P w).op = .OfSet U) (hU : (members U.val).card ≤ P.terms.f.val)
    (hS : S < 2 ^ P.terms.n.val) (hv : Values .Bit (node P w).count.val v) (hy : ∀ j ∈ members S, Knows P w j → y j = v) :
    Batch.Shares P .Bit (node P w).count.val (node P w).slot.val S P.terms.f.val (fun j => Parts.ofSet P j w U.val (y j))
      (.k ((List.range (node P w).count.val).map (v.ks.getD · 0))) := by
  obtain ⟨-, -, -, hs, hn⟩ := F.nodes w hw
  have hm := F.degree
  simp only [ho] at hn
  obtain ⟨-, lt, kn⟩ := hn
  have bit (i) : ∃ a < 2 ^ 1, inE (deg P) a = v.ks.getD i 0 := plane_one.2 (lane_bit (fills (P := P) (.inl rfl) hv) i)
  refine HonestDraw.shares_k (y := fun j i => v.ks.getD i 0 * phi (pointE (deg P)) (slotE P.terms (node P w).slot.val) U.val j) (fun j hj => ?_)
    (.inr ⟨rfl, bit, fun j _ i => .mul hm ?_ (HonestDraw.lies_phi hm (HonestDraw.lies_slot hm _) _ _)⟩) fun i => ?_
  · unfold Parts.ofSet
    by_cases c : U.val.testBit j
    · simp only [HonestDraw.phi_mem _ _ (SeedEngine.Proof.mem_members.2 ⟨(SeedEngine.Proof.mem_members.1 hj).1, c⟩), mul_zero]
    · rw [hy j hj]
      rw [Knows, kn, Nat.sub_sub, Nat.add_comm, Nat.testBit_two_pow_sub_succ lt]
      simp [c, lt_of_member hS hj]
  · obtain ⟨a, -, e⟩ := bit i
    exact e ▸ HonestDraw.lies_inE hm a
  · exact ((HonestDraw.phi_curve _ _ S U.val _ hU fun b hb => slotE_apart F.terms hs (lt_of_member lt hb)).mul_left _).congr (fun _ _ => rfl) (mul_one _)
/-- What a sum of bits reads of the public vectors. -/
def Fits (P : Plan) (p : ℕ) (v : Vec) : Prop := ((shown P p).ring = .Bit → Values .Bit (shown P p).count.val v) ∧
  (IsPicks (shown P p) → v.ns.length = (shown P p).count.val)
theorem sum_shared (F : FirmOk P) (hw : w < P.nodes.val.length) (hl : Local (node P w).op) (hU : ∀ U, (node P w).op ≠ .OfSet U)
    {x : ℕ → ℕ → Vec} {u : ℕ → Vec}
    (ha : ∀ a ∈ operands (node P w).op, ∃ v, Shared P (node P a).ring (node P a).count.val s S d (x · a) v)
    (hp : ∀ p ∈ coefficients (node P w).op, Fits P p (u p)) : ∃ v, Batch.Shares P .Bit (node P w).count.val s S d (fun j => linear (node P w) (x j) u) v := by
  have N := F.nodes w hw
  have hm := F.toFramed.degree
  have : Nonempty Vec := ⟨.none⟩
  choose! V hV using ha
  have bit {a} (m : a ∈ operands (node P w).op) (f : Feeds P w a) : Batch.Shares P .Bit (node P a).count.val s S d (x · a) (V a) :=
    to_shares (.inl rfl) (F.nodes a (f.1.trans hw)).2.1 (f.2.1 ▸ hV a m)
  have pub {p} (m : p ∈ coefficients (node P w).op) (i : IsShown P p .Bit (node P w).count.val) : (u p).Fills (deg P) 1 .Bit (node P w).count.val :=
    fills (.inl rfl) (i.2.2.1 ▸ (hp p m).1 i.2.1)
  obtain ⟨-, -, -, -, hn⟩ := N
  generalize ho : (node P w).op = op at hn hl hU hV hp bit pub
  cases op <;> simp only [linear, ho, Local] at hn hl ⊢
  case OfSet U => exact absurd rfl (hU U)
  case Xor a b => exact ⟨_, (hn.2.1.2 ▸ bit (by simp [operands]) hn.2.1.1).add hm (hn.2.2.2 ▸ bit (by simp [operands]) hn.2.2.1)⟩
  case Not a => exact ⟨_, (hn.2.2 ▸ bit (by simp [operands]) hn.2.1).add hm (.const hm (by simpa using fills_replicate _ _ true) ..)⟩
  case And a p => exact ⟨_, HonestLocal.times hm (hn.2.1.2 ▸ bit (by simp [operands]) hn.2.1.1) (pub (by simp [coefficients]) hn.2.2.1)⟩
  case Flip a p => exact ⟨_, (hn.2.1.2 ▸ bit (by simp [operands]) hn.2.1.1).add hm (.const hm (pub (by simp [coefficients]) hn.2.2.1) ..)⟩
  case Sum l one => exact ⟨_, HonestLocal.fold (u := V) hm l.val (fun a m => (hn.2.2 a m).2 ▸ bit (List.mem_map_of_mem m) (hn.2.2 a m).1)
    (.const hm (fills_replicate ..) ..)⟩
  case Concat l => exact ⟨_, hn.2.1 ▸ Lanes.flat l.val fun a m =>
    (Lanes.of (bit (List.mem_map_of_mem (f := fun a : Wire × Usize × Usize => a.1.val) m) (hn.2.2 a m).1)).run (hn.2.2 a m).2⟩
  case Zero => exact ⟨_, .zero hm (.inl rfl) ..⟩
  case Low a =>
    obtain ⟨-, lt, ⟨n, e⟩, ec, -⟩ := hn
    have := hV a.val (by simp [operands])
    rw [e, ec] at this
    have r := RingOk.bits (.inl (e ▸ (F.nodes _ (lt.trans hw)).1))
    exact low_bits F.terms r.1 r.2 this
  case Pick l p =>
    obtain ⟨-, -, -, pk, ec, -, fe, -⟩ := hn
    have all := Lanes.flat l.val fun a m => Lanes.of (bit (List.mem_map_of_mem m) (fe a m))
    have len : (u p.val).ns.length = (node P w).count.val := ec ▸ (hp _ (by simp [coefficients])).2 pk
    have pick {b} {z : List K} (q : ∀ a ∈ z, ∃ n < 2 ^ b, inE (deg P) n = a) : ∀ a ∈ (u p.val).ns.map (z.getD · 0), ∃ n < 2 ^ b, inE (deg P) n = a :=
      List.forall_mem_map.2 fun i _ => by
        by_cases c : i < z.length
        exacts [q _ (List.getD_eq_getElem _ _ c ▸ List.getElem_mem c), ⟨0, by positivity, by rw [List.getD_eq_default _ _ (not_lt.1 c)]; exact digits_zero _⟩]
    refine ⟨_, Lanes.make (v := (u p.val).ns.map ((l.val.flatMap fun a => (V a.val).ks).getD · 0)) ⟨by simpa using len, pick (bits all.1).2⟩
      (fun j hj => ⟨by simpa using len, pick (bits (all.2.1 j hj)).2⟩) fun i => ?_⟩
    by_cases c : i < (u p.val).ns.length
    · simpa [List.getD_eq_getElem?_getD, c, Vec.ks] using (all.2.2 (u p.val).ns[i]).1
    · simpa [List.getD_eq_getElem?_getD, c] using OnCurve.zero ..

end Refine.SeedEngineFirm.Honest.Gap
