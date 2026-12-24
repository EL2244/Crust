import Refine.SeedEngineFirm.Proof.Honest.Round.Masks
import Refine.SeedEngine.Proof.Honest.Terms
/-! # Terms add up to the value, and whole words to zero -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngineFirm.Proof hiding mem_members
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Refine.SeedEngineFirm.Honest.Pair (Placed Free told_of_has told_numbers)
variable {P : Plan} {ring : Batch.Ring} {m c s U d p r : ℕ} {y : ℕ → Vec} {v e : Vec} {R : Type} [CommRing R]

theorem free_ne (h : Free ring) : ring ≠ .Bit ∧ ∀ n, ring ≠ .Z n := by
  rcases h with rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, -⟩ <;> exact ⟨nofun, nofun⟩
theorem placed_ok (h : Placed ring) : RingOk ring := by
  rcases h with (rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, a, b⟩) | rfl | ⟨n, rfl, a, b⟩
  exacts [okQ, okK, okF, okS, okP26, okL a b, okBit, okZ a b]
theorem told_z {n : Usize} (h : Wide.Told m (.Z n) c v) : ∃ l : List ℕ, l.length = c ∧ v = numbersOf n.val l := by
  rcases h with ⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩
  exacts [by simp [PlainRing] at a, a, by simp [ShortRing] at a]
theorem told_bit (h : Wide.Told m .Bit c v) : v.Fills m 1 .Bit c := by
  rcases h with ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩
  exacts [a, by simp [WideRing] at a, by simp [ShortRing] at a]
theorem Lens.points_have (L : Lens P ring R) (nz : ∀ n, ring ≠ .Z n) (hc : 0 < c) (a : Shared P ring c s U d y v) {j} (hj : j ∈ members U) :
    (y j).Has ring c :=
  have len := ((L.shared _ _ _ _ _ _ a).1 j hj).1
  (L.has ..).2 ⟨L.own nz _ (a.2.1 j hj) (List.ne_nil_of_length_pos (len ▸ hc)), len⟩
/-- The term of a place from weighted points. -/
def cut (m : ℕ) : Batch.Ring → Vec → Vec
  | .Bit, y => y.low m
  | ring, y => y.first m ring
theorem cut_eq : (if ring = .Bit then v.low m else v.first m ring) = cut m ring v := by cases ring <;> simp [cut]
theorem term_sum (h : Valid P.terms) (hr : Placed ring) (hc : 0 < c) (hU : U < 2 ^ P.terms.n.val) (a : Shared P ring c s U d y v) (hd : d < #(members U)) :
    let T (j : ℕ) := cut (deg P) ring ((y j).scale (weightsAt P.terms U j s))
    (∀ j ∈ members U, Wide.Told (deg P) ring c (T j)) ∧ (listed U).foldl (fun s j => Vec.add s (T j)) (.zero ring c) = v := by
  intro T
  have hm : Degree (deg P) := (degree_of h).1
  have tv := Values.told (m := deg P) a.1 (placed_ok hr)
  have close {R : Type} [CommRing R] (L : Lens P ring R) (t : ∀ j ∈ members U, Wide.Told (deg P) ring c (T j))
      (e : ∀ i < c, ∑ j ∈ members U, L.at' (T j) i = L.at' v i) :
      (∀ j ∈ members U, Wide.Told (deg P) ring c (T j)) ∧ (listed U).foldl (fun s j => Vec.add s (T j)) (.zero ring c) = v :=
    have := L.total fun j hj => (t j hj).has hm
    ⟨t, L.ext this.1 (tv.has hm) fun i hi => (this.2 i).trans (e i hi)⟩
  rcases hr with f | rfl | ⟨n, rfl, p, top⟩
  · obtain ⟨R, _, ⟨L⟩⟩ := exists_lens (P := P) h (.inl f)
    have has := fun j => L.points_have (j := j) (free_ne f).2 hc a
    have eT (j) : T j = (y j).scale (weightsAt P.terms U j s) := by
      rcases f with rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, -⟩ <;> rfl
    refine close L (fun j hj => eT j ▸ told_of_has f ((has j hj).scale _)) fun i hi => ?_
    exact (sum_congr rfl fun j hj => by rw [eT, L.at_scale (has j hj)]).trans (L.interp hU ((L.shared _ _ _ _ _ _ a).2 i hi) hd)
  · let L := lensK (P := P) h (.inr rfl)
    have has := fun j => L.points_have (j := j) nofun hc a
    have lies (j) (hj : j ∈ members U) (i) : Lies (deg P) (L.ρ (weightsAt P.terms U j s) * L.at' (y j) i) :=
      mul_mem (L.weight_in U j s) (L.at_in ((L.shared _ _ _ _ _ _ a).1 j hj).2 i)
    refine close L (fun j hj => .inl ⟨.inl rfl, ((List.length_map _).trans ((has j hj).scale _).2), .inr ⟨rfl, fun u hu => ?_⟩⟩) fun i hi => ?_
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
      exact plane_one.2 ⟨_, rfl⟩
    · obtain ⟨b, eb⟩ := lane_bit (told_bit tv) i
      have := congrArg (fun u => bitK (pr (deg P) u)) (L.interp hU ((L.shared _ _ _ _ _ _ a).2 i hi) hd)
      simp only [pr_sum hm fun j hj => lies j hj i] at this
      refine Eq.trans (sum_congr rfl fun j hj => ?_) (this.trans (by rw [show (L.val v).getD i 0 = _ from eb, pr_bit hm]; exact eb.symm))
      rw [← L.at_scale (has j hj)]
      exact getD_map0 (fun u => bitK (pr (deg P) u)) (by rw [pr_zero hm]; exact bitK_false) _ i
  · let L := lensZ (P := P) h p (.inl rfl)
    have sh := L.shared _ _ _ _ _ _ a
    have dn := degree_of h
    have ls (j) (hj : j ∈ members U) : ((y j).scale (weightsAt P.terms U j s)).ls n.val = (L.val (y j)).map (L.ρ (weightsAt P.terms U j s) * ·) := by
      have b := (a.2.1 j hj).1
      revert b
      rcases y j with _ | _ | _ | _ | ⟨w, l⟩ | _ <;> intro b <;> first | exact b.elim | skip
      replace b : n.val ≤ w := b
      have dz : down b (weightZ P.terms w U j s) = weightZ P.terms n.val U j s := by
        rw [weightZ, Gather.weight_down dn.1 p b (h := P.terms.n.val) (by have := h.2.2.2.2.1; omega) hU (lt_of_member hU hj),
          Gather.slot_down dn.1 p b, weightZ]
      show _ = ((Vec.two w l).ls n.val).map (weightZ P.terms n.val U j s * ·)
      simp only [Vec.scale, Vec.ls, List.map_map, Function.comp_def, ← down_eq b, map_mul, weightsAt, dz]
    have img (j) (hj : j ∈ members U) (i) : Wide.Img (deg P) n.val (L.ρ (weightsAt P.terms U j s) * L.at' (y j) i) :=
      (Wide.img_iff hm p).2 (mul_mem (L.weight_in U j s) (L.at_in (sh.1 j hj).2 i))
    refine close L (fun j hj => told_numbers p top (by rw [List.length_map, ls j hj, List.length_map, (sh.1 j hj).1])) fun i hi => ?_
    obtain ⟨l, ll, rfl⟩ := told_z tv
    have := congrArg (fun u => (prZ (deg P) n.val u : Lam n.val)) (L.interp hU (sh.2 i hi) hd)
    simp only [Wide.pr_sum hm p _ fun j hj => img j hj i] at this
    have val (l : List ℕ) : L.at' (numbersOf n.val l) i = (l.getD i 0 : ℕ) := by
      show ((numbersOf n.val l).ls n.val).getD i 0 = _
      rw [Codes.numbersOf_eq, Vec.ls_two, getD_map0 _ Nat.cast_zero]
    refine Eq.trans (sum_congr rfl fun j hj => ?_) (this.trans ?_)
    · have z : prZ (deg P) n.val 0 = 0 := by simpa using prZ_cast hm p 0
      rw [show T j = numbersOf n.val _ from rfl, val, ls j hj, getD_map0 _ z, getD_map0 _ (mul_zero _)]
    · rw [show (L.val _).getD i 0 = _ from val l, val, prZ_cast hm p, cast_mod_pow (two_pow_L le_rfl)]

/-! ## The parts of a place -/
theorem worth_told {z} (h : FirmOk P) (hp : p < P.steps.val.length) (w : Worth P z p e) : Wide.Told (deg P) (step P p).ring (step P p).count.val e := by
  have ok := (h.toFramed.sized hp).ring
  have hm := h.toFramed.degree
  unfold Worth at w
  dsimp only at w
  split at w
  · obtain ⟨v, V, a, b, rfl⟩ := w
    exact List.foldlRecOn _ _ (Values.told a.1 ok) fun _ t u hu => t.add hm (Values.told (b u hu).1 ok)
  · exact w.2 ▸ (Wide.fold_add hm (.zero ok) fun j hj => Values.told (w.1 j (listed_toFinset _ ▸ List.mem_toFinset.2 hj)) ok).1
theorem card_pos' (h : Framed P) (hp : p < P.steps.val.length) : 0 < #(members (step P p).senders.val) := by
  obtain ⟨i, hi, -⟩ := Nat.exists_most_significant_bit (h.steps p hp).2.2.2.2.2.1
  have := h.n_le
  refine card_pos.2 ⟨i, mem_members.2 ⟨?_, hi⟩⟩
  have := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit hi).trans_lt (senders_lt h hp))
  omega
theorem sum_list {ι : Type} (I : Finset ℕ) (l : List ι) (f : ℕ → ι → R) : ∑ j ∈ I, (l.map (f j)).sum = (l.map fun a => ∑ j ∈ I, f j a).sum := by
  induction l <;> simp [sum_add_distrib, *]
theorem worth_parts {z : ℕ → Member} (h : FirmOk P) (hp : p < P.steps.val.length) (pk : (step P p).packed = none)
    (ready : ∀ j ∈ members (step P p).senders.val, (z j).plan = P ∧ (z j).me = j) (w : Worth P z p e) :
    (∀ j ∈ members (step P p).senders.val, Wide.Told (deg P) (step P p).ring (step P p).count.val ((z j).part p)) ∧ partSum P (z · |>.toParty) p = e := by
  have ok := h.toFramed.sized hp
  have hm := h.toFramed.degree
  unfold Worth at w
  dsimp only at w
  split at w
  swap
  · exact ⟨fun j hj => Values.told (w.1 j hj) ok.ring, w.2.symm⟩
  rename_i kind
  obtain ⟨v, V, a, b, rfl⟩ := w
  have hd : decoded P (step P p) < #(members (step P p).senders.val) := by
    have := card_pos' h.toFramed hp
    rw [decoded, pk, if_neg (by simp)]
    omega
  have one := fun {s y v} (a : Shared P _ _ s _ _ y v) => term_sum h.terms (Pair.placed h hp) ok.pos (senders_lt h.toFramed hp) a hd
  obtain ⟨R, _, ⟨L⟩⟩ := exists_lens (P := P) h.terms (Pair.placed h hp)
  let T (s : ℕ) (y : Vec) (j : ℕ) := cut (deg P) (step P p).ring (y.scale (weightsAt P.terms (step P p).senders.val j s))
  have part (j) (hj : j ∈ members (step P p).senders.val) : (z j).part p = (step P p).parts.val.foldl
      (fun v a => Vec.add v (T (node P a.val).slot.val ((z j).mem.points a.val) j))
      (T (step P p).slot.val (masked (z j).mem.points (step P p) ((z j).mem.handed p)) j) := by
    have fur : ∀ a ∈ (step P p).parts.val, further P (z j).mem.points (step P p) j a.val = T (node P a.val).slot.val ((z j).mem.points a.val) j :=
      fun a ha => by
        rcases ((h.steps p hp).2.2.2.2.2.2.2.2.2.2.1.2 a ha).2.2.2.1 with e | e | e <;> simp only [further, T, show (step P p).ring = _ from e, reduceCtorEq, if_true, if_false] <;> rfl
    unfold Party.part
    rw [(ready j hj).1, (ready j hj).2]
    rcases kind with c | c <;> simp only [c, term, cut_eq] <;> exact List.foldl_ext _ _ _ fun v a ha => by rw [fur a ha]
  have each (j) (hj : j ∈ members (step P p).senders.val) := L.fold (l := (step P p).parts.val) (((one a).1 j hj).has hm)
    fun u hu => ((one (b u hu)).1 j hj).has hm
  have told (j) (hj : j ∈ members (step P p).senders.val) : Wide.Told (deg P) (step P p).ring (step P p).count.val ((z j).part p) :=
    part j hj ▸ List.foldlRecOn _ _ ((one a).1 j hj) fun _ t u hu => t.add hm ((one (b u hu)).1 j hj)
  have all := L.total fun j hj => (told j hj).has hm
  have val := L.fold (l := (step P p).parts.val) ((Values.told (m := deg P) a.1 ok.ring).has hm)
    fun u hu => (Values.told (m := deg P) (b u hu).1 ok.ring).has hm
  have lane {s y v} (a : Shared P (step P p).ring (step P p).count.val s (step P p).senders.val (decoded P (step P p)) y v) (i) :
      L.at' v i = ∑ j ∈ members (step P p).senders.val, L.at' (T s (y j) j) i := by
    rw [← (one a).2]; exact (L.total fun j hj => ((one a).1 j hj).has hm).2 i
  refine ⟨told, L.ext all.1 val.1 fun i _ => ?_⟩
  refine (all.2 i).trans ((sum_congr rfl fun j hj => by rw [part j hj, (each j hj).2]).trans ?_)
  rw [val.2, sum_add_distrib, ← lane a, sum_list, List.map_congr_left fun u hu => (lane (b u hu) i).symm]

/-! ## Whole words -/
theorem joined_zero {U : Finset ℕ} {w : ℕ → R} {n : ℕ} {g : ℕ → R} {y : ℕ → ℕ → R} (h : ∀ a < n, ∑ j ∈ U, w j * y j a = 0) :
    ∑ j ∈ U, w j * ∑ a ∈ range n, g a * y j a = 0 := by
  simp only [mul_sum, mul_left_comm (w _)]
  rw [sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a (mem_range.1 ha), mul_zero]
theorem Lens.vanish (L : Lens P ring R) {I : Finset ℕ} {w} (h : combine ring c I w y = .zero ring c) {i} (hi : i < c) :
    ∑ j ∈ I, L.ρ (w j) * L.at' (y j) i = 0 := by rw [← L.lane hi, h, L.lane_zero]
theorem vanish32 {t : keys.Terms} (z : combine (.Z 32#usize) c (members U) (weightsAt t U · s) y = .zero (.Z 32#usize) c) {i} (hi : i < c) :
    ∑ j ∈ members U, weightZ t 32 U j s * ((y j).ls 32).getD i 0 = 0 := by
  have z : (List.range c).map (fun a => ∑ j ∈ members U, weightZ t 32 U j s * ((y j).ls 32).getD a 0) = List.replicate c 0 :=
    (map_readAt_self _).symm.trans ((congrArg (Vec.ls 32) z).trans (map_readAt_self _))
  exact List.eq_of_mem_replicate (z ▸ List.mem_map_of_mem (List.mem_range.2 hi))
theorem chunk {p n i a : ℕ} [NeZero p] (ι : ZMod p →+* R) (l : List (ZMod p)) (ha : a < n) :
    ((((l.map ZMod.val).drop (n * i)).take n).getD a 0 : ℕ) = ι (l.getD (n * i + a) 0) := by
  rw [← map_natCast ι, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ha, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    getD_map0 _ ZMod.val_zero, ZMod.natCast_zmod_val]
theorem whole_zero (h : Valid P.terms) (hr : Free ring) (h32 : ∀ n, ring = .L n → n.val ≤ 32) (hU : U < 2 ^ P.terms.n.val)
    (hy : ∀ j ∈ members U, (y j).Has (unitRing (classOf ring)) (wordCount (deg P) ring c))
    (z : combine (unitRing (classOf ring)) (wordCount (deg P) ring c) (members U) (weightsAt P.terms U · 0) y =
      .zero (unitRing (classOf ring)) (wordCount (deg P) ring c)) :
    let W (j : ℕ) := (narrowed ring (wholeOf (deg P) ring c (y j))).scale (weightsAt P.terms U j 0)
    (∀ j ∈ members U, (W j).Has ring c) ∧ (listed U).foldl (fun s j => Vec.add s (W j)) (.zero ring c) = .zero ring c := by
  intro W
  have dn := degree_of h
  have close {R : Type} [CommRing R] (L : Lens P ring R) (t : ∀ j ∈ members U, (narrowed ring (wholeOf (deg P) ring c (y j))).Has ring c)
      (e : ∀ i < c, ∑ j ∈ members U, L.ρ (weightsAt P.terms U j 0) * L.at' (narrowed ring (wholeOf (deg P) ring c (y j))) i = 0) :
      (∀ j ∈ members U, (W j).Has ring c) ∧ (listed U).foldl (fun s j => Vec.add s (W j)) (.zero ring c) = .zero ring c :=
    have := L.total (f := W) fun j hj => (t j hj).scale _
    ⟨fun j hj => (t j hj).scale _, L.ext this.1 (Vec.has_zero ..) fun i hi => by
      rw [this.2, Lens.at', L.lane_zero, ← e i hi]; exact sum_congr rfl fun j hj => L.at_scale (t j hj) ..⟩
  have room {i a : ℕ} (hi : i < c) (ha : a < 256 / deg P) : 256 / deg P * i + a < c * 256 / deg P := by
    rw [Nat.mul_div_assoc _ (show deg P ∣ 256 by rcases dn.1 with e | e | e <;> rw [deg, e] <;> decide)]
    calc _ < 256 / deg P * (i + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi
  rcases hr with rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, p, -⟩
  · exact close (lensQ h) hy fun i hi => (lensQ h).vanish z hi
  · refine close (lensK h (.inl rfl)) (fun j _ => ⟨rfl, by simp [narrowed, wholeOf, Vec.ks]⟩) fun i hi => ?_
    refine Eq.trans (sum_congr rfl fun j _ => congrArg _ (Bridge.getD_range _ hi))
      (joined_zero (g := (gen ^ ·)) fun a ha => (lensK h (.inr rfl)).vanish z (room hi ha))
  · refine close (lensF h) (fun j _ => ⟨rfl, by simp [narrowed, wholeOf, wholeF, Vec.fs]⟩) fun i hi => ?_
    refine Eq.trans (sum_congr rfl fun j hj => congrArg _ ((Bridge.getD_range _ hi).trans ?_)) (joined_zero (n := 11) (g := (genF ^ ·))
      (y := fun j a => toF ((y j).qs.getD (11 * i + a) 0)) fun a ha => ?_)
    · have len : (y j).qs.length = 11 * c := (hy j hj).2
      rw [Rings.fOf_eq, List.length_take, List.length_drop, List.length_map, len, min_eq_left (by omega)]
      exact sum_congr rfl fun a ha => by rw [chunk toF _ (mem_range.1 ha), mul_comm]
    · have := congrArg toF ((lensQ h).vanish z (show 11 * i + a < 11 * c by omega))
      simp only [map_sum, map_mul, map_zero] at this
      exact this
  · exact close (lensS h) hy fun i hi => (lensS h).vanish z hi
  · refine close (lensP h) (fun j _ => ⟨rfl, by simp [narrowed, wholeOf, pList, Vec.ts]⟩) fun i hi => ?_
    refine Eq.trans (sum_congr rfl fun j hj => congrArg _ ((Bridge.getD_range _ hi).trans ?_)) (joined_zero (n := 26) (g := (genP ^ ·))
      (y := fun j a => Later.toT ((y j).ss.getD (26 * i + a) 0)) fun a ha => ?_)
    · have len : (y j).ss.length = 26 * c := (hy j hj).2
      rw [pOf_eq, List.length_take, List.length_drop, List.length_map, len, min_eq_left (by omega)]
      exact sum_congr rfl fun a ha => by
        rw [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, mul_comm]; exact congrArg _ (chunk Later.toT _ (mem_range.1 ha))
    · have := congrArg Later.toT ((lensS h).vanish z (show 26 * i + a < 26 * c by omega))
      simp only [map_sum, map_mul, map_zero] at this
      exact this
  · have le : n.val ≤ 32 := h32 n rfl
    refine close (lensZ h p (.inr rfl)) (fun j _ => two_has _ (by simp [wholeOf, Vec.ls])) fun i hi => ?_
    have := congrArg (down le) (joined_zero (g := (genL 32 ^ ·)) fun a ha => vanish32 z (room hi ha))
    rw [map_sum, map_zero] at this
    refine (sum_congr rfl fun j hj => ?_).trans this
    rw [map_mul]
    congr 1
    · show weightZ .. = _
      rw [weightZ, weightZ, Gather.weight_down dn.1 p le (h := P.terms.n.val) (by have := h.2.2.2.2.1; omega) hU (lt_of_member hU hj),
        Gather.slot_down dn.1 p le]
    · show (Vec.ls n.val (.two n.val ((Vec.two 32 _).ls n.val))).getD i 0 = _
      rw [Vec.ls_two, Vec.ls, List.map_map, Bridge.getD_range _ hi, down_eq]
      rfl

end Refine.SeedEngineFirm.Honest.Round
