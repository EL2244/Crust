import Refine.SeedEngineFirm.Proof.Honest.Round.Terms
/-! # Vectors that travel as points -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngineFirm.Proof hiding mem_members
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Vectors (Pointed)
variable {P : Plan} {ring : Batch.Ring} {m c : ℕ} {R : Type} [CommRing R]

/-- A lens on a ring of bundles. A point carries D lanes on the powers of z, and Val are the values of a lane. -/
structure Plane (P : Plan) (ring : Batch.Ring) (R : Type) [CommRing R] extends Lens P ring R where
  D : ℕ
  z : R
  Val : R → Prop
  basis : z ∈ S ∧ Val 0 ∧ D = if ring = .Bit ∨ ∃ n, ring = .Z n then deg P else 1
  told : ∀ c v, Wide.Told (deg P) ring c v → ∀ y ∈ val v, Val y
  laid : ∀ c v, ∀ i < c, (val (laid (deg P) ring c v)).getD i 0 = ∑ b ∈ range D, z ^ b * (val v).getD (b * c + i) 0
  joined : ∀ l, val (joined ring l) = l.flatMap val
  unlaid : ∀ c a n v (u : ℕ → R), (∀ i, Val (u i)) → (∀ i < c, (val v).getD i 0 = ∑ b ∈ range D, z ^ b * u (b * c + i)) → a + n ≤ D * c →
    unlaid (deg P) ring c a n v = wrap ((List.range' a n).map u)
  take : ∀ l : Load, l.ring = ring → Pointed (deg P) l → ∀ v, v.Has ring l.count → (∀ y ∈ val v, y ∈ S) →
    (putPoints (deg P) ring v).length = l.bytes ∧ takeBundle (deg P) l (putPoints (deg P) ring v) = some v
  row : ∀ l : Load, l.ring = ring → ∀ a x, ∀ y ∈ val (coverRow P l a x), y ∈ S
  word_add : ∀ c u w, u.Has ring c → w.Has (unitRing (classOf ring)) c →
    u.add (w.scale 1) = wrap (List.zipWith (· + ·) (val u) (val w)) ∧ (val w).length = c
  word_zero : ∀ c s U y, U < 2 ^ P.terms.n.val → combine (unitRing (classOf ring)) c (members U) (weightsAt P.terms U · s) y = .zero (unitRing (classOf ring)) c →
    ∀ i < c, ∑ j ∈ members U, ρ (weightsAt P.terms U j s) * (val (y j)).getD i 0 = 0
  word_in : ∀ aes k label U asks a j, k.terms = P.terms → askRing asks[a]! = unitRing (classOf ring) → ∀ y ∈ val (wordOf aes k label U asks a j), y ∈ S

theorem Lens.word_in (L : Lens P ring R) (rows : ∀ c x, ∀ y ∈ L.val (rowOf (deg P) ring c true x), y ∈ L.S) {aes k label U asks a j}
    (ht : k.terms = P.terms) (e : askRing asks[a]! = ring) : ∀ y ∈ L.val (wordOf aes k label U asks a j), y ∈ L.S := by
  simp only [wordOf, e, ht]
  refine L.in_of (L.comb_has ..) fun i hi => ?_
  rw [Lens.at', L.lane hi]
  refine sum_mem fun r _ => mul_mem ?_ (L.at_in (rows _ _) _)
  simp only [wordWeight, L.mul, L.prod, L.sub, L.inv, L.pow]
  obtain ⟨a, b, c⟩ := L.mem
  exact mul_mem (mul_mem (prod_mem fun _ _ => mul_mem (sub_mem (a _) (a _)) (c _ (sub_mem (a _) (a _))))
    (mul_mem (prod_mem fun _ _ => sub_mem (a _) (b _)) (prod_mem fun _ _ => sub_mem (a _) (a _)))) (pow_mem (a _) _)
theorem Lens.word_add (L : Lens P ring R) {u w : Vec} (a : u.Has ring c) (b : w.Has ring c) :
    u.add (w.scale 1) = L.wrap (List.zipWith (· + ·) (L.val u) (L.val w)) ∧ (L.val w).length = c := by
  refine ⟨?_, ((L.has ..).1 b).2⟩
  conv_lhs => rw [((L.has ..).1 a).1, ((L.has ..).1 b).1, L.scale, L.one, L.add]
  simp only [one_mul, List.map_id']
theorem lies_planes (hm : Degree m) (f : ℕ → Bool) : Lies m (∑ b ∈ range m, bitK (f b) * zeta m ^ b) :=
  .sum fun _ _ => (Lies.bit hm _).mul hm ((Lies.zeta hm).pow hm _)
theorem mem_two {n : ℕ} {l : List (Lam n)} {y} (h : y ∈ (Vec.two n l).ls n) : y ∈ l := Vec.ls_two l ▸ h
theorem split_at {i D c : ℕ} (h : i < D * c) : i % c < c ∧ i / c < D ∧ i / c * c + i % c = i :=
  have p : 0 < c := Nat.pos_of_ne_zero fun e => by simp [e] at h
  ⟨Nat.mod_lt _ p, (Nat.div_lt_iff_lt_mul p).2 h, Nat.div_add_mod' ..⟩
theorem take_lane {l : Load} {v : Vec} (hm : Degree m) (hp : Pointed m l) (f : Pair.Free l.ring) (e : l.ring = .Residue ∨ l.ring = .Short)
    (h : v.Has l.ring l.count) : (putPoints m l.ring v).length = l.bytes ∧ takeBundle m l (putPoints m l.ring v) = some v := by
  refine ⟨(Pair.points_read hm hp ⟨h, fun n c => absurd c ((free_ne f).2 n)⟩).1, ?_⟩
  have := (Pair.told_of_has (m := m) f h).reads hm
  unfold takeBundle
  rcases e with e | e <;> rw [e] at this ⊢ <;> exact this

section
variable (h : Valid P.terms)
def planeK : Plane P .Bit K where
  toLens := lensK h (.inr rfl)
  D := deg P
  z := zeta (deg P)
  Val y := ∃ b, y = bitK b
  basis := ⟨Lies.zeta (degree_of h).1, ⟨false, bitK_false.symm⟩, by simp⟩
  told _ _ t y hy := plane_one.1 ((told_bit t).lanes y hy)
  laid _ _ _ hi := Bridge.getD_range _ hi
  joined _ := rfl
  unlaid c a n v u hu hv le := congrArg Vec.k (List.map_congr_left fun i hi => by
    obtain ⟨a1, a2, a3⟩ := split_at (show i < deg P * c by have := List.mem_range'_1.1 hi; omega)
    rw [show v.ks.getD (i % c) 0 = _ from hv _ a1, Bundles.coords_bits (m := deg P) (degree_of h).1 (fun _ => hu _) a2, a3])
  take l e hp v a b := by
    have hm : Degree (deg P) := (degree_of h).1
    obtain ⟨r1, r2⟩ := Pair.points_read hm hp (v := v) ⟨e ▸ a, fun n c => by rw [e] at c; cases c⟩
    rw [e] at r1 r2
    refine ⟨r1, ?_⟩
    unfold takeBundle unpackBits at r2 ⊢
    rw [e] at r2 ⊢
    dsimp only at r2 ⊢
    split at r2
    swap
    · cases r2
    rw [if_pos ‹_›, Option.map_some, a.1]
    refine congrArg (fun x => some (Vec.k x)) (list_ext (by simp) a.2 fun i hi => ?_)
    obtain ⟨n, hn, en⟩ := Bundles.lies_getD (m := deg P) b i
    rw [Bridge.getD_range _ hi, show v.ks.getD i 0 = _ from en.symm, inE, digits_eq _ hn]
    refine sum_congr rfl fun d hd => congrArg (· * _) (congrArg Nat.cast ?_)
    have hd := mem_range.1 hd
    have grid := Vectors.grid_eq (deg P) l.count fun d i => ((coords (deg P) (v.ks.getD i 0)).testBit d).toNat
    have lt : d * l.count + i < deg P * l.count := by
      calc _ < (d + 1) * l.count := by rw [Nat.succ_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hd
    rw [show putPoints (deg P) .Bit (.k v.ks) = pack 1 _ from congrArg (pack 1) (Eq.trans (List.flatMap_congr fun d _ => by
      conv_lhs => rw [Vec.ks, Wide.own_range a.2, List.map_map]
      rfl) grid), Bundles.pack_bit (fun x hx => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact Bool.toNat_lt _) (by simpa using lt)]
    simp only [List.getElem_map, List.getElem_range]
    rw [Nat.mul_comm d, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero,
      show v.ks.getD i 0 = _ from en.symm, coords_inE hm hn]
  row l e a x y hy := by
    simp only [coverRow, e] at hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact lies_planes (degree_of h).1 _
  word_add _ _ _ := (lensK h (.inr rfl)).word_add
  word_zero _ _ _ _ _ z _ := (lensK h (.inr rfl)).vanish z
  word_in _ _ _ _ _ _ _ := (lensK h (.inr rfl)).word_in fun _ _ y hy => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact lies_planes (degree_of h).1 _
def planeQ : Plane P .Residue Fq where
  toLens := lensQ h
  D := 1
  z := 1
  Val _ := True
  basis := ⟨trivial, trivial, by simp⟩
  told _ _ _ _ _ := trivial
  laid _ _ _ _ := by simp; rfl
  joined _ := rfl
  unlaid c a n v u _ hv le := congrArg Vec.q (List.map_congr_left fun i hi =>
    (hv i (by have := List.mem_range'_1.1 hi; omega)).trans (by simp))
  take l e hp v a _ := e ▸ take_lane (degree_of h).1 hp (.inl e) (.inl e) (e ▸ a)
  row _ _ _ _ _ _ := trivial
  word_add _ _ _ := (lensQ h).word_add
  word_zero _ _ _ _ _ z _ := (lensQ h).vanish z
  word_in _ _ _ _ _ _ _ _ _ _ _ := trivial
def planeS : Plane P .Short Fs where
  toLens := lensS h
  D := 1
  z := 1
  Val _ := True
  basis := ⟨trivial, trivial, by simp⟩
  told _ _ _ _ _ := trivial
  laid _ _ _ _ := by simp; rfl
  joined _ := rfl
  unlaid c a n v u _ hv le := congrArg Vec.ten (List.map_congr_left fun i hi =>
    (hv i (by have := List.mem_range'_1.1 hi; omega)).trans (by simp))
  take l e hp v a _ := e ▸ take_lane (degree_of h).1 hp (.inr (.inr (.inr (.inl (.inl e))))) (.inr e) (e ▸ a)
  row _ _ _ _ _ _ := trivial
  word_add _ _ _ := (lensS h).word_add
  word_zero _ _ _ _ _ z _ := (lensS h).vanish z
  word_in _ _ _ _ _ _ _ _ _ _ _ := trivial
def planeZ {n N : Usize} (p : 1 ≤ n.val) (le : n.val ≤ N.val) (top : N.val ≤ 32) (eN : unitRing (classOf (.Z n)) = .Z N) : Plane P (.Z n) (Lam n.val) where
  toLens := lensZ h p (.inl rfl)
  D := deg P
  z := zetaL (deg P) n.val
  Val y := ∃ a : ℕ, y = a
  basis := ⟨⟨_, embedL_gen (degree_of h).1 p⟩, ⟨0, Nat.cast_zero.symm⟩, by simp⟩
  told _ _ t y hy := by
    obtain ⟨l, -, rfl⟩ := told_z t
    rw [Codes.numbersOf_eq] at hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 (mem_two hy)
    exact ⟨a, rfl⟩
  laid _ _ i hi := (congrArg (List.getD · i 0) (Vec.ls_two _)).trans (Bridge.getD_range _ hi)
  joined _ := Vec.ls_two _
  unlaid c a k v u hu hv le := by
    choose f hf using hu
    rw [SeedEngineFirm.unlaid, Codes.numbersOf_eq, List.map_map]
    refine congrArg (Vec.two n.val) (List.map_congr_left fun i hi => ?_)
    obtain ⟨a1, a2, a3⟩ := split_at (show i < deg P * c by have := List.mem_range'_1.1 hi; omega)
    rw [Function.comp, show (v.ls n.val).getD (i % c) 0 = along (zetaL (deg P) n.val) (deg P) fun b => f (b * c + i % c) from
      (hv _ a1).trans (sum_congr rfl fun b _ => by rw [hf, mul_comm]), coordsZ_along (m := deg P) (degree_of h).1 p _ a2, a3, cast_mod_pow (two_pow_L le_rfl), hf]
  take l e hp v a b := by
    have hm : Degree (deg P) := (degree_of h).1
    have img : ∀ y ∈ v.ls n.val, Wide.Img (deg P) n.val y := fun y hy => (Wide.img_iff hm p).2 (b y hy)
    have := (Pair.points_read hm hp (v := v) ⟨e ▸ a, fun k c => by rw [e] at c; cases c; exact img⟩).1
    rw [e] at this
    refine ⟨this, ?_⟩
    obtain ⟨r1, r2⟩ := Wide.planes_back hm p (c := l.count) (y := ((v.ls n.val).getD · 0)) fun i _ =>
      (Wide.img_iff hm p).2 (Pair.getD_in _ b i)
    rw [← Wide.own_range a.2] at r1 r2
    unfold takeBundle
    rw [e]
    unfold unpack at r1 ⊢
    split at r1
    swap
    · cases r1
    rw [show putPoints (deg P) (.Z n) v = ringPlanes (deg P) n.val (v.ls n.val) from rfl]
    dsimp only
    rw [if_pos ‹_›, Option.map_some]
    exact congrArg some ((congrArg (Vec.two n.val) ((List.map_congr_left fun i hi => r2 i (List.mem_range.1 hi)).trans
      (Wide.own_range a.2).symm)).trans a.1.symm)
  row l e a x y hy := by
    simp only [coverRow, e] at hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (mem_two hy)
    exact (Wide.img_iff (degree_of h).1 p).1 ⟨_, rfl⟩
  word_add c u w a b := by
    rw [eN] at b
    rw [a.1, b.1]
    refine ⟨?_, (List.length_map _).trans b.2⟩
    generalize u.ls n.val = x, w.ls N.val = y
    show Vec.two n.val (List.zipWith (· + ·) x ((y.map (1 * ·)).map (readAt (genL n.val)))) =
      .two n.val (List.zipWith (· + ·) (x.map (readAt (genL n.val))) (y.map (readAt (genL n.val))))
    simp only [one_mul, List.map_id', map_readAt_self]
  word_zero c s U y hU z i hi := by
    have dn := degree_of h
    have := congrArg (down le) ((lensZ h (p.trans le) (.inl rfl)).vanish (eN ▸ z) hi)
    rw [map_sum, map_zero] at this
    refine (sum_congr rfl fun j hj => ?_).trans this
    rw [map_mul]
    congr 1
    · show weightZ .. = down le (weightZ ..)
      rw [weightZ, weightZ, Gather.weight_down dn.1 p le (h := P.terms.n.val) (by have := h.2.2.2.2.1; omega) hU (lt_of_member hU hj),
        Gather.slot_down dn.1 p le]
    · show ((y j).ls n.val).getD i 0 = down le (((y j).ls N.val).getD i 0)
      rw [← getD_map0 _ (map_zero (down le))]
      cases y j <;> simp only [Vec.ls, List.map_map, Function.comp_def, down_readAt, List.map_nil]
  word_in aes k label U asks a j ht e y hy := by
    have hm : Degree (deg P) := (degree_of h).1
    rw [eN] at e
    have all := (lensZ h (p.trans le) (.inl rfl)).word_in (aes := aes) (label := label) (U := U) (j := j) (fun _ _ y hy => by
      obtain ⟨_, hu, rfl⟩ := List.mem_map.1 hy
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
      exact (Wide.img_iff hm (p.trans le)).1 ⟨_, readAt_point hm (p.trans le) top ..⟩) ht e
    have has : (wordOf aes k label U asks a j).Has (.Z N) asks[a]!.count.val := by simp only [wordOf, e]; exact Pair.combine_has ..
    rw [has.1] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    obtain ⟨f, rfl⟩ := (Wide.img_iff hm (p.trans le)).2 (all u hu)
    exact (Wide.img_iff hm p).1 ⟨f, readAt_point hm p le ..⟩
end
theorem exists_plane (h : Valid P.terms) (hr : LaneRing ring ∨ ∃ n, ring = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 32) :
    ∃ (R : Type) (_ : CommRing R), Nonempty (Plane P ring R) := by
  rcases hr with (rfl | rfl | rfl) | ⟨n, rfl, p, le⟩
  exacts [⟨_, _, ⟨planeK h⟩⟩, ⟨_, _, ⟨planeQ h⟩⟩, ⟨_, _, ⟨planeS h⟩⟩, ⟨_, _, ⟨planeZ (N := 32#usize) h p le le_rfl rfl⟩⟩]

end Refine.SeedEngineFirm.Honest.Round
