import Refine.Pingo.Statement.Relation
import Refine.Pingo.Proof.Seeds
/-! # Keys and blinds under a view -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

/-- The factor of set i toward the keeper at place p. -/
def keyFactor (s : seeds.Seeds) (p i : ℕ) : ℤ := if (setOf s i).testBit p then 0 else weightOf s i
theorem keyFactor_le (s p i) : |keyFactor s p i| ≤ |weightOf s i| := by unfold keyFactor; split <;> simp
/-- W holds, in the five limbs of each key k, the sum of the pieces times the factors c k. -/
def Keyed (W : ℕ → ℤ) (bs : List seeds.Batch) (B : ℕ → ℤ) (c : ℕ → ℕ → ℤ) (st : ℕ → Masks.Stream) (n : ℕ) : Prop :=
  (∀ a, |W a| ≤ 2 ^ 63 * across bs B) ∧ ∀ k < n, five W (5 * k) = across bs fun i => c k i * Masks.number (st i) (256 * k) 255
theorem Keyed.nil {W B c st n} (h : ∀ a, W a = 0) : Keyed W [] B c st n :=
  ⟨fun a => by simp [h, across], fun k _ => by simp only [five, h, across, List.map_nil, List.sum_nil, zero_mul, sum_const_zero]⟩
theorem Keyed.snoc {W W' bs B c st n} {b : seeds.Batch} (h : Keyed W bs B c st n) (L : ℕ → ℕ → ℤ) (hL : ∀ l a, |L l a| ≤ 2 ^ 63)
    (hc : ∀ l < 4, ∀ k < n, five (L l) (5 * k) = Masks.number (st (idx b l)) (256 * k) 255) (hb : ∀ l < 4, 0 ≤ -live b l)
    (hB : ∀ k i, |c k i| ≤ B i)
    (hW : ∀ a, W' a = W a + if a < 5 * n then ∑ l ∈ range 4, -live b l * c (a / 5) (idx b l) * L l a else 0) :
    Keyed W' (bs ++ [b]) B c st n := by
  refine ⟨fun a => ?_, fun k hk => ?_⟩
  · have pos : ∀ l ∈ range 4, 0 ≤ -live b l * B (idx b l) := fun l hl =>
      mul_nonneg (hb l (mem_range.1 hl)) ((abs_nonneg _).trans (hB 0 _))
    have : |∑ l ∈ range 4, -live b l * c (a / 5) (idx b l) * L l a| ≤ 2 ^ 63 * ∑ l ∈ range 4, -live b l * B (idx b l) := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hb l (mem_range.1 hl)), mul_comm]
      exact mul_le_mul (hL l a) (mul_le_mul_of_nonneg_left (hB _ _) (hb l (mem_range.1 hl)))
        (mul_nonneg (hb l (mem_range.1 hl)) (abs_nonneg _)) (by norm_num)
    have h0 := sum_nonneg pos
    rw [hW, across_snoc, mul_add]
    refine (abs_add_le _ _).trans (add_le_add (h.1 a) ?_)
    split_ifs
    · exact this
    · rw [abs_zero]; positivity
  · rw [five_add (c := fun l => -live b l * c k (idx b l)) (W := W) (L := L) fun i hi => by
      rw [hW, if_pos (by omega), show (5 * k + i) / 5 = k by omega], across_snoc, h.2 k hk]
    exact congrArg _ (sum_congr rfl fun l hl => by rw [hc l (mem_range.1 hl) k hk, mul_assoc])

/-- One batch: the keys are weighed, and the own key is also added. -/
theorem keys_inner (s : seeds.Seeds) (x : Slice Usize) (hx : ∀ k ∈ x.val, k.val < 32) (hl : x.length ≤ 17) (bs : alloc.vec.Vec seeds.Batch)
    (b : Usize) (hb : b.val < bs.length) (fb : Fine s bs.val[b.val]) (z : seeds.Sums) (h1 : z.weighed.length = 5 * x.length)
    (h2 : z.plain.length = 5 * x.length) (h3 : z.limbs.length = 5 * x.length)
    (w1 : ∀ a, |sumAt z.weighed.val a| + 2 ^ 63 * ∑ l ∈ range 4, |wt bs.val[b.val] l| < 2 ^ 127) (w2 : ∀ a, |sumAt z.plain.val a| < 2 ^ 126) :
    seeds.Seeds.locks_loop0_loop0 ⟨0#usize, x.len⟩ s x bs z b ⦃ s' r => s' = s ∧ r.limbs = z.limbs ∧ r.weighed.length = z.weighed.length ∧
      r.plain.length = z.plain.length ∧ (∀ a, sumAt r.weighed.val a = sumAt z.weighed.val a + if a < 5 * x.length then
        ∑ l ∈ range 4, -live bs.val[b.val] l * keyFactor s (x.val[a / 5]!).val (idx bs.val[b.val] l) * limbs z.limbs.val l a else 0) ∧
      ∀ a, sumAt r.plain.val a = sumAt z.plain.val a + if a < 5 * x.length then
        ∑ l ∈ range 4, -live bs.val[b.val] l * (if x.val[a / 5]! = s.me then 1 else 0) * limbs z.limbs.val l a else 0 ⦄ := by
  unfold seeds.Seeds.locks_loop0_loop0
  have e5 : seeds.LIMBS.val = 5 := by simp [seeds.LIMBS]
  have big := @usize_big
  generalize hB : bs.val[b.val] = B at *
  refine index_loop _ (fun k (r : seeds.Sums) => r.limbs = z.limbs ∧ r.weighed.length = z.weighed.length ∧ r.plain.length = z.plain.length ∧
    (∀ a, sumAt r.weighed.val a = sumAt z.weighed.val a + if a < 5 * k then
      ∑ l ∈ range 4, -live B l * keyFactor s (x.val[a / 5]!).val (idx B l) * limbs z.limbs.val l a else 0) ∧
    ∀ a, sumAt r.plain.val a = sumAt z.plain.val a + if a < 5 * k then
      ∑ l ∈ range 4, -live B l * (if x.val[a / 5]! = s.me then 1 else 0) * limbs z.limbs.val l a else 0) _ _ _ _ (by simp)
    ⟨rfl, rfl, rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2, g3, g4, g5⟩
    have hi : i.val < x.val.length := by simpa using hi
    have hl : x.val.length ≤ 17 := hl
    simp only [seeds.Seeds.locks_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, v1⟩
    step as ⟨i2, v2⟩
    step as ⟨i3, v3⟩
    rw [e5] at v1 v3
    step as ⟨b1, hb1⟩
    rw [hB] at hb1; subst hb1
    step as ⟨p, hp⟩
    step with lacking_spec s b1 fb p (hx p (hp ▸ List.getElem_mem hi)) as ⟨w, hw⟩
    have ew : ∀ l < 4, (w.val[l]!).val = -live b1 l * keyFactor s p.val (idx b1 l) := fun l hl => by
      rw [hw l hl, keyFactor, fb.wt l hl]; split <;> simp
    step with weigh_spec r i1 i3 w (by omega) (by scalar_tac) (by rw [g1]; scalar_tac) (fun a ha _ => by
      rw [g4, if_neg (by omega), add_zero]
      refine lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum fun l hl => ?_) (by norm_num)) _) (w1 a)
      rw [hw l (mem_range.1 hl)]; split <;> simp) as ⟨r1, k1, k2, k3, k4⟩
    have px : ∀ a, 5 * i.val ≤ a → a < 5 * (i.val + 1) → x.val[a / 5]! = p := fun a h h' => by
      rw [show a / 5 = i.val by omega, bang _ _ hi, hp]
    have wn : ∀ a, sumAt r1.weighed.val a = sumAt z.weighed.val a + if a < 5 * (i.val + 1) then
        ∑ l ∈ range 4, -live b1 l * keyFactor s (x.val[a / 5]!).val (idx b1 l) * limbs z.limbs.val l a else 0 := fun a => by
      rw [k4, g4, g1]
      by_cases c : a < 5 * i.val
      · rw [if_pos c, if_neg (by omega), if_pos (by omega), add_zero]
      · by_cases c' : a < 5 * (i.val + 1)
        · rw [if_neg c, if_pos (by omega), if_pos c', add_zero, px a (by omega) c']
          exact congrArg _ (sum_congr rfl fun l hl => by rw [ew l (mem_range.1 hl)])
        · rw [if_neg c, if_neg (by omega), if_neg c', add_zero]
    step as ⟨q, hq⟩
    obtain rfl : q = p := hq.trans hp.symm
    split
    · rename_i c
      step as ⟨i6, v6⟩
      step as ⟨i7, v7⟩
      step as ⟨i8, v8⟩
      rw [e5] at v6 v8
      step as ⟨b2, hb2⟩
      rw [hB] at hb2; subst hb2
      step with add_lanes_spec r1 i6 i8 b2.live (by omega) (by rw [k1]; scalar_tac) (by rw [k2, g1]; scalar_tac)
        (fun l hl => by rcases (fb l hl).2 with e | e; exacts [.inl e.1, .inr e.1]) (fun a ha _ => by
          rw [k1, g5, if_neg (by omega), add_zero]; exact w2 a) as ⟨r2, m1, m2, m3, m4⟩
      refine ⟨_, rfl, by rw [m2, k2, g1], by rw [m1, k3, g2], by rw [m3, k1, g3], by rw [m1]; exact wn, fun a => ?_⟩
      rw [m4, k1, g5, k2, g1]
      by_cases d : a < 5 * i.val
      · rw [if_pos d, if_neg (show ¬ (i6.val ≤ a ∧ a < i8.val) by omega), if_pos (show a < 5 * (i.val + 1) by omega), add_zero]
      · by_cases d' : a < 5 * (i.val + 1)
        · rw [if_neg d, if_pos (show i6.val ≤ a ∧ a < i8.val by omega), if_pos d', add_zero, px a (by omega) d', if_pos c]
          simp only [mul_one, live]
        · rw [if_neg d, if_neg (show ¬ (i6.val ≤ a ∧ a < i8.val) by omega), if_neg d', add_zero]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, by rw [k2, g1], by rw [k3, g2], by rw [k1, g3], wn, fun a => ?_⟩
      rw [k1, g5]
      by_cases d : a < 5 * i.val
      · rw [if_pos d, if_pos (show a < 5 * (i.val + 1) by omega)]
      · by_cases d' : a < 5 * (i.val + 1)
        · rw [if_neg d, if_pos d', px a (by omega) d', if_neg c]; simp
        · rw [if_neg d, if_neg d']
  · rintro it it' r e h
    simp only [seeds.Seeds.locks_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

theorem key_named : Named seeds.KEY "pingo/key" := by
  rw [seeds.KEY]; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem blind_named : Named seeds.BLIND "pingo/blind" := by
  rw [seeds.BLIND]; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem no_bytes : (Std.Array.empty U8).to_slice.val = [] := List.eq_nil_of_length_eq_zero (by simp)

theorem keys_outer (hx : Laws) (hw : Words64) (s : seeds.Seeds) (hs : Wf s) (x : Slice Usize) (hk : ∀ k ∈ x.val, k.val < 32) (hl : x.length ≤ 17)
    (bs : alloc.vec.Vec seeds.Batch) {p} (hbs : Batched s p bs.val) {v c} (r : seeds.Room) (r1 : Starts r.start "pingo/key" v)
    (r2 : r.words.length = 17 * c + 1) (hc : 4 * x.length ≤ 17 * c) (z : seeds.Sums) (z1 : z.weighed.length = 5 * x.length)
    (z2 : z.plain.length = 5 * x.length) (z3 : z.limbs.length = 5 * x.length) (z4 : ∀ a, sumAt z.weighed.val a = 0 ∧ sumAt z.plain.val a = 0) :
    seeds.Seeds.locks_loop0 ⟨0#usize, bs.len⟩ s x bs x.len r z ⦃ s' y => let st i := bitsOf (flowOf s "pingo/key" v i)
      s' = s ∧ y.weighed.length = 5 * x.length ∧ y.plain.length = 5 * x.length ∧
      Keyed (sumAt y.weighed.val) bs.val (fun i => |weightOf s i|) (fun k => keyFactor s (x.val[k]!).val) st x.length ∧
      Keyed (sumAt y.plain.val) bs.val (fun _ => |1|) (fun k _ => if x.val[k]! = s.me then 1 else 0) st x.length ⦄ := by
  unfold seeds.Seeds.locks_loop0
  refine index_loop _ (fun k (y : seeds.Seeds × seeds.Room × seeds.Sums) => y.1 = s ∧ Starts y.2.1.start "pingo/key" v ∧
    y.2.1.words.length = 17 * c + 1 ∧ y.2.2.weighed.length = 5 * x.length ∧ y.2.2.plain.length = 5 * x.length ∧ y.2.2.limbs.length = 5 * x.length ∧
    Keyed (sumAt y.2.2.weighed.val) (bs.val.take k) (fun i => |weightOf s i|) (fun k => keyFactor s (x.val[k]!).val)
      (fun i => bitsOf (flowOf s "pingo/key" v i)) x.length ∧
    Keyed (sumAt y.2.2.plain.val) (bs.val.take k) (fun _ => |1|) (fun k _ => if x.val[k]! = s.me then 1 else 0)
      (fun i => bitsOf (flowOf s "pingo/key" v i)) x.length)
    _ _ _ _ (by simp) ⟨rfl, r1, r2, z1, z2, z3, Keyed.nil fun a => (z4 a).1, Keyed.nil fun a => (z4 a).2⟩ ?_ ?_
  · rintro i it it' ⟨s0, r, a⟩ hi e ⟨rfl, h2, h3, h4, h5, h6, h7, h8⟩
    have hi : i.val < bs.val.length := by simpa using hi
    simp only [seeds.Seeds.locks_loop0.body, e, bind_tc_ok, lift] at *
    step as ⟨b, hb⟩
    have fb : Fine s0 b := hbs.1 b (hb ▸ List.getElem_mem hi)
    have tk : bs.val.take (i.val + 1) = bs.val.take i.val ++ [b] := by rw [hb, List.take_succ_eq_append_getElem hi]
    step with read_spec hx s0 hs b fb r h2 h3 as ⟨ra, a1, a2, a3⟩
    have xl : x.len.val = x.length := by simp
    step with cut_spec hw a (alloc.vec.Vec.deref ra.words) (by simpa using a3) (by rw [Slice.length, deref_val]; exact (Nat.lt_succ_self _).trans_eq (a2.trans h3).symm)
      (Std.Array.empty U8).to_slice x.len 0#usize (by rw [no_bytes]; simp) (by simp) (by omega)
      (by rw [no_bytes, xl]; simpa [span, place, nats] using hc) (by rw [no_bytes, xl, h6]; simp [slot, nats]) as ⟨sc, d1, d2, d3, _, d5⟩
    have cuts : ∀ l < 4, ∀ k < x.length, five (limbs sc.limbs.val l) (5 * k) =
        Masks.number (bitsOf (flowOf s0 "pingo/key" v (idx b l))) (256 * k) 255 := fun l hl k hk => by
      have := (d5 l hl).2 k (by omega)
      rw [no_bytes] at this
      simp only [elAt, slot, span, place, nats, List.map_nil, List.take_nil, List.sum_nil, zero_add] at this
      rwa [show 64 * (63 / 64 + 4 * k) = 256 * k by omega] at this
    have wl := hbs.weight_le hs (i.val + 1)
    rw [tk, across_snoc, ← sum_congr rfl fun l hl => fb.abs l (mem_range.1 hl)] at wl
    have cl := hbs.count_le hs i.val
    step with keys_inner s0 x hk hl bs i hi (hb ▸ fb) sc (by rw [d1, h4]) (by rw [d2, h5]) (by rw [d3, h6])
      (fun j => by have := h7.1 j; rw [d1, ← hb]; omega)
      (fun j => by have := (h8.1 j).trans (mul_le_mul_of_nonneg_left cl (by norm_num)); rw [d2]; omega) as ⟨s1, sd, g0, g1, g2, g3, g4, g5⟩
    rw [← hb] at g4 g5
    refine ⟨_, rfl, g0, a1 ▸ h2, a2.trans h3, by rw [g2, d1, h4], by rw [g3, d2, h5], by rw [g1, d3, h6], ?_, ?_⟩ <;> rw [tk]
    · exact h7.snoc (limbs sc.limbs.val) (limbs_abs _) cuts fb.pos (fun _ _ => keyFactor_le ..) fun j => by rw [g4, d1]
    · exact h8.snoc (limbs sc.limbs.val) (limbs_abs _) cuts fb.pos (fun _ _ => by split <;> simp) fun j => by rw [g5, d2]
  · rintro it it' ⟨s0, r, a⟩ e ⟨h1, -, -, h4, h5, -, h7, h8⟩
    simp only [seeds.Seeds.locks_loop0.body, e, bind_tc_ok] at *
    rw [List.take_of_length_le (by simp)] at h7 h8
    exact (spec_ok _).2 ⟨_, rfl, h1, h4, h5, h7, h8⟩

theorem own_loop (s : seeds.Seeds) (x : Slice Usize) (hl : x.length ≤ 17) (nd : x.val.Nodup) (z : seeds.Sums) (hz : z.plain.length = 5 * x.length) :
    seeds.Seeds.locks_loop1 ⟨0#usize, x.len⟩ s x z none ⦃ s' z' o => s' = s ∧ z' = z ∧ (∀ y ∈ o, Canon y) ∧
      (∀ m < x.length, x.val[m]! = s.me → o.map fe = some ((five (sumAt z.plain.val) (5 * m) : ℤ) : F)) ∧
      ((∀ m < x.length, x.val[m]! ≠ s.me) → o = none) ⦄ := by
  unfold seeds.Seeds.locks_loop1
  have e5 : seeds.LIMBS.val = 5 := by simp [seeds.LIMBS]
  have big := @usize_big
  refine index_loop _ (fun k (o : Option field.Fe) => (∀ y ∈ o, Canon y) ∧
    (∀ m < k, x.val[m]! = s.me → o.map fe = some ((five (sumAt z.plain.val) (5 * m) : ℤ) : F)) ∧ ((∀ m < k, x.val[m]! ≠ s.me) → o = none))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨g1, g2, g3⟩
    have hi : i.val < x.val.length := by simpa using hi
    have hl : x.val.length ≤ 17 := hl
    simp only [seeds.Seeds.locks_loop1.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    rw [← bang _ _ hi] at hp
    split
    · rename_i c
      step as ⟨j, hj⟩
      rw [e5] at hj
      step with field_of_spec (alloc.vec.Vec.deref z.plain) j (by rw [Slice.length, deref_val]; scalar_tac) as ⟨y, hy⟩
      refine ⟨_, rfl, fun y' h => by cases h; exact hy.1, fun m hm em => ?_, fun h => absurd (hp ▸ c) (h _ (by omega))⟩
      rw [← c, hp, bang _ _ hi, bang _ _ (by omega), nd.getElem_inj_iff] at em
      rw [Option.map_some, hy.2, hj, deref_val, em]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, g1, fun m hm em => g2 m ?_ em, fun h => g3 fun m hm => h m (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with d | rfl
      · exact d
      · exact absurd (hp ▸ em) c
  · rintro it it' o e h
    simp only [seeds.Seeds.locks_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simpa using h⟩

end Sd
open Sd Finset

theorem locks_spec (hx : Laws) (hw : Words64) {T f} {π : Places T F} {s j} {g : Sets T f → ℕ} {σ} (h : IsSeeds π s j g σ)
    (vw : Digest) (x : Slice Usize) (keepers : List (Fin T)) (hk : nats x.val = keepers.map (·.val)) (nd : keepers.Nodup) :
    let key (m : ℕ) (U : Sets T f) := drawF (seeded "pingo/key" (σ U) (g U) (bytes vw.val)) (32 * m)
    let blind (m : ℕ) (U : Sets T f) := drawF (seeded "pingo/blind" (σ U) (g U) (bytes vw.val)) (32 * m)
    seeds.Seeds.locks s vw x ⦃ r => Holds r.keys.val (keepers.mapIdx fun m i => π.point (without i (key m)) j) ∧
      Holds r.blinds.val (keepers.mapIdx fun m _ => π.point (blind m) j) ∧
      r.own.map fe = (keepers.idxOf? j).map (fun m => value (without j (key m))) ∧ ∀ y ∈ r.own, Canon y ⦄ := by
  intro key blind
  obtain ⟨wf, ls, hs⟩ := h.listed
  have hT : T ≤ 17 := h.2.2.2.2.1
  have me : s.me.val = j := h.2.2.1
  have xl : x.val.length = keepers.length := by simpa using congrArg List.length hk
  have kl : keepers.length ≤ 17 := (nd.length_le_card).trans (by simpa using hT)
  have get : ∀ k (hk' : k < keepers.length), (x.val[k]!).val = keepers[k].val := map_get hk
  have small : ∀ k ∈ x.val, k.val < 32 := fun k m => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m
    have := get n (by omega); have := keepers[n].2; rw [bang _ _ hn] at *; omega
  have xn : x.val.Nodup := List.Nodup.of_map (fun u : Usize => u.val) (by
    have := nd.map Fin.val_injective; rw [← hk] at this; exact this)
  have xl' : x.length ≤ 17 := by rw [Slice.length]; omega
  have e5 : seeds.LIMBS.val = 5 := by simp [seeds.LIMBS]
  have big := @usize_big
  have lx : x.len.val = x.length := by simp
  have dr (u : Flow) (k : ℕ) : ((Masks.number (bitsOf u) (256 * k) 255 : ℤ) : F) = drawF u (32 * k) := by
    rw [Int.cast_natCast, ← number_drawF, show 8 * (32 * k) = 256 * k by ring]
  unfold seeds.Seeds.locks seeds.Room.keys
  simp only [lift, bind_tc_ok, bind_assoc_eq]
  step with batches_spec s wf 0#u32 as ⟨bs, hbs⟩
  step as ⟨w, hw4⟩
  step with room_new_spec hw key_named vw.to_slice (by simp) w (by omega) as ⟨r0, r1, r2⟩
  step as ⟨n, hn⟩
  rw [e5, lx] at hn
  step with sums_new_spec n as ⟨z, z1, z2, z3, z4⟩
  step with keys_outer hx hw s wf x small xl' bs hbs r0 r1 r2 (by omega) z (z1.trans hn) (z2.trans hn) (z3.trans hn) z4 as ⟨s1, y, y0, y1, y2, y3, y4⟩
  subst y0
  step with own_loop s1 x xl' xn y y2 as ⟨s2, y', own, o1, o2, o3, o4, o5⟩
  subst o1 o2
  step with points_of_spec s2 y' (Std.Array.empty U8).to_slice x.len (by simp) (by rw [no_bytes, y1]; simp [extentOf, slot, nats]) as ⟨keys, _, k2⟩
  step with sums_spec hx hw s2 wf false 0#u32 blind_named vw.to_slice (Std.Array.empty U8).to_slice x.len (by simp) (by rw [no_bytes]; simp)
    (by simp) (by omega) as ⟨b, hb, _⟩
  step with points_summed hs (q := fun _ => False) (by simp) b _ x.len (by simp) hb as ⟨blinds, hbl⟩
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine (spec_ok _).2 ?_
  have all : ∀ i (hi : i < ls.length), (setOf s2 i &&& 0 = 0) ↔ ¬ False := by simp
  refine ⟨?_, ?_, ?_, o3⟩
  · refine cast (congrArg _ (List.ext_getElem (by simp [xl]) fun k h1 h2 => ?_)) k2
    have hk' : k < keepers.length := by simpa using h2
    rw [List.getElem_map, List.getElem_range, List.getElem_mapIdx, no_bytes]
    obtain ⟨p, hp⟩ : ∃ p : ℕ → Prop, ∀ i, p i ↔ ¬ (setOf s2 i).testBit keepers[k].val := ⟨_, fun _ => Iff.rfl⟩
    have e : elAt (sumAt y'.weighed.val) (nats ([] : List U8)) k = ∑ i ∈ range s2.sets.length with p i,
        weightOf s2 i * Masks.number (bitsOf (flowOf s2 "pingo/key" (bytes vw.val) i)) (256 * k) 255 := by
      have := y3.2 k (by rw [Slice.length]; omega)
      rw [hbs.2] at this
      simp only [get k hk', Array.val_to_slice] at this
      simp only [elAt, slot, nats, List.map_nil, List.take_nil, List.sum_nil, zero_add]
      rw [this, sum_filter, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [if_pos (Nat.and_zero _), keyFactor]
      by_cases c : (setOf s2 i).testBit keepers[k].val = true
      · rw [if_pos c, if_neg (fun d => (hp i).1 d c), zero_mul]
      · rw [if_neg c, if_pos ((hp i).2 c)]
    rw [e, hs.point (q := fun U => keepers[k] ∈ U.1) (fun i hi => by rw [hp, hs.set i hi, testBit_word]) _ _
      fun u => Masks.number (bitsOf u) (256 * k) 255]
    refine congrArg (π.point · j) (funext fun U => ?_)
    rw [without, dr]
    by_cases c : keepers[k] ∈ U.1
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
  · refine cast (congrArg _ (List.ext_getElem (by simp [xl]) fun k h1 h2 => ?_)) hbl.2
    rw [List.getElem_map, List.getElem_range, List.getElem_mapIdx, no_bytes]
    simp [blind, element, place, nats]
  · cases c : keepers.idxOf? j with
    | none =>
      rw [o5 fun m hm em => List.idxOf?_eq_none_iff.1 c ?_]
      · rfl
      · have hm : m < keepers.length := xl ▸ hm
        rw [← show keepers[m] = j from Fin.ext (by rw [← get m hm, em, me])]; exact List.getElem_mem hm
    | some m =>
      obtain ⟨hm, em, -⟩ := List.idxOf?_eq_some_iff.1 c
      have := y4.2 m (by rw [Slice.length]; omega)
      have xm : x.val[m]! = s2.me := UScalar.eq_of_val_eq (by rw [get m hm, em, me])
      simp only [xm, if_true] at this
      rw [o4 m (by rw [Slice.length]; omega) xm, Option.map_some, this, hbs.2,
        hs.plain (q := fun _ => False) all _ _ fun u => Masks.number (bitsOf u) (256 * m) 255, value_without, Int.cast_sum]
      simp only [if_false, dr, key, Array.val_to_slice]

end Refine.Pingo
