import Refine.Frazil.Proof.SecondDraw.Kernels
import Refine.Mldsa.Proof.Scalar
/-! # The masks of a move, and the sums with them -/
noncomputable section
namespace Refine.Frazil.Second
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.SeedEngine.Batch (bitK lanesOf)
open Refine.Mldsa (read)
open Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.Frazil.Sources (lend lendZ)
variable [X : Ext] {σ : Source}

/-- The sets that weigh lane s, and mask i of g₀ Γ. -/
def byLane (σ : Source) (s : ℕ) : ℕ → ℕ := if s = 0 then σ.set else σ.signed
def byPlace (σ : Source) (i : ℕ) : ℕ → ℕ := if i < 128 then σ.set else σ.signed
/-- The masks after a sets, c of them since the last reduction. -/
structure Sums (σ : Source) (L G a c : ℕ) (m : fixed.Masks) : Prop where
  long : m.long.val.val.length = (1 + L) * 1280 ∧ ∀ s ≤ L, ∀ i < 1280, Near (nth m.long.val.val (1280 * s + i))
    (formTo σ (byLane σ s) pointQ (-(s : Fq)) 0 (σ.residue · i) a) (q + c * q ^ 2)
  large : m.large.val.val.length = G ∧ ∀ i < G, Near (nth m.large.val.val i)
    (formTo σ (byPlace σ i) (pointM P) 0 0 (σ.value P · (1280 + 2 * (i % 128))) a) (2 ^ 49 + c * 2 ^ 113)

theorem Sums.reduce {L G a c : ℕ} {m : fixed.Masks} (h : Sums σ L G a c m) : fixed.Masks.reduce m ⦃ r => Sums σ L G a 0 r ∧
    (∀ n < (1 + L) * 1280, nth r.long.val.val n < q) ∧ ∀ i < G, nth r.large.val.val i < P ⦄ := by
  refine spec_mono (reduce_masks m) fun r ⟨⟨l1, p1⟩, l2, p2⟩ => ?_
  rw [h.long.1] at l1 p1
  rw [h.large.1] at l2 p2
  have q0 : 0 < q := by norm_num
  have P0 : 0 < P := by norm_num [P]
  have P49 : P < 2 ^ 49 := by rw [Proof.P_eq]; norm_num
  refine ⟨⟨⟨l1, fun s hs i hi => ?_⟩, l2, fun i hi => ?_⟩, fun n hn => p1 n hn ▸ Nat.mod_lt _ q0, fun i hi => p2 i hi ▸ Nat.mod_lt _ P0⟩
  · rw [p1 _ (by omega)]
    exact ⟨(ZMod.natCast_mod _ _).trans (h.long.2 s hs i hi).1, by have := Nat.mod_lt (nth m.long.val.val (1280 * s + i)) q0; omega⟩
  · rw [p2 _ hi]
    exact ⟨(ZMod.natCast_mod _ _).trans (h.large.2 i hi).1, by have := Nat.mod_lt (nth m.large.val.val i) P0; omega⟩

theorem add_lanes_spec (W : Words64) (hk : Seeded σ.keys) {L G a c : ℕ} (hL : L < 32) (hc : c < 2 ^ 14) (ha : a < σ.keys.sets.val.length)
    (m : fixed.Masks) (h : Sums σ L G a c m) (o : Slice sources.OverQ) (ho : o.val.length = 1 + L ∧ ∀ s (h : s < o.val.length), WeighsQ σ.keys s o.val[s])
    (U V : U32) (hU : U.val = σ.set a) (hV : V.val = σ.signed a) (x : Slice U32) (hx : x.val.length = 1280 ∧ ∀ i < 1280, nth x.val i = σ.residue a i) :
    fixed.Masks.add_lanes m o (U, V) x ⦃ r => r.large = m.large ∧ r.long.val.val.length = (1 + L) * 1280 ∧ ∀ s ≤ L, ∀ i < 1280,
      Near (nth r.long.val.val (1280 * s + i)) (formTo σ (byLane σ s) pointQ (-(s : Fq)) 0 (σ.residue · i) (a + 1)) (q + (c + 1) * q ^ 2) ⦄ := by
  have lU : U.val < 2 ^ σ.keys.terms.n.val := by rw [hU, Source.set, Proof.Gr.nats_at]; exact (Sources.sets_facts hk).2 a ha
  have lV : V.val < 2 ^ σ.keys.terms.n.val := hV ▸ Sources.signed_lt hk ha
  have cq : c * q ^ 2 ≤ 2 ^ 14 * q ^ 2 := Nat.mul_le_mul_right _ hc.le
  unfold fixed.Masks.add_lanes fixed.Masks.add_lanes_loop
  simp only [Std.uncurry_apply_pair]
  refine index_loop _ (fun k (r : fixed.Masks) => r.large = m.large ∧ r.long.val.val.length = (1 + L) * 1280 ∧ ∀ s ≤ L, ∀ i < 1280,
    if s < k then Near (nth r.long.val.val (1280 * s + i)) (formTo σ (byLane σ s) pointQ (-(s : Fq)) 0 (σ.residue · i) (a + 1)) (q + (c + 1) * q ^ 2)
    else nth r.long.val.val (1280 * s + i) = nth m.long.val.val (1280 * s + i)) _ _ _ _ (by simp) ⟨rfl, h.long.1, by simp⟩ ?_ ?_
  · rintro s it it' y hs nx ⟨e, l, p⟩
    have hs : s.val < 1 + L := by simpa [ho.1] using hs
    have key : ∀ w : U32, IsQ w (phi pointQ (-(s.val : Fq)) (byLane σ s.val a) σ.me) → fixed.Masks.add_long y s x w ⦃ r => r.large = m.large ∧
        r.long.val.val.length = (1 + L) * 1280 ∧ ∀ t ≤ L, ∀ i < 1280, if t < s.val + 1 then Near (nth r.long.val.val (1280 * t + i))
          (formTo σ (byLane σ t) pointQ (-(t : Fq)) 0 (σ.residue · i) (a + 1)) (q + (c + 1) * q ^ 2)
        else nth r.long.val.val (1280 * t + i) = nth m.long.val.val (1280 * t + i) ⦄ := fun w hw => by
      have old : ∀ i < 1280, nth y.long.val.val (1280 * s.val + i) = nth m.long.val.val (1280 * s.val + i) := fun i hi =>
        (if_neg (lt_irrefl _)).mp (p s.val (by omega) i hi)
      have term : ∀ i < 1280, nth x.val i * w.val ≤ q ^ 2 := fun i hi => by
        rw [hx.2 i hi, sq]; exact Nat.mul_le_mul (residue_lt ..).le hw.1.le
      refine spec_mono (add_long_spec W y s x w (by omega) hx.1 (by omega) fun i hi => ?_) fun r ⟨a1, a2, a3⟩ =>
        ⟨a1.trans e, a2.trans l, fun t ht i hi => ?_⟩
      · have := (h.long.2 s.val (by omega) i hi).2
        have := term i hi
        rw [old i hi]; simp only [q] at *; omega
      rw [a3]
      by_cases c1 : t = s.val
      · subst t
        obtain ⟨n1, n2⟩ := h.long.2 s.val (by omega) i hi
        have := term i hi
        rw [if_pos (by omega), if_pos (by omega), old i hi, Nat.add_sub_cancel_left, formTo_free]
        refine ⟨?_, by rw [Nat.add_mul]; omega⟩
        rw [Nat.cast_add, n1, Nat.cast_mul, hx.2 i hi]
        exact congrArg _ (congrArg _ hw.2)
      · have := p t ht i hi
        rw [if_neg (c := 1280 * s.val ≤ _ ∧ _) (by omega), Nat.add_zero]
        by_cases c2 : t < s.val
        · rw [if_pos c2] at this; rwa [if_pos (by omega)]
        · rw [if_neg c2] at this; rwa [if_neg (by omega)]
    simp only [fixed.Masks.add_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨w, hw⟩
    have ws : WeighsQ σ.keys s.val w := hw ▸ ho.2 _ (by omega)
    split
    · rename_i c0
      have c0 : s.val = 0 := by rw [c0]; rfl
      refine spec_bind (ws U lU) fun i hi => spec_bind (key i (by rw [byLane, if_pos c0, ← hU]; exact hi)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · rename_i c0
      have c0 : s.val ≠ 0 := fun e => c0 (UScalar.eq_of_val_eq e)
      refine spec_bind (ws V lV) fun i hi => spec_bind (key i (by rw [byLane, if_neg c0, ← hV]; exact hi)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' y nx ⟨e, l, p⟩
    simp only [fixed.Masks.add_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, e, l, fun s hs i hi => (if_pos (by simp [ho.1]; omega)).mp (p s hs i hi)⟩

theorem sets_loop (R : Real X σ.aes) (hk : Seeded σ.keys) {L G : ℕ} (hL : L < 32) (hG : G ≤ 256) (op : sources.OverP) (hop : WeighsP σ.keys op)
    (o : alloc.vec.Vec sources.OverQ) (ho : o.val.length = 1 + L ∧ ∀ s (h : s < o.val.length), WeighsQ σ.keys s o.val[s]) (n : Usize)
    (hn : n.val = σ.keys.sets.val.length) (pc) (hp : Opens pc σ.keys σ.title) (m) (hm : Sums σ L G 0 0 m)
    (words : zeroize.Zeroizing (alloc.vec.Vec U64)) (hw : words.val.val.length = 768) (x : zeroize.Zeroizing (alloc.vec.Vec U32))
    (hx : x.val.val.length = 1280) :
    fixed.draw_loop1 ⟨0#usize, n⟩ σ.keys pc op o m words x ⦃ r => ∃ c, Sums σ L G σ.keys.sets.val.length c r ⦄ := by
  have W := R.words
  have max := Refine.SeedEngine.Proof.usize_max W
  have hbits : System.Platform.numBits = 64 := W
  have g := Proof.GAMMA_val
  have count := hk.seeds.2
  have span : sources.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
    unfold sources.SPAN sources.MOST
    step as ⟨r, hr⟩
    rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [Usize.size, Usize.numBits]; simp only [UScalarTy.numBits, hbits]; omega), Nat.one_mul]
  unfold fixed.draw_loop1
  refine index_loop _ (fun a (s : seed_engine.pieces.Pieces × fixed.Masks × zeroize.Zeroizing (alloc.vec.Vec U64) ×
    zeroize.Zeroizing (alloc.vec.Vec U32)) => Opens s.1 σ.keys σ.title ∧ Sums σ L G a (a % 2 ^ 14) s.2.1 ∧ s.2.2.1.val.val.length = 768 ∧
      s.2.2.2.val.val.length = 1280) _ _ _ _ (by simp) ⟨hp, by simpa using hm, hw, hx⟩ ?_ ?_
  · rintro a it it' ⟨pc, m, words, x⟩ ha nx ⟨hp, hm, hw, hx⟩
    dsimp only at hp hm hw hx
    have ha : a.val < σ.keys.sets.val.length := hn ▸ ha
    obtain ⟨hsets, -, hread⟩ := (Sources.hands W _ _ R.cipher _ hk).2 pc _ hp
    simp only [fixed.draw_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, readZ, lendZ, places_spec, alloc.vec.Vec.deref_mut]
    refine spec_bind hsets fun s es => ?_
    have : a.val < s.val.length := es ▸ ha
    step as ⟨U, hU⟩
    have hU : U.val = σ.set a.val := by rw [Source.set, Proof.Gr.nats_at, ← es, hU, getElem!_pos]
    refine spec_bind (Sources.form_spec σ a U hk ha hU) fun V hV => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have e6 : (Std.Usize.wrapping_add i4 i5).val = 384 := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, show i4.val = 320 from e4, show i5.val = 64 by rw [e5, g]]
      exact Nat.mod_eq_of_lt (by rw [UScalar.size, UScalarTy.numBits, hbits]; norm_num)
    have runs : runsOf (Array.make 1#usize [((0#usize : Usize), Std.Usize.wrapping_add i4 i5)]).to_slice.val = [(0, 384)] := by
      simp [runsOf, Array.make, e6]
    refine spec_bind ((hread a ha).1 _ words.val (by rw [runs]; simp [Short, blocksIn]) (by rw [runs, hw]; simp [blocksIn])) fun ⟨pc1, v1⟩ ⟨hp1, hv1⟩ => ?_
    rw [runs] at hv1
    have at1 : WordsAt (σ.tape a.val) v1.val 0 0 384 := (ahead_of_words [] _ hv1).1
    have l1 : v1.val.length = 768 := by
      have := congrArg List.length hv1
      rw [nats_length, List.length_append, List.length_drop, nats_length, hw, wordsOf, List.length_map, List.length_range, runBytes,
        List.flatMap_singleton, Mldsa.read, List.length_ofFn] at this
      exact this
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (residues_spec R hk pc1 hp1 a ha _ (by simpa using at1) x.val.slice hx) fun x1 hx1 => ?_
    have mod : a.val % 2 ^ 14 < 2 ^ 14 := Nat.mod_lt _ (by norm_num)
    refine spec_bind (add_lanes_spec W hk hL mod ha m hm o.deref (by simpa using ho) U V hU hV _ (by simpa using hx1)) fun m1 ⟨k1, k2, k3⟩ => ?_
    step as ⟨i8, e8⟩
    step as ⟨i10, e10⟩
    have e8 : i8.val = 320 := e8
    have e10 : i10.val = 640 := e10
    refine spec_bind (from_mut v1 i10 (by omega)) fun ⟨s7, back⟩ ⟨f1, f2⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind inP.2.1 fun rm erm => ?_
    have l7 : s7.val.length = 128 := by simp [f1, l1, e10]
    refine spec_bind (mend_spec R σ rfl hk pc1 hp1 a i8 ha s7 rm P (by rw [Proof.P_eq]; norm_num) erm ⟨by omega, by omega⟩ fun j hj => by
      rw [f1, nth_drop, e10, e8]
      have := at1.2 (640 + j) (by omega)
      rw [Nat.zero_add] at this
      rw [this]; congr 2; omega) fun s8 ⟨l8, h8⟩ => ?_
    rw [l7] at l8 h8
    step as ⟨i13, e13⟩
    have e13 : i13.val = 640 := e13
    have lb : (back s8).val.length = 768 := by rw [f2, List.length_setSlice!, l1]
    refine spec_bind (Pₘ := fun (s : Slice U64) => s.val = s8.val) ?_ fun s9 e9 => ?_
    · unfold alloc.vec.Vec.index
      have : i13.val ≤ (back s8).slice.length := by show _ ≤ (back s8).val.length; omega
      step as ⟨u, h1, h2⟩
      refine h1.trans ?_
      show (back s8).val.drop i13.val = _
      rw [f2, e13, e10, List.setSlice!, List.append_assoc, List.drop_left' (by simp [l1])]
      simp [l8, l1]
    have lU : U.val < 2 ^ σ.keys.terms.n.val := by rw [hU, Source.set, Proof.Gr.nats_at]; exact (Sources.sets_facts hk).2 _ ha
    refine spec_bind (hop U lU) fun wa hwa => spec_bind (hop V (hV ▸ Sources.signed_lt hk ha)) fun wb hwb => ?_
    have P49 : P < 2 ^ 49 := by rw [Proof.P_eq]; norm_num
    have wt : ∀ i, (if i < 128 then wa.val else wb.val) < 2 ^ 49 ∧
        (((if i < 128 then wa.val else wb.val : ℕ) : ZMod P) = weightOf σ (byPlace σ i) (pointM P) 0 a.val) := fun i => by
      unfold byPlace weightOf
      split
      · exact ⟨hwa.1.trans P49, hU ▸ hwa.2⟩
      · exact ⟨hwb.1.trans P49, hV ▸ hwb.2⟩
    have term : ∀ i, nth s9.val (i % 128) * (if i < 128 then wa.val else wb.val) ≤ 2 ^ 113 := fun i =>
      (Nat.mul_le_mul (nth_lt s9.val _).le (wt i).1.le).trans (by norm_num [UScalarTy.numBits])
    have cb : a.val % 2 ^ 14 * 2 ^ 113 ≤ 2 ^ 14 * 2 ^ 113 := Nat.mul_le_mul_right _ mod.le
    have lg : m1.large.val.val.length = G := k1 ▸ hm.large.1
    refine spec_bind (add_large_spec m1 s9 wa wb _ (e9 ▸ l8) (by omega) fun i hi => by
      have := (hm.large.2 i (lg ▸ hi)).2
      have := term i
      rw [k1]; omega) fun m2 ⟨j1, j2, j3⟩ => ?_
    have sum : Sums σ L G (a.val + 1) (a.val % 2 ^ 14 + 1) m2 := by
      refine ⟨j1 ▸ ⟨k2, k3⟩, j2.trans lg, fun i hi => ?_⟩
      obtain ⟨n1, n2⟩ := hm.large.2 i hi
      have := term i
      rw [j3 i (lg ▸ hi), k1, formTo_free]
      refine ⟨?_, by rw [Nat.add_mul]; omega⟩
      rw [Nat.cast_add, n1, Nat.cast_mul, (wt i).2, e9, h8 _ (Nat.mod_lt _ (by norm_num)), e8, Source.value, ZMod.natCast_mod]
    step as ⟨i16, e16⟩
    refine spec_bind span fun sp esp => ?_
    step as ⟨b, hb⟩
    split
    · have : (a.val + 1) % 2 ^ 14 = 0 := by simp_all
      exact spec_bind sum.reduce fun m3 h3 => (spec_ok _).2 ⟨_, rfl, hp1, this ▸ h3.1, lb, hx1.1⟩
    · have : (a.val + 1) % 2 ^ 14 ≠ 0 := by simp_all
      exact (spec_ok _).2 ⟨_, rfl, hp1, (show (a.val + 1) % 2 ^ 14 = a.val % 2 ^ 14 + 1 by omega) ▸ sum, lb, hx1.1⟩
  · rintro it it' ⟨pc, m, words, x⟩ nx ⟨-, hm, -⟩
    simp only [fixed.draw_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, hn ▸ hm⟩

omit X in
theorem moveMasks_holds : MoveMasks := by
  intro X aes R k p rid lanes gamma hk hl hg σ
  have big := usize_big
  have g := Proof.GAMMA_val
  unfold fixed.draw
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, places_spec, is_three]
  refine spec_bind (Refine.SeedEngine.Proof.digest_spec "frazil/key-move" _ (by unfold Label; decide)) fun nm hnm => ?_
  have hnm : bytes nm.val = σ.title := by rw [hnm]; simp [SeedEngine.joined, parts, σ, ofKeyMove]
  refine spec_bind ((Sources.hands R.words _ _ R.cipher k hk).1 nm) fun pc hp => ?_
  rw [hnm] at hp
  refine spec_bind (Sources.overP_spec hk) fun op hop => ?_
  have three : (UScalar.cast_fromBool .Usize (decide (Three p))).val = if Three p then 1 else 0 := by by_cases c : Three p <;> simp [c]
  have one : (UScalar.cast_fromBool .Usize (decide (Three p))).val ≤ 1 := by rw [three]; split <;> omega
  step with Usize.mul_spec (x := profile.GAMMA) (y := UScalar.cast_fromBool .Usize (decide (Three p))) (by rw [g]; omega) as ⟨count, ec⟩
  have ec : count.val = if Three p then 128 else 0 := by rw [ec, g, three]; split <;> rfl
  have c128 : count.val ≤ 128 := by rw [ec]; split <;> omega
  step as ⟨i1, e1⟩
  unfold fixed.draw_loop0
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec sources.OverQ) => v.val.length = j ∧ ∀ s (h : s < v.val.length), WeighsQ k s v.val[s])
    (fun v => v.val.length = 1 + lanes.val ∧ ∀ s (h : s < v.val.length), WeighsQ k s v.val[s]) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · rintro s it it' v hs e ⟨lv, pv⟩
    simp only [fixed.draw_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Sources.overQ_spec hk s (by omega)) fun o ho => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, lv], fun t ht => ?_⟩
    simp only [hw, List.getElem_append]
    split
    · exact pv _ _
    · obtain rfl : t = s.val := by simp [hw] at ht; omega
      simpa using ho
  · rintro it it' v e ⟨lv, pv⟩
    simp only [fixed.draw_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by omega, pv⟩
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  step as ⟨long, hlong⟩
  step as ⟨i5, e5⟩
  step as ⟨large, hlarge⟩
  step as ⟨z, hz⟩
  step as ⟨z1, hz1⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨v, hv⟩
  step as ⟨words, hwords⟩
  step as ⟨v1, hv1⟩
  step as ⟨x, hx⟩
  refine spec_bind ((Sources.hands R.words _ _ R.cipher k hk).2 pc _ hp).1 fun s es => ?_
  refine spec_bind (sets_loop (σ := σ) (L := lanes.val) (G := count.val + gamma.val) R hk hl (by omega) op hop o ho _ (by simp [es, σ, ofKeyMove]) pc hp _
    ⟨⟨by simp [hz, hlong, e4, e2], fun s _ i _ => ⟨by simp [hz, hlong, nth_zeros (show (0#u64).val = 0 from rfl)], by simp [hz, hlong, nth_zeros (show (0#u64).val = 0 from rfl)]⟩⟩,
      by simp [hz1, hlarge, e5], fun i _ => ⟨by simp [hz1, hlarge, nth_zeros (show (0#u128).val = 0 from rfl)], by simp [hz1, hlarge, nth_zeros (show (0#u128).val = 0 from rfl)]⟩⟩
    words (by rw [hwords, hv, List.length_replicate, e8, e7, g]) x (by rw [hx, hv1, List.length_replicate])) fun m ⟨c, hm⟩ => ?_
  refine spec_mono hm.reduce fun r ⟨h, b1, b2⟩ => ⟨nats_ext (by simp [residues, h.long.1]) fun n hn => ?_, nats_ext (by simp [residues, h.large.1, ec]) fun i hi => ?_⟩
  · rw [h.long.1] at hn
    have := (h.long.2 (n / 1280) (by omega) (n % 1280) (by omega)).1
    rw [Nat.div_add_mod] at this
    rw [getElem!_pos _ _ (by simpa [residues] using hn), ← Nat.mod_eq_of_lt (b1 n hn), val_of_cast this]
    simp only [residues, List.getElem_map, List.getElem_range, Source.keyMask, byLane]
    split
    · rename_i c; rw [c]; rfl
    · rfl
  · rw [h.large.1] at hi
    have := (h.large.2 i hi).1
    rw [getElem!_pos _ _ (by simpa [residues, ← ec] using hi), ← Nat.mod_eq_of_lt (b2 i hi), val_of_cast this]
    simp only [residues, List.getElem_map, List.getElem_range, Source.gammaMask, byPlace]
    split
    · rw [Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [show i % 128 = i - 128 by omega]; rfl

end Refine.Frazil.Second
