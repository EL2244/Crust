import NistP.Small.Aeneas.Params.Sets
import NistP.Small.Aeneas.Inverse
/-! # Parameters::new -/
namespace NistP.Small.Aeneas.Param
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

/-- The 39 words of the slots of m, with −1/m = inv. -/
def slots (m scale count inv : ℕ) : List ℕ := nine m ++ [inv] ++ limbs60 m ++ [0] ++
  (List.range 9).map (fun i => if i < count then (2 ^ (60 * count + 4) - m) / 2 ^ (60 * i) % 2 ^ (if i + 1 = count then 64 else 60) else 0) ++ [0] ++ limbs60 (2 ^ (scale + 6) % m)

theorem parts (l : List ℕ) (h : 39 ≤ l.length) :
    l = l.take 9 ++ [l.getD 9 0] ++ (l.drop 10).take 9 ++ [l.getD 19 0] ++ (l.drop 20).take 9 ++ [l.getD 29 0] ++ (l.drop 30).take 9 ++ l.drop 39 := by
  iterate 39 (obtain _ | ⟨_, l⟩ := l; · simp at h)
  rfl

theorem modulus_spec (s : Slice U64) (m : Nine) (scale count : Usize) (inv : ℕ) (hs : 40 ≤ s.length) (h : ∃ passes, (num m.val, scale.val, count.val, passes) ∈ moduli)
    (i : inv < 2 ^ 64 ∧ (inv * num m.val + 1) % 2 ^ 64 = 0) (z : (nl s.val).getD 19 0 = 0 ∧ (nl s.val).getD 29 0 = 0) :
    modulus.new_modulus s m scale count ⦃ r => r.length = s.length ∧ nl r.val = slots (num m.val) scale.val count.val inv ++ (nl s.val).drop 39 ⦄ := by
  apply spec_mono (new_modulus_spec s m scale count hs h)
  rintro r ⟨l, ⟨a, b, c, d, e⟩, k⟩
  have same (j) (hj : j ∈ [19, 29] ∨ 39 ≤ j) : (nl r.val)[j]? = (nl s.val)[j]? := by simp only [nl, List.getElem?_map, k j hj]
  have lt : (nl r.val).getD 9 0 < 2 ^ 64 := by
    have : 9 < r.val.length := by scalar_tac
    simp only [nl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem this, Option.map_some, Option.getD_some]; scalar_tac
  have u : (nl r.val).getD 9 0 = inv := by
    generalize (nl r.val).getD 9 0 = x at *
    have p1 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero b) inv)
    have p2 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero i.2) x)
    rw [Nat.mul_add, Nat.mul_one] at p1 p2
    rw [Nat.mul_left_comm] at p1
    omega
  refine ⟨l, (parts _ (by simp [nl]; scalar_tac)).trans ?_⟩
  rw [a, u, c, d, e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, same 19 (by simp), same 29 (by simp), ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, z.1, z.2,
    show (nl r.val).drop 39 = (nl s.val).drop 39 from List.ext_getElem? fun j => by rw [List.getElem?_drop, List.getElem?_drop, same _ (.inr (by omega))]]
  rfl

/-- The constants, without CPU, PACE, MODE and CHOICE. -/
def constants (bits : ℕ) (lanes lad : Bool) (lay : ℕ × ℕ × ℕ × ℕ) (p n ip inn : ℕ) : List ℕ :=
  let (w, l) := ((bits + 63) / 64, (bits + 6) / 60 + 1)
  let k := slots p 0 l ip ++ [0] ++ slots n (64 * w - 1) l inn ++ .replicate 91 0
  let k := (putN (putN k 80 (nine (2 ^ (64 * w - 1) % n))) 90 (nine (2 ^ (128 * w) % n))).set 100 1
  let o (k : List ℕ) (i : ℕ) := offsets k bits n i (row bits lanes lay i) (i == 2 && lad)
  putN (o (o (o k 0) 1) 2) 120 (nine ((p + 1) / 2))

/-- What the dump has to hold. -/
def Fit (Q : NistP.Params) (lanes lad : Bool) (entry least : ℕ) (lay : ℕ × ℕ × ℕ × ℕ) (D : Dump) (top := true) : Prop :=
  (((D.constants.set 109 0).set 119 0).set 129 0).set 169 0 = constants Q.bits lanes lad lay Q.p Q.n (D.constants.getD 9 0) (D.constants.getD 49 0) ∧ D.b = 4 * Q.b % Q.p ∧
  (D.constants.getD 9 0 < 2 ^ 64 ∧ (D.constants.getD 9 0 * Q.p + 1) % 2 ^ 64 = 0) ∧ (D.constants.getD 49 0 < 2 ^ 64 ∧ (D.constants.getD 49 0 * Q.n + 1) % 2 ^ 64 = 0) ∧
  ∀ x ∈ [(0, 0), (1, 1), (2, 2), (3, 1)], let (c, r, w) := (D.comb x.1, row Q.bits lanes lay x.2, x.2 == 2 && lad)
    let T := (Q.bits + r.1 - 1) / r.1
    Sound Q.bits Q.n r ∧ (if w then 1 else r.1) = c.shape.columns ∧ r.2.1 = c.shape.count ∧ (T + if r.2.2.2 = 0 then 0 else 1) = c.shape.teeth ∧ 13 + x.2 = c.offset ∧
    placed entry least (T + if r.2.2.2 = 0 then 0 else 1) r.2.1 r.2.2.1 x.2 = padded c ∧
    (if x.2 = 0 ∧ top ∧ Q.bits - 1 ≤ r.1 * (T - 1) then 1 else r.2.2.1) = (if x.1 = 0 then D.top.toNat else c.shape.join) ∧ r.2.2.2 = c.shape.shift
instance (Q a b e l y D t) : Decidable (Fit Q a b e l y D t) := by unfold Fit; infer_instance

theorem lend (k : Std.Array U64 170#usize) : lift k.to_slice_mut ⦃ y => y.1.length = 170 ∧ nl y.1.val = nl k.val ∧ ∀ s : Slice U64, s.length = 170 → nl (y.2 s).val = nl s.val ⦄ := by
  simp only [lift, spec_ok, Std.Array.to_slice_mut]
  refine ⟨by simp, by simp, fun s h => ?_⟩
  rw [Std.Array.from_slice_val _ _ (by simpa using h)]

theorem tail (k : List U64) (s : Slice U64) (a) (h : a + s.length = k.length) : nl (k.setSlice! a s.val) = (nl k).take a ++ nl s.val := by
  have : s.val.length = k.length - a := by simp only [Slice.length] at h; omega
  simp [List.setSlice!, nl, this, List.map_take, List.take_of_length_le (this ▸ le_rfl : s.val.length ≤ k.length - a), List.drop_eq_nil_of_le (show k.length ≤ a + (k.length - a) by omega)]

set_option exponentiation.threshold 600 in
theorem doubled (x p : Nine) (h : num x.val < num p.val) (hp : num p.val < 2 ^ 575) {β} (k : Nine → Result β) {Q} (hk : ∀ r : Nine, num r.val = 2 * num x.val % num p.val → k r ⦃ Q ⦄) :
    (do let a ← modulus.add x x; let r ← modulus.reduce a p; k r) ⦃ Q ⦄ := by
  step as ⟨a, ea⟩; step as ⟨r, er⟩
  rw [Nat.mod_eq_of_lt (by omega)] at ea
  refine hk r ?_
  rw [er, ea, ← two_mul]; split
  · rwa [Nat.mod_eq_of_lt]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem has_spec (c b : U32) (k : ℕ) (h : b.val = 2 ^ k) : curve.Parameters.new.closure.Insts.CoreOpsFunctionFnTupleU32U64.call c b ⦃ r => r.val = c.val / 2 ^ k % 2 ⦄ := by
  simp only [curve.Parameters.new.closure.Insts.CoreOpsFunctionFnTupleU32U64.call, lift, bind_tc_ok, bit c k b h, spec_ok, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (c.val / 2 ^ k) with e | e <;> simp [e]

set_option exponentiation.threshold 600 in
theorem new_spec {C} (K : Kit C) (D : Dump) (Q : NistP.Params) (bits : Usize) (cpu : system.Cpu) (hQ : Q = params384 ∨ Q = params521) (hb : bits.val = Q.bits) {cw} (hD : K.D = forCpu (D.chosen cw) cpu.val)
    {way : Usize} (ch : field.Field.choose bits cpu ⦃ f => (if way.val = 0 then f else { f with set := 0#usize }) = K.f ⦄) (f1 : K.f.bits = bits) (f2 : K.f.limbs.val = (Q.bits + 6) / 60 + 1) (f3 : K.f.entry.val ≤ 22) (f4 : K.f.least.val ≤ 8)
    {l lad top} (lay : layouts.layout K.f way ⦃ Gives K.f.bits.val (K.f.unit.val == 1) top l ⦄) (kn' : lad = false)
    (fit : Fit Q (K.f.unit.val == 1) lad K.f.entry.val K.f.least.val l D top)
    (hw : field.Field.choice K.f ⦃ w => w.val = cw ⦄) (hm : way.val = D.method + 256 * K.layout ∧ D.method ≤ 10 := by exact ⟨by show _ = _ + 256 * 0; decide +kernel, by decide +kernel⟩) : curve.Parameters.new bits cpu way ⦃ c => Params K c ⦄ := by
  unfold curve.Parameters.new
  simp only [one_eq, half_y_eq, rr_eq, cpu_eq, pace_eq, mode_eq, choice_eq, once_eq, secret_eq, bind_tc_ok, machine.SLOT, machine.P, machine.N, machine.HALF, comb.PUBLIC, comb.FROM_START, machine.PACED, machine.WIDE, machine.SPACED, machine.COLD, system.Cpu.DIT, system.Cpu.SB, system.Cpu.PAIRS]
  apply spec_bind ch; intro f0 ef
  have bb : Q.bits = 384 ∨ Q.bits = 521 := by rcases hQ with rfl | rfl <;> simp [params384, params521]
  step as ⟨w, ew⟩
  refine spec_bind (Pₘ := (· = K.f)) (by clear hm; rw [← ef]; split <;> rename_i z <;> simp_all [UScalar.eq_equiv]) ?_; rintro _ rfl
  apply spec_bind parameters_spec; intro a ea
  step as ⟨i, ei⟩
  have li : i.val < 2 := by omega
  step as ⟨a1, e1⟩; step as ⟨p, ep⟩; step as ⟨n, en⟩; step as ⟨b, eb⟩
  have pq : a1.val.map (num ·.val) = [Q.p, Q.n, Q.b, Q.gx, Q.gy] := by
    have := congrArg (·[i.val]?) ea
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < a.val.length by simpa using li), ← e1, Option.map_some] at this
    rcases hQ with rfl | rfl <;> rw [hb] at ei <;> simp only [params384, params521] at ei <;> rw [ei] at this <;> exact Option.some.inj this
  have kp : num p.val = Q.p := by have := congrArg (·[0]?) pq; simpa [ep] using this
  have kn : num n.val = Q.n := by have := congrArg (·[1]?) pq; simpa [en] using this
  have kb : num b.val = Q.b := by have := congrArg (·[2]?) pq; simpa [eb] using this
  obtain ⟨c1, c2, c3, c4, c5⟩ := fit
  have w9 : w.val = (Q.bits + 63) / 64 := by omega
  have wb : 6 ≤ w.val ∧ w.val ≤ 9 := by omega
  clear ea pq ep en eb
  have small : 1 < Q.n ∧ Q.n < 2 ^ 575 ∧ Q.p < 2 ^ 575 ∧ Q.b < Q.p ∧ (∃ x, (Q.p, 0, (Q.bits + 6) / 60 + 1, x) ∈ moduli) ∧ ∃ x, (Q.n, 64 * ((Q.bits + 63) / 64) - 1, (Q.bits + 6) / 60 + 1, x) ∈ moduli := by
    rcases hQ with rfl | rfl
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨15, by decide +kernel⟩, ⟨15, by decide +kernel⟩⟩
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨20, by decide +kernel⟩, ⟨20, by decide +kernel⟩⟩
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := small
  refine doubled b p (by omega) (by omega) _ fun twice tw => ?_
  step as ⟨i1, e1⟩
  step as ⟨s, back, s1, s2, s3⟩
  have z0 : nl s.val = .replicate 170 0 := by rw [s1, e1, Std.Array.repeat_val, nl, List.drop_zero, List.map_replicate]; rfl
  apply spec_bind (modulus_spec s p _ _ _ (by omega) (by rwa [kp, f2]) (kp ▸ c3) (by rw [z0]; decide)); rintro t1 ⟨l1, k1⟩
  have k1 : nl (back t1).val = slots Q.p 0 ((Q.bits + 6) / 60 + 1) (D.constants.getD 9 0) ++ .replicate 131 0 := by
    rw [s3, tail _ _ _ (by rw [Std.Array.property]; scalar_tac), e1, k1, z0, kp, f2]; rfl
  have sl (m a b c) : (slots m a b c).length = 39 := by simp [slots, nine, limbs60]
  step as ⟨i2, e2⟩
  step as ⟨u, back1, u1, u2, u3⟩
  have z1 : nl u.val = .replicate 130 0 := by
    rw [u1, nl, List.map_drop, ← nl, k1, e2, List.drop_append, List.drop_eq_nil_of_le (by rw [sl]; decide), sl]; rfl
  step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
  apply spec_bind (modulus_spec u n _ _ _ (by omega) (by rwa [kn, f2, e4, e3, w9]) (kn ▸ c4) (by rw [z1]; decide)); rintro t2 ⟨l2, k2⟩
  have k2 : nl (back1 t2).val = slots Q.p 0 ((Q.bits + 6) / 60 + 1) (D.constants.getD 9 0) ++ [0] ++
      slots Q.n (64 * ((Q.bits + 63) / 64) - 1) ((Q.bits + 6) / 60 + 1) (D.constants.getD 49 0) ++ .replicate 91 0 := by
    rw [u3, tail _ _ _ (by rw [Std.Array.property]; scalar_tac), e2, k1, k2, z1, kn, f2, e4, e3, w9, List.take_append, List.take_of_length_le (by rw [sl]; decide), sl, List.append_assoc _ (slots ..)]; rfl
  apply spec_bind (lend _); rintro ⟨s4, b4⟩ ⟨l4, k4, h4⟩
  step as ⟨i5, e5⟩; step as ⟨i6, e6⟩; step as ⟨a2, p2⟩; step as ⟨s5, e5'⟩
  apply spec_bind (put_nl _ _ _ (by scalar_tac)); rintro s6 ⟨l6, k6⟩
  apply spec_bind (lend _); rintro ⟨s7, b7⟩ ⟨l7, k7, h7⟩
  step as ⟨i8, e8⟩; step as ⟨i9, e9⟩; step as ⟨a3, p3⟩; step as ⟨s8, e8'⟩
  apply spec_bind (put_nl _ _ _ (by scalar_tac)); rintro s9 ⟨l9, k9⟩
  step as ⟨i11, e11⟩; step as ⟨k5, e5''⟩
  have fb : K.f.bits.val = Q.bits := f1 ▸ hb
  obtain ⟨q0, q1, q2, q3, q4, q5, q7, q8⟩ := c5 (0, 0) (by simp)
  obtain ⟨r0, r1, r2, r3, r4, r5, r7, r8⟩ := c5 (1, 1) (by simp)
  obtain ⟨t0, t1', t2', t3, t4, t5, t7, t8⟩ := c5 (2, 2) (by simp)
  obtain ⟨-, v1, v2, v3, v4, v5, v7, v8⟩ := c5 (3, 1) (by simp)
  rw [← fb, ← kn] at q0 r0 t0
  apply spec_bind (lend _); rintro ⟨s10, b10⟩ ⟨l10, k10, h10⟩
  apply spec_bind (shape_spec _ 0#usize n s10 (fb ▸ bb) f3 f4 (by decide) lay kn' rfl q0 l10); rintro ⟨x0, s11⟩ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a10, a11, l11, k11⟩
  apply spec_bind (lend _); rintro ⟨s12, b12⟩ ⟨l12, k12, h12⟩
  apply spec_bind (shape_spec _ 1#usize n s12 (fb ▸ bb) f3 f4 (by decide) lay kn' rfl r0 l12); rintro ⟨x1, s13⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8, b10', b11, l13, k13⟩
  apply spec_bind (lend _); rintro ⟨s14, b14⟩ ⟨l14, k14, h14⟩
  apply spec_bind (shape_spec _ 2#usize n s14 (fb ▸ bb) f3 f4 (by decide) lay kn' rfl t0 l14); rintro ⟨x2, s15⟩ ⟨d1, d2, d3, d4, d5, d6, d7, d8, d10, d11, l15, k15⟩
  rw [fb] at a1 a2 a3 a8 a10 a11 k11 b1 b2 b3 b8 b10' b11 k13 d1 d2 d3 d8 d10 d11 k15
  have sh : let E := forCpu (D.chosen cw) cpu.val; Shaped E 0 2 x0 ∧ (Shaped E 1 1 x1 ∧ Shaped E 3 1 x1) ∧ Shaped E 2 1 x2 ∧ Shaped E 0 1 { x0 with sides := 1#usize, join := 0#usize } :=
    ⟨⟨a1.trans q1, by rw [a3, a11]; exact q3, a2.trans q2, a4, a5, a6, a7.trans q4, a8.trans q5, a10.trans q7, a11.trans q8⟩,
      ⟨⟨b1.trans r1, by rw [b3, b11]; exact r3, b2.trans r2, b4, b5, b6, b7.trans r4, b8.trans r5, b10'.trans r7, b11.trans r8⟩,
        ⟨b1.trans v1, by rw [b3, b11]; exact v3, b2.trans v2, b4, b5, b6, b7.trans v4, b8.trans v5, b10'.trans v7, b11.trans v8⟩⟩,
      ⟨d1.trans t1', by rw [d3, d11]; exact t3, d2.trans t2', d4, d5, d6, d7.trans t4, d8.trans t5, d10.trans t7, d11.trans t8⟩,
      ⟨a1.trans q1, by rw [a3, a11]; exact q3, a2.trans q2, a4, rfl, a6, a7.trans q4, a8.trans q5, rfl, a11.trans q8⟩⟩
  clear c5 q0 q1 q2 q3 q4 q5 q7 q8 r0 r1 r2 r3 r4 r5 r7 r8 t0 t1' t2' t3 t4 t5 t7 t8 v1 v2 v3 v4 v5 v7 v8 a1 a2 a3 a4 a5 a6 a7 a8 a10 a11 b1 b2 b3 b4 b5 b6 b7 b8 b10' b11 d1 d2 d3 d4 d5 d6 d7 d8 d10 d11
  apply spec_bind (lend _); rintro ⟨s16, b16⟩ ⟨l16, k16, h16⟩
  step as ⟨i15, e15⟩; step as ⟨y3, p3'⟩; step as ⟨y4, p4⟩; step as ⟨y5, p5⟩; step as ⟨s17, e17⟩
  apply spec_bind (put_nl _ _ _ (by scalar_tac)); rintro s18 ⟨l18, k18⟩
  step as ⟨i18, e18⟩; step as ⟨y10, e10⟩; step as ⟨o1, d1'⟩; step as ⟨o2, d2'⟩; step as ⟨o3, d3'⟩; step as ⟨o4, d4'⟩; step as ⟨y12, e12⟩
  apply spec_bind (has_spec cpu _ 6 (by simp [system.Cpu.PACED])); intro j18 g18; step as ⟨j19, g19⟩; step as ⟨j20, g20⟩
  apply spec_bind (has_spec cpu _ 7 (by simp [system.Cpu.WIDE])); intro j21 g21; step as ⟨j22, g22⟩; step as ⟨j23, g23⟩
  apply spec_bind (has_spec cpu _ 9 (by simp [system.Cpu.SPACED])); intro j24 g24; step as ⟨j25, g25⟩; step as ⟨j27, g27⟩; step as ⟨y11, e23⟩
  apply spec_bind hw; intro cv ec; step as ⟨y13, e24⟩
  refine doubled twice p (by rw [tw]; exact Nat.mod_lt _ (by omega)) (by omega) _ fun four fo => (spec_ok _).2 ?_
  simp only at *
  have half : num y5.val = (Q.p + 1) / 2 := by rw [p5, p4, p3', kp, Nat.mod_eq_of_lt (by omega)]; rfl
  have all : nl s18.val = constants Q.bits (K.f.unit.val == 1) lad l Q.p Q.n (D.constants.getD 9 0) (D.constants.getD 49 0) := by
    rw [k18, k16, h14 _ l15, k15, k14, h12 _ l13, k13, k12, h10 _ l11, k11, k10, e5'', show ∀ (k : Std.Array U64 170#usize), nl (k.set i11 1#u64).val = (nl k.val).set 100 1 by simp [nl, List.map_set, e11],
      h7 _ (l9.trans l7), k9, k7, h4 _ (l6.trans l4), k6, k4, k2, e17, e8', e5', e15, e8, e5]
    simp only [Std.Array.val_to_slice, nl_nine, half, p2, p3, kn, e6, e9, e3, w9]
    rfl
  refine ⟨rfl, by rw [hD]; exact hm, ⟨_, _, _, _, Std.Array.make_val _ _ rfl, ?_⟩, ?_, by rw [hD, fo, tw, kb, kp, Nat.mul_mod_mod, ← mul_assoc]; exact c2.symm⟩ <;> rw [hD]
  · exact sh
  · have w22 : j27.val = 4 + cpu.val / 64 % 4 + cpu.val / 512 % 2 * 8 := by omega
    have md : o4.val = cpu.val &&& 280 := by rw [d4', U32.cast_U64_val_eq, d3', UScalar.val_and, d2', UScalar.val_or, d1', UScalar.val_or]; rfl
    have set (k : Std.Array U64 170#usize) (j x) : nl (k.set j x).val = (nl k.val).set j.val x.val := by simp [nl, List.map_set]
    rw [e24, set, e23, set, e12, set, e10, set, h16 _ (l18.trans l16), all, ← c1, w22, md, e18, U32.cast_U64_val_eq, ec]
    exact List.ext_getElem? fun j => by simp only [forCpu, Dump.chosen, List.getElem?_set, List.length_set, show (109#usize).val = 109 from rfl, show (119#usize).val = 119 from rfl, show (129#usize).val = 129 from rfl, show (169#usize).val = 169 from rfl]; split_ifs <;> first | rfl | omega

end NistP.Small.Aeneas.Param
