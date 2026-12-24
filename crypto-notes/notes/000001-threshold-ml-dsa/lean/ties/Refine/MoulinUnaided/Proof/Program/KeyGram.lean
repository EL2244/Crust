import Refine.MoulinUnaided.Proof.Program.KeyTest
import Refine.MoulinUnaided.Proof.Program.Placed
/-! # src/keygen/program.rs: the slots of the key, the rows of t and the Gram values -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open _root_.Moulin.Proof (ntt intt)
open _root_.MoulinUnaided.Box (nth meet)
open _root_.Moulin.Proof (poly ntts)
variable {V : View} {R : Run} {p : program.Program} {ls : List Lab} {h c n : ℕ} {X Y : ℕ → Lin} {u v : program.Wires}

theorem deref_is {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp
/-- Slot i of a vector of polynomials. -/
def slotted (X : ℕ → Lin) (i : ℕ) : Lin := ntt (fun e => X (256 * (i / 256) + e)) (.ofNat _ i)
theorem block_sum {m b : ℕ} (hb : b < m) (a : ℕ → Fp) :
    ∑ j ∈ range (256 * m), (if b = j / 256 then a (j % 256) else 0) • X j = ∑ e : Fin 256, a e • X (256 * b + e) := by
  rw [← sum_subset (s₁ := Ico (256 * b) (256 * b + 256)) (fun j hj => by rw [mem_Ico] at hj; rw [mem_range]; omega)
    (fun j _ hj => by rw [mem_Ico] at hj; rw [if_neg (by omega), zero_smul]), sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    sum_range]
  exact sum_congr rfl fun e _ => by rw [if_pos (by omega), show (256 * b + e.val) % 256 = e by omega]
theorem slotted_nth {m : ℕ} (x : Common.Vec m Lin) (b : Fin m) (k : Fin 256) (e : ∀ i : Fin 256, X (256 * (n + b) + i) = nth x (256 * b + i)) :
    slotted X (256 * (n + b) + k) = ntt (poly x b) k := by
  rw [slotted, show (256 * (n + b) + k.val) / 256 = n + b by omega, Ord.ofNat_eq k (by omega)]
  refine congrArg (ntt · k) (funext fun i => ?_)
  rw [e, nth, dif_pos (by have := b.2; omega)]
  exact congrArg x (Fin.ext (by simp [finProdFinEquiv_apply_val, add_comm]))
theorem whole_low (x : Moulin.Proof.Both Lin) (b : Fin 5) (k : Fin 256) : slotted (MoulinUnaided.Layout.whole x) (256 * b + k) = ntt (poly x.1 b) k := by
  simpa using slotted_nth (X := MoulinUnaided.Layout.whole x) (n := 0) x.1 b k fun i => by rw [MoulinUnaided.Layout.whole, if_pos (by omega), Nat.zero_add]
theorem whole_slots (x : Moulin.Proof.Both Lin) {i : ℕ} (hi : i < 2816) : MoulinUnaided.Layout.whole (MoulinUnaided.Layout.slots x) i = slotted (MoulinUnaided.Layout.whole x) i := by
  rw [MoulinUnaided.Layout.whole]
  split_ifs with z
  · have := whole_low x ⟨i / 256, by omega⟩ ⟨i % 256, by omega⟩
    simp only [Nat.div_add_mod] at this
    rw [nth, dif_pos z, this]; rfl
  · have := slotted_nth (X := MoulinUnaided.Layout.whole x) (n := 5) x.2 ⟨(i - 1280) / 256, by omega⟩ ⟨(i - 1280) % 256, by omega⟩ fun j => by
      rw [MoulinUnaided.Layout.whole, if_neg (by omega)]; exact congrArg _ (by omega)
    rw [show 256 * (5 + (⟨(i - 1280) / 256, by omega⟩ : Fin 6).val) + (⟨(i - 1280) % 256, by omega⟩ : Fin 256).val = i by
      dsimp only; omega] at this
    rw [nth, dif_pos (by omega), this]; rfl
/-- The twin of number t, and its product. -/
abbrev gmTwin (t : ℕ) : Factors := .gm (.ofNat _ (t / 128)) (.ofNat _ t)
abbrev gmProd (V : View) (t : ℕ) : Lin := V.twins (.left (gmTwin t)) (.right (gmTwin t)) (.twin (gmTwin t))
theorem paired_eq (k : Fin 256) : MoulinUnaided.Layout.paired 1 16 V.mirror k =
    ∑ b ∈ range 11, (if b < 5 then 1 else 16 : Fp) • gmProd V (128 * b + if k.val < 128 then k.val else 255 - k.val) := by
  have one (b : ℕ) (hb : b < 11) : V.mirror (k.val + 256 * b) = gmProd V (128 * b + if k.val < 128 then k.val else 255 - k.val) := by
    have : Factors.gm (.ofNat 11 ((k.val + 256 * b) / 256)) (.ofNat 128 (min ((k.val + 256 * b) % 256) (255 - (k.val + 256 * b) % 256))) =
        gmTwin (128 * b + if k.val < 128 then k.val else 255 - k.val) := by
      refine congrArg₂ Factors.gm (Fin.ext ?_) (Fin.ext ?_) <;> simp only [Fin.val_ofNat] <;> split_ifs <;> omega
    simp only [View.mirror, this]
  generalize V.mirror = m at one
  generalize gmProd V = G at one
  rw [show 11 = 5 + 6 from rfl, sum_range_add, sum_range, sum_range]
  simp only [MoulinUnaided.Layout.paired, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_sum, poly, finProdFinEquiv_apply_val]
  refine congrArg₂ (· + ·) (sum_congr rfl fun b _ => ?_) (sum_congr rfl fun b _ => ?_)
  · rw [if_pos b.2, ← one b (by omega)]
  · rw [if_neg (by omega), ← one (5 + b) (by omega), show 1280 + (k.val + 256 * b.val) = k.val + 256 * (5 + b.val) by omega]
/-- The ties of the rows of t. -/
abbrev tzRow (r : ℕ) : RowId := .tz (.ofNat _ (r / 2), .ofNat _ r)
abbrev tzTies : List Lab := ties (512 * 8) fun i => maskAt (tzRow (i / 8)) (i % 8)
theorem key_params {params k} (e : ParamsAre params k) : params.key = .Fips204 ∧ params.caps.val = [181888#u64, 3184000000#u64] ∧
    (params.scales = Array.make 2#usize [5#i64, 20#i64] ∨ params.scales = Array.make 2#usize [6#i64, 24#i64]) := by
  cases k
  · unfold ParamsAre moulin_core.params.FIPS_SMALL at e
    obtain ⟨_, e⟩ := Second.bind_some e; obtain ⟨_, e⟩ := Second.bind_some e; obtain ⟨_, e⟩ := Second.bind_some e
    obtain ⟨_, e⟩ := Second.bind_some e
    obtain rfl := Result.ok_injective e; exact ⟨rfl, rfl, .inl rfl⟩
  · unfold ParamsAre moulin_core.params.FIPS_LARGE at e
    obtain ⟨_, e⟩ := Second.bind_some e; obtain ⟨_, e⟩ := Second.bind_some e; obtain ⟨_, e⟩ := Second.bind_some e
    obtain ⟨_, e⟩ := Second.bind_some e
    obtain rfl := Result.ok_injective e; exact ⟨rfl, rfl, .inr rfl⟩

variable [Ext]
theorem n_is : moulin_core.ntt.N.val = 256 := by unfold moulin_core.ntt.N; rfl
theorem gram_is : placement.GRAM.val = 128 := by unfold placement.GRAM; rfl
theorem part_is : moulin_core.params.PART_1.val = 5 := by unfold moulin_core.params.PART_1; rfl
theorem polys_is : moulin_core.params.POLYNOMIALS.val = 11 := by unfold moulin_core.params.POLYNOMIALS; rfl
theorem gram_weights_spec {params k} (e : ParamsAre params k) : keygen.program.gram_weights params ⦃ y =>
    Word y.1.val[0]! (1 : Fp) ∧ Word y.1.val[1]! (16 : Fp) ∧ Word y.2 (1 : Fp) ⦄ := by
  obtain ⟨key, -, sc⟩ := key_params e
  unfold keygen.program.gram_weights online.gram_form
  simp only [moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, key, decide_true, bind_tc_ok, if_true]
  refine spec_bind (show _ ⦃ (w : Array I64 2#usize) => w.val[0]!.val = 1 ∧ w.val[1]!.val = 16 ⦄ from ?_) fun w ⟨w0, w1⟩ => ?_
  · unfold moulin_core.statistic.Gram.weights
    rcases sc with sc | sc <;> rw [sc] <;> step* <;> simp_all <;> scalar_tac
  step as ⟨a, ha⟩
  refine spec_bind (fp_from_i64 a) fun f hf => ?_
  step as ⟨b, hb⟩
  refine spec_bind (fp_from_i64 b) fun f1 hf1 => ?_
  simp only [moulin_core.statistic.Gram.to_scale_free, bind_tc_ok]
  refine spec.ret ⟨hf.congr ?_, hf1.congr ?_, fp_one⟩
  · rw [ha, ← getElem!_pos w.val 0 (by simp), w0]; rfl
  · rw [hb, ← getElem!_pos w.val 1 (by simp), w1]; rfl
variable (s : St V R p ls h c)
include s
theorem m_ntt {m : ℕ} (hu : Means V R p u (256 * m) X) (hc : c + (256 * m + 2) < 2 ^ 31) :
    p.map u .Ntt ⦃ r => Go V R p r.2 ls [] h c (256 * m + 2) ∧ Means V R r.2 r.1 (256 * m) (slotted X) ∧ (Rdys p u → Rdys r.2 r.1) ⦄ :=
  spec_mono (m_map s hu (Dvd.intro _ rfl) hc) fun _ ⟨g, b, y⟩ => ⟨g, b.ext fun i hi =>
    block_sum (by omega) fun e => psi ^ ((2 * (i % 256) + 1) * e), y⟩
theorem gram_values_spec (hu : Means V R p u 1408 (gmProd V)) (ru : Rdys p u) {w : Array U64 2#usize}
    (w0 : Word w.val[0]! (1 : Fp)) (w1 : Word w.val[1]! (16 : Fp)) (hc : c + 2 ^ 12 < 2 ^ 31) :
    keygen.program.gram_values p u w ⦃ y => Go V R p y.2 ls [] h c (2 ^ 12) ∧
      Means V R y.2 y.1 128 (fun i => V.gm (.ofNat _ i)) ∧ Rdys y.2 y.1 ⦄ := by
  unfold keygen.program.gram_values keygen.program.gram_values_loop0
  let I (k : ℕ) (l : alloc.vec.Vec program.Input) : Prop := l.val.length = k ∧ ∀ j < k,
    (Means V R p l.val[j]!.wires 128 (fun i => gmProd V (128 * j + i)) ∧
      Scales R p l.val[j]!.factor 0 128 fun _ => if j < 5 then 1 else 16) ∧ Rdys p l.val[j]!.wires
  refine spec_bind (index_loop _ I (I 11) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun ins ⟨len, hins⟩ => ?_
  · rintro b it it' l hb e ⟨len, hl⟩
    rw [polys_is] at hb
    simp only [keygen.program.gram_values_loop0.body, e, bind_tc_ok]
    refine spec_bind (show _ ⦃ (f : U64) => Word f (if b.val < 5 then 1 else 16 : Fp) ⦄ from ?_) fun f hf => ?_
    · by_cases z : b < moulin_core.params.PART_1
      · rw [if_pos z, if_pos (part_is ▸ z)]
        step as ⟨a, ha⟩; rw [ha, ← getElem!_pos w.val 0 (by simp)]; exact w0
      · rw [if_neg z, if_neg (part_is ▸ z)]
        step as ⟨a, ha⟩; rw [ha, ← getElem!_pos w.val 1 (by simp)]; exact w1
    have := gram_is
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [gram_is] at hi hi2
    refine spec_bind (m_slice s.good.toFormed hu (by omega) (by omega)) fun x ⟨hx, rx⟩ => ?_
    rw [show i2.val - i.val = 128 by omega, hi] at hx
    refine spec_bind (factor_number R p 0 128 hf) fun fa hfa => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨_, rfl, by simp [el, len], fun j hj => ?_⟩
    rw [el]
    exact snoc_get (P := fun j (a : program.Input) => (Means V R p a.wires 128 (fun i => gmProd V (128 * j + i)) ∧
      Scales R p a.factor 0 128 fun _ => if j < 5 then 1 else 16) ∧ Rdys p a.wires) len hj (hl j) ⟨⟨hx, hfa⟩, rx ru⟩
  · rintro it it' l e hl
    simp only [keygen.program.gram_values_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, polys_is ▸ hl⟩
  refine spec_bind (m_lanes s (inputs := ins.deref) (m := 11) (top := 0) (by simpa using len) (by decide) (Nat.zero_le _)
    (n := 128) (F := fun j _ => if j < 5 then 1 else 16) (Z := fun j i => gmProd V (128 * j + i))
    (fun j hj => deref_is ins ▸ (hins j hj).1) (by omega)) ?_
  rintro ⟨half, p1⟩ ⟨g1, hh, rh⟩
  replace rh := rh (Nat.zero_le _) fun j hj => deref_is ins ▸ (hins j hj).2
  unfold keygen.program.gram_values_loop1
  refine spec_bind (wire_loop (V := V) (R := R) (p := p1) (rdy := True) (X := nth (MoulinUnaided.Layout.paired 1 16 V.mirror)) _ n_is rfl id
    (fun k it it' l hk e len => ?_) fun it it' l e => ?_) ?_
  · simp only [keygen.program.gram_values_loop1.body, e, bind_tc_ok]
    rw [nth, dif_pos hk, paired_eq]
    show spec (if k < placement.GRAM then _ else _) _
    by_cases z : k < placement.GRAM
    · have z' : k.val < 128 := gram_is ▸ z
      simp only [if_pos z, if_pos z']
      exact spec_bind (m_at g1.st0.good.toFormed hh z') fun a ha =>
        spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨l', a, rfl, el, ha.1, fun _ => ha.2 rh⟩
    · have z' : ¬ k.val < 128 := gram_is ▸ z
      simp only [if_neg z, if_neg z']
      have := n_is
      step as ⟨i, hi⟩
      step as ⟨k1, hk1⟩
      refine spec_bind (m_at g1.st0.good.toFormed hh (by omega)) fun a ha =>
        spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨l', a, rfl, el, ?_, ha.2 rh⟩
      rw [show 255 - k.val = k1.val by omega]; exact ha.1
  · simp only [keygen.program.gram_values_loop1.body, e, bind_tc_ok]; rfl
  rintro l ⟨_, rfl, hl⟩
  refine spec_bind (m_list g1.st0 (l := l.deref) (deref_is l ▸ hl) (by omega)) ?_
  rintro ⟨sl, p2⟩ ⟨g2, hs, rs⟩
  refine spec_bind (m_map g2.st0 hs (m := .InverseNtt) (dvd_refl 256) (by omega)) ?_
  rintro ⟨x, p3⟩ ⟨g3, hx, rx⟩
  refine spec_bind (m_slice g3.st0.good.toFormed hx (by simp) (by rw [gram_is]; decide)) fun y ⟨hy, ry⟩ => ?_
  rw [gram_is] at hy
  refine spec.ret ⟨.of0 ((g1.later.trans g2.later).trans g3.later) g3.st0 (by omega), Means.ext hy fun i hi => ?_, ry (rx (rs trivial))⟩
  rw [ofNat_lt hi, View.gm, nth, dif_pos (show i < 256 by omega), intt, smul_sum, sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [show (0#usize : Usize).val + i = i from Nat.zero_add i, mat, if_pos (by omega), nth, dif_pos j.2, smul_smul,
    Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt (show i < 256 by omega)]; rfl
variable (T : Told V R)
include T
theorem gram_products_spec (hu : Means V R p u 2816 (MoulinUnaided.Layout.whole (MoulinUnaided.Layout.slots V.s))) (ru : Rdys p u) {m : Array program.Wires 2#usize}
    (m0 : Names V p m.val[0]! 1408 fun t => .mask (.left (gmTwin t))) (m1 : Names V p m.val[1]! 1408 fun t => .mask (.right (gmTwin t)))
    (hp : ls ++ twinTies 1408 gmTwin <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    keygen.program.gram_products p u m ⦃ y => Go V R p y.2 ls (twinTies 1408 gmTwin) h c (2 ^ 16) ∧ Means V R y.2 y.1 1408 (gmProd V) ⦄ := by
  unfold keygen.program.gram_products keygen.program.gram_products_loop
  have := gram_is; have := polys_is; have := n_is
  step as ⟨n, hn⟩
  replace hn : n.val = 1408 := by rw [hn, polys_is, gram_is]
  let I (k : ℕ) (l : alloc.vec.Vec U32 × alloc.vec.Vec U32) : Prop :=
    Wired V R p l.1.val k (fun i => MoulinUnaided.Layout.whole (MoulinUnaided.Layout.slots V.s) (256 * (i / 128) + i % 128)) True ∧
    Wired V R p l.2.val k (fun i => MoulinUnaided.Layout.whole (MoulinUnaided.Layout.slots V.s) (256 * (i / 128) + (255 - i % 128))) True
  refine spec_bind (index_loop _ I (I 1408) _ _ _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
    have la : a.val.length = i.val := ha.1
    have lb : b.val.length = i.val := hb.1
    simp only [keygen.program.gram_products_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
    rw [gram_is] at h1 h3; rw [n_is] at h2
    refine spec_bind (m_at s.good.toFormed hu (by omega)) fun w hw => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun a' ea => ?_
    step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨i9, h9⟩
    rw [gram_is] at h5 h9; rw [n_is] at h6 h7
    step as ⟨i10, h10⟩
    refine spec_bind (m_at s.good.toFormed hu (by omega)) fun w' hw' => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun b' eb => spec.ret ⟨_, rfl,
      ea ▸ ha.push ⟨?_, fun _ => hw.2 ru⟩, eb ▸ hb.push ⟨?_, fun _ => hw'.2 ru⟩⟩
    · rw [show 256 * (i.val / 128) + i.val % 128 = i4.val by omega]; exact hw.1
    · rw [show 256 * (i.val / 128) + (255 - i.val % 128) = i10.val by omega]; exact hw'.1
  · rintro it it' ⟨a, b⟩ e hl
    simp only [keygen.program.gram_products_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hn ▸ hl⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (m_list s (l := a.deref) (deref_is a ▸ ha) (by omega)) ?_
  rintro ⟨l, p1⟩ ⟨g1, hl, rl⟩
  refine spec_bind (m_list g1.st0 (l := b.deref) (deref_is b ▸ hb.mono g1.later) (by omega)) ?_
  rintro ⟨r, p2⟩ ⟨g2, hr, rr⟩
  have l2 := g1.later.trans g2.later
  step as ⟨w0, e0⟩
  step as ⟨w1, e1⟩
  rw [← getElem!_pos m.val _ (by simp)] at e0 e1
  subst e0 e1
  refine spec_mono (twin_ties T g2.st0 (hl.mono g2.later) hr ((rl trivial).mono hl.valid g2.later) (rr trivial) (m0.mono l2) (m1.mono l2)
    hp (fun i hi => ?_) (by omega)) fun y ⟨g3, hy⟩ => ⟨.of (l2.trans g3.later) g3.st (by omega), hy⟩
  simp only [View.tiedTo, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (show i / 128 < 11 by omega)]; exact ⟨rfl, rfl⟩
theorem carry_t_spec (hk : V.k = .keygen) {S} (a : Carried V S 512 8 tzRow ls) (hu : Means V R p u 2816 (MoulinUnaided.Layout.whole (MoulinUnaided.Layout.slots V.s))) (ru : Rdys p u)
    (hv : Means V R p v 1536 (slotted (nth V.rest))) (rv : Rdys p v) (hp : ls ++ tzTies <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    keygen.program.carry_t p S u v ⦃ y => Go V R p y.1 ls tzTies h c (2 ^ 16) ∧ Carried V y.2 512 8 tzRow (ls ++ tzTies) ⦄ := by
  unfold keygen.program.carry_t keygen.program.carry_t_loop0
  let I (k : ℕ) (y : program.Program × alloc.vec.Vec program.Wires) : Prop := Go V R p y.1 ls [] h c (513 * k) ∧
    y.2.val.length = k ∧ ∀ j < k, Means V R y.1 y.2.val[j]! 512 (fun r => V.masked (tzRow r) j) ∧ Rdys y.1 y.2.val[j]!
  have eight : placement.T_MASKS.val = 8 := by unfold placement.T_MASKS; rfl
  have rows : placement.T_ROWS.val = 512 := by unfold placement.T_ROWS; rfl
  refine spec_bind (index_loop _ I (I 8) _ _ _ (by simp) ⟨Go.refl s, rfl, by simp⟩ ?_ ?_) ?_
  · rintro j it it' ⟨p1, l⟩ hj e ⟨g, len, hl⟩
    rw [eight] at hj
    dsimp only at g len hl
    simp only [keygen.program.carry_t_loop0.body, e, bind_tc_ok]
    unfold keygen.program.carry_t_loop0_loop0
    refine spec_bind (wire_loop (V := V) (R := R) (p := p1) (rdy := True) (X := fun r => V.masked (tzRow r) j) _ rows rfl id
      (fun r jt jt' w hr e len => ?_) fun jt jt' w e => ?_) ?_
    · simp only [keygen.program.carry_t_loop0_loop0.body, e, bind_tc_ok]
      have := n_is; have := part_is
      show spec (if j < moulin_core.params.PART_1 then _ else _) _
      by_cases z : j < moulin_core.params.PART_1
      · have z' : j.val < 5 := part_is ▸ z
        rw [if_pos z]
        step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
        rw [n_is] at hi
        refine spec_bind (m_at g.st0.good.toFormed (hu.mono g.later) (by omega)) fun x hx =>
          spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun w' ew => spec.ret ⟨w', x, rfl, ew, ?_,
            hx.2 (ru.mono hu.valid g.later)⟩
        rw [View.masked, if_pos z', nth, dif_pos z']
        refine (congrArg (IsL V R p1 x) ?_).mp hx.1
        rw [whole_slots _ (by omega), show i2.val = 256 * (⟨j, z'⟩ : Fin 5).val + (Fin.ofNat 256 (r.val / 2)).val by
          simp only [Fin.val_ofNat]; omega, whole_low]; rfl
      · have z' : ¬ j.val < 5 := part_is ▸ z
        rw [if_neg z]
        step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
        rw [part_is] at h3
        step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
        rw [n_is] at h4
        step as ⟨i6, h6⟩
        refine spec_bind (m_at g.st0.good.toFormed (hv.mono g.later) (by omega)) fun x hx =>
          spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun w' ew => spec.ret ⟨w', x, rfl, ew, ?_,
            hx.2 (rv.mono hv.valid g.later)⟩
        rw [View.masked, if_neg z', nth, dif_pos (show j.val - 5 < 3 by omega)]
        refine (congrArg (IsL V R p1 x) ?_).mp hx.1
        rw [show i6.val = 256 * (0 + (finProdFinEquiv (Fin.ofNat 2 r.val, (⟨j.val - 5, by omega⟩ : Fin 3))).val) +
          (Fin.ofNat 256 (r.val / 2)).val by simp only [finProdFinEquiv_apply_val, Fin.val_ofNat]; omega,
          slotted_nth (m := 6) V.rest _ _ fun _ => by rw [Nat.zero_add]]; rfl
    · simp only [keygen.program.carry_t_loop0_loop0.body, e, bind_tc_ok]; rfl
    rintro w ⟨_, rfl, hw⟩
    refine spec_bind (m_list g.st0 (l := w.deref) (deref_is w ▸ hw) (by omega)) ?_
    rintro ⟨x, p2⟩ ⟨g2, hx, rx⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨_, rfl,
      .of0 (g.later.trans g2.later) g2.st0 (by omega), by simp [el, len], fun i hi => ?_⟩
    show Means V R p2 l'.val[i]! 512 _ ∧ Rdys p2 l'.val[i]!
    rw [el]
    exact snoc_get (P := fun j a => Means V R p2 a 512 (fun r => V.masked (tzRow r) j) ∧ Rdys p2 a) len hi
      (fun z => ⟨(hl i z).1.mono g2.later, (hl i z).2.mono (hl i z).1.valid g2.later⟩) ⟨hx, rx trivial⟩
  · rintro it it' ⟨p1, l⟩ e hl
    simp only [keygen.program.carry_t_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, eight ▸ hl⟩
  rintro ⟨p1, l⟩ ⟨g, len, hl⟩
  have ez : (ties (512 * 8) fun i => maskAt (tzRow (i / 8)) ((0#usize : Usize).val + i % 8)) = tzTies :=
    congrArg _ (funext fun i => congrArg _ (Nat.zero_add _))
  refine spec_bind (carry_in_rows_spec T g.st0 a (m := 8) (first := 0#usize) (by decide) (by decide) (vs := l.deref) (deref_is l ▸ len)
    (Y := fun j r => V.masked (tzRow r) j) (fun j hj => by rw [deref_is]; exact ⟨(hl j hj).1, (hl j hj).2, fun _ _ => congrArg _ (Nat.zero_add _)⟩)
    (ez ▸ hp) (by omega)) ?_
  rintro ⟨S', p2⟩ hy
  simp only [ez] at hy
  exact spec.ret ⟨.of (g.later.trans hy.1.later) hy.1.st (by omega), hy.2⟩
end Refine.MoulinUnaided.Prog
