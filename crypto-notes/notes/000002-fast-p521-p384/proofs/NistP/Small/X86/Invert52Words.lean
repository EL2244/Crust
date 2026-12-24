import NistP.Small.Check.Invert52
import NistP.Cert.Inv.NeonShort
import NistP.Cert.Inv.Front
/-! # INVERT with IFMA: between the groups of steps -/
namespace NistP.Small.X86.Inv52
open Isa NistP.Inversion NistP.Cert.Inv.Neon
variable {F : Calls} {a b : W} {x y : ℤ} {k : ℕ}

def lo52 (a b : W) : W := Op.eval .mul52lo a b 0
def u32 (a b : W) : W := Op.eval .mul32u a b 0
def s32 (a b : W) : W := Op.eval .mul32s a b 0

theorem md_nat {n : ℕ} (hk : k ≤ 64) (h : (2 : ℤ) ^ k ∣ n - x) : Md k (BitVec.ofNat 64 n) x := (Md.word hk (n : ℤ)).congr h
theorem md_mod {j : ℕ} (hk : k ≤ j) (h : Md k a x) : (2 : ℤ) ^ k ∣ (a.toNat % 2 ^ j : ℕ) - x := by
  have : (2 : ℤ) ^ k ∣ (a.toNat % 2 ^ j : ℕ) - a.toNat := by push_cast; rw [← neg_sub]; exact ((pow_dvd_pow 2 hk).trans Int.dvd_self_sub_emod).neg_right
  simpa using this.add h
theorem dvd_mul2 {m p q : ℤ} (h : m ∣ p - x) (g : m ∣ q - y) : m ∣ p * q - x * y := by convert (h.mul_right q).add (g.mul_left x) using 1; ring
theorem md_lo52 (h : Md k a x) (g : Md k b y) (hk : k ≤ 52 := by omega) : Md k (lo52 a b) (x * y) := by
  refine md_nat (by omega) ?_
  have := dvd_mul2 (md_mod hk h) (md_mod hk g)
  rw [← Nat.cast_mul] at this
  generalize a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) = n at this ⊢
  have e : (2 : ℤ) ^ k ∣ (n % 2 ^ 52 : ℕ) - n := by push_cast; rw [← neg_sub]; exact ((pow_dvd_pow 2 hk).trans Int.dvd_self_sub_emod).neg_right
  simpa using e.add this
theorem md_u32 (h : Md k a x) (g : Md k b y) (hk : k ≤ 32 := by omega) : Md k (u32 a b) (x * y) :=
  md_nat (by omega) (by rw [Nat.cast_mul]; exact dvd_mul2 (md_mod hk h) (md_mod hk g))
theorem md_sval (h : Md 32 a x) (hx : |x| ≤ 2 ^ 30) : a.sval 32 = x := by
  rw [abs_le] at hx; simp only [W.sval]; unfold Md at h; split <;> omega
theorem s32_eq (h : Md 32 a x) (g : Md 32 b y) (hx : |x| ≤ 2 ^ 30) (hy : |y| ≤ 2 ^ 30) : s32 a b = word (x * y) := by
  simp only [s32, Op.eval, md_sval h hx, md_sval g hy]; rfl
theorem md_cut {lo len : ℕ} (h : Md (lo + k) a x) (h1 : k ≤ len) (h2 : len ≤ 64) : Md k (c1 a lo len) (x / 2 ^ lo) := by
  obtain ⟨n, e⟩ := h
  unfold Md; rw [c1_toNat _ _ h2]; push_cast
  rw [show (a.toNat : ℤ) = x + 2 ^ lo * (2 ^ k * n) by rw [pow_add] at e; linear_combination e, Int.add_mul_ediv_left _ _ (by positivity)]
  have : (2 : ℤ) ^ k ∣ (x / 2 ^ lo + 2 ^ k * n) - (x / 2 ^ lo + 2 ^ k * n) % 2 ^ len := (pow_dvd_pow 2 h1).trans Int.dvd_self_sub_emod
  convert (Dvd.intro n rfl).sub this using 1; ring
theorem md_t32 (h : Md 32 a (64 * x)) : t32W a = word (64 * (x % 2 ^ 26)) := by
  have := word_toNat (64 * (x % 2 ^ 26))
  apply BitVec.eq_of_toNat_eq; rw [t32W, c1_toNat _ _ (by omega)]; unfold Md at h; omega
theorem md_up (h : Md 32 a x) : Md 32 (upW a 20 44) (2 ^ 20 * x) := by
  obtain ⟨n, h⟩ := h
  exact ((Md.up (k := 20) (len := 44) (x := a.toNat) (by simp [Md]) (by omega)).mono (by omega)).congr ⟨2 ^ 20 * n, by linear_combination 2 ^ 20 * h⟩
theorem md_w (x : ℤ) (hk : k ≤ 64 := by omega) : Md k (word x) x := Md.word hk x

/-- na = 2^20·i and nb = g·i for i = −1/f. -/
def Ratio (f g : ℤ) (na nb : W) : Prop := ∃ i, (2 : ℤ) ^ 32 ∣ i * f + 1 ∧ Md 32 na (2 ^ 20 * i) ∧ Md 32 nb (g * i)

theorem ratio_spec {f g : ℤ} (ho : f % 2 = 1) (hf : 0 ≤ f ∧ f < 2 ^ 26) (hg : 0 ≤ g ∧ g < 2 ^ 26) :
    ∃ na nb, ratio.eval F [word (64 * f), word (64 * g)] = [na, nb] ∧ Ratio f g na nb := by
  have e (a h : W) : ratio.eval F [a, h] = let f := c1 a 6 58; let i := (c1 a 5 59 + f) ^^^ 0xfffffffffffffffc#64; let e := 1 + lo52 i f; let e2 := u32 e e
      let i := i + lo52 i e; let i := i + lo52 i e2; let i := i + lo52 i (u32 e2 e2); [upW i 20 44, u32 i (c1 h 6 58)] := by kernel_rfl
  have c6 (z : ℤ) : Md 32 (c1 (word (64 * z)) 6 58) z := by simpa using md_cut (lo := 6) (k := 32) (len := 58) (md_w (64 * z)) (by omega) (by omega)
  have c5 : Md 32 (c1 (word (64 * f)) 5 59) (2 * f) := by
    have := md_cut (lo := 5) (k := 32) (len := 59) (md_w (64 * f)) (by omega) (by omega); rwa [show 64 * f / 2 ^ 5 = 2 * f by omega] at this
  refine ⟨_, _, e _ _, ?_⟩
  have s := start_neg ho (x := c1 (word (64 * f)) 5 59 + c1 (word (64 * f)) 6 58) (by have := c5.add (by omega) (c6 f); unfold Md at this; omega)
  generalize _ ^^^ 0xfffffffffffffffc#64 = i at s ⊢
  have hi : Md 32 i i.toNat := by simp [Md]
  generalize (i.toNat : ℤ) = j at s hi
  have he := (md_w 1).add (by omega) (md_lo52 hi (c6 f))
  have h2 := md_u32 he he
  have i1 := hi.add (by omega) (md_lo52 hi he)
  have i2 := i1.add (by omega) (md_lo52 i1 h2)
  have i3 := i2.add (by omega) (md_lo52 i2 (md_u32 h2 h2))
  generalize he : j + j * (1 + j * f) + (j + j * (1 + j * f)) * ((1 + j * f) * (1 + j * f)) = j2 at i3
  refine ⟨j2 + j2 * ((1 + j * f) * (1 + j * f) * ((1 + j * f) * (1 + j * f))), ?_, ?_, (md_u32 i3 (c6 g)).congr (by rw [mul_comm g]; simp)⟩
  · have := pow_dvd_pow_of_dvd s 8
    rw [← pow_mul] at this
    convert (pow_dvd_pow 2 (by omega : 32 ≤ 5 * 8)).trans this using 1; rw [← he]; ring
  · exact md_up i3

theorem gamma_spec {nb fh gh : W} {n f g : ℤ} (hn : Md 32 nb n) (hf : Md 26 fh f) (hg : Md 26 gh g) : ∃ w, gamma.eval F [nb, fh, gh] = [w] ∧ Md 32 w (64 * (g + n * f)) :=
  ⟨upW (gh + lo52 nb fh) 6 26, by kernel_rfl, (hg.add (by omega) (md_lo52 (hn.mono (by omega)) hf)).up (k := 6) (by omega)⟩

/-- A row (U, V) of the matrix of a group, scaled to 2^26: z₁ comes of the low bits f₀, g₀, and z of the whole numbers, whose further bits are f, g. -/
structure Row (f₀ g₀ f g z₁ z U V : ℤ) : Prop where
  low : 2 ^ 26 * z₁ = U * f₀ + V * g₀
  all : z = z₁ + U * f + V * g
  small : |z₁| < 2 ^ 26
  size : |U| + |V| ≤ 2 ^ 26

variable {f₀ g₀ f g z₁ z U V ε : ℤ} {na nb : W}

/-- The last word of a group, rounded -/
def kept (z₁ V : ℤ) : W := word (64 * z₁ + 2 ^ 33 * V + 2 ^ 32)
def signOf (second : Bool) : ℤ := if second then -1 else 1

theorem kept_top (h : |z₁| < 2 ^ 26) (hv : |V| ≤ 2 ^ 26) : sar (kept z₁ V) 33 = word V := by
  rw [abs_lt] at h; rw [abs_le] at hv
  rw [kept, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
theorem kept_low : Md 32 (kept z₁ V) (64 * z₁) := (md_w _).congr ⟨2 * V + 1, by ring⟩

/-- What column makes of na, nb and a last word is the row (U, V). -/
def Column (second : Bool) (na nb w : W) (U V : ℤ) : Prop := ∀ F, ∃ u, (column second).eval F [na, nb, w] = [u, word V] ∧ Md 32 u U

theorem column_eval (s : Bool) (w : W) : (column s).eval F [na, nb, w] = [if s then u32 nb (sar w 33) + u32 na w else u32 nb (sar w 33) - u32 na w, sar w 33] := by
  cases s <;> kernel_rfl

theorem Row.column (R : Row f₀ g₀ f g z₁ z U V) (h : Ratio f₀ g₀ na nb) (s : Bool) : Column s na nb (kept z₁ (signOf s * V)) (signOf s * U) (signOf s * V) := fun F => by
  obtain ⟨i, hi, ha, hb⟩ := h
  have := abs_nonneg U; have := R.size
  rw [column_eval, kept_top R.small (by cases s <;> simp [signOf] <;> omega)]
  have p := md_u32 hb (md_w (signOf s * V)); have q := md_u32 ha (kept_low (z₁ := z₁) (V := signOf s * V))
  cases s <;> refine ⟨_, rfl, ?_⟩ <;> simp only [signOf, if_true, if_false, Bool.false_eq_true] at *
  · exact (p.sub (by omega) q).congr (by convert hi.mul_left (-U) using 1; linear_combination (-i) * R.low)
  · exact (p.add (by omega) q).congr (by convert hi.mul_left U using 1; linear_combination i * R.low)

/-- The column entry times γ is what the further bits add. -/
theorem Row.more (R : Row f₀ g₀ f g z₁ z U V) {i : ℤ} (hi : (2 : ℤ) ^ 32 ∣ i * f₀ + 1) {v w : W} (hv : Md 26 v (ε * V)) (hw : Md 32 w (64 * (g + g₀ * i * f))) :
    Md 32 (v * w) (ε * (64 * z - 64 * z₁)) := by
  obtain ⟨n, hv⟩ := hv; obtain ⟨n', hw⟩ := hw; obtain ⟨j, hi⟩ := hi
  refine (Md.mul (by omega) (x := v.toNat) (y := w.toNat) (by simp [Md]) (by simp [Md])).congr
    ⟨n * (g + g₀ * i * f) + v.toNat * n' + ε * f * (i * z₁ - 64 * U * j), ?_⟩
  rw [R.all]
  linear_combination 64 * (g + g₀ * i * f) * hv + v.toNat * hw - 64 * ε * f * i * R.low - 64 * ε * f * U * hi

theorem joint_spec {g₁ g' Q R' : ℤ} (R : Row f₀ g₀ f g z₁ z U V) (S : Row f₀ g₀ f g g₁ g' Q R') {i : ℤ} (hi : (2 : ℤ) ^ 32 ∣ i * f₀ + 1) {w : W}
    (hw : Md 32 w (64 * (g + g₀ * i * f))) (s : Bool) : ∃ j, (joint s).eval F [word (64 * (z₁ + 2 ^ 27 * (signOf s * V))), word (128 * (g₁ + 2 ^ 27 * (signOf s * R'))), w] =
      [word (64 * (signOf s * z % 2 ^ 26)), j, word (64 * (signOf s * g' % 2 ^ 26)), kept z₁ (signOf s * V), kept g₁ (signOf s * R')] ∧ Md 8 j (128 * g') := by
  have e (A G : W) : (joint s).eval F [A, G, w] = let g := G + word (2 ^ 33); let a := A + word (2 ^ 32); let h := sar g 1
      let v := c2 a 33 31 a 0 1 * w; let r := c2 g 34 30 g 0 2 * w
      if s then [t32W (t32W (0 - t32W a) + t32W v), t32W (upW r 1 32 + t32W (h + h)), t32W (t32W r - t32W h), a, h]
      else [t32W (t32W a + t32W v), t32W (g + upW r 1 32), t32W (t32W r + t32W h), a, h] := by cases s <;> kernel_rfl
  have := abs_nonneg U; have := abs_nonneg Q; have := R.size; have := S.size; have r1 := abs_lt.1 R.small; have s1 := abs_lt.1 S.small
  have bv : |signOf s * V| ≤ 2 ^ 26 ∧ |signOf s * R'| ≤ 2 ^ 26 := by cases s <;> simp [signOf] <;> omega
  rw [e]
  generalize hV : signOf s * V = V' at *; generalize hR : signOf s * R' = R'' at *
  rw [abs_le, abs_le] at bv
  have ea : word (64 * (z₁ + 2 ^ 27 * V')) + word (2 ^ 32) = kept z₁ V' := by rw [word_add, kept]; congr 1; ring
  have eh : sar (word (128 * (g₁ + 2 ^ 27 * R'')) + word (2 ^ 33)) 1 = kept g₁ R'' := by rw [word_add, sar_one (by omega) (by omega), kept]; congr 1; omega
  have mg : Md 64 (word (128 * (g₁ + 2 ^ 27 * R'')) + word (2 ^ 33)) (128 * g₁ + 2 ^ 33 + 2 ^ 34 * R'') := by rw [word_add]; exact (md_w _).congr ⟨0, by ring⟩
  simp only [ea, eh]
  generalize word (128 * (g₁ + 2 ^ 27 * R'')) + word (2 ^ 33) = G at *
  have cv : Md 26 (c2 (kept z₁ V') 33 31 (kept z₁ V') 0 1) V' := by
    have := word_toNat (64 * z₁ + 2 ^ 33 * V' + 2 ^ 32)
    unfold Md; rw [c2_toNat _ _ _ _ (by omega), kept]; omega
  have cr : Md 26 (c2 G 34 30 G 0 2) R'' := by unfold Md at *; rw [c2_toNat _ _ _ _ (by omega)]; omega
  have mv := R.more hi (v := c2 (kept z₁ V') 33 31 (kept z₁ V') 0 1) (by rw [hV]; exact cv) hw; have mr := S.more hi (hR ▸ cr) hw
  clear e
  have ka := kept_low (z₁ := z₁) (V := V'); have kh := kept_low (z₁ := g₁) (V := R'')
  have up := (mr.up (k := 1) (by omega)).mono (j := 8) (by omega)
  cases s <;> simp only [signOf, if_true, if_false, Bool.false_eq_true] at * <;> refine ⟨_, (List.cons.injEq ..).mpr ⟨md_t32 (x := _ * z) ?_, (List.cons.injEq ..).mpr ⟨rfl, (List.cons.injEq ..).mpr ⟨md_t32 (x := _ * g') ?_, rfl⟩⟩⟩, Md.t32 ?_⟩
  · exact (ka.t32.add (by omega) mv.t32).congr ⟨0, by ring⟩
  · exact (mr.t32.add (by omega) kh.t32).congr ⟨0, by ring⟩
  · exact ((mg.mono (by omega)).add (by omega) up).congr ⟨2 ^ 25 + 2 ^ 26 * R'', by ring⟩
  · exact (((md_w 0).sub (by omega) ka.t32).t32.add (by omega) mv.t32).congr ⟨0, by ring⟩
  · exact (mr.t32.sub (by omega) kh.t32).congr ⟨0, by ring⟩
  · exact (up.add (by omega) (((kh.add (by omega) kh).t32).mono (by omega))).congr ⟨g₁ - g', by ring⟩

theorem Row.middle (R : Row f₀ g₀ f g z₁ z U V) {u fw gw : W} (hu : Md 32 u U) (hf : Md 52 fw f) (hg : Md 52 gw (g - 2 ^ 27)) :
    ∃ h, middle.eval F [kept z₁ V, u, word V, fw, gw] = [h] ∧ Md 26 h (z / 2 ^ 26) := by
  have := abs_nonneg U; have := abs_nonneg V; have := R.size; have r1 := abs_lt.1 R.small; have := abs_le.1 (le_refl |V|)
  refine ⟨c1 (sar (kept z₁ V) 6 - word (2 ^ 26) + lo52 (word V) gw + lo52 (s32 u (word 1)) fw) 26 38, by kernel_rfl, md_cut ?_ (by omega) (by omega)⟩
  rw [s32_eq hu (md_w 1) (by omega) (by simp), kept, sar_word (by omega) (by omega), word_sub, show (64 * z₁ + 2 ^ 33 * V + 2 ^ 32) / 2 ^ 6 - 2 ^ 26 = z₁ + 2 ^ 27 * V by omega]
  exact (((md_w _).add (by omega) (md_lo52 (md_w V) hg)).add (by omega) (md_lo52 (md_w _) hf)).congr ⟨0, by rw [R.all]; ring⟩

/-- P in 52 bits and a sign -/
def Entry (d s : W) (P : ℤ) : Prop := d.toNat < 2 ^ 52 ∧ s.toNat < 2 ∧ (d.toNat : ℤ) - 2 ^ 52 * s.toNat = P

theorem entry_word {P : ℤ} (h : -2 ^ 52 ≤ P ∧ P < 2 ^ 52) : Entry (c1 (word P) 0 52) (c1 (word P) 63 1) P := by
  have := word_toNat P
  simp only [Entry, c1_toNat _ _ (show 52 ≤ 64 by omega), c1_toNat _ _ (show 1 ≤ 64 by omega)]; omega

theorem product_spec (h13 : ∀ x, F.fn 13 x = (column true).eval F x) {w a b c d : W} {A B C D : ℤ} (h : Column true na nb w U V) (hs : |U| + |V| ≤ 2 ^ 26)
    (ha : Md 32 a A) (hb : Md 32 b B) (hc : Md 32 c C) (hd : Md 32 d D) (s : |A| ≤ 2 ^ 26 ∧ |B| ≤ 2 ^ 26 ∧ |C| ≤ 2 ^ 26 ∧ |D| ≤ 2 ^ 26)
    {P Q : ℤ} (eP : P = U * A + V * B) (eQ : Q = U * C + V * D) (hP : -2 ^ 52 ≤ P ∧ P < 2 ^ 52) (hQ : -2 ^ 52 ≤ Q ∧ Q < 2 ^ 52) :
    ∃ d0 k0 d1 k1, product.eval F [na, nb, w, a, b, c, d] = [d0, k0, d1, k1, word ((P + Q) / 2 - 2 ^ 51)] ∧ Entry d0 k0 P ∧ Entry d1 k1 Q := by
  have e : product.eval F [na, nb, w, a, b, c, d] = let r := F.fn 13 [na, nb, w]
      let p := s32 a (r.getD 0 0) + s32 b (r.getD 1 0); let q := s32 c (r.getD 0 0) + s32 d (r.getD 1 0)
      [c1 p 0 52, c1 p 63 1, c1 q 0 52, c1 q 63 1, sar (p + q) 1 - word (2 ^ 51)] := by kernel_rfl
  obtain ⟨u, eu, hu⟩ := h F
  have := abs_nonneg U; have := abs_nonneg V
  simp only [e, h13, eu, List.getD_cons_zero, List.getD_cons_succ, s32_eq ha hu (by omega) (by omega), s32_eq hb (md_w V) (by omega) (by omega),
    s32_eq hc hu (by omega) (by omega), s32_eq hd (md_w V) (by omega) (by omega), word_add, mul_comm _ U, mul_comm _ V, ← eP, ← eQ]
  rw [sar_one (by omega) (by omega), word_sub]
  exact ⟨_, _, _, _, rfl, entry_word hP, entry_word hQ⟩

theorem sign_spec (f : W) : ∃ s : ℤ, (s = 0 ∨ s = -1) ∧ sign.eval F [f] = [word s] ∧ ∀ a : ℤ, a = 1 ∨ a = -1 → Md 2 f a → a = 1 + 2 * s := by
  have e : sign.eval F [f] = [sar (upW f 62 2) 63] := by kernel_rfl
  have t : (upW f 62 2).toNat = 2 ^ 62 * (f.toNat % 4) := by rw [upW, c2_toNat _ _ _ _ (by omega)]; simp
  rw [e, ← word_of_toNat (upW f 62 2), t]
  unfold Md
  by_cases c : f.toNat % 4 < 2
  · exact ⟨0, .inl rfl, by rw [sar_63_nonneg (by omega) (by omega)], by omega⟩
  · exact ⟨-1, .inr rfl, by rw [sar_63_high (by omega) (by omega)], by omega⟩

theorem multiple_spec (i w : W) : ∃ t : W, multiple.eval F [i, w] = [t] ∧ 32 ≤ t.toNat ∧ t.toNat < 96 ∧ Md 6 t (i.toNat * w.toNat) := by
  refine ⟨t32W (c1 (t32W (i * w) - 32) 0 6 + 32), by kernel_rfl, ?_⟩
  have m : Md 6 (c1 (t32W (i * w) - 32) 0 6) (i.toNat * w.toNat - 32) :=
    (((Md.mul (x := i.toNat) (y := w.toNat) (by omega) (by simp [Md]) (by simp [Md])).t32).sub (by omega) (md_w 32)).low le_rfl (by omega)
  have l : (c1 (t32W (i * w) - 32) 0 6).toNat < 64 := by rw [c1_toNat _ _ (by omega)]; omega
  generalize c1 (t32W (i * w) - 32) 0 6 = v at *
  have : (t32W (v + 32)).toNat = v.toNat + 32 := by rw [t32W, c1_toNat _ _ (by omega), BitVec.toNat_add, show (32 : W).toNat = 32 from rfl]; omega
  unfold Md at *; omega

end NistP.Small.X86.Inv52
