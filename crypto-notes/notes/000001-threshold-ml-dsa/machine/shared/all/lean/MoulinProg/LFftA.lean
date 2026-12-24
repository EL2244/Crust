import MoulinProg.LField
import MoulinProg.LFftCode
import MoulinProg.LFftM
/-! The fast transform modulo P. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle)
attribute [local instance] Semiring.natCast Ring.intCast

/-- The table of j_roots for n powers of w. -/
def IsRoots (t : Vec) (n : Nat) (w : FP) : Prop := IsV t (2 * n) fun z => w ^ (z / 2) * (2 : FP) ^ (22 + 21 * (z % 2))
/-- Entry t of row r has the property Q r t. -/
def Rw (a : Vec) (c n : Nat) (Q : Nat → Nat → Nat → Prop) : Prop := a.size = c * n ∧ ∀ r t, r < n → t < c → Q r t (rd a (c * r + t))
theorem Rw.mono {a : Vec} {c n : Nat} {Q Q' : Nat → Nat → Nat → Prop} (h : Rw a c n Q) (e : ∀ r t v, r < n → t < c → Q r t v → Q' r t v) :
    Rw a c n Q' := ⟨h.1, fun r t hr ht => e r t _ hr ht (h.2 r t hr ht)⟩
theorem Rw.flat {a : Vec} {c n : Nat} {Q : Nat → Nat → Nat → Prop} (h : Rw a c n Q) {z} (hz : z < c * n) : Q (z / c) (z % c) (rd a z) := by
  have := row_of hz
  have k := h.2 _ _ this.1 this.2.1
  rwa [this.2.2] at k

theorem nat_P : (nat 16291530649 : FP) = 0 := by decide +kernel
theorem two22 : (2 : FP) ^ 22 ≠ 0 := by decide +kernel
theorem _root_.Threshold.JCode.j_tw.spec (v w0 w1 : Nat) (hv : v < 2 ^ 42) (h0 : w0 < 16291530649) (h1 : w1 < 16291530649) :
    j_tw.Does O [v, w0, w1] [] fun r _ => r ≤ 32583061298 ∧ ∃ m, r * 2 ^ 22 = v % 2 ^ 21 * w0 + v / 2 ^ 21 * w1 + m * 16291530649 := by
  have m0 : v % 2 ^ 21 * w0 ≤ 2097151 * 16291530649 := Nat.mul_le_mul (by omega) (by omega)
  have m1 : v / 2 ^ 21 * w1 ≤ 2097151 * 16291530649 := Nat.mul_le_mul (by omega) (by omega)
  vc_start
  vc_step 2
  subst hv0 hv1
  vc
  · obtain ⟨a, m, b⟩ := h_j_step
    exact ⟨by omega, m, b⟩
  all_goals omega
/-- The two entries of the table for ω. -/
def IsTw (w0 w1 : Nat) (ω : FP) : Prop := w0 = (ω * (2 : FP) ^ 22).val ∧ w1 = (ω * (2 : FP) ^ 43).val
theorem IsTw.lt {w0 w1 : Nat} {ω : FP} (h : IsTw w0 w1 ω) : w0 < 16291530649 ∧ w1 < 16291530649 := ⟨h.1 ▸ val_lt _, h.2 ▸ val_lt _⟩
theorem IsTw.val {w0 w1 v r : Nat} {ω : FP} (h : IsTw w0 w1 ω) (e : ∃ m, r * 2 ^ 22 = v % 2 ^ 21 * w0 + v / 2 ^ 21 * w1 + m * 16291530649) :
    (nat r : FP) = ω * nat v := by
  obtain ⟨m, e⟩ := e
  rw [h.1, h.2] at e
  have e := congrArg (nat : Nat → FP) e
  have ev : (nat v : FP) = nat (v % 2 ^ 21) + nat (v / 2 ^ 21) * nat 2097152 := by rw [← nat_mul, ← nat_add]; congr 1; omega
  simp only [nat_add, nat_mul, nat_val, nat_P] at e
  have c1 : (nat (2 ^ 22) : FP) = (2 : FP) ^ 22 := by decide +kernel
  have c2 : (nat 2097152 : FP) * (2 : FP) ^ 22 = (2 : FP) ^ 43 := by decide +kernel
  rw [c1, ← c2] at e
  have k : ((nat r : FP) - ω * nat v) * (2 : FP) ^ 22 = 0 := by
    rw [ev]; clear h c1 c2; generalize (2 : FP) ^ 22 = T at *; grind
  rcases Field.of_mul_eq_zero k with z | z
  · grind
  · exact absurd z two22
theorem roots_at {t : Vec} {n k o : Nat} {w : FP} (h : IsRoots t n w) (hk : k < n) (e : o = 2 * k) : IsTw (rd t o) (rd t (o + 1)) (w ^ k) := by
  subst e
  have a := IsV.get h (i := 2 * k) (by omega)
  have b := IsV.get h (i := 2 * k + 1) (by omega)
  simp only [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega] at a b
  exact ⟨a, b⟩
theorem nat_off {u r k : Nat} (h : r ≤ u + k * 16291530649) : (nat (u + k * 16291530649 - r) : FP) = nat u - nat r := by
  have e : (nat (u + k * 16291530649 - r) : FP) + nat r = nat u + nat k * nat 16291530649 := by
    rw [← nat_mul, ← nat_add, ← nat_add]; congr 1; omega
  rw [nat_P] at e; grind
/-- Entries are at most B and have the values F. -/
def At (B : Nat) (F : Nat → Nat → FP) (r t v : Nat) : Prop := v ≤ B ∧ (nat v : FP) = F r t
/-- The entries with D have the property Q. -/
def PD (a : Vec) (c n : Nat) (D : Nat → Nat → Prop) (Q : Nat → Nat → Nat → Prop) : Prop :=
  a.size = c * n ∧ ∀ r t, r < n → t < c → D r t → Q r t (rd a (c * r + t))
theorem PD.mono {a : Vec} {c n : Nat} {D D' : Nat → Nat → Prop} {Q : Nat → Nat → Nat → Prop} (h : PD a c n D Q)
    (e : ∀ r t, r < n → t < c → D' r t → D r t) : PD a c n D' Q := ⟨h.1, fun r t hr ht d => h.2 r t hr ht (e r t hr ht d)⟩
theorem PD.put {a : Vec} {c n r0 t0 o v : Nat} {D : Nat → Nat → Prop} {Q : Nat → Nat → Nat → Prop} (h : PD a c n D Q) (hr : r0 < n) (ht : t0 < c)
    (e : o = c * r0 + t0) (q : Q r0 t0 v) : PD (wr a o v) c n (fun r t => D r t ∨ (r = r0 ∧ t = t0)) Q := by
  have l := @lf_row_le c r0 n hr
  have s := h.1
  refine ⟨by rw [size_wr]; exact s, fun r t hr' ht' d => ?_⟩
  rw [rd_wr]; split
  · next x =>
    have a := lf_row_div (r := r) ht'
    rw [x.1, e, (lf_row_div ht).1, (lf_row_div ht).2] at a
    obtain ⟨rfl, rfl⟩ := a
    exact q
  · next x =>
    rcases d with d | ⟨rfl, rfl⟩
    · exact h.2 r t hr' ht' d
    · exact absurd ⟨e.symm, by omega⟩ x

section
variable {y x t : Vec} {h m c n B B' h' m' : Nat} {w : FP} {G : Nat → Nat → FP}
theorem lay2_spec (hx : Rw x c n (At B fun r s => dlay w (G s) h m' r)) (hy : y.size = c * n) (ht : IsRoots t n w) (hw : w ^ (n / 2) = -1)
    (e : n = 2 * (h * m) ∧ m' = 2 * m ∧ h' = 2 * h ∧ 0 < m ∧ 0 < h ∧ n ≤ 972 ∧ B + 48874591947 ≤ B' ∧ B' < 2 ^ 42) (hc : c < 2 ^ 20) :
    j_lay2.Does O [h, m, c] [y, x, t] fun _ out => Rw (out 0) c n (At B' fun r s => dlay w (G s) h' m r) := by
  obtain ⟨e1, rfl, rfl, m0, h0, n0, b1, b2⟩ := e
  rw [show n / 2 = h * m by omega] at hw
  have sx := hx.1
  have st : t.size = 2 * n := IsV.size ht
  have cn : c * n ≤ 2 ^ 20 * 972 := Nat.mul_le_mul (by omega) n0
  have dd : c * (h * m) ≤ c * n := Nat.mul_le_mul_left _ (by omega)
  have as : 2 * h * m = 2 * (h * m) := Nat.mul_assoc ..
  have cm : m * h = h * m := Nat.mul_comm ..
  have h1 : h ≤ h * m := Nat.le_mul_of_pos_right _ m0
  generalize hQ : (At B' fun r s => dlay w (G s) (2 * h) m r) = Q
  vc_start
  vc_step 1
  subst hd
  vc_for PD y c n (fun r _ => r % h < k) Q
  · exact ⟨hy, fun r s _ _ d => absurd d (Nat.not_lt_zero _)⟩
  · have mk := @lf_row_le m k h hi_k
    have rt := roots_at ht (k := m * k) (by omega) rfl
    have rb := rt.lt
    vc_step 2
    rw [← hw0, ← hw1] at rt rb
    vc_for PD y c n (fun r _ => r % h < k ∨ (r % h = k ∧ r / (2 * h) < j)) Q
    · exact inv.mono fun r s _ _ d => d.elim id fun x => absurd x.2 (Nat.not_lt_zero _)
    · have r1 := @lf_row_le (2 * h) j m hi_j
      have r2 := @lf_row_le h j m hi_j
      have l2 := @lf_row_le c (h * j + k + h * m) n (by omega)
      have l3 := @lf_row_le c (2 * h * j + k + h) n (by omega)
      have a1 : c * (h * j + k + h * m) = c * (h * j + k) + c * (h * m) := Nat.mul_add ..
      have a2 : c * (2 * h * j + k + h) = c * (2 * h * j + k) + c * h := Nat.mul_add ..
      vc_step 3
      subst hi ho he
      vc_for PD y c n (fun r s => r % h < k ∨ (r % h = k ∧ (r / (2 * h) < j ∨ (r / (2 * h) = j ∧ s < z)))) Q
      · exact inv.mono fun r s _ _ d => by omega
      · have p1 := hx.2 (h * j + k) z (by omega) hi_z
        have p2 := hx.2 (h * j + k + h * m) z (by omega) hi_z
        rw [a1] at p2
        have q1 := p1.1
        have q2 := p2.1
        have sz := inv.1
        have lv := dlay_two hw (G z) j hi_k
        vc
        have fr := rt.val h_j_tw.2
        have rr := h_j_tw.1
        subst hQ
        refine ((inv.put (r0 := 2 * h * j + k + h * 0) (by omega) hi_z (by simp only [Nat.mul_zero, Nat.add_zero]) ⟨by omega, ?_⟩).put
          (r0 := 2 * h * j + k + h * 1) (by omega) hi_z (by rw [Nat.mul_one, a2]) ⟨by omega, ?_⟩).mono fun r' s _ _ d => ?_
        · show _ = dlay w (G z) (2 * h) m _
          rw [lv.1, nat_add, fr, hu, p1.2, p2.2]
        · show _ = dlay w (G z) (2 * h) m _
          rw [lv.2, nat_off (k := 3) (by omega), fr, hu, p1.2, p2.2]
        · by_cases d' : r' % h = k ∧ r' / (2 * h) = j ∧ s = z
          · obtain ⟨v, v1, v2⟩ := rows_of d'.1 d'.2.1 h0 (by decide)
            have : v = 0 ∨ v = 1 := by omega
            rcases this with rfl | rfl
            · exact .inl (.inr ⟨v2, d'.2.2⟩)
            · exact .inr ⟨v2, d'.2.2⟩
          · exact .inl (.inl (by omega))
      · vc
        exact inv.mono fun r s _ hs d => by omega
    · vc
      refine inv.mono fun r s hr _ d => ?_
      have : r / (2 * h) < m := Nat.div_lt_of_lt_mul (by omega)
      omega
  · vc
    exact ⟨inv.1, fun r s hr hs => inv.2 r s hr hs (Nat.mod_lt _ h0)⟩
theorem lay3_spec (hx : Rw x c n (At B fun r s => dlay w (G s) h m' r)) (hy : y.size = c * n) (ht : IsRoots t n w)
    (hw : w ^ (n / 3) * w ^ (n / 3) + w ^ (n / 3) + 1 = 0)
    (e : n = 3 * (h * m) ∧ m' = 3 * m ∧ h' = 3 * h ∧ 0 < m ∧ 0 < h ∧ n ≤ 972 ∧ B + 97749183894 ≤ B' ∧ B' < 2 ^ 42) (hc : c < 2 ^ 20) :
    j_lay3.Does O [h, m, c] [y, x, t] fun _ out => Rw (out 0) c n (At B' fun r s => dlay w (G s) h' m r) := by
  obtain ⟨e1, rfl, rfl, m0, h0, n0, b1, b2⟩ := e
  rw [show n / 3 = h * m by omega] at hw
  have sx := hx.1
  have st : t.size = 2 * n := IsV.size ht
  have cn : c * n ≤ 2 ^ 20 * 972 := Nat.mul_le_mul (by omega) n0
  have dd : c * (h * m) ≤ c * n := Nat.mul_le_mul_left _ (by omega)
  have as : 3 * h * m = 3 * (h * m) := Nat.mul_assoc ..
  have cm : m * h = h * m := Nat.mul_comm ..
  have h1 : h ≤ h * m := Nat.le_mul_of_pos_right _ m0
  have rs := roots_at ht (k := h * m) (by omega) rfl
  have rc := rs.lt
  generalize hQ : (At B' fun r s => dlay w (G s) (3 * h) m r) = Q
  vc_start
  vc_step 3
  subst hd
  rw [← hs0, ← hs1] at rs rc
  vc_for PD y c n (fun r _ => r % h < k) Q
  · exact ⟨hy, fun r s _ _ d => absurd d (Nat.not_lt_zero _)⟩
  · have mk := @lf_row_le m k h hi_k
    have rt := roots_at ht (k := m * k) (by omega) rfl
    have rb := rt.lt
    have rv := roots_at ht (k := 2 * (m * k)) (o := 4 * (m * k)) (by omega) (by omega)
    have rd' := rv.lt
    vc_step 4
    rw [← hw0, ← hw1] at rt rb
    rw [← hv0, ← hv1] at rv rd'
    vc_for PD y c n (fun r _ => r % h < k ∨ (r % h = k ∧ r / (3 * h) < j)) Q
    · exact inv.mono fun r s _ _ d => d.elim id fun x => absurd x.2 (Nat.not_lt_zero _)
    · have r1 := @lf_row_le (3 * h) j m hi_j
      have r2 := @lf_row_le h j m hi_j
      have l2 := @lf_row_le c (h * j + k + 2 * (h * m)) n (by omega)
      have l3 := @lf_row_le c (3 * h * j + k + h * 2) n (by omega)
      have a1 : c * (h * j + k + h * m) = c * (h * j + k) + c * (h * m) := Nat.mul_add ..
      have a1' : c * (h * j + k + 2 * (h * m)) = c * (h * j + k) + 2 * (c * (h * m)) := by grind
      have a2 : c * (3 * h * j + k + h * 1) = c * (3 * h * j + k) + c * h := by grind
      have a3 : c * (3 * h * j + k + h * 2) = c * (3 * h * j + k) + c * h + c * h := by grind
      vc_step 4
      subst hi ho he hg
      vc_for PD y c n (fun r s => r % h < k ∨ (r % h = k ∧ (r / (3 * h) < j ∨ (r / (3 * h) = j ∧ s < z)))) Q
      · exact inv.mono fun r s _ _ d => by omega
      · have p1 := hx.2 (h * j + k) z (by omega) hi_z
        have p2 := hx.2 (h * j + k + h * m) z (by omega) hi_z
        have p3 := hx.2 (h * j + k + 2 * (h * m)) z (by omega) hi_z
        rw [a1] at p2
        rw [a1'] at p3
        have q1 := p1.1
        have q2 := p2.1
        have q3 := p3.1
        have sz := inv.1
        vc_step 1
        vc_step 1
        have fa := rt.val h_j_tw.2
        have ra := h_j_tw.1
        clear h_j_tw
        vc_step 1
        have fb := rv.val h_j_tw.2
        have rb' := h_j_tw.1
        clear h_j_tw
        vc_step 1
        have fr := rs.val h_j_tw.2
        have rr := h_j_tw.1
        rw [nat_off (k := 3) (by omega)] at fr
        have lv := dlay_three hw (G z) j hi_k (u := nat u) (a := nat a) (b := nat b) (by rw [hu]; exact p1.2) (by rw [fa, p2.2]) (by rw [fb, p3.2])
        vc
        subst hQ
        refine (((inv.put (r0 := 3 * h * j + k + h * 0) (by omega) hi_z (by simp only [Nat.mul_zero, Nat.add_zero]) ⟨by omega, ?_⟩).put
          (r0 := 3 * h * j + k + h * 1) (by omega) hi_z (by rw [a2]) ⟨by omega, ?_⟩).put
          (r0 := 3 * h * j + k + h * 2) (by omega) hi_z (by rw [a3]) ⟨by omega, ?_⟩).mono fun r' s _ _ d => ?_
        · show _ = dlay w (G z) (3 * h) m _
          rw [lv.1, nat_add, nat_add]
        · show _ = dlay w (G z) (3 * h) m _
          rw [lv.2.1, nat_add, nat_off (k := 3) (by omega), fr]
        · show _ = dlay w (G z) (3 * h) m _
          rw [lv.2.2, show u + 97749183894 - a - r = u + 6 * 16291530649 - (a + r) by omega, nat_off (by omega), nat_add, fr]; grind
        · by_cases d' : r' % h = k ∧ r' / (3 * h) = j ∧ s = z
          · obtain ⟨v, v1, v2⟩ := rows_of d'.1 d'.2.1 h0 (by decide)
            have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
            rcases this with rfl | rfl | rfl
            · exact .inl (.inl (.inr ⟨v2, d'.2.2⟩))
            · exact .inl (.inr ⟨v2, d'.2.2⟩)
            · exact .inr ⟨v2, d'.2.2⟩
          · exact .inl (.inl (.inl (by omega)))
      · vc
        exact inv.mono fun r s _ hs d => by omega
    · vc
      refine inv.mono fun r s hr _ d => ?_
      have : r / (3 * h) < m := Nat.div_lt_of_lt_mul (by omega)
      omega
  · vc
    exact ⟨inv.1, fun r s hr hs => inv.2 r s hr hs (Nat.mod_lt _ h0)⟩
end
end Threshold.JPf
