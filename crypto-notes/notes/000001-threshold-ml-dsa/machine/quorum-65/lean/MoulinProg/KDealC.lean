import MoulinProg.KDealB
/-! Contract: the pieces of one deal. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kLen_mono {p a b : Nat} (h : a ≤ b) : lenZ p a ≤ lenZ p b := by unfold lenZ lenP; split <;> omega
theorem kTab_add {α : Type} (a l : Nat) (f : Nat → α) : tab (a + l) f = tab a f ++ tab l fun t => f (a + t) := by
  simp [tab, List.range_add, Function.comp_def]
theorem kTab_len {α : Type} (a : Nat) (f : Nat → α) : (tab a f).length = a := by simp [tab]
/-- A further part of one piece is written. -/
theorem kPut {p : Nat} [FermatPrime p] {m X : Vec} {S : Nat → Prop} {f : Nat → Nat} {F : Nat → Nat → Zp p} {c c' : Nat → Nat} {nd k0 l : Nat}
    (h1 : ∀ k, S k → f k + lenZ p nd ≤ m.size) (h2 : ∀ k k', k < k' → S k → S k' → f k + lenZ p nd ≤ f k')
    (hc : ∀ k, c k ≤ nd) (inv : ∀ k, S k → Has m (f k) (encZ (tab (c k) (F k)))) (s0 : S k0) (ev : c k0 % 2 = 0) (hl : c k0 + l ≤ nd)
    (hX : X.toList = encZ (tab l fun t => F k0 (c k0 + t))) (e0 : c' k0 = c k0 + l) (e : ∀ k, S k → k ≠ k0 → c' k = c k) :
    (∀ k, S k → Has (splice m (f k0 + lenZ p (c k0)) X) (f k) (encZ (tab (c' k) (F k)))) ∧
      ∀ n, n < f k0 ∨ f k0 + lenZ p nd ≤ n → rd (splice m (f k0 + lenZ p (c k0)) X) n = rd m n := by
  have sX : X.size = lenZ p l := by rw [size_of_toList hX, length_encZ, kTab_len]
  have a := lenZ_add (p := p) ev l; have a' := kLen_mono (p := p) hl; have b := h1 k0 s0
  refine ⟨fun k hk => ?_, fun n hn => rd_splice_out (by omega)⟩
  by_cases z : k = k0
  · subst z
    rw [e0, kTab_add, encZ_append (by rw [kTab_len]; exact ev), Has.append, length_encZ, kTab_len]
    refine ⟨(inv k hk).keep size_splice fun n _ hn => rd_splice_out ?_, hX ▸ Has.splice (by omega)⟩
    rw [length_encZ, kTab_len] at hn; omega
  · rw [e k hk z]
    refine (inv k hk).keep size_splice fun n h0 hn => rd_splice_out ?_
    rw [length_encZ, kTab_len] at hn
    have := kLen_mono (p := p) (hc k)
    rcases Nat.lt_or_gt_of_ne z with y | y
    · have := h2 k k0 y hk s0; omega
    · have := h2 k0 k y s0 hk; omega
section
variable {R : Par} {i : Place} {hd : Vec} (up : ¬ R.pk) (ok : R.Ok) (hh : Params R i hd)
  {p : Nat} [FermatPrime p] (hp : Md p) {o : Ops} (hO : Tied O o) {ks g : Vec} {kept : Bool} {st : E2E.Lab → Place → Place → Nat → Zp p}
  (hk : ks.size = 75048) (bk : Bnd ks 256) (hl : Lanes o R i ks st) (hg : IsGeo R kept g)
include up ok hh hp hg hO hk bk hl
/-- The places of the pieces are in m and do not meet. -/
theorem dealOut_spec {m off : Vec} {c cnt : Nat} (hi : i ∈ R.D) (bm : Bnd m 256) (sm : m.size < 2 ^ 40) (ho : off.size = 1024) (hc : c < 4)
    (hn : ndeal cnt R.wd ≤ 512 * 2304)
    (h1 : ∀ k, k < R.places.length → R.Sends kept i R.places[k]! → rd off (4 * k + c) + lenZ p (ndeal cnt R.wd) ≤ m.size)
    (h2 : ∀ k k', k < k' → k' < R.places.length → R.Sends kept i R.places[k]! → R.Sends kept i R.places[k']! →
      rd off (4 * k + c) + lenZ p (ndeal cnt R.wd) ≤ rd off (4 * k' + c)) :
    j_dealOut.Does O [kept.toNat, c, cnt, p] [m, off, hd, ks, g] fun _ out => (out 0).size = m.size ∧ Bnd (out 0) 256 ∧
      (∀ k, k < R.places.length → R.Sends kept i R.places[k]! →
        Has (out 0) (rd off (4 * k + c)) (encZ (R.piece (ptZ p) st kept cnt i R.places[k]!))) ∧
      ∀ n, (∀ k, k < R.places.length → R.Sends kept i R.places[k]! → n < rd off (4 * k + c) ∨ rd off (4 * k + c) + lenZ p (ndeal cnt R.wd) ≤ n) →
        rd (out 0) n = rd m n := by
  have G := geo up ok; have nm := G.num kept; have ln := G.len
  obtain ⟨g7, g0, g1, g2, g3, g4, g5, g6⟩ := hg.get
  obtain ⟨s1, s2, s3, s4⟩ := G.seeded_facts kept hi
  have sz := hh.size; have bh := hh.bnd; have e2 := hh.par.2.1; obtain ⟨p1, p2⟩ := hh.pos
  have kb : 2 + kept.toNat = labByte (.deal kept) := by cases kept <;> rfl
  have kb' : kept.toNat ≤ 1 := by cases kept <;> decide
  have p0 : 0 < p := by rcases hp with h | h <;> omega
  have cn : cnt < 2 ^ 28 := by
    have a := Nat.lt_mul_div_succ (cnt + R.wd - 1) (show 0 < R.wd by omega)
    have b := Nat.mul_le_mul (show R.wd ≤ 128 by omega) (show (cnt + R.wd - 1) / R.wd + 1 ≤ 512 * 2304 + 1 from Nat.succ_le_succ hn)
    omega
  generalize eF : (fun (k t : Nat) => R.dpoly (ptZ p) st kept t i (ptZ p R.places[k]!) + st (.deal kept) i R.places[k]! t) = F
  generalize eS : (fun k => k < R.places.length ∧ R.Sends kept i R.places[k]!) = S
  generalize eL : (fun (k t : Nat) => sc p * lag (ptZ p) (R.seeded kept i) (R.seeded kept i)[t]! (ptZ p R.places[k]!)) = L
  generalize ef : (fun k => rd off (4 * k + c)) = f
  have hS : ∀ k, S k ↔ k < R.places.length ∧ R.Sends kept i R.places[k]! := fun k => by rw [← eS]
  have hf : ∀ k, rd off (4 * k + c) = f k := fun k => by rw [← ef]
  have rS : ∀ k, S k → rd g 5 ≤ k ∧ k < rd g 6 := fun k h => g5 ▸ g6 ▸ (G.mem_recv ((hS k).1 h).1).1 ((hS k).1 h).2.2.1
  have q1 : ∀ k, S k → f k + lenZ p (ndeal cnt R.wd) ≤ m.size := fun k h => hf k ▸ h1 k ((hS k).1 h).1 ((hS k).1 h).2
  have q2 : ∀ k k', k < k' → S k → S k' → f k + lenZ p (ndeal cnt R.wd) ≤ f k' := fun k k' a b c =>
    hf k ▸ hf k' ▸ h2 k k' a ((hS _).1 c).1 ((hS _).1 b).2 ((hS _).1 c).2
  have sd : ∀ k, k < R.places.length → j_sends.Does O [rd hd 10, k] [g] fun r _ => r = bit (S k) := fun k h =>
    (sends_spec O up ok hh hg p1 h).mono fun r _ e => by rw [e, p2]; exact kBit_congr ((hS k).trans (and_iff_right h)).symm
  vc_start
  vc_step 3
  have en : n = (R.seeded kept i).length := by omega
  have end' : nd = ndeal cnt R.wd := by rw [hnd, g1]; rfl
  rw [← end'] at q1 q2 hn_0
  vc_call (fun (x : Vec) (h : x.size = R.deg kept + 1) => seedpts_spec O up ok hh hp hg hi h)
  obtain ⟨x1, x2, -⟩ := h_j_seedpts
  vc_call (fun (d t : Vec) h1 h2 => dens_spec O hp (d := d) (t := t) x1 x2 h1 h2 (by omega))
  have nums : ∀ k, k < R.places.length → ∀ w : Vec, w.size = n →
      j_nums.Does O [rd hd (16 + k) % 128 + 1, p] [w, e', x'] fun _ out => IsV (out 0) n (L k) := fun k h w hw => by
    rw [hh.kat h, pt_val hp, en, ← eL]; exact nums_spec O hp x1 x2 (hw.trans en) h_j_dens.1 (by omega)
  vc_for (∀ y, rd g 5 ≤ y → y < k → IsV (slice W (64 * (y - rd g 5)) n) n (L y)) ∧ any ≤ 1 ∧ (any = 0 → ∀ y, rd g 5 ≤ y → y < k → ¬ S y)
  · exact ⟨fun y a b => by omega, by omega, fun _ y a b => by omega⟩
  · have i2 := inv.2.1
    vc_call (nums k (by omega))
    vc_call (sd k (by omega))
    have bl : j_sends_r ≤ 1 := h_j_sends ▸ bit_le
    vc
    refine ⟨fun y a b => ?_, ?_, fun z y a b => ?_⟩
    · by_cases z : y = k
      · subst z; rw [slice_splice_same sz_W' (by omega)]; exact h_j_nums
      · rw [slice_splice_out (by omega)]; exact inv.1 y a (by omega)
    · rw [hany]; exact Nat.le_of_lt_succ (Nat.or_lt_two_pow (n := 1) (by omega) (by omega))
    · rw [hany, Nat.or_eq_zero_iff] at z
      by_cases z' : y = k
      · subst z'; exact bit_eq_zero.1 (h_j_sends ▸ z.2)
      · exact inv.2.2 z.1 y a (by omega)
  obtain ⟨hW, hA1, hA⟩ := inv
  vc_for Bnd m 256 ∧ Bnd V p ∧ (∀ y, S y → Has m (f y) (encZ (tab (min nd (512 * b)) (F y)))) ∧
    ∀ z, (∀ y, S y → z < f y ∨ f y + lenZ p nd ≤ z) → rd m z = rd m₀ z
  · exact ⟨bm, Bnd.zeros p0, fun y h => ⟨by have := q1 y h; simp [tab, encZ, encN]; omega, by simp [tab, encZ, encN, cut]⟩, fun _ _ => rfl⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc_split
    · vc_step 1
      have el : l = min nd (512 * (b + 1)) - 512 * b ∧ l ≤ 512 ∧ 512 * b + l ≤ nd := by rw [hl]; split <;> omega
      vc_call (fun (V : Vec) h1 h2 => seedrows_spec O up ok hh hp hO hk bk hl_0 hg (V := V) (b := b) hi h1 h2 (by omega))
      obtain ⟨-, v2, v3⟩ := h_j_seedrows
      have vV : IsV (slice V 0 (512 * n)) (512 * n) fun z => st (.point kept) i (R.seeded kept i)[z / 512]! (512 * b + z % 512) :=
        ⟨size_slice (by omega), fun z hz => by
          rw [rd_slice_lt hz]; exact (congrArg _ (by omega)).trans (v3 (z / 512) (by omega) (z % 512) (by omega))⟩
      vc_for Bnd m 256 ∧ (∀ y, S y → Has m (f y) (encZ (tab (if y < rd g 5 + s then 512 * b + l else 512 * b) (F y)))) ∧
        ∀ z, (∀ y, S y → z < f y ∨ f y + lenZ p nd ≤ z) → rd m z = rd m₀ z
      · refine ⟨i1, fun y h => ?_, fun _ _ => rfl⟩
        rw [if_neg (by have := rS y h; omega), ← show min nd (512 * b) = 512 * b by omega]; exact i3 y h
      · obtain ⟨j1, j2, j3⟩ := inv
        have skip : ¬ S (rd g 5 + s) → ∀ y, S y → Has m (f y) (encZ (tab (if y < rd g 5 + (s + 1) then 512 * b + l else 512 * b) (F y))) :=
          fun z y h => by
            have : y ≠ rd g 5 + s := fun e => z (e ▸ h)
            have := j2 y h
            rwa [show (if y < rd g 5 + s then 512 * b + l else 512 * b) = if y < rd g 5 + (s + 1) then 512 * b + l else 512 * b by
              split <;> split <;> omega] at this
        vc_split
        · vc_call (sd (rd g 5 + s) (by omega))
          vc_split
          · have s0 : S (rd g 5 + s) := bit_eq_one.1 (h_j_sends ▸ hc)
            obtain ⟨s5, s6⟩ := (hS _).1 s0
            vc_step 1
            have ej : j = (R.places[rd g 5 + s]!).val := by rw [hj, ← hh.kat s5, Nat.add_assoc]
            have pa := G.partner up (i := i) (G.recv_sub kept s6.2.1) s6.2.2.1 (.inl hi)
            have hw := hW (rd g 5 + s) (by omega) (by omega)
            rw [Nat.add_sub_cancel_left, ← eL] at hw
            vc_call (fun (r : Vec) (h : r.size = 512) => comb_spec O hp hw vV h (by omega) (by omega) (by omega))
            vc_call (kStrm O hO hp hk (hl_0 _ pa (.deal kept) (by cases kept <;> simp [laneLabels])).1 kb e2 ej ej (b := b) (by omega))
            vc_call (vadd_spec O hp h_j_comb h_j_strm)
            have hv : IsV (slice v 0 l) l fun t => F (rd g 5 + s) (512 * b + t) := (h_j_vadd.slice (o := 0) (by omega)).congr fun t ht => by
              rw [← eF]
              show _ = interp _ _ _ _ + _
              rw [← lsum_lag, ← en, Nat.zero_add]
              congr 1
              refine lsum_congr fun a _ => ?_
              rw [show (512 * a + t) / 512 = a by omega, show (512 * a + t) % 512 = t by omega]
            have b1 := q1 _ s0; have b2 := lenZ_add (p := p) (show 512 * b % 2 = 0 by omega) l; have b3 := kLen_mono (p := p) el.2.2
            have b4 := hf (rd g 5 + s)
            vc_step 2
            obtain ⟨rfl, -⟩ := h_j_bytes
            obtain ⟨rfl, -⟩ := h_j_bytes_0
            vc_call (fun (r : Vec) h => pack_spec O hp (s := r) hv h (by omega))
            vc
            have c0 : (if rd g 5 + s < rd g 5 + s then 512 * b + l else 512 * b) = 512 * b := if_neg (by omega)
            have := kPut (m := m) (X := m') (c := fun y => if y < rd g 5 + s then 512 * b + l else 512 * b)
              (c' := fun y => if y < rd g 5 + (s + 1) then 512 * b + l else 512 * b) (nd := nd) (l := l) (fun y h => sz_m ▸ q1 y h) q2
              (fun y => by split <;> omega) j2 s0 (by rw [c0]; omega) (by rw [c0]; omega) (by simp only [c0]; exact h_j_pack)
              (by rw [c0]; exact if_pos (by omega)) fun y _ z => by split <;> split <;> omega
            simp only [c0] at this
            rw [b4]
            exact ⟨j1.splice (Pf.bnd_of_bytes h_j_pack (encZ_bytes _)), this.1, fun z hz => (this.2 z (hz _ s0)).trans (j3 z hz)⟩
          · vc
            exact ⟨j1, skip fun z => hc (h_j_sends ▸ bit_pos z), j3⟩
        · vc
          exact ⟨j1, skip fun z => by have := rS _ z; omega, j3⟩
      · vc
        refine ⟨inv.1, v2, fun y h => ?_, fun z hz => (inv.2.2 z hz).trans (i4 z hz)⟩
        have := inv.2.1 y h
        rwa [if_pos (by have := rS y h; omega), show 512 * b + l = min nd (512 * (b + 1)) by omega] at this
    · vc
      refine ⟨i1, i2, fun y h => ?_, i4⟩
      by_cases z : any = 0
      · have := rS y h; exact absurd h (hA z y (by omega) (by omega))
      · rw [show min nd (512 * (b + 1)) = min nd (512 * b) by omega]; exact i3 y h
  · vc
    refine ⟨by omega, inv.1, fun k a b => ?_, fun z hz => inv.2.2.2 z fun y h => hf y ▸ end' ▸ hz y ((hS y).1 h).1 ((hS y).1 h).2⟩
    have := inv.2.2.1 k ((hS k).2 ⟨a, b⟩)
    rw [show min nd (512 * 2304) = nd by omega, ← eF, ← hf] at this
    rw [Par.piece, if_pos b, ← end']; exact this
end
end Threshold.JPf
