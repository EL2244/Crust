import MoulinProg.OTags1
/-! Symbols. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem ot_lenZ_mono {a b : Nat} (h : a ≤ b) : lenZ p a ≤ lenZ p b := by unfold lenZ lenP; split <;> omega
theorem ot_lenZ_le (a : Nat) : lenZ p a ≤ 6 * a := by unfold lenZ lenP; split <;> omega
theorem ot_tab_add {α : Type} (a b : Nat) (f : Nat → α) : tab (a + b) f = tab a f ++ tab b fun t => f (a + t) := by
  simp [tab, List.range_add]
theorem ot_tab_congr {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ t, t < n → f t = g t) : tab n f = tab n g :=
  List.map_congr_left fun t ht => h t (List.mem_range.1 ht)
theorem ot_length_tab {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]
/-- The chunk number b of n values in chunks of 64 groups. -/
theorem ot_chunk_count {f n b m : Nat} (hb : 64 * (f + 1) * b < n) (hm : m = if n - 64 * (f + 1) * b < 64 * (f + 1) then n - 64 * (f + 1) * b else 64 * (f + 1)) :
    groups f m ≤ 64 ∧ 64 * b + groups f m = min (64 * (b + 1)) (groups f n) := by
  have e : groups f n = 64 * b + (n - 64 * (f + 1) * b + f) / (f + 1) := by
    rw [groups, show n + f = (n - 64 * (f + 1) * b + f) + (f + 1) * (64 * b) by
      rw [show (f + 1) * (64 * b) = 64 * (f + 1) * b by ac_rfl]; omega, Nat.add_mul_div_left _ _ (by omega), Nat.add_comm]
  have full : groups f (64 * (f + 1)) = 64 := by
    rw [groups, show 64 * (f + 1) + f = f + (f + 1) * 64 by omega, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  have mono : ∀ {x y : Nat}, x ≤ y → groups f x ≤ groups f y := fun h => Nat.div_le_div_right (by omega)
  rw [e]
  split at hm
  · have := mono (x := m) (y := 64 * (f + 1)) (by omega)
    rw [full] at this
    have e2 : (n - 64 * (f + 1) * b + f) / (f + 1) = groups f m := by rw [hm]; rfl
    omega
  · have := mono (x := 64 * (f + 1)) (y := n - 64 * (f + 1) * b) (by omega)
    rw [full] at this
    rw [hm, full]
    unfold groups at this
    omega
theorem ot_chunk_end (f n : Nat) : groups f n ≤ 64 * ((n + 64 * (f + 1) - 1) / (64 * (f + 1))) := by
  have a := Nat.div_add_mod (n + 64 * (f + 1) - 1) (64 * (f + 1))
  have b := Nat.mod_lt (n + 64 * (f + 1) - 1) (show 64 * (f + 1) > 0 by omega)
  generalize (n + 64 * (f + 1) - 1) / (64 * (f + 1)) = B at a ⊢
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
  rw [Nat.succ_mul, show 64 * B * (f + 1) = 64 * (f + 1) * B by ac_rfl]
  omega
theorem ot_sym_chunk {f n b m t : Nat} {l : List (Zp p)} {y : Zp p} (ht : t < 64)
    (hm : m = if n - 64 * (f + 1) * b < 64 * (f + 1) then n - 64 * (f + 1) * b else 64 * (f + 1)) :
    sym f m ((l.drop (64 * (f + 1) * b)).getD · 0) t y = sym f n (l.getD · 0) (64 * b + t) y := by
  unfold sym
  refine lsum_congr fun r hr => congrArg (· * _) ?_
  have hr := List.mem_range.1 hr
  have e : (f + 1) * (64 * b + t) + r = 64 * (f + 1) * b + ((f + 1) * t + r) := by
    rw [Nat.mul_add, show (f + 1) * (64 * b) = 64 * (f + 1) * b by ac_rfl]; omega
  have k : (f + 1) * t ≤ (f + 1) * 63 := Nat.mul_le_mul_left _ (by omega)
  unfold MM.Share.padv
  dsimp only
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  generalize (f + 1) * t = u at k ⊢
  generalize 64 * (f + 1) * b = w at hm ⊢
  split at hm <;> split <;> split <;> first | rfl | omega
theorem symbols_spec (hp : Md p) {a : Vec} {src dst f : Nat} {l : List (Zp p)} {y : Zp p} (h : Has a src (encZ l)) (ba : Bnd a 256)
    (hf : 1 ≤ f ∧ f ≤ 63) (hl : l.length ≤ 49152) (hd : dst + lenZ p (groups f l.length) ≤ a.size)
    (hx : dst + lenZ p (groups f l.length) ≤ src ∨ src + lenZ p l.length ≤ dst) (hs : a.size < 2 ^ 41) :
    j_symbols.Does O [src, dst, l.length, f, y.val, p] [a] fun _ out => Keeps a (out 0) dst (dst + lenZ p (groups f l.length)) ∧ Bnd (out 0) 256 ∧
      Has (out 0) dst (encZ (tab (groups f l.length) fun t => sym f l.length (l.getD · 0) t y)) := by
  have hf1 := hf.1
  have hf2 := hf.2
  have h0 := h.1
  rw [length_encZ] at h0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = fun t => sym f l.length (l.getD · 0) t y := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = groups f l.length := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Nat → Bytes, E = fun k => encZ (tab k σ) := ⟨_, rfl⟩
  obtain ⟨LG, hLG⟩ : ∃ LG, LG = lenZ p G := ⟨_, rfl⟩
  rw [← hσ, ← hG, ← hLG]
  rw [← hG, ← hLG] at hd hx
  have lp : p < 2 ^ 64 := by rcases hp with e | e <;> omega
  have ly := val_lt y
  vc_start
  vc_step 1
  subst hc
  vc_for Keeps a₀ a dst (dst + LG) ∧ Bnd a 256 ∧ Has a dst (E (min (64 * b) G))
  · refine ⟨⟨rfl, fun _ _ => rfl⟩, ba, ?_⟩
    have z : (E (min (64 * 0) G)).length = 0 := by
      rw [hE]; dsimp only; rw [length_encZ, ot_length_tab, Nat.mul_zero, Nat.zero_min]; have := ot_lenZ_le (p := p) 0; omega
    exact has_iff.2 ⟨by omega, fun k hk => by omega⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have hb : 64 * (f + 1) * b < l.length := by
      have := (Nat.le_div_iff_mul_le (show 0 < 64 * (f + 1) by omega)).1 (show b + 1 ≤ _ from hi_b)
      rw [Nat.succ_mul, Nat.mul_comm b] at this
      omega
    have lb : b < 49152 := by
      have : 1 * b ≤ 64 * (f + 1) * b := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsrc : Has a src (encZ l) := h.keep i1.1 fun k h1 h2 => i1.2 k (by rw [length_encZ] at h2; omega)
    vc_step 2
    obtain ⟨c1, c2⟩ := ot_chunk_count hb hm
    rw [← hG] at c2
    have eg : g = groups f m := hg
    have m1 : m ≤ 4096 ∧ 64 * (f + 1) * b + m ≤ l.length := by rw [hm]; split <;> omega
    obtain ⟨k1, k2⟩ := Has.chunk (k := 64 * (f + 1) * b) (m := m) hsrc (by rw [Nat.mul_assoc]; omega) m1.2
    have l1 : lenZ p (64 * b + g) = lenZ p (64 * b) + lenZ p g := lenZ_add (by omega) g
    have l2 : lenZ p (64 * b + g) ≤ LG := hLG ▸ ot_lenZ_mono (by omega)
    vc_step 2
    rw [← h_j_bytes_0.1, ← h_j_bytes.1] at k1 k2
    vc_call unpack_spec O hp (n := m) (l := l.drop (64 * (f + 1) * b)) (size_slice (by omega)) ((size_slice (by omega)).trans h_j_bytes.1)
      (by rw [List.length_drop]; omega) k2 (by omega)
    vc_call sym_spec O hp (n := m) (f := ((l.drop (64 * (f + 1) * b)).getD · 0))
      (by first | exact h_j_unpack | (rw [slice_splice_same sz_v' (by omega)]; exact h_j_unpack)) (by rw [size_slice (by omega)]; exact eg)
      (by omega) (by omega)
    rw [← eg] at h_j_sym
    vc_step 2
    have j3 := h_j_bytes_2
    have j4 := h_j_bytes
    vc_call pack_spec O hp (n := g) (f := fun t => sym f m ((l.drop (64 * (f + 1) * b)).getD · 0) t y)
      (by first | exact h_j_sym | (rw [slice_splice_same h_j_sym.size (by omega)]; exact h_j_sym)) (by rw [size_slice (by omega)]; exact j4.1) (by omega)
    vc
    have e : E (64 * b + g) = E (64 * b) ++ a'.toList := by
      rw [hE, h_j_pack]
      dsimp only
      rw [ot_tab_add, encZ_append (by rw [ot_length_tab]; omega), hσ]
      exact congrArg (_ ++ encZ ·) (ot_tab_congr fun t ht => (ot_sym_chunk (by omega) hm).symm)
    have lE : (E (64 * b)).length = lenZ p (64 * b) := by rw [hE]; dsimp only; rw [length_encZ, ot_length_tab]
    rw [Nat.min_eq_left (by omega)] at i3
    rw [← c2, ← eg, e]
    refine ⟨⟨by rw [size_splice]; exact i1.1, fun z hz => ?_⟩, i2.splice (Pf.bnd_of_bytes h_j_pack (encZ_bytes _)), has_append.2 ⟨?_, ?_⟩⟩
    · rw [rd_splice_out (by omega)]; exact i1.2 z hz
    · exact i3.keep size_splice fun z _ _ => rd_splice_out (by omega)
    · rw [lE, ← j3.1]; exact Has.splice (by omega)
  · vc
    rw [Nat.min_eq_right (hG ▸ ot_chunk_end f l.length), hE] at inv
    exact inv
  all_goals exact Nat.zero_le _
end Threshold.JPf
