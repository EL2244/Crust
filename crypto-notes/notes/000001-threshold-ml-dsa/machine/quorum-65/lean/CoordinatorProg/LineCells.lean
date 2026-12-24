import CoordinatorProg.LineNoteA
/-! One column of the messages of round 19. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {i : Place}
variable {p : Nat} [FermatPrime p]

theorem cl_xor : ∀ (m : Nat) (x z : Bytes), m ≤ z.length → xorB (List.replicate m 0 ++ x) z = z.take m ++ xorB x (z.drop m)
  | 0, _, _, _ => rfl
  | m + 1, x, a :: z, h => by
    have := cl_xor m x z (by simpa using h)
    simp only [xorB] at this ⊢
    simp [List.replicate_succ, this]
/-- r reads n values from b. -/
def Got' (r : Option (List (Zp p))) (n : Nat) (b : Bytes) : Prop :=
  ((∃ l : List (Zp p), l.length = n ∧ encZ l = b) → r.isSome = true) ∧ ∀ l, r = some l → l.length = n ∧ encZ l = b
theorem cells_spec (T : Tied O o) (hp : Md p) {a sx hd sums heads cells : Vec} {u n : Nat} {y : Y} {e : Place → Option (List (Zp p))} (f : Fine c)
    (h : Params c.R i hd) (hy : Has hd 544 (bytesOf y)) (sa : a.size = 384) (ss : sx.size = 2 ^ 25 ∧ Bnd sx 256)
    (h1 : sums.size = 64 * c.R.S.length ∧ Bnd sums 256) (h2 : heads.size = 64 * c.R.S.length ∧ Bnd heads 256) (h3 : cells.size = 9 * c.R.S.length ∧ Bnd cells 256)
    (hu : u < 17792) (hn : n ≤ 3 ∧ lenZ p n = 9) {z : Nat → Bytes}
    (hz : ∀ k, z k = (o.ro (.key (cut sums.toList (64 * k) 64) (.stream y c.R.S[k]! false))).take (73 + 9 * u))
    (he : ∀ k, k < c.R.S.length → Got' (e c.R.S[k]!) n (xorB (cut cells.toList (9 * k) 9) ((z k).drop (64 + 9 * u)))) :
    l_cells.Does O [u, n, p] [a, sx, hd, sums, heads, cells] fun r out =>
      r = bit (∀ k, k < c.R.S.length → (z k).take 64 = cut heads.toList (64 * k) 64 ∧ (e c.R.S[k]!).isSome = true) ∧
        (r = 1 → ∀ k, k < c.R.S.length → ∀ t, t < n → rd (out 0) (n * k + t) = (((e c.R.S[k]!).getD []).getD t 0).val) := by
  obtain ⟨n1, n2, -⟩ := f.nums
  obtain ⟨s1, b1⟩ := ss
  obtain ⟨s2, b2⟩ := h1
  obtain ⟨s3, b3⟩ := h2
  obtain ⟨s4, b4⟩ := h3
  obtain ⟨n3, n4⟩ := hn
  have sh := h.size
  have bh := h.bnd
  have q7 := h.par.2.2.2.2.2.2.1
  vc_start
  vc
  vc_for Bnd sx 256 ∧ ok = bit (∀ j, j < k → j < c.R.S.length → (z j).take 64 = cut heads.toList (64 * j) 64 ∧ (e c.R.S[j]!).isSome = true) ∧
    (ok = 1 → ∀ j, j < k → j < c.R.S.length → ∀ t, t < n → rd a (n * j + t) = (((e c.R.S[j]!).getD []).getD t 0).val)
  · exact ⟨b1, (bit_pos nofun).symm, fun _ => nofun⟩
  rotate_left
  · vc
    exact ⟨inv.2.1.trans (bit_congr ⟨fun z k hk => z k (by omega) hk, fun z k _ hk => z k hk⟩), fun z k hk => inv.2.2 z k (by omega) hk⟩
  obtain ⟨i1, i2, i3⟩ := inv
  vc_split
  rotate_left
  · vc
    exact ⟨i1, i2.trans (bit_congr ⟨fun z j a b => z j (by omega) b, fun z j a b => z j (by omega) b⟩), fun z j a b => i3 z j (by omega) b⟩
  have lt : k < c.R.S.length := by omega
  have pk : rd hd (16 + k) = c.R.S[k]!.val := by
    rw [h.at (k := k) (by omega), getElem!_pos c.R.S k lt]; exact congrArg Fin.val (List.getElem_append_left lt)
  have sc : (slice cells (9 * k) 9).size = 9 := size_slice (by omega)
  have nk : n * k ≤ 3 * k := Nat.mul_le_mul_right _ n3
  vc_step 3
  have tx := grow (b := slice cells (9 * k) 9) (o := 64 + 9 * u) (Has.splice (a := sx) (o := 0) (b := Lang.zeros (64 + 9 * u)) (by rw [size_zeros]; omega))
    (by rw [length_toList', size_zeros]) (by rw [size_splice]; omega)
  have lx : ((Lang.zeros (64 + 9 * u)).toList ++ (slice cells (9 * k) 9).toList).length = 73 + 9 * u := by
    rw [List.length_append, length_toList', length_toList', size_zeros, sc]; omega
  have CV := j_cover.spec O T y c.R.S[k]! (some false) _ _ (slice sums (64 * k) 64) (slice hd 544 64) 0 ⟨size_slice (by omega), b2.slice⟩ (slice_y hy)
    ⟨tx, by omega⟩ ((i1.splice (Bnd.zeros (by decide))).splice b4.slice) (by simp only [size_splice]; omega)
  rw [lx, ← pk, toList_slice, toList_slice, toList_zeros, ← cut, ← cut, ← hz, show wtByte (some false) = 0 from rfl] at CV
  rw [size_slice (by omega)]
  vc_call CV
  obtain ⟨-, c1, c2, -⟩ := h_j_cover
  have lz : (z k).length = 73 + 9 * u := by rw [hz, length_take']
  rw [cl_xor _ _ _ (by omega), Has.append, List.take_add, Has.append] at c2
  have e1 := c2.1.1.slice
  have e2 := c2.2.slice
  simp only [List.length_take, List.length_append, List.length_drop, xorB, List.length_zipWith, cut, length_toList', lz] at e1 e2
  rw [show min 64 (73 + 9 * u) = 64 by omega] at e1
  rw [show 0 + _ = 64 + 9 * u by omega, show min _ _ = 9 by omega] at e2
  obtain ⟨g1, g2⟩ := he k lt
  rw [xorB, cut, ← e2] at g1 g2
  have s9 : (slice sx (64 + 9 * u) 9).size = lenZ p n := by rw [n4]; exact size_slice (by omega)
  clear c2 CV tx
  vc_step 1
  vc_call valid_spec O hp s9 c1.slice (by omega)
  have eb : same_r &&& j_valid_r = bit ((z k).take 64 = cut heads.toList (64 * k) 64 ∧ (e c.R.S[k]!).isSome = true) := by
    rw [h_same, h_j_valid, Sj.band]
    refine bit_congr (and_congr ?_ ⟨g1, fun z => (Option.isSome_iff_exists.1 z).imp g2⟩)
    rw [← e1, cut, ← toList_slice, Array.toList_inj]
  have nx : ok &&& (same_r &&& j_valid_r) =
      bit (∀ j, j < k + 1 → j < c.R.S.length → (z j).take 64 = cut heads.toList (64 * j) 64 ∧ (e c.R.S[j]!).isSome = true) := by
    rw [eb, i2, Sj.band]
    exact bit_congr ⟨fun z j a b => if q : j = k then q ▸ z.2 else z.1 j (by omega) b, fun z => ⟨fun j a b => z j (by omega) b, z k (by omega) lt⟩⟩
  have o1 := i2 ▸ bit_le
  clear h_same h_j_valid i2
  vc_step 1
  vc_split
  · obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 (bit_eq_one.1 (eb.symm.trans (hb.symm.trans hc))).2
    obtain ⟨l1, l2⟩ := g2 l el
    vc_call unpack_spec O hp (size_slice (by omega)) s9 (Nat.le_of_eq l1.symm) (l2 ▸ List.prefix_refl _) (by omega)
    vc
    refine ⟨c1, by rw [hok, ← nx, ← hb, hc], fun z j x y t ht => ?_⟩
    have sz := h_j_unpack.size
    by_cases q : j = k
    · subst q; rw [rd_splice_add (by omega) (by omega), el]; exact h_j_unpack.get ht
    · have : n * (j + 1) ≤ n * k := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      rw [rd_splice_out (by omega)]
      have : ok ≤ ok_0 := by rw [hok]; exact Nat.and_le_left
      exact i3 (by omega) j (by omega) y t ht
  · vc
    refine ⟨c1, by rw [hok, hb, nx], fun z => ?_⟩
    have := eb ▸ bit_le
    rw [hok, show b = 0 by omega, Nat.and_zero] at z
    cases z
end Threshold.JPf.Ln
