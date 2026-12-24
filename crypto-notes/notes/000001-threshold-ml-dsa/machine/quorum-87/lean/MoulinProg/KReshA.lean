import MoulinProg.KLog
import MoulinProg.KTopCode
/-! A resharing: places, helpers, the parts of the kept deal, and entries. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
namespace Resh
theorem sorted_le {l : List Place} (h : l.Pairwise (· < ·)) {a b : Nat} (hl : ∀ x ∈ l, a ≤ x.val ∧ x.val < b) : l.length ≤ b - a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    have h1 := List.pairwise_cons.1 h
    have := ih h1.2 (a := x.val + 1) fun y hy => ⟨h1.1 y hy, (hl y (List.mem_cons_of_mem _ hy)).2⟩
    have := hl x List.mem_cons_self
    simp only [List.length_cons]; omega
/-- The places of a resharing. -/
structure ReshF (R : Par) : Prop where
  up : ¬ R.pk
  D : R.D = R.S
  tS : R.places.take R.S.length = R.S
  tS' : (R.places.drop 0).take R.S.length = R.S
  tN : (R.places.drop R.S.length).take R.N.length = R.N
  len : R.places.length = R.S.length + R.N.length
  nS : R.S.length ≤ 128 ∧ 2 * R.f + 1 ≤ R.S.length ∧ 1 ≤ R.f
  nN : 2 * R.f' + 1 ≤ R.N.length ∧ R.N.length ≤ 128
  ndS : R.S.Nodup
  ndN : R.N.Nodup
  nd : R.places.Nodup
  oS : ∀ j ∈ R.S, j.val < 128
  oN : ∀ j ∈ R.N, 128 ≤ j.val
theorem reshF {R : Par} (hr : R.kind = .reshare) (ok : R.Ok) : ReshF R := by
  obtain ⟨a, b, c, d, -⟩ := ok.N_ok hr
  have e := sorted_le b (a := 128) (b := 256) fun x hx => ⟨c x hx, x.isLt⟩
  have e' := sorted_le ok.S_sorted (a := 0) (b := 128) fun x hx => ⟨Nat.zero_le _, ok.S_old x hx⟩
  have := ok.S_len; have := ok.f_pos
  have n1 : R.S.Nodup := ok.S_sorted.imp fun h => Fin.ne_of_lt h
  have n2 : R.N.Nodup := b.imp fun h => Fin.ne_of_lt h
  refine ⟨fun h => by simp [Par.pk, hr] at h, by simp [Par.D, hr], by simp [Par.places], by simp [Par.places], by simp [Par.places],
    by simp [Par.places], by omega, by omega, n1, n2, List.nodup_append.2 ⟨n1, n2, fun x hx y hy e => ?_⟩, ok.S_old, c⟩
  have := ok.S_old x hx; have := c y hy; subst e; omega
theorem does_args {q : Lang.Proc} {xs xs' : List Nat} {bs : List Vec} {Q : Nat → (Nat → Vec) → Prop} (h : q.Does O xs bs Q) (e : xs = xs') :
    q.Does O xs' bs Q := e ▸ h
theorem tab_same {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ k, k < n → f k = g k) : E2E.tab n f = E2E.tab n g :=
  List.map_congr_left fun k hk => h k (List.mem_range.1 hk)
theorem has_moved {a b : Vec} {o u : Nat} {x : Bytes} (h : Has b o x) (hu : u + x.length ≤ a.size)
    (e : ∀ k, k < x.length → rd a (u + k) = rd b (o + k)) : Has a u x :=
  Has.of_slice (n := x.length)
    ((congrArg Array.toList (slice_eq hu (size_slice h.1) fun j hj => by rw [rd_slice_lt hj, e j hj])).trans h.slice) hu
theorem bit_and {a b : Prop} [Decidable a] [Decidable b] : bit a &&& bit b = bit (a ∧ b) := by
  by_cases h : a <;> by_cases h' : b <;> simp [bit, h, h']
section
variable {p : Nat} [FermatPrime p] (hp : Md p)
include hp
theorem pt_val (i : Place) : (ptZ p i).val = i.val % 128 + 1 := val_nat (by rcases hp with h | h <;> omega)
theorem zero_val : (0 : Zp p).val = 0 := val_nat (x := 0) (by rcases hp with h | h <;> omega)
theorem sc_drop {x y : Zp p} (h : x * sc p = y * sc p) : x = y := by
  have e := Lean.Grind.Field.mul_inv_cancel (sc_ne hp)
  generalize (sc p)⁻¹ = t at e
  grind
omit hp in
theorem addPad_tab (st : E2E.Lab → Place → Place → Nat → Zp p) (l : E2E.Lab) (G : List Place) (i : Place) (n : Nat) (g : Nat → Zp p) :
    addPad st l G i (E2E.tab n g) = E2E.tab n fun k => g k + padAt st l G i k := by
  apply List.ext_getElem <;> simp [addPad, E2E.tab]
omit hp in
theorem wd_cut {s : Nat} {a : Vec} {o n : Nat} {f : Nat → Zp p} (h : Wd s a o n f) : Wd s (Lang.slice a o (s * n)) 0 n f := by
  have := h.slice (u := o) (l := s * n) (Nat.le_refl _) (Nat.le_refl _) h.1
  rwa [Nat.sub_self] at this
theorem ldAt {a : Vec} {o n : Nat} {f : Nat → Zp p} (h : Wd 8 a o n f) (ba : Bnd a 256) (hn : n < 2 ^ 40) (x : Vec) (o' l : Nat) (hx : x.size = n)
    (eo : o' = o) (el : l = 8 * n) : j_ld.Does O [] [x, Lang.slice a o' l] fun _ out => IsV (out 0) n f := by
  subst eo el; exact ld_spec O hp hx (wd_cut h) ba.slice hn
theorem ld4At {a : Vec} {o n : Nat} {f : Nat → Zp p} (h : Wd 4 a o n f) (ba : Bnd a 256) (hn : n < 2 ^ 40) (x : Vec) (o' l : Nat) (hx : x.size = n)
    (eo : o' = o) (el : l = 4 * n) : j_ld4.Does O [] [x, Lang.slice a o' l] fun _ out => IsV (out 0) n f := by
  subst eo el; exact ld4_spec O hp hx (wd_cut h) ba.slice hn
omit hp in
theorem isV_two {b c : Vec} {n k m : Nat} {f g : Nat → Zp p} (h1 : IsV b n f) (h2 : IsV c k g) (h : n + k ≤ 4096) (hm : m = 4096) :
    IsV (Lang.splice (Lang.splice (Lang.zeros m) 0 b) n c) 4096 fun j => if j < n then f j else if j < n + k then g (j - n) else 0 := by
  subst hm
  have s1 := h1.size; have s2 := h2.size
  refine ⟨by simp, fun j hj => ?_⟩
  dsimp only
  by_cases c1 : j < n
  · rw [rd_splice_out (.inl c1), rd_splice_in (by omega) (by omega) (by simp; omega), if_pos c1]; exact h1.get c1
  by_cases c2 : j < n + k
  · rw [rd_splice_in (by omega) (by omega) (by simp; omega), if_neg c1, if_pos c2]; exact h2.get (by omega)
  · rw [rd_splice_out (.inr (by omega)), rd_splice_out (.inr (by omega)), if_neg c1, if_neg c2]; exact (IsV.zeros (n := 4096)).get hj
end
variable {R : Par} {i : Place} {o : Ops} {v : View} {hd px a ks d inp ix res : Vec} {s : Val → FP}
theorem parts_aux {p : Nat} [FermatPrime p] (hp : Md p) {oo : Ops} (hO : Tied O oo) (hr : R.kind = .reshare) (ok : R.Ok) (hh : Params R i hd)
    (hi : i ∈ R.S) {st : E2E.Lab → Place → Place → Nat → Zp p} (h1 : ks.size = 85672) (bk : Bnd ks 256) (hl : Lanes oo R i ks st) {w : Vec}
    (hx : w.size ≤ 3984) : j_parts.Does O [p] [w, hd, ks] fun _ out => IsV (out 0) w.size (R.part (ptZ p) st i) := by
  have F := reshF hr ok
  have hD : i ∈ R.D := F.D ▸ hi
  have sh := hh.size; have bh := hh.bnd; have h2 := hh.par.2.1
  have nS := F.nS; have nN := F.nN
  have wd : R.wd = R.S.length - R.f := by rw [Par.wd, F.D]
  have dg : R.deg true = R.f' := by simp [Par.deg, hr]
  have pp : 0 < p := by rcases hp with h | h <;> omega
  have pv := pt_val hp i
  vc_start
  vc_call (fun (g : Vec) (hg : g.size = 7) => does_args O (xs' := [1]) (kgeo_spec O F.up ok hh hg true) rfl)
  have G := h_j_kgeo
  have g1 : rd g 1 = R.wd := rd_of_toList G
  have g4 : rd g 4 = R.deg true := rd_of_toList G
  have g1' : 2 ≤ rd g 1 ∧ rd g 1 ≤ 127 := by omega
  have g4' : rd g 4 < 64 := by omega
  vc_step
  vc_call (fun (x : Vec) (h : x.size = R.deg true + 1) => seedpts_spec O F.up ok hh hp G hD h)
  obtain ⟨s1, s2, s3⟩ := h_j_seedpts
  vc_call (fun (z : Vec) (h : z.size = (R.seeded true i).length) => does_args O (xs' := [0, p]) (lag_spec O hp s1 s2 (y := 0) h (by omega))
    (by rw [zero_val hp]))
  vc_for Bnd V p ∧ Bnd o p ∧ ∀ c, c < b → 512 * c * R.wd < w.size → ∀ t, t < 512 →
    rd o (512 * c + t) = (R.dpoly (ptZ p) st true (512 * c + t) i 0).val
  · exact ⟨Bnd.zeros pp, Bnd.zeros pp, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have bb : 512 * b * rd g 1 ≤ 1536 * 127 := Nat.mul_le_mul (by omega) g1'.2
    vc_split
    · vc_call (fun (V : Vec) (h : V.size = 32768) (h' : Bnd V p) =>
        does_args O (xs' := [1, p, b]) (seedrows_spec O F.up ok hh hp hO h1 bk hl G (b := b) hD h h' (by omega)) rfl)
      obtain ⟨r1, r2, r3⟩ := h_j_seedrows
      have hV : IsV (Lang.slice V 0 (512 * n)) (512 * n) fun j => st (.point true) i (R.seeded true i)[j / 512]! (512 * b + j % 512) :=
        ⟨size_slice (by omega), fun j hj => by
          have := r3 (j / 512) (by omega) (j % 512) (by omega)
          rw [Nat.div_add_mod] at this
          rw [rd_slice_lt hj, Nat.zero_add]; exact this⟩
      vc_call (fun (r : Vec) (h : r.size = 512) => comb_spec O hp h_j_lag hV h (by omega) (by omega) (by decide))
      vc
      refine ⟨r2, i2.splice h_j_comb.bnd, fun c hc h t ht => ?_⟩
      have sc := h_j_comb.size
      by_cases e : c = b
      · subst e
        rw [rd_splice_add (by omega) (by omega), h_j_comb.get ht, Par.dpoly, ← lsum_lag]
        exact congrArg _ (lsum_congr fun k _ => by rw [show (512 * k + t) / 512 = k by omega, show (512 * k + t) % 512 = t by omega])
      · rw [rd_splice_out (by omega)]; exact i3 c (by omega) h t ht
    · vc
      refine ⟨i1, i2, fun c hc' h t ht => i3 c ?_ h t ht⟩
      by_cases e : c = b
      · subst e; rw [← g1] at h; first | exact absurd h hc | omega | simp_all
      · omega
  obtain ⟨i1, i2, i3⟩ := inv
  vc_call (fun (z : Vec) (y : Nat) (hy : y = (ptZ p i).val) => does_args O (xs' := [y, p]) (powers_spec O hp (w := z) (x := ptZ p i)) (by rw [hy]))
  have bz := h_j_powers.bnd
  vc_for ∀ j, j < k → rd v j = (R.part (ptZ p) st i j).val
  · intro j hj; omega
  · have b1 : k / rd g 1 < 2048 := Nat.div_lt_of_lt_mul (by omega)
    have b2 : k % rd g 1 < 128 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    vc_call (j_mont.spec O _ _ hp (i2 _) (bz _))
    vc
    intro j hj
    rw [rd_wr]
    split
    · rename_i e
      rw [e.1]
      have e1 := i3 (k / R.wd / 512) (by rw [← g1]; omega)
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) (Nat.div_mul_le_self _ _)) hi_k) (k / R.wd % 512) (by omega)
      rw [Nat.div_add_mod] at e1
      have e2 := h_j_powers.get (i := k % R.wd) (by rw [← g1]; simpa using b2)
      have e3 := h_j_mont.2
      rw [g1, e1, e2, nat_val, nat_val] at e3
      rw [← val_nat h_j_mont.1, Par.part]
      exact congrArg _ (sc_drop hp (e3.trans (by grind)))
    · apply inv; omega
  vc
  exact ⟨sz_v, inv⟩
theorem entry_aux {x y : Vec} {f : Nat → FP} {g : Nat → Fq} {t : Nat} (ba : Bnd a 256) (sa : a.size < 2 ^ 40) (hx : IsP x 16 f) (hy : IsQ y 32 g)
    (h1 : res.size = 4) (ht : 8192 ≤ t ∧ t + 232 ≤ a.size) : j_entry.Does O [t] [a, res, x, y] fun _ out =>
      Only a (out 0) [(0, 168), (t + 64, t + 232)] ∧ Has (out 0) 0 (body ⟨tab 16 f, tab 32 g⟩) ∧ Has (out 0) (t + 64) (body ⟨tab 16 f, tab 32 g⟩) ∧
      (out 1).size = 4 ∧ rd (out 1) 1 = 232 ∧ rd (out 1) 2 = 16 ∧ rd (out 1) 3 = 32 := by
  have sx := hx.1; have sy := hy.1
  vc_start
  vc_call (fun (s : Vec) (hs : s.size = 72) => pack_spec O Md.P hx (hs.trans (by rw [lenZ_P]; rfl)) (by decide))
  have b1 := Pf.bnd_of_bytes h_j_pack (encZ_bytes _)
  vc_call (fun (s : Vec) (hs : s.size = 96) => pack_spec O Md.q hy (hs.trans (by rw [lenZ_Q])) (by decide))
  have b2 := Pf.bnd_of_bytes h_j_pack (encZ_bytes _)
  vc_call (fun (b : Vec) (t s n : Nat) (bb : Bnd b 256) (sb : b.size < 2 ^ 40) => kmove_spec O bb sb (t := t) (s := s) (n := n))
  vc
  obtain ⟨k1, k2⟩ := h_j_kmove
  have e : body ⟨tab 16 f, tab 32 g⟩ = a'_0.toList ++ a'.toList := by rw [h_j_pack_0, h_j_pack, encZ_P, encZ_Q]; rfl
  have l1 : a'_0.toList.length = 72 := by simp [sz_a'_0]
  have l2 : (a'_0.toList ++ a'.toList).length = 168 := by simp [sz_a'_0, sz_a']
  have hb : Has (Lang.splice (Lang.splice a_0 0 a'_0) 72 a') 0 (a'_0.toList ++ a'.toList) := Has.append.2
    ⟨(Has.splice (by omega)).keep size_splice fun k _ h => rd_splice_out (.inl (by omega)), by
      rw [l1]; exact Has.splice (by simp; omega)⟩
  rw [e]
  refine ⟨⟨sz_a, k1.2.1, fun n hn => ?_⟩, k1.has hb (by simp [sz_a'_0, sz_a']; omega), has_moved hb (by omega) (by rw [l2]; exact k2),
    by simp [h1], by simp [rd_wr, h1], by simp [rd_wr, h1], by simp [rd_wr, h1]⟩
  have c1 := hn _ List.mem_cons_self
  have c2 := hn _ (List.mem_cons_of_mem _ List.mem_cons_self)
  dsimp only at c1 c2
  rw [k1.2.2 n (by simp; omega), rd_splice_out (by omega), rd_splice_out (by omega)]
end Resh
end Threshold.JPf
