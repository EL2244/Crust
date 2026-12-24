import MoulinProg.OHold
import MoulinProg.OPostCode
import MoulinProg.LStream
import MoulinProg.LExt
import MoulinProg.LFft
import MoulinProg.LGauss
import Prog.Proof.Expand
import Prog.Proof.Mul
/-! The shares of w, their long opening, and the tables of a batch that turns ready. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem Wd.lcut {s : Nat} {a : Vec} {y n : Nat} {f : Nat → Zp p} (h : Wd s a y n f) {m : Nat} (hm : m ≤ n) : Wd s (Lang.slice a y (s * m)) 0 m f := by
  have a1 : s * m ≤ s * n := Nat.mul_le_mul_left _ hm
  have := ((h.sub (k := 0) (m := m) (by omega)).congr (g := f) fun i _ => by rw [Nat.zero_add]).slice (u := y) (l := s * m) (by omega) (by omega)
    (by have := h.1; omega)
  rwa [show y + s * 0 - y = 0 by omega] at this
theorem ol_ldq {y s : Vec} {n : Nat} {f : Nat → Fq} (hy : y.size = n) (hs : Wd 4 s 0 n f) (bs : Bnd s 256) (hn : n < 2 ^ 40) :
    j_ldq.Does O [] [y, s] fun _ out => IsV (out 0) n f := by
  have s1 := hs.1
  vc_start
  vc_for Fill y y₀ (fun i => (f i).val) i
  · exact Fill.start
  · vc
    refine inv.wr (by omega) ?_
    rw [h_load32.1, le_slice_zero (Nat.le_refl _), ← hs.2 i (by omega), Nat.zero_add]
  · vc
    exact (inv.cast (by omega)).is (by omega)
theorem ol_coefs {a : Vec} {k y : Nat} {v : Nat → Fq} (h : IsV a (256 * k) fun n => v (y + n)) : Coefs a k (polyQ v y) :=
  Is.congr h fun n _ => by
    rw [Sig.Assemble.coef, polyQ, Sig.NP.coeff_ofCoeffs _ (Nat.mod_lt _ (by decide)), Nat.add_assoc, Nat.div_add_mod]; rfl
theorem ol_isV {a : Vec} {k : Nat} {v : Nat → Sig.Assemble.Rq} (h : Coefs a k v) :
    IsV (p := Fields.q) a (256 * k) fun n => (v (n / 256)).coeff (n % 256) := Is.congr h fun _ _ => rfl
theorem ol_abar {w A y : Vec} {M : Mat} {v : Nat → Sig.Assemble.Rq} (hw : w.size = 2048) (hA : IsA A M) (hc : Coefs y 15 v) :
    Code.abar.Does O [] [w, A, y] fun _ out => Coefs (out 0) 8 (E2E.abar M v) := by
  have sy : y.size = 3840 := hc.size
  have sA : A.size = 14336 := Hats.size hA
  have h1 : Coefs (slice y 0 1792) 7 v := (hc.slice (o := 0) (m := 7) (by omega)).congr fun i _ => by rw [Nat.zero_add]
  have h2 : Coefs (slice y 1792 2048) 8 fun i => v (7 + i) := hc.slice (o := 7) (m := 8) (by omega)
  have b2 := h2.bnd; have s2 := h2.size
  vc_start
  vc_step 1
  have b1 := h_amul.bnd
  vc
  exact coefs_add h_amul h2 h_vadd (by omega)
/-- One more string is written after b. -/
theorem ol_more {s0 s t : Vec} {x y : Nat} {b c : Bytes} (k : Keeps s0 s x (x + b.length)) (bs : Bnd s 256) (h : Has s x b) (ht : t.toList = c)
    (bc : IsBytes c) (hy : y = x + b.length) (hs : y + c.length ≤ s.size) :
    Keeps s0 (splice s y t) x (x + (b ++ c).length) ∧ Bnd (splice s y t) 256 ∧ Has (splice s y t) x (b ++ c) := by
  have st := size_of_toList ht
  subst hy
  refine ⟨⟨by rw [size_splice, k.1], fun n hn => ?_⟩, bs.splice (Pf.bnd_of_bytes ht bc), has_append.2 ⟨?_, ?_⟩⟩
  · rw [List.length_append] at hn
    rw [rd_splice_out (by omega), k.2 n (by omega)]
  · exact h.keep size_splice fun n _ _ => rd_splice_out (by omega)
  · rw [← ht]; exact Has.splice (by omega)
theorem ol_start {s : Vec} {x : Nat} (h : x ≤ s.size) : Keeps s s x (x + ([] : Bytes).length) ∧ Has s x [] :=
  ⟨⟨rfl, fun _ _ => rfl⟩, has_iff.2 ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
theorem ol_encQ (l m : List Fq) : encQ (l ++ m) = encQ l ++ encQ m := List.flatMap_append
theorem ol_rows {α β : Type} (f : α → List β) (n : Nat) (h : ∀ a, (f a).length = n) (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ]; omega
theorem ol_tab {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]
def wRow (op : Ops) (z : Sec) (ρ : Rho) (a : Nat) : List Fq :=
  tab 2048 fun n => (E2E.abar (op.E.xa ρ) (polyQ z.q (3840 * a)) (n / 256)).coeff (n % 256)
theorem formw_spec {op : Ops} (T : Tied O op) {sx rho : Vec} {z key : Sec} {ρ : Rho} {n x : Nat} (hn : n ≤ 32) (hr : rho.toList = rhoBytes ρ)
    (hz : W4 sx (38912 + 35904 * n) (3840 * n) z.q) (bs : Bnd sx 256) (hx : 38912 + 51264 * n ≤ x ∧ x + 6144 * n ≤ sx.size ∧ sx.size < 2 ^ 40) :
    j_formw.Does O [n, x] [sx, rho] fun _ out => Keeps sx (out 0) x (x + 6144 * n) ∧ Bnd (out 0) 256 ∧
      Has (out 0) x (encQ (form op.E z key (.load ρ n)).q) := by
  obtain ⟨r1, r2, r3⟩ := hx
  have sr : rho.size = 32 := by rw [size_of_toList hr]; exact ol_tab ..
  have lw : ∀ k, (encQ ((List.range k).flatMap (wRow op z ρ))).length = 6144 * k := fun k => by
    rw [length_encQ, ol_rows (wRow op z ρ) 2048 fun _ => ol_tab .., List.length_range]; omega
  have hz' := w4_iff.1 hz
  vc_start
  vc_step 1
  have hA : IsA A (op.E.xa ρ) := by rw [← T.xa, ← hr]; exact h_expandA
  vc_for Keeps sx₀ sx x (x + (encQ ((List.range k).flatMap (wRow op z ρ))).length) ∧ Bnd sx 256 ∧ Has sx x (encQ ((List.range k).flatMap (wRow op z ρ)))
  · exact ⟨(ol_start (by omega)).1, bs, (ol_start (by omega)).2⟩
  · obtain ⟨k1, b1, h1⟩ := inv
    have l1 := lw k
    have a3 := (hz'.keep k1.1 fun m _ _ => k1.2 m (.inl (by omega))).sub (k := 3840 * k) (m := 3840) (by omega)
    rw [show 38912 + 35904 * n + 4 * (3840 * k) = 38912 + 35904 * n + 15360 * k by omega] at a3
    have a4 := a3.lcut (Nat.le_refl _)
    vc_call ol_ldq O sz_y a4 b1.slice (by decide)
    vc_call ol_abar O sz_w hA (ol_coefs (k := 15) h_j_ldq)
    have hv := ol_isV h_abar
    have sw := hv.size
    vc_step 1
    vc_call pack_spec O Md.q hv (by rw [size_slice (by omega), lenZ_Q]) (by decide)
    vc
    rw [List.range_succ, List.flatMap_append, ol_encQ, List.flatMap_singleton]
    refine ol_more k1 b1 h1 (by rw [h_j_pack, encZ_Q]; rfl) (encZ_Q _ ▸ encZ_bytes _) (by omega) ?_
    rw [length_encQ, wRow, ol_tab]; omega
  · vc
    rw [lw] at inv
    exact inv
theorem longq_spec {R : Par} {i : Place} {r v inp ix hd : Vec} {m g s : Nat} {e : Place → List (Zp Fields.q)} (hh : Params R i hd)
    (hm : 0 + m ≤ R.places.length) (hl : R.places.length ≤ 256) (hi : ix.size = 1288) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40)
    (he : Rows i ((R.places.drop 0).take m) e (groups g r.size) v inp ix 8 0 s s 0) (hG : Distinct (ptZ Fields.q) ((R.places.drop 0).take m))
    (hg : g < m) (hg' : g < 64) (hr : r.size < 2 ^ 30) : j_longq.Does O [g, s] [r, inp, ix, hd] fun _ out => (out 0).size = r.size ∧ Bnd (out 0) Fields.q ∧
      (FitAll (ptZ Fields.q) g ((R.places.drop 0).take m) e 0 (groups g r.size) →
        IsV (out 0) r.size ((readLong (ptZ Fields.q) g ((R.places.drop 0).take m) e r.size).getD · 0)) := by
  have hp := Md.q
  have sh := hh.size
  have ln : ((R.places.drop 0).take m).length = m := by simp; omega
  have tk : ((R.places.drop 0).take m).take (g + 1) = (R.places.drop 0).take (g + 1) := by rw [List.take_take]; congr 1; omega
  have gr : groups g r.size ≤ r.size ∧ r.size ≤ (g + 1) * groups g r.size := by
    have a := Nat.div_add_mod (r.size + g) (g + 1)
    have b := Nat.mod_lt (r.size + g) (show 0 < g + 1 by omega)
    refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_), by unfold groups; omega⟩
    rw [Nat.succ_mul, Nat.mul_add]; omega
  have rows := fun (a x : Vec) (lo n : Nat) (h1 : a.size = (g + 1) * n) (h2 : lo % 2 = 0) (h3 : lo + n ≤ groups g r.size) =>
    rows_spec O (v := x) (c := 0) (s1 := s) (s2 := s) (own := 0) (e := e) hp hh (m := g + 1) (o := 0) (by omega) hl (base := 8) (by omega) hi bi si
      (fun k hk => by
        have := he k (by rw [← tk] at hk; simp at hk ⊢; omega)
        simp only [List.getElem_take, Nat.zero_ne_one, false_and, if_false] at this ⊢
        exact this) h1 h2 h3 (by omega)
  have pts := fun (x : Vec) (h : x.size = g + 1) => points_spec O hp (x := x) (o := 0) hh (by omega) hl
  have := hp.lp_rng
  rw [← tk] at rows
  generalize hG' : (R.places.drop 0).take m = G at *
  have lt : (G.take (g + 1)).length = g + 1 := by simp; omega
  have sq : (g + 1) * (g + 1) ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
  have hgm : g < G.length := by omega
  clear hm ln hg hG'
  vc_start
  vc_step 1
  have hm' : m = groups g r.size := by assumption
  vc_call pts
  have X : IsPts x' (ptZ Fields.q) (G.take (g + 1)) := by rw [size_zeros, ← tk] at h_j_points; exact h_j_points
  vc_call fun (c : Vec) (a : c.size = (g + 1) * (g + 1)) => coefs_spec O (c := c) hp X (hG.take _) (by rw [lt]; exact a) (by omega) (by omega)
  obtain ⟨U, C, hU⟩ := h_j_coefs
  rw [lt] at C hU
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat → Zp Fields.q, Z = fun z => lsum (List.range (g + 1)) fun k =>
    U ((g + 1) * (z % (g + 1)) + k) * (e (G.take (g + 1))[k]!).getD (z / (g + 1)) 0 := ⟨_, rfl⟩
  vc_for Bnd a Fields.q ∧ ∀ z, z < r₀.size → z < (g + 1) * (64 * b) → rd r z = (Z z).val
  · exact ⟨Bnd.zeros (by omega), fun z _ h => by omega⟩
  · vc_step 1
    have n1 : 0 < n ∧ n ≤ 64 ∧ 64 * b + n ≤ m ∧ (n = 64 ∨ 64 * b + n = m) := by split at hn <;> omega
    have sm : (g + 1) * n ≤ 64 * 64 := Nat.mul_le_mul (by omega) n1.2.1
    vc_call rows
    have bA : Bnd (splice a 0 a') Fields.q := inv.1.splice h_j_rows.bnd
    have A := IsV.of_bnd (n := 4096) (by rw [size_splice]; omega) bA
    vc_for ∀ z, z < r₀.size → z < (g + 1) * (64 * b + t) → rd r z = (Z z).val
    · exact fun z h => inv.2 z (by omega)
    · have s3 : (g + 1) * (64 * b + t) ≤ 64 * 2 ^ 30 := Nat.mul_le_mul (by omega) (by omega)
      vc_for ∀ z, z < r₀.size → z < (g + 1) * (64 * b + t) + u → rd r z = (Z z).val
      · exact fun z h => inv z (by omega)
      · have s4 : (g + 1) * u + (g + 1) ≤ (g + 1) * (g + 1) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi_u
        have s5 := lp_row_lt (k := g) (m := g + 1) hi_t (by omega)
        vc_step 1
        vc_split
        · vc_call dot1_spec O (o := t) (s := n) (u := fun k => U ((g + 1) * u + k)) hp (C.slice s4) A (by omega) (.inr (by rw [Nat.add_sub_cancel]; omega)) (by omega)
          vc
          intro y h1 h2
          rw [rd_wr]; split
          · rename_i q
            rw [h_j_dot1, q.1, hZ, hz]; dsimp only
            rw [(lp_row_div hi_u).1, (lp_row_div hi_u).2]
            refine congrArg _ (lsum_congr fun k hk => ?_)
            have l := lp_row_lt hi_t (List.mem_range.1 hk)
            have sz := h_j_rows.size
            rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, Nat.add_comm t, h_j_rows.lp_at l, (lp_row_div hi_t).1, (lp_row_div hi_t).2]
          · exact inv y (by omega) (by omega)
        · vc
          exact fun y h1 h2 => inv y (by omega) (by omega)
      · vc
        intro z h1 h2
        exact inv z (by omega) (by rw [← Nat.add_assoc, Nat.mul_add _ _ 1] at h2; omega)
    · vc
      refine ⟨bA, fun z h1 h2 => inv z (by omega) ?_⟩
      rcases n1.2.2.2 with q | q
      · rw [q]; rwa [Nat.mul_add 64] at h2
      · rw [q, hm']; omega
  · vc
    have all : ∀ z, z < r_0.size → rd r z = (Z z).val := fun z h => inv.2 z h (Nat.lt_of_lt_of_le h (Nat.le_trans gr.2 (Nat.mul_le_mul_left _ (by omega))))
    refine ⟨sz_r, Bnd.of_lt (by omega) fun t ht => by rw [all t (by omega)]; exact val_lt _, fun h => ⟨sz_r, fun z hz => ?_⟩⟩
    have lz : z / (g + 1) < groups g r_0.size := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; omega)
    rw [all z hz, hZ]; dsimp only
    rw [lp_coefs_eq hG hgm (h _ (Nat.zero_le _) lz) hU _ (Nat.mod_lt _ (by omega)), readLong, tab]
    simp [List.getD_eq_getElem?_getD, hz]
/-- The kits with a candidate, by the flags from 108800 on. -/
def flagged (K : Nat) (pub : Vec) : List Nat := (List.range (nKit K)).filter fun t => rd pub (108800 + t) = 1
structure Tabled (K : Nat) (pub pub' : Vec) : Prop where
  size : pub'.size = pub.size ∧ Bnd pub' 256
  valid : Has pub' 18464 (flagged K pub)
  codes : ∀ c, c < 1056 → rd pub' (17408 + c) = if c < K ∨ (1024 ≤ c ∧ c < 1024 + min 24 ((flagged K pub).length / 3)) then 1 else 0
  rest : ∀ n, n < 17408 ∨ 18560 ≤ n → rd pub' n = rd pub n
theorem ready_spec {pub : Vec} {K : Nat} (hK : K ≤ 32) (hs : 108800 + 256 ≤ pub.size ∧ pub.size < 2 ^ 41) (bp : Bnd pub 256)
    (hz : ∀ n, 17408 ≤ n → n < 18560 → rd pub n = 0) : j_ready.Does O [K] [pub] fun _ out => Tabled K pub (out 0) := by
  obtain ⟨q0, e0⟩ : ∃ q0, q0 = pub := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Nat → List Nat, F = fun t => (List.range t).filter fun t => rd q0 (108800 + t) = 1 := ⟨_, rfl⟩
  have lF : ∀ t, (F t).length ≤ t := fun t => by rw [hF]; exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  have eF : flagged K q0 = F 80 := by rw [hF]; rfl
  have s1 := hs.1
  have s2 := hs.2
  have s0 : q0.size = pub.size := by rw [e0]
  have hz0 : ∀ n, 17408 ≤ n → n < 18560 → rd q0 n = 0 := e0 ▸ hz
  suffices h : j_ready.Does O [K] [pub] fun _ out => Tabled K q0 (out 0) from e0 ▸ h
  vc_start
  vc_step 1
  vc_for c = (F t).length ∧ Bnd pub 256 ∧ Has pub 18464 (F t) ∧ ∀ n, n < 18464 ∨ 18560 ≤ n → rd pub n = rd q0 n
  · exact ⟨by rw [hF]; rfl, bp, by rw [hF]; exact (ol_start (by omega)).2, fun _ _ => by rw [e0]⟩
  · obtain ⟨e1, b1, h1, k1⟩ := inv
    have l := lF t
    have g : rd pub (108800 + t) = rd q0 (108800 + t) := k1 (108800 + t) (by omega)
    vc_split
    · vc
      have e : F (t + 1) = F t ++ [t] := by
        rw [hF]; dsimp only; rw [List.range_succ, List.filter_append, List.filter_cons_of_pos (by simpa using g ▸ hc_0)]; rfl
      rw [e]
      refine ⟨by rw [List.length_append, List.length_singleton]; omega, b1.wr (by omega), has_append.2 ⟨h1.keep (by simp) fun n _ _ => rd_wr_ne (by omega), ?_⟩, fun n hn => ?_⟩
      · refine has_iff.2 ⟨by simp; omega, fun k hk => ?_⟩
        obtain rfl : k = 0 := by simpa using hk
        rw [← e1, Nat.add_zero, rd_wr, if_pos ⟨rfl, by omega⟩]
        first | rfl | (simp; omega) | simp
      · rw [rd_wr_ne (by omega)]; exact k1 n hn
    · vc
      have e : F (t + 1) = F t := by
        rw [hF]; dsimp only; rw [List.range_succ, List.filter_append, List.filter_cons_of_neg (by simpa using g ▸ hc)]; simp
      rw [e]; exact ⟨e1, b1, h1, k1⟩
  · obtain ⟨e1, b1, h1, k1⟩ := inv
    have l := lF 80
    have e2 : c = (flagged K q0).length := by rw [eF]; exact e1
    have h2 : Has pub 18464 (flagged K q0) := by rw [eF]; exact h1
    have lc : c ≤ 80 := by rw [e2, eF]; omega
    obtain ⟨p1, hp1⟩ : ∃ p1, p1 = pub := ⟨_, rfl⟩
    have z1 : p1.size = q0.size := by rw [hp1]; omega
    rw [← hp1] at h2 k1
    vc_for Bnd pub 256 ∧ ∀ n, rd pub n = if 17408 ≤ n ∧ n < 17408 + a then 1 else rd p1 n
    · exact ⟨b1, fun n => by rw [if_neg (by omega), hp1]⟩
    · vc
      refine ⟨inv.1.wr (by decide), fun n => ?_⟩
      rw [rd_wr, inv.2 n]; split <;> split <;> (try split) <;> first | rfl | omega
    · obtain ⟨b2, k2⟩ := inv
      have e24 : (if c < 72 then c / 3 else 24) ≤ 24 := by split <;> omega
      vc_for Bnd pub 256 ∧ ∀ n, rd pub n = if (17408 ≤ n ∧ n < 17408 + K) ∨ (18432 ≤ n ∧ n < 18432 + p) then 1 else rd p1 n
      · exact ⟨b2, fun n => by rw [k2 n]; split <;> split <;> first | rfl | omega⟩
      · vc
        refine ⟨inv.1.wr (by decide), fun n => ?_⟩
        rw [rd_wr, inv.2 n]; split <;> split <;> (try split) <;> first | rfl | omega
      · vc
        obtain ⟨b3, k3⟩ := inv
        have em : (if c < 72 then c / 3 else 24) = min 24 (c / 3) := by split <;> omega
        simp only [em] at k3
        refine ⟨⟨by omega, b3⟩, h2.keep (by omega) fun n a b => by rw [k3 n, if_neg (by omega)], fun x hx => ?_, fun n hn => ?_⟩
        · rw [k3, ← e2, k1 (17408 + x) (by omega), hz0 (17408 + x) (by omega) (by omega)]
          split <;> split <;> first | rfl | omega
        · rw [k3 n, if_neg (by omega), k1 n (by omega)]
end Threshold.JPf
