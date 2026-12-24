import MoulinProg.OMask
import MoulinProg.SSeal
import MoulinProg.OAid
/-! View tags for all holders, and the sum over those of a mask. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {pub hd sx ks : Vec} {e d x : Nat}

open Seal in
theorem sealu_spec (T : Tied O o) {sk th u : Vec} {y : Y} (cx : HCtx U P hd sx) (hk : ks.size = 75048 ∧ Bnd ks 256) (hs : sk.size = 64)
    (ht : th.toList = bytesOf y) (hu : u.size = 16 ∧ Bnd u 256) (pk : ∀ j ∈ (U.par P.hd).S, j ≠ P.i → pkAt ks j = P.pk j) (hx : x + 8192 ≤ sx.size) :
    j_sealu.Does O [x] [sx, sk, ks, hd, th, u] fun _ out => (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧
      Has (out 0) x ((mates U P.hd P.i).flatMap fun j => derive o (P.pk j) (.vtag P.i j y none)) ∧
      (∀ k, k < x ∨ x + 64 * (mates U P.hd P.i).length ≤ k → rd (out 0) k = rd sx k) ∧
      (out 1).toList = sumKey o P y none ((mates U P.hd P.i).filter (· ∈ inMask u.toList 0)) ∧ (out 1).size = 64 ∧ Bnd (out 1) 256 := by
  have nu := cx.nums
  have eT : span (U.par P.hd) 0 (U.par P.hd).S.length = (U.par P.hd).S := nu.2.2.2.2.2.2.2.2.2.2.2.2
  have n7 := nu.2.2.2.1
  have n8 := nu.2.2.2.2.2.2.1
  have me := nu.1
  have h := cx.par
  have lo := cx.ok.S_old
  have bs := cx.room.2.2
  have sz := cx.room.2.1
  have pl : (U.par P.hd).S.length ≤ (U.par P.hd).places.length := by simp [Par.places]
  unfold mates
  clear nu cx
  generalize U.par P.hd = R at *
  obtain ⟨n, hn⟩ : ∃ n, n = R.S.length := ⟨_, rfl⟩
  rw [← hn] at eT n7 pl
  rw [← eT] at pk lo ⊢
  obtain ⟨G, hG⟩ : ∃ G : Nat → List Place, G = fun k => (span R 0 k).filter (· ≠ P.i) := ⟨_, rfl⟩
  obtain ⟨VT, hVT⟩ : ∃ f : Place → Bytes, f = fun j => derive o (P.pk j) (.vtag P.i j y none) := ⟨_, rfl⟩
  obtain ⟨EX, hEX⟩ : ∃ f : Place → Bytes, f = fun j => derive o (P.pk j) (.vtag j P.i y none) := ⟨_, rfl⟩
  obtain ⟨SK, hSK⟩ : ∃ f : List Place → Bytes, f = fun L => sumOf ((L.filter (· ∈ inMask u.toList 0)).map EX) := ⟨_, rfl⟩
  have lVT : ∀ j, (VT j).length = 64 := fun j => by rw [hVT]; exact len_take ..
  have eG : (span R 0 n).filter (· ≠ P.i) = G n := by rw [hG]
  have eK : sumKey o P y none ((G n).filter (· ∈ inMask u.toList 0)) = SK (G n) := by rw [hSK, hEX]; rfl
  rw [eG, eK, ← hVT]
  have gle : ∀ k, k ≤ n → (G k).length ≤ (G n).length := fun k hk => by rw [hG]; exact span_len R P.i 0 hk
  have gn : (G n).length ≤ n := by rw [hG]; exact Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..)
  have st := size_y ht
  have sh := h.size
  have bh := h.bnd
  have sks := hk.1
  have bks := hk.2
  have su := hu.1
  obtain ⟨g, hg⟩ : ∃ g, g = (G n).length := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = x := ⟨_, rfl⟩
  rw [← hg] at gle gn ⊢
  vc_start
  vc
  vc_for Bnd sx 256 ∧ Bnd sk 256 ∧ c = (G (min k n)).length ∧ Has sx x0 ((G (min k n)).flatMap VT) ∧
    sk.toList = SK (G (min k n)) ∧ ∀ p, p < x0 ∨ x0 + 64 * g ≤ p → rd sx p = rd sx₀ p
  · have g0 : G (min 0 n) = [] := by rw [hG]; simp [span]
    rw [g0]
    refine ⟨bs, Bnd.zeros (by decide), rfl, ⟨by simp; omega, by simp [cut]⟩, ?_, fun _ _ => rfl⟩
    rw [toList_zeros, hs, hSK]; rfl
  · obtain ⟨bS, bK, ic, iv, ik, ifr⟩ := inv
    vc_split
    · rw [Nat.min_eq_left (by omega)] at ic iv ik
      have lt : 0 + k < R.places.length := by omega
      have at' : rd hd (16 + k) = (R.places[0 + k]).val := by have := h.at lt; rwa [show 16 + (0 + k) = 16 + k by omega] at this
      obtain ⟨J, hJ⟩ : ∃ J, J = R.places[0 + k] := ⟨_, rfl⟩
      have sp : span R 0 (k + 1) = span R 0 k ++ [J] := hJ ▸ span_succ R lt
      have mem : J ∈ span R 0 n := (List.take_sublist_take_left (show k + 1 ≤ n by omega)).subset (by
        show J ∈ span R 0 (k + 1); rw [sp]; simp)
      rw [← hJ] at at'
      have jl := lo J mem
      vc_step 1
      have ej : j = J.val := hj.trans at'
      vc_split
      · have ne : J ≠ P.i := fun e => hc (by rw [ej, me, e])
        have g1 : G (k + 1) = G k ++ [J] := by rw [hG]; simp [sp, ne]
        have gl : c + 1 ≤ g := by have := gle (k + 1) (by omega); rw [g1] at this; simp at this; omega
        have kk : (slice ks (1320 + 64 * j) 64).toList = P.pk J := by rw [← pk J mem ne, toList_slice, ej]; rfl
        have lv := len_flat (G k) VT 64 lVT
        vc_call (vtag_run O T y P.i J none _ _ _ _ _ 2 me ej rfl sz_t (size_slice (by omega)) bks.slice ht)
        have e1 := h_j_vtag.1
        rw [kk] at e1
        rw [hx0] at iv ifr
        have v1 : Has (splice sx (x + 64 * c) t) x ((G (k + 1)).flatMap VT) := by
          rw [g1, List.flatMap_append, List.flatMap_singleton, hVT]
          show Has _ _ (_ ++ derive o (P.pk J) _)
          rw [← e1, ← hVT]
          exact grow iv (by omega) (by omega)
        have b1 := bS.splice (o := x + 64 * c) h_j_vtag.2
        have f1 : ∀ p, p < x ∨ x + 64 * g ≤ p → rd (splice sx (x + 64 * c) t) p = rd sx p := fun p hp => rd_splice_out (by omega)
        have gk : (G (k + 1)).length = c + 1 := by rw [g1, ic]; simp
        vc_step 1
        vc_call Does.args O (bit_spec O (j := J) hu jl) _ _ (by rw [ej]) rfl
        vc_split
        · have mu : J ∈ inMask u.toList 0 := by rw [h_j_bit] at hc; exact bit_eq_one.1 hc
          vc_call (vtag_run O T y J P.i none _ _ _ _ _ 2 ej me rfl (by assumption) (size_slice (by omega)) bks.slice ht)
          have e2 := h_j_vtag.1
          have b2 := h_j_vtag.2
          rw [kk] at e2
          have k0 : ∀ s : Vec, Is s 64 (fun i => rd sk i ^^^ rd t i) → s.toList = SK (G (k + 1)) := fun s q => by
            rw [hSK] at ik ⊢
            dsimp only at ik ⊢
            rw [g1, List.filter_append, List.filter_cons_of_pos (by simpa using mu), List.filter_nil, List.map_append, List.map_singleton, sumOf_snoc, ← ik, hEX]
            show _ = xorB _ (derive o (P.pk J) _)
            rw [← e2, q.toList, toList_eq_map (a := sk) (n := 64) (by omega), toList_eq_map sz_t, xorB, List.zipWith_map, List.zipWith_self]
          vc_for Bnd sk 256 ∧ Fill sk sk₀ (fun i => rd sk₀ i ^^^ rd t i) i
          · exact ⟨bK, Fill.start⟩
          · obtain ⟨j1, j2⟩ := inv
            have b3 := xor_lt (j1 i) (b2 i)
            vc
            exact ⟨j1.wr b3, j2.wr (by omega) (by rw [j2.here])⟩
          have ek := k0 _ (inv.2.is sz_sk)
          vc
          rw [Nat.min_eq_left (by omega), hx0]
          exact ⟨b1, inv.1, by omega, v1, ek, fun p hp => (f1 p hp).trans (ifr p hp)⟩
        · have mu : J ∉ inMask u.toList 0 := fun m => hc (by rw [h_j_bit]; exact bit_pos m)
          vc
          rw [Nat.min_eq_left (by omega), hx0]
          refine ⟨b1, bK, by omega, v1, ?_, fun p hp => (f1 p hp).trans (ifr p hp)⟩
          rw [ik, hSK]
          dsimp only
          rw [g1, List.filter_append, List.filter_cons_of_neg (by simpa using mu), List.filter_nil, List.append_nil]
      · vc
        have g1 : G (k + 1) = G k := by
          have e : J = P.i := Fin.ext (by have := Classical.not_not.1 hc; omega)
          rw [hG]; simp [sp, e]
        rw [Nat.min_eq_left (by omega), g1]
        exact ⟨bS, bK, ic, iv, ik, ifr⟩
    · vc
      rw [Nat.min_eq_right (by omega)] at ic iv ik ⊢
      exact ⟨bS, bK, ic, iv, ik, ifr⟩
  · obtain ⟨bS, bK, ic, iv, ik, ifr⟩ := inv
    rw [Nat.min_eq_right (by omega)] at iv ik
    rw [hx0] at iv ifr
    vc
    exact ⟨sz_sx, bS, iv, ifr, ik, by omega, bK⟩
end Threshold.JPf
