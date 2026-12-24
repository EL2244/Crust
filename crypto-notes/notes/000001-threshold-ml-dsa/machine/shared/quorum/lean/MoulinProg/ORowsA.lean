import MoulinProg.OForm0
import MoulinProg.ORowCode
/-! The key polynomials and their corrections. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- Column z is among the first t columns 20 h + s + e, e < 10. -/
def Col (s t z : Nat) : Prop := s ≤ z % 20 ∧ z % 20 < s + 10 ∧ 10 * (z / 20) + z % 20 < t + s
theorem IsV.put {a : Vec} {n k v : Nat} {f g : Nat → FP} (h : IsV a n f) (hk : k < n) (hv : v = (g k).val) (e : ∀ u, u < n → u ≠ k → g u = f u) :
    IsV (wr a k v) n g := ⟨by rw [size_wr, h.size], fun u hu => by
  have s := h.size
  show _ = (g u).val
  by_cases c : u = k
  · rw [c, rd_wr_same (by omega), hv]
  · rw [rd_wr_ne c, h.get hu, e u hu c]⟩
theorem col_step {s t n z : Nat} (hs : s ≤ 10) (hn : n ≤ 3) (ht : t < 10 * n) (hz : z = 20 * (t / 10) + s + t % 10) :
    Col s (10 * n) z ∧ z < 60 ∧ Col s (t + 1) z ∧ ¬ Col s t z ∧ ∀ u, u ≠ z → (Col s (t + 1) u ↔ Col s t u) := by
  unfold Col
  refine ⟨by omega, by omega, by omega, by omega, fun u hu => ⟨fun h => by omega, fun h => by omega⟩⟩
theorem rests_spec {ι : Type} [Inhabited ι] [DecidableEq ι] {pt : ι → FP} {G : List ι} {a m x : Vec} {yy : FP} {g d s n : Nat} {f h : Nat → FP}
    {v : ι → Nat → FP} (hG : Distinct pt G) (hl : G.length = g + 1) (hg : d ≤ g ∧ g < 128) (hs : s ≤ 10) (hn : n ≤ 3)
    (hx : x.size = 128 ∧ ∀ c, c ≤ g → rd x c = (pt G[c]!).val) (ha : IsV a 7680 f) (hm : IsV m 60 h)
    (hf : ∀ c z, c ≤ d → Col s (10 * n) z → f (60 * c + z) = v G[c]! z) :
    j_rests.Does O [yy.val, g, d, s, n] [a, m, x] fun _ out =>
      (IsV (out 0) 7680 fun u => if d < u / 60 ∧ u / 60 ≤ g ∧ Col s (10 * n) (u % 60) then
        interp pt (G.take (d + 1)) (v · (u % 60)) (pt G[u / 60]!) - f u else f u) ∧
      IsV (out 1) 60 fun z => if Col s (10 * n) z then interp pt (G.take (d + 1)) (v · z) yy else h z := by
  obtain ⟨sx, ex⟩ := hx
  obtain ⟨g1, g2⟩ := hg
  have sa := ha.size
  have sm := hm.size
  have ln : (G.take (d + 1)).length = d + 1 := by rw [List.length_take]; omega
  have X : IsPts (slice x 0 (d + 1)) pt (G.take (d + 1)) := by
    rw [IsPts, ln]
    exact ⟨size_slice (by omega), fun k hk => by
      show _ = (pt (G.take (d + 1))[k]!).val
      rw [rd_slice_lt hk, Nat.zero_add, ex k (by omega), lp_pos_take hk (by omega)]⟩
  obtain ⟨F, hF⟩ : ∃ F : Nat → FP → FP, F = fun z u => interp pt (G.take (d + 1)) (v · z) u := ⟨_, rfl⟩
  have dot : ∀ (u : FP) (e : Nat → FP) z, Col s (10 * n) z → (∀ c, c ≤ d → e c = f (60 * c + z)) →
      lsum (List.range (d + 1)) (fun k => lag pt (G.take (d + 1)) (G.take (d + 1))[k]! u * e k) = F z u := fun u e z hz he => by
    rw [hF]
    show _ = interp pt (G.take (d + 1)) (v · z) u
    rw [← lsum_lag, ln]
    exact lsum_congr fun k hk => by
      have := List.mem_range.1 hk
      rw [he k (by omega), hf k z (by omega) hz, lp_pos_take (G := G) this (by omega)]
  suffices q : j_rests.Does O [yy.val, g, d, s, n] [a, m, x] fun _ out =>
      (IsV (out 0) 7680 fun u => if d < u / 60 ∧ u / 60 ≤ g ∧ Col s (10 * n) (u % 60) then F (u % 60) (pt G[u / 60]!) - f u else f u) ∧
      IsV (out 1) 60 fun z => if Col s (10 * n) z then F z yy else h z by subst hF; exact q
  clear hF hf
  vc_start
  vc_call fun (e t : Vec) (a : e.size = (G.take (d + 1)).length) (b : t.size = (G.take (d + 1)).length) => dens_spec O Md.P X (hG.take _) a b (by omega)
  have Dv := h_j_dens.1
  have key := fun (u : FP) (w : Vec) (a : w.size = d + 1) => nums_spec O (y := u) Md.P X (hG.take _) (a.trans ln.symm) Dv (by omega)
  vc_call key yy
  have Wv := h_j_nums
  rw [ln] at Wv
  vc_for IsV m 60 fun u => if Col s t u then F u yy else h u
  · exact hm.congr fun u _ => (if_neg (by unfold Col; omega)).symm
  · vc_step 1
    obtain ⟨c1, c2, c3, -, c5⟩ := col_step hs hn hi_t hz
    vc_call dot1_spec O (o := z) (s := 60) Md.P Wv ha (by omega) (.inr (by omega)) (by omega)
    have v1 := h_j_dot1
    replace v1 := v1.trans (congrArg Zp.val (dot yy _ z c1 fun c _ => congrArg f (Nat.add_comm ..)))
    vc
    exact inv.put c2 (by rw [if_pos c3]; exact v1) fun u _ q => by simp only [c5 u q]
  have M := inv
  clear inv
  vc_for IsV a 7680 fun u => if d < u / 60 ∧ u / 60 < c ∧ Col s (10 * n) (u % 60) then F (u % 60) (pt G[u / 60]!) - f u else f u
  · exact ha.congr fun u _ => (if_neg (by omega)).symm
  · have k2 := key (pt G[c]!)
    rw [← ex c (by omega)] at k2
    vc_call k2
    have W2 := h_j_nums
    rw [ln] at W2
    have I0 := inv
    clear inv
    vc_for IsV a 7680 fun u => if (d < u / 60 ∧ u / 60 < c ∧ Col s (10 * n) (u % 60)) ∨ (u / 60 = c ∧ Col s t (u % 60)) then
      F (u % 60) (pt G[u / 60]!) - f u else f u
    · exact I0.congr fun u _ => by
        have : ¬ Col s 0 (u % 60) := by unfold Col; omega
        simp only [this, and_false, or_false]
    · vc_step 1
      obtain ⟨z, rfl⟩ : ∃ z, z = z_2 := ⟨_, rfl⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := col_step hs hn hi_t hz_2
      have e1 : (60 * c + z) / 60 = c := by omega
      have e2 : (60 * c + z) % 60 = z := by omega
      have v2 : rd a (60 * c + z) = (f (60 * c + z)).val := by
        rw [inv.get (by omega), if_neg]
        rw [e1, e2]
        exact fun q => q.elim (fun q => by omega) fun q => c4 q.2
      vc_call dot1_spec O (o := z) (s := 60) Md.P W2 inv (by omega) (.inr (by omega)) (by omega)
      have v1 := h_j_dot1
      replace v1 := v1.trans (congrArg Zp.val (dot (pt G[c]!) _ z c1 fun u _ =>
        (if_neg fun q => q.elim (fun q => by have := q.1; omega) fun q => by have := q.1; omega).trans (congrArg f (Nat.add_comm ..))))
      vc_call j_sub.spec O (p := Fields.P) _ _ Md.P (v1 ▸ val_lt _) (v2 ▸ val_lt _)
      have v3 := h_j_sub
      vc
      refine inv.put (by omega) ?_ fun u _ q => ?_
      · rw [e1, e2, if_pos (.inr ⟨rfl, c3⟩), ← val_nat v3.1, v3.2, v1, v2, nat_val, nat_val]
      · by_cases q2 : u / 60 = c
        · simp only [c5 (u % 60) (by omega)]
        · simp only [q2, false_and]
    · vc
      exact inv.congr fun u _ => by
        by_cases q : Col s (10 * n) (u % 60)
        · simp only [q, and_true, show (d < u / 60 ∧ u / 60 < c ∨ u / 60 = c) ↔ (d < u / 60 ∧ u / 60 < c + 1) by omega]
        · simp only [q, and_false, or_false]
  · vc
    exact ⟨inv.congr fun u _ => by simp only [Nat.lt_succ_iff], M⟩
end Threshold.JPf
