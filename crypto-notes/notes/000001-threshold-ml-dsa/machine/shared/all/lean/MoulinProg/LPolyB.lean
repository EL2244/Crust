import MoulinProg.LBytes
import MoulinProg.LPolyCode
import MoulinProg.LPolyA
/-! Contracts for points and weights. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

/-- The points of G, by position. -/
abbrev IsPts {ι : Type} [Inhabited ι] (x : Vec) (pt : ι → Zp p) (G : List ι) : Prop := IsV x G.length fun k => pt G[k]!
/-- The inverse denominator of the weight of j. -/
noncomputable def den {ι : Type} [DecidableEq ι] (pt : ι → Zp p) (G : List ι) (j : ι) : Zp p := lprod (G.filter (· ≠ j)) fun k => (pt j - pt k)⁻¹
omit [FermatPrime p] in
theorem Md.lp_rng (hp : Md p) : 8380417 ≤ p ∧ p < 2 ^ 44 := by rcases hp with h | h <;> omega
theorem lp_unsc (hp : Md p) {r v : Zp p} (e : r * sc p = sc p * v) : r = v := by have := sc_ne hp; grind
theorem IsV.lp_at {a : Vec} {n : Nat} {f : Nat → Zp p} (h : IsV a n f) {i : Nat} (hi : i < n) : (nat (rd a i) : Zp p) = f i := by
  rw [h.get hi, nat_val]
theorem IsV.lp_next {a : Vec} {n k v : Nat} {f g : Nat → Zp p} (h : IsV a n fun u => if u < k then f u else g u) (hk : k < n) (hv : v = (f k).val) :
    IsV (wr a k v) n fun u => if u < k + 1 then f u else g u := by
  refine ⟨by rw [size_wr, h.size], fun u hu => ?_⟩
  rw [rd_wr]; dsimp only; split
  · rename_i e; rw [if_pos (by omega), hv, e.1]
  · have := h.size
    rw [h.get hu]; congr 1
    by_cases c : u < k
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]
theorem lp_nat_one' : (nat 1 : Zp p) = 1 := by rw [nat_cast]; exact Semiring.natCast_one
theorem lp_pos_sub {G : List Place} {o m k : Nat} (hk : k < m) (hm : o + m ≤ G.length) : ((G.drop o).take m)[k]! = G[o + k]! := by
  rw [lp_pos_take hk (by simp; omega), getElem!_pos G _ (by omega), getElem!_pos _ k (by simp; omega), List.getElem_drop]
theorem Params.lp_place {R : Par} {i : Place} {hd : Vec} (hh : Params R i hd) {k : Nat} (hk : k < R.places.length) :
    rd hd (16 + k) = R.places[k]!.val := by
  rw [hh.places.get (by simpa using hk), getElem!_pos R.places k hk]; simp [hk]

theorem points_spec (hp : Md p) {R : Par} {i : Place} {x hd : Vec} {o : Nat} (hh : Params R i hd) (hx : o + x.size ≤ R.places.length)
    (hl : R.places.length ≤ 256) : j_points.Does O [o] [x, hd] fun _ out => IsPts (out 0) (ptZ p) ((R.places.drop o).take x.size) := by
  have sh := hh.size
  have bh := hh.bnd
  have := hp.lp_rng
  vc_start
  vc_for Fill x x₀ (fun k => (ptZ p R.places[o + k]!).val) k
  · exact Fill.start
  · vc
    refine inv.wr (by omega) ?_
    rw [Nat.add_assoc, hh.lp_place (by omega), ptZ, placePt, val_nat (by omega)]
  · vc
    rw [IsPts, show ((R.places.drop o).take x_0.size).length = x_0.size by simp; omega]
    exact (inv.is sz_x).congr fun k hk => by dsimp only; rw [lp_pos_sub hk hx]
section
variable (hp : Md p) {ι : Type} [Inhabited ι] [DecidableEq ι] {pt : ι → Zp p} {G : List ι} {x w d t a : Vec} {y : Zp p}
  (hx : IsPts x pt G) (hG : Distinct pt G)
include hp hx hG
theorem dens_spec (hd : d.size = G.length) (ht : t.size = G.length) (hn : G.length < 2 ^ 30) : j_dens.Does O [p] [d, t, x] fun _ out =>
    IsV (out 0) G.length (fun k => sc p * den pt G G[k]!) ∧ (out 1).size = G.length ∧ Bnd (out 1) p := by
  have sx := hx.size
  have bx := hx.bnd
  have := hp.lp_rng
  vc_start
  vc_for Fill t t₀ (fun k => (sc p * pt G[k]!).val) k ∧ Fill d d₀ (fun _ => (1 : Zp p).val) k
  · exact ⟨Fill.start, Fill.start⟩
  · have := bx k
    vc
    exact ⟨inv.1.wr (by omega) (eq_val h_j_up.1 (by rw [h_j_up.2, hx.lp_at (by omega)])), inv.2.wr (by omega) (eq_val (by omega) lp_nat_one')⟩
  have T : IsV t G.length fun k => sc p * pt G[k]! := inv.1.is (by omega)
  have bt := T.bnd
  vc_for IsV d G.length fun k => lp_off j k fun j => pt G[k]! - pt G[j]!
  · exact inv.2.is (by omega)
  · vc
    vc_for IsV d G.length fun u => if u < k then lp_off (j + 1) u fun j => pt G[u]! - pt G[j]! else lp_off j u fun j => pt G[u]! - pt G[j]!
    · exact inv.congr fun u _ => by rw [if_neg (by omega)]
    · have := inv.bnd k
      have := bt k
      have := bt j
      vc
      refine inv.lp_next (by omega) (eq_val h_j_mont.1 (lp_unsc hp ?_))
      rw [h_j_mont.2, h_j_sub.2, inv.lp_at (by omega), if_neg (by omega), hy, T.lp_at (by omega), T.lp_at (by omega), lp_off_succ, if_neg (by omega)]; grind
    vc_for IsV d G.length fun u => if u < k then lp_off (j + 1) u fun j => pt G[u]! - pt G[j]! else lp_off j u fun j => pt G[u]! - pt G[j]!
    · refine inv.congr fun u _ => ?_
      by_cases e : u = j
      · rw [if_neg (by omega), if_pos (by omega), lp_off_succ, if_pos e.symm]; grind
      · by_cases c : u < j
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have := inv.bnd k
      have := bt k
      have := bt j
      vc
      refine inv.lp_next (by omega) (eq_val h_j_mont.1 (lp_unsc hp ?_))
      rw [h_j_mont.2, h_j_sub.2, inv.lp_at (by omega), if_neg (by omega), hy, T.lp_at (by omega), T.lp_at (by omega), lp_off_succ, if_neg (by omega)]; grind
    · vc
      exact inv.congr fun u _ => by rw [if_pos (by omega)]
  have Dv : IsV d G.length fun k => lp_off G.length k fun j => pt G[k]! - pt G[j]! := inv
  vc_call binv_spec O hp Dv (t := t) (by omega) (fun k hk => (lp_off_inv fun j hj e => lp_pt_ne hG hj hk e).1) (by omega)
  vc
  refine ⟨h_j_binv.1.congr fun k hk => ?_, h_j_binv.2⟩
  rw [(lp_off_inv fun j hj e => lp_pt_ne hG hj hk e).2, den, lp_off_filter hG.nodup hk]
theorem nums_spec (hw : w.size = G.length) (hd : IsV d G.length fun k => sc p * den pt G G[k]!) (hn : G.length < 2 ^ 30) :
    j_nums.Does O [y.val, p] [w, d, x] fun _ out => IsV (out 0) G.length fun k => sc p * lag pt G G[k]! y := by
  have sx := hx.size
  have bx := hx.bnd
  have sd := hd.size
  have bd := hd.bnd
  have := hp.lp_rng
  have hy := val_lt y
  obtain ⟨F, hF⟩ : ∃ F : Nat → Zp p, F = fun j => y - pt G[j]! := ⟨_, rfl⟩
  have hF' : ∀ j, y - pt G[j]! = F j := fun j => by rw [hF]
  obtain ⟨L, hL⟩ : ∃ L : Nat → Zp p, L = fun k => sc p * lag pt G G[k]! y := ⟨_, rfl⟩
  vc_start
  vc
  vc_for Fill w w₀ (fun k => (sc p * (den pt G G[k]! * lprod (List.range k) F)).val) k ∧ r < p ∧
    (nat r : Zp p) = sc p * lprod (List.range k) F
  · exact ⟨Fill.start, h_j_up.1, by rw [h_j_up.2, lp_nat_one']; rfl⟩
  · have i1 := inv.2.1
    have := bd k
    have := bx k
    vc
    refine ⟨inv.1.wr (by omega) (eq_val h_j_mont.1 (lp_unsc hp ?_)), h_j_mul.1, ?_⟩
    · rw [h_j_mont.2, inv.2.2, hd.lp_at (by omega)]; grind
    · rw [h_j_mul.2, h_j_sub.2, inv.2.2, hx.lp_at (by omega), nat_val, lp_lprod_range_succ, hF']; grind
  have Wv : IsV w G.length fun k => sc p * (den pt G G[k]! * lprod (List.range k) F) := inv.1.is (by omega)
  vc
  vc_for r < p ∧ ((nat r : Zp p) = sc p * lprod (List.range' (G.length - j) j) F) ∧
    IsV w G.length fun k => if k < G.length - j then sc p * (den pt G G[k]! * lprod (List.range k) F) else L k
  · exact ⟨h_j_up.1, by rw [h_j_up.2, lp_nat_one']; rfl, Wv.congr fun k hk => by rw [if_pos (by omega)]⟩
  · have i1 := inv.1
    vc_step 1
    have := inv.2.2.bnd k_2
    have := bx k_2
    vc
    refine ⟨h_j_mul.1, ?_, by simp [inv.2.2.size], fun u hu => ?_⟩
    · rw [h_j_mul.2, h_j_sub.2, inv.2.1, hx.lp_at (by omega), nat_val, hF', List.range'_succ, lprod_cons, show G.length - (j + 1) = k_2 by omega,
        show k_2 + 1 = G.length - j by omega]; grind
    · rw [rd_wr]; dsimp only; split
      · rename_i e
        refine eq_val h_j_mont.1 (lp_unsc hp ?_)
        rw [h_j_mont.2, inv.2.1, inv.2.2.lp_at (by omega), if_pos (by omega), if_neg (by omega), e.1, hL]
        dsimp only
        rw [lag, lp_off_filter hG.nodup (by omega), lp_off_mul, ← hF,
          den, lp_off_filter hG.nodup (by omega), lp_off_split (k := k_2) (by omega) F, show G.length - (k_2 + 1) = j by omega,
          show G.length - j = k_2 + 1 by omega]
        grind
      · have := inv.2.2.size
        rw [inv.2.2.get hu]; congr 1
        by_cases c : u < G.length - (j + 1)
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]
  · vc
    exact inv.2.2.congr fun k hk => by rw [if_neg (by omega), hL]
theorem lag_spec (hw : w.size = G.length) (hn : G.length ≤ 256) :
    j_lag.Does O [y.val, p] [w, x] fun _ out => IsV (out 0) G.length fun k => sc p * lag pt G G[k]! y := by
  have sx := hx.size
  vc_start
  vc_call fun (d t : Vec) (a : d.size = G.length) (b : t.size = G.length) => dens_spec O hp hx hG a b (by omega)
  vc_call fun (w d : Vec) (a : w.size = G.length) (b : IsV d G.length fun k => sc p * den pt G G[k]!) => nums_spec O (y := y) hp hx hG a b (by omega)
  vc
  exact h_j_nums
end
/-- A sum over the positions of G with the weights at y is the interpolated value. -/
theorem lsum_lag {ι : Type} [Inhabited ι] [DecidableEq ι] (pt : ι → Zp p) (G : List ι) (v : ι → Zp p) (y : Zp p) :
    lsum (List.range G.length) (fun k => lag pt G G[k]! y * v G[k]!) = interp pt G v y := lp_lsum_pos G fun i => lag pt G i y * v i
theorem wt_spec (hp : Md p) {R : Par} {i : Place} {hd : Vec} {n : Nat} (hh : Params R i hd) (hn : n ≤ R.places.length) (hl : R.places.length ≤ 256)
    (hd' : R.places.Nodup) (hG : Distinct (ptZ p) (R.places.take n)) : j_wt.Does O [n, p] [hd] fun r _ =>
      r = (sc p * if i ∈ R.places.take n then lag (ptZ p) (R.places.take n) i 0 else 0).val := by
  have sh := hh.size
  have bh := hh.bnd
  have pos := hh.par.2.2.2.2.2.2.2.2
  have lt := List.idxOf_lt_length_of_mem hh.me
  have ln : (R.places.take n).length = n := by simp; omega
  have at' : R.places[R.places.idxOf i]! = i := by rw [getElem!_pos R.places _ lt]; exact List.getElem_idxOf lt
  vc_start
  vc
  vc_split
  · vc_call fun (x : Vec) (a : 0 + x.size ≤ R.places.length) => points_spec O hp (x := x) hh a hl
    have X : IsPts x' (ptZ p) (R.places.take n) := by rw [List.drop_zero, size_zeros] at h_j_points; exact h_j_points
    vc_call fun (w : Vec) (a : w.size = (R.places.take n).length) => (show j_lag.Does O [0, p] [w, x'] _ from lag_spec O (y := 0) hp X hG a (by omega))
    vc
    rw [hr, h_j_lag.get (by omega), pos, lp_pos_take (by omega) hn, at', if_pos (by rw [← at', ← lp_pos_take (n := n) (by omega) hn]; exact lp_pos_mem (by omega))]
  · vc
    rw [if_neg, Semiring.mul_zero]; · rfl
    intro m
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem m
    rw [← getElem!_pos _ k hk, lp_pos_take (by omega) hn, ← at', lp_pos_inj hd' (by omega) lt] at e
    omega
end Threshold.JPf
