import MoulinProg.LPolyB
/-! Contracts for Fit, coefficients and symbols. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
open MM.Share (sym groups)
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

omit [FermatPrime p] in
theorem lp_row_div {n k t : Nat} (h : t < n) : (n * k + t) / n = k ∧ (n * k + t) % n = t :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
omit [FermatPrime p] in
theorem lp_row_lt {n k t m : Nat} (h : t < n) (hk : k < m) : n * k + t < m * n := by
  have := Nat.mul_le_mul_left n (show k + 1 ≤ m from hk); rw [Nat.mul_comm m]; rw [Nat.mul_add] at this; omega
theorem IsPts.lp_take {ι : Type} [Inhabited ι] {pt : ι → Zp p} {G : List ι} {x : Vec} (hx : IsPts x pt G) {m : Nat} (hm : m ≤ G.length) :
    IsPts (slice x 0 m) pt (G.take m) := by
  rw [IsPts, show (G.take m).length = m by simp; omega]
  exact (IsV.slice hx (by omega)).congr fun k hk => by rw [Nat.zero_add, lp_pos_take hk hm]
section
variable (hp : Md p) {ι : Type} [Inhabited ι] [DecidableEq ι] {pt : ι → Zp p} {G : List ι} {x w d t a : Vec} {y : Zp p}
  (hx : IsPts x pt G) (hG : Distinct pt G)
include hp hx hG
theorem fit_spec {g n : Nat} {e : ι → Nat → Zp p} (ha : IsV a (G.length * n) fun z => e G[z / n]! (z % n)) (hg : g < G.length) (hg' : g < 128)
    (hl : G.length ≤ 256) (hn : n < 2 ^ 20) : j_fit.Does O [g, n, p] [a, x] fun r _ => r = bit (∀ t, t < n → Cons pt g G fun j => e j t) := by
  have sx := hx.size
  have bx := hx.bnd
  have sa := ha.size
  have ba := ha.bnd
  have := hp.lp_rng
  have ln : (G.take (g + 1)).length = g + 1 := by simp; omega
  have X := hx.lp_take (m := g + 1) hg
  have sm : G.length * n ≤ 256 * 2 ^ 20 := Nat.mul_le_mul hl (by omega)
  obtain ⟨ee, he⟩ : ∃ ee, ee = e := ⟨_, rfl⟩
  rw [← he] at ha ⊢
  clear he
  vc_start
  vc_step 1
  vc_call fun (d t : Vec) (a : d.size = (G.take (g + 1)).length) (b : t.size = (G.take (g + 1)).length) => dens_spec O hp X (hG.take _) a b (by omega)
  have Dv := h_j_dens.1
  vc_for e < 2 ^ 44 ∧ (e = 0 ↔ ∀ u, g + 1 ≤ u → u < k → ∀ t, t < n → interp pt (G.take (g + 1)) (fun j => ee j t) (pt G[u]!) = ee G[u]! t)
  · exact ⟨by omega, by simp; intro u a b; omega⟩
  · have key := fun (w : Vec) (a : w.size = g + 1) => nums_spec O (y := pt G[k]!) hp X (hG.take _) (a.trans ln.symm) Dv (by omega)
    rw [← hx.get (i := k) (by omega)] at key
    vc_call key
    have Wv := h_j_nums
    rw [ln] at Wv
    vc_for e < 2 ^ 44 ∧ (e = 0 ↔ e₀ = 0 ∧ ∀ s, s < t → interp pt (G.take (g + 1)) (fun j => ee j s) (pt G[k]!) = ee G[k]! s)
    · exact ⟨inv.1, by simp⟩
    · have l1 := lp_row_lt hi_t hg
      have l2 : n * k + t < G.length * n := lp_row_lt hi_t (by omega)
      vc_call dot1_spec O (o := t) (s := n) hp Wv ha (by omega) (.inr (by rw [Nat.add_sub_cancel]; omega)) (by omega)
      have v1 : j_dot1_r = (interp pt (G.take (g + 1)) (fun j => ee j t) (pt G[k]!)).val := by
        rw [h_j_dot1, ← lsum_lag, ln]
        exact congrArg _ (lsum_congr fun u hu => by
          rw [Nat.add_comm t, (lp_row_div hi_t).1, (lp_row_div hi_t).2, lp_pos_take (G := G) (List.mem_range.1 hu) hg])
      have v2 : rd a (n * k + t) = (ee G[k]! t).val := by rw [ha.get l2, (lp_row_div hi_t).1, (lp_row_div hi_t).2]
      have b1 : j_dot1_r < 2 ^ 44 := by rw [v1]; exact Nat.lt_trans (val_lt _) (by omega)
      have b2 : j_dot1_r ^^^ rd a (n * k + t) < 2 ^ 44 := Nat.xor_lt_two_pow b1 (Nat.lt_trans (ba _) (by omega))
      vc
      rw [he]
      refine ⟨Nat.or_lt_two_pow inv.1 b2, ?_⟩
      rw [Nat.or_eq_zero_iff, Lang.xor_eq_zero, inv.2, forall_lt_succ', v1, v2, and_assoc]
      exact and_congr_right fun _ => and_congr_right fun _ => ⟨val_inj, congrArg _⟩
    · vc
      refine ⟨inv.1, ?_⟩
      rw [inv.2, inv_0.2]
      exact ⟨fun h u a b => if c : u = k then c ▸ h.2 else h.1 u a (by omega), fun h => ⟨fun u a b => h u a (by omega), h k lo_k (by omega)⟩⟩
  · vc
    congr 1
    rw [inv.2]
    exact propext ⟨fun h t ht => (lp_cons_iff hG hg _).2 fun u a b => h u a (by omega) t ht, fun h u a b t ht => (lp_cons_iff hG hg _).1 (h t ht) u a (by omega)⟩
/-- The output holds the coefficients of the Lagrange polynomials of the points, times sc p: it turns values at the points into coefficients. -/
theorem coefs_spec {c : Vec} (hc : c.size = G.length * G.length) (hn : G.length ≤ 64) (h0 : 0 < G.length) : j_coefs.Does O [p] [c, x] fun _ out =>
    ∃ u : Nat → Zp p, IsV (out 0) (G.length * G.length) (fun z => sc p * u z) ∧ ∀ (k : Nat) (z : Zp p), k < G.length →
      lag pt G G[k]! z = lsum (List.range G.length) fun r => u (G.length * r + k) * z ^ r := by
  have sx := hx.size
  have bx := hx.bnd
  have := hp.lp_rng
  have sm : G.length * G.length ≤ 64 * 64 := Nat.mul_le_mul hn hn
  obtain ⟨X, hX⟩ : ∃ X : Nat → Zp p, X = fun j => pt G[j]! := ⟨_, rfl⟩
  have xa : ∀ j, j < G.length → (nat (rd x j) : Zp p) = X j := fun j hj => by rw [hx.lp_at hj, hX]
  obtain ⟨U, hU⟩ : ∃ U : Nat → Zp p, U = fun z => lp_hor (X (z % G.length)) (fun u => lp_mp X G.length (G.length - u)) (G.length - z / G.length) *
    den pt G G[z % G.length]! := ⟨_, rfl⟩
  vc_start
  vc_step 1
  vc_call fun (d t : Vec) (a : d.size = G.length) (b : t.size = G.length) => dens_spec O hp hx hG a b (by omega)
  have Dv := h_j_dens.1
  have bD := Dv.bnd
  vc
  vc_for IsV t 65 (lp_mp X j)
  · refine ⟨by simp [*], fun r hr => ?_⟩
    rw [rd_wr]; simp only [lp_mp]; split
    · rw [if_pos (by omega)]; exact eq_val (by omega) lp_nat_one'
    · rw [if_neg (by simp at *; omega), rd_zeros]; rfl
  · vc_for IsV t 65 fun r => if j + 1 - u < r then lp_mp X (j + 1) r else lp_mp X j r
    · refine inv.congr fun r _ => ?_
      split
      · rw [lp_mp_zero _ _ _ (by omega), lp_mp_zero _ _ _ (by omega)]
      · rfl
    · have := inv.bnd (j + 1 - u)
      have := inv.bnd (j - u)
      have := bx j
      vc
      refine ⟨by simp [inv.size], fun r hr => ?_⟩
      rw [rd_wr]; dsimp only; split
      · rename_i e
        refine eq_val h_j_sub.1 ?_
        rw [h_j_sub.2, h_j_mul.2, inv.lp_at (by omega), inv.lp_at (by omega), xa _ (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e.1, lp_mp,
          if_neg (by omega), show j + 1 - u - 1 = j - u by omega]
      · have := inv.size
        rw [inv.get hr]; congr 1
        by_cases c : j + 1 - u < r
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]
    · have := inv.bnd 0
      have := bx j
      vc
      refine ⟨by simp [inv.size], fun r hr => ?_⟩
      rw [rd_wr]; dsimp only; split
      · rename_i e
        refine eq_val h_j_sub.1 ?_
        rw [h_j_sub.2, h_j_mul.2, inv.lp_at (by omega), xa _ (by omega), if_neg (by omega), e.1, lp_mp, if_pos rfl]; rfl
      · have := inv.size
        rw [inv.get hr, if_pos (by omega)]
  have T : IsV t 65 (lp_mp X G.length) := by first | exact inv | (rw [show G.length = n by omega]; exact inv)
  have bt := T.bnd
  vc_for ∀ z, z < G.length * G.length → z % G.length < k → rd c z = (sc p * U z).val
  · intro z _ h; omega
  · vc
    vc_for s < p ∧ (nat s : Zp p) = lp_hor (X k) (fun u => lp_mp X G.length (G.length - u)) u ∧
      ∀ z, z < G.length * G.length → z % G.length < k ∨ (z % G.length = k ∧ G.length - u ≤ z / G.length) → rd c z = (sc p * U z).val
    · refine ⟨by omega, rfl, fun z hz h => inv z hz (h.resolve_right fun e => ?_)⟩
      have := (Nat.div_lt_iff_lt_mul h0).2 hz; omega
    · have i1 := inv.1
      have := bx k
      have := bt (n - u)
      have dk : (nat (rd d' k) : Zp p) = sc p * den pt G G[k]! ∧ rd d' k < p := ⟨Dv.lp_at (by omega), bD k⟩
      have := dk.2
      have l1 : n * (n - 1 - u) + k < G.length * G.length := by rw [show n = G.length by omega]; exact lp_row_lt (by omega) (by omega)
      vc
      have s1 : (nat s : Zp p) = lp_hor (X k) (fun u => lp_mp X G.length (G.length - u)) (u + 1) := by
        rw [h_j_add.2, h_j_mul_0.2, inv.2.1, T.lp_at (by omega), xa _ (by omega), lp_hor, show n = G.length by omega]
      refine ⟨h_j_add.1, s1, fun z hz h => ?_⟩
      have dm := lp_row_div (n := G.length) (k := G.length - 1 - u) (t := k) (by omega)
      rw [show n = G.length by omega] at *
      rw [rd_wr]; split
      · rename_i e
        refine eq_val h_j_mul.1 ?_
        rw [h_j_mul.2, s1, e.1, hU]; dsimp only
        rw [dm.1, dm.2, show G.length - (G.length - 1 - u) = u + 1 by omega, dk.1]
        grind
      · rename_i e
        refine inv.2.2 z hz (h.imp id fun h' => ⟨h'.1, ?_⟩)
        have := Nat.div_add_mod z G.length
        by_cases q : z / G.length = G.length - 1 - u
        · rw [q, h'.1] at this; omega
        · omega
    · vc
      intro z hz h
      exact inv.2.2 z hz (by have := Nat.zero_le (z / G.length); omega)
  · vc
    refine ⟨U, ⟨by omega, fun z hz => inv z hz (by have := Nat.mod_lt z h0; omega)⟩, fun k z hk => ?_⟩
    rw [lag, lp_off_filter hG.nodup hk, lp_off_mul, ← lp_off_filter hG.nodup hk fun j => (pt G[k]! - pt j)⁻¹, ← den,
      show (fun j => z - pt G[j]!) = fun j => z - X j by rw [hX], ← lp_div_eq X hk (by omega), ← lsum_mul_right]
    exact lsum_congr fun r _ => by rw [hU]; dsimp only; rw [(lp_row_div hk).1, (lp_row_div hk).2]; grind
end
theorem sym_spec (hp : Md p) {r v : Vec} {g n : Nat} {f : Nat → Zp p} {y : Zp p} (hv : IsV v n f) (hr : r.size = groups g n) (hg : g < 64)
    (hn : n < 2 ^ 30) : j_sym.Does O [g, y.val, p] [r, v] fun _ out => IsV (out 0) (groups g n) fun t => sym g n f t y := by
  have sv := hv.size
  obtain ⟨S, hS⟩ : ∃ S : Nat → Zp p, S = fun t => sym g n f t y := ⟨_, rfl⟩
  rw [← hS]
  vc_start
  vc_call fun (w : Vec) => powers_spec O (w := w) (x := y) hp
  vc_for Fill r r₀ (fun t => (S t).val) t
  · exact Fill.start
  · have l : (g + 1) * t < n := by
      have := (Nat.le_div_iff_mul_le (show 0 < g + 1 by omega)).1 (show t + 1 ≤ groups g n by omega)
      rw [Nat.add_mul, Nat.mul_comm t] at this; omega
    vc_step 1
    obtain ⟨m, hm⟩ : ∃ m, m = if n - o < g + 1 then n - o else g + 1 := ⟨_, rfl⟩
    have m1 : m ≤ g + 1 ∧ o + m ≤ n ∧ (m = g + 1 ∨ o + m = n) ∧ 0 < m := by split at hm <;> omega
    have Wv := IsV.slice (o := 0) (m := m) h_j_powers (by simp; omega)
    simp only [Nat.zero_add] at Wv
    have key := dot1_spec O (o := o) (s := 1) hp Wv hv (by omega) (.inr (by omega)) (by omega)
    rw [hm] at key
    vc_call key
    vc
    refine inv.wr (by omega) ?_
    rw [h_j_dot1, ← hm, ho, hS, lp_sym_eq (n := n) f y (by omega) (by omega) (by omega)]
  · vc
    exact hr ▸ inv.is sz_r
end Threshold.JPf
