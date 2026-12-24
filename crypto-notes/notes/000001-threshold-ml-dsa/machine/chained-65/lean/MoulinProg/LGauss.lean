import MoulinProg.LBytes
import MoulinProg.LGaussB
/-! Contracts for Gauss, chains and the rounding. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
open Threshold.JPf.G
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

/-- The array a holds n signed values of size at most 2^20 P. -/
def IsS (a : Vec) (n : Nat) (e : Nat → Int) : Prop :=
  Is a n (fun k => enc (2 ^ 64) (e k)) ∧ ∀ k, k < n → -17082908041805824 ≤ e k ∧ e k ≤ 17082908041805824
theorem chain_small {n a : Nat} (h : 155 * Sig.chainSum n a ≤ 17082908041805824) (x : Nat → Nat) :
    -17082908041805824 ≤ Sig.chainVal n a (fun u => Sig.gauss gaussM (x u)) ∧
      Sig.chainVal n a (fun u => Sig.gauss gaussM (x u)) ≤ 17082908041805824 := by
  have := Sig.chain_bound n (a := a) (Int.natCast_nonneg a) (fun u => Sig.gauss gaussM (x u)) fun u => Sig.gauss_range _ _
  omega
theorem sq_part {f n n' : Nat} (h : n < 1280 ↔ n' < 1280) : rowL.sq f n = rowL.sq f n' := by
  have e : rowL.part n = rowL.part n' := by
    unfold Lighter.Row.part
    rw [show rowL.d1 = 1280 from rfl]
    by_cases c : n < 1280
    · rw [if_pos c, if_pos (h.1 c)]
    · rw [if_neg c, if_neg (mt h.2 c)]
  unfold Lighter.Row.sq; rw [e]
section
variable {o : Ops} (hO : Tied O o) {e : Vec} (he : e.size = 256) {blk : Nat → Nat → Nat}
include hO he
theorem dither_spec {R : Par} {i : Place} {rid : Y} {seed hd salt : Vec} {c k : Nat} (hh : Params R i hd) (hf : 1 ≤ R.f ∧ R.f ≤ 63)
    (hr : Has hd 480 (bytesOf rid)) (hs : Octs 64 seed.toList) (ht : Octs 64 salt.toList) (hc : c < 256) (hk : k < 11)
    (h : ∀ (n : Fin 2816) (u : Fin 21), blk n u = ((o.ro (.key seed.toList (.dither rid salt.toList i c))).2.2.2 (n, u)).val) :
    j_dither.Does O [c, k] [e, seed, hd, salt] fun _ out =>
      IsS (out 0) 256 fun t => ditherL R.f (256 * k + t) fun u => Sig.gauss gaussM (blk (256 * k + t) u) := by
  have s1 : seed.size = 64 := by rw [← length_toList']; exact hs.1
  have s2 : salt.size = 64 := by rw [← length_toList']; exact ht.1
  have s3 := hh.size
  have b3 := hh.bnd
  have e2 : rd hd 2 = i.val := hh.par.2.1
  have e3 : rd hd 3 = R.f := hh.par.2.2.1
  vc_start
  have hr1 := Has.slice hr
  rw [show (bytesOf rid).length = 64 by simp [bytesOf]] at hr1
  vc_step 5
  have tl : (wr (wr (splice (splice (Lang.zeros 130) 0 (slice hd 480 64)) 64 salt) 128 (rd hd 2)) 129 c).toList =
      bytesOf rid ++ salt.toList ++ [i.val, c] := by
    have l1 : (slice hd 480 64).size = 64 := size_slice (by omega)
    rw [← hr1, ← e2]
    generalize slice hd 480 64 = u at l1
    refine toList_of_rd (by simp [l1, s2]) fun n hn => ?_
    have hn' : n < 130 := by simpa using hn
    rw [rd_wr, rd_wr, rd_splice, rd_splice]
    simp only [size_wr, size_splice, size_zeros, l1, s2, List.getD_eq_getElem?_getD]
    by_cases c1 : n < 64
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), List.append_assoc,
        List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD, getD_toList, Nat.sub_zero]
    · by_cases c2 : n < 128
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by simp; omega), ← List.getD_eq_getElem?_getD, getD_toList]
        simp [l1]
      · rw [List.getElem?_append_right (by simp; omega)]
        by_cases c3 : n = 128
        · subst c3; simp [l1, s2]
        · have : n = 129 := by omega
          subst this; simp [l1, s2]
  have rb : r < 128 ∧ r % 64 ≠ 0 := by rw [hr, e3]; split <;> omega
  vc_call chain_run0 O hO (c := .key seed.toList (.dither rid salt.toList i c)) (blk := blk) he s1 ⟨hs, ht, hc⟩ rfl
    (fun b => by rw [tl]; simp [input, encKeyed]) (by decide) hk (j_ruleN.bnd _) (j_ruleA.bnd _) h
  vc
  have q : ∀ t, t < 256 → Lighter.rule (rowL.sq R.f (256 * k + t)) = (rd j_ruleN.data r, rd j_ruleA.data r) := fun t ht => by
    have := rule_tab R.f (by omega) hf.1
    by_cases g : k < 5
    · rw [sq_part (n' := 0) (by omega), this.1, hr, e3, if_pos g, Nat.add_zero]
    · rw [sq_part (n' := 1280) (by omega), this.2, hr, e3, if_neg g]
  exact ⟨h_j_chain.congr fun t ht => by simp only [ditherL, q t ht], fun t ht => by
    simp only [ditherL, q t ht]; exact chain_small (rule_sum r rb.1 rb.2) _⟩
theorem wide_spec {key : Vec} {k : Nat} (hs : Octs 64 key.toList) (hk : k < 12)
    (h : ∀ (n : Fin 2816) (u : Fin 21), blk n u = ((o.ro (.key key.toList .wide)).2.2.2 (n, u)).val) :
    j_wide.Does O [k] [e, key] fun _ out => IsS (out 0) 256 fun t =>
      wideOf fun u => Sig.gauss gaussM (blk ((256 * k + t) % 2816) (u + 10 * ((256 * k + t) / 2816))) := by
  have s1 : key.size = 64 := by rw [← length_toList']; exact hs.1
  have run := chain_run O hO (c := .key key.toList .wide) (blk := blk) (tail := #[]) (l := 80) (g := k % 11) (n := 9) (a := 9437184)
    (d := 10 * (k / 11)) he s1 hs rfl (fun b => by simp [input, encKeyed]) (by decide) (by omega) (by omega) (by decide) h
  rw [show k % 11 + 11 * (10 * (k / 11)) = if k < 11 then k else 110 by split <;> omega] at run
  vc_start
  vc_call run
  vc
  refine ⟨h_j_chain.congr fun t ht => ?_, fun t _ => chain_small (n := 9) (a := 9437184) wide_sum _⟩
  beta_goal
  rw [show (256 * k + t) % 2816 = 256 * (k % 11) + t by omega, show (256 * k + t) / 2816 = k / 11 by omega]; rfl
end
theorem subN (a b m : Nat) (hm : m < 2 ^ 62) (ha : a < m) (hb : b < m) : j_sub.Does O [a, b, m] [] fun r _ => r = (a + m - b) % m ∧ r < m := by
  vc_start; vc; exact h_j_csub
theorem addN (a b m : Nat) (hm : m < 2 ^ 62) (ha : a < m) (hb : b < m) : j_add.Does O [a, b, m] [] fun r _ => r = (a + b) % m ∧ r < m := by
  vc_start; vc; exact h_j_csub
theorem sgnN {m : Nat} (hp : Md m) {z : Int} (h : -17082908041805824 ≤ z ∧ z ≤ 17082908041805824) :
    j_sgn.Does O [enc (2 ^ 64) z, m] [] fun r _ => r = (z % m).toNat ∧ r < m := by
  have b : enc (2 ^ 64) z < 2 ^ 64 := enc_lt (by decide)
  have e : (enc (2 ^ 64) z + 17082908041805824) % 2 ^ 64 = (z + 17082908041805824).toNat := enc_bias (by omega) (by omega)
  generalize enc (2 ^ 64) z = y at b e
  vc_start
  vc_step 2
  vc_split
  · vc_step 1
    vc_call subN O _ _ _ (by decide) h_j_redq.2 (by decide)
    vc
    obtain ⟨a1, -⟩ := h_j_redq
    obtain ⟨a2, -⟩ := h_j_sub
    subst hc
    omega
  · vc
    obtain ⟨a1, -⟩ := h_j_redp
    have : m = 16291530649 := hp.resolve_right hc
    subst this
    omega
theorem sgn_spec (hp : Md p) {z : Int} (h : -17082908041805824 ≤ z ∧ z ≤ 17082908041805824) :
    j_sgn.Does O [enc (2 ^ 64) z, p] [] fun r _ => r = (z : Zp p).val := (sgnN O hp h).mono fun _ _ h => by rw [val_int]; exact h.1
theorem round_pure {lam x m n1 s2 n2 s1 ce r : Nat} {z : Int} (hm : m = x * (8380417 * lam) % 16291530649)
    (h1 : n1 = (0 + 16291530649 - m) % 16291530649) (h2 : s2 = (z % (16291530649 : Nat)).toNat)
    (h3 : n2 = (n1 + 16291530649 - s2) % 16291530649) (h4 : s1 = (z % (8380417 : Nat)).toNat)
    (h5 : ce = (Sig.cmod n2 16291530649 % 8380417).toNat) (h6 : r = (s1 + ce) % 8380417) : r = (Lighter.roundTo (8380417 * ((lam : Int) * x % 16291530649) + z) % 8380417).toNat := by
  rw [show x * (8380417 * lam) = 8380417 * (lam * x) by grind] at hm
  rw [← Int.natCast_mul]
  generalize lam * x = y at *
  have e : (n2 : Int) = (-(8380417 * ((y : Int) % 16291530649) + z)) % 16291530649 := by omega
  generalize (y : Int) % 16291530649 = v at *
  have g : ∀ N : Int, 16291530649 * Lighter.roundTo N = N + Sig.cmod ((-N) % 16291530649) 16291530649 := fun N => by
    unfold Lighter.roundTo Sig.cmod; rw [Int.emod_emod_of_dvd _ (Int.dvd_refl _)]; split <;> omega
  have k := g (8380417 * v + z)
  rw [← e] at k
  generalize Sig.cmod n2 16291530649 = u at *
  generalize Lighter.roundTo (8380417 * v + z) = R at *
  clear e g hm h1 h2 h3
  have : R = z + u + 8380417 * (v - 1944 * R) := by omega
  rw [this, Int.add_mul_emod_self_left]
  omega
theorem round1_spec {x c lam : Nat} {z : Int} (hx : x < 16291530649) (hc : c < 16291530649)
    (hv : (nat c : FP) = sc Fields.P * nat (8380417 * lam)) (h : -17082908041805824 ≤ z ∧ z ≤ 17082908041805824) :
    j_round1.Does O [x, enc (2 ^ 64) z, c] [] fun r _ => r = (Lighter.roundTo (8380417 * ((lam : Int) * x % 16291530649) + z) % 8380417).toNat := by
  vc_start
  vc_call sgnN O (m := 8380417) (.inr rfl) h
  vc_call j_montp.spec O x c (by omega) hc
  vc_call subN O _ _ _ (by decide) (by decide) h_j_montp.1
  vc_call sgnN O (m := 16291530649) (.inl rfl) h
  vc_call subN O _ _ _ (by decide) h_j_sub.2 h_j_sgn.2
  vc_call j_cen.spec O _ h_j_sub.2
  vc_call addN O _ _ _ (by decide) h_j_sgn_0.2 h_j_cen.1
  vc
  refine round_pure ?_ h_j_sub_0.1 h_j_sgn.1 h_j_sub.1 h_j_sgn_0.1 ?_ h_j_add.1
  · have e := h_j_montp.2
    have s := sc_ne (p := Fields.P) Md.P
    have e' : (nat j_montp_r : FP) = nat (x * (8380417 * lam)) := by
      rw [nat_mul]; rw [hv] at e
      generalize (nat j_montp_r : FP) = a at *; generalize (nat x : FP) = b at *; generalize (nat (8380417 * lam) : FP) = d at *
      generalize sc Fields.P = u at *; grind
    have := congrArg Zp.val e'
    rwa [val_nat h_j_montp.1, nat, Zp.val_ofNat] at this
  · have := congrArg Zp.val h_j_cen.2
    rwa [val_nat h_j_cen.1, val_int] at this
theorem round_spec {x e : Vec} {n lam : Nat} {f : Nat → FP} {z : Nat → Int} (hx : IsV x n f) (he : IsS e n z) (hl : lam ≤ 1944) :
    j_round.Does O [lam] [x, e] fun _ out => IsV (out 0) n fun k => ((Lighter.roundTo (8380417 * ((lam : Int) * (f k).val % 16291530649) + z k) : Int) : Fq) := by
  have s1 := hx.1
  have s2 := he.1.1
  vc_start
  vc_call j_up.spec O (p := Fields.P) (8380417 * lam) Md.P (by show _ < 16291530649; omega)
  vc_step 1
  vc_for Fill x x₀ (fun k => (((Lighter.roundTo (8380417 * ((lam : Int) * (f k).val % 16291530649) + z k) : Int) : Fq)).val) k
  · exact Fill.start
  · have a1 : rd x k = (f k).val := inv.here.trans (hx.2 k (by omega))
    have a2 : rd e k = enc (2 ^ 64) (z k) := he.1.2 k (by omega)
    have cs := round1_spec O (x := rd x k) (lam := lam) (a1 ▸ val_lt _) h_j_up.1 h_j_up.2 (he.2 k (by omega))
    rw [← a2] at cs
    vc_call cs
    vc
    refine inv.wr (by omega) ?_
    rw [val_int, ← a1]; exact h_j_round1
  · vc; exact inv.is (by omega)
end Threshold.JPf
