import Fips204.Witness.Check
import Fips204.Proof.Interface
/-! # Assemble on natural numbers -/
noncomputable section
namespace Refine.Freshet.Run
open Fips204 Fips204.Twin
variable {p : Params}

/-- Assemble gives σ for the response z and the high bits w. -/
def assembleT (p : Params) (Z : ℕ) (pk ct : Bytes) (z : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (σ : Bytes) : Bool :=
  now p.gamma1 fun g => now p.gamma2 fun G => now (cells p) fun m => now (bitlen (g - 1 + g)) fun cz => now (g - p.beta) fun B =>
  now (num pk) fun T => matrix p (part pk 0 32) fun A => ball p Z ct fun c => tab p.l z fun z =>
  tab p.l (fun i => nttN Z (z i)) fun zh => tab p.k (fun i => now (piece T (32 + 320 * i) 320) fun t =>
    inttN Z (subN (dot (fun s => A (p.l * i + s)) zh p.l) (mulN c (nttN Z (mkq fun x => dig 10 t x * 8192))))) fun v =>
  tab p.k (fun r => mk 1 (fun x => (!Nat.beq (cell G (val (v r) x) % m) (w r x)).toNat) 256) fun H =>
  all2 p.l (fun r x => near B (val (z r) x)) && all2 p.k (fun r x => Nat.beq (useN G m (bit (H r) x) (val (v r) x)) (w r x)) &&
    Nat.ble ((rows p.k H).map List.length).sum p.omega &&
    ct ++ enc p.l cz (fun r x => now (val (z r) x) fun a => cond (Nat.ble a 4190208) (g - a) (g + (8380417 - a))) ++
      hintBytes p (rows p.k H) == σ
theorem useHint_nonneg (hp : Stock p) (h : Bool) (r : Fq) : 0 ≤ useHint p h r := by
  have u : useHint p h r = if h ∧ lowBits p r > 0 then (highBits p r + 1) % cells p else
    if h ∧ lowBits p r ≤ 0 then (highBits p r - 1) % cells p else highBits p r := by
    rw [Fips204.useHint_form, Fips204.lowBits_form, Fips204.highBits_form]; rfl
  have c : (cells p : ℤ) ≠ 0 := by rcases hp with rfl | rfl | rfl <;> decide
  rw [u]
  split_ifs
  exacts [Int.emod_nonneg _ c, Int.emod_nonneg _ c, (round_spec hp r).1 ▸ Int.natCast_nonneg _]
theorem assemble_spec (hp : Stock p) {pk ct z w σ} (h : assembleT p zetasN pk ct z w σ = true) {b : Bound} (hb : bnd.Le b)
    (W : Vector R p.k) (hW : ∀ r (_ : r < p.k) x (_ : x < 256), W[r][x] = w r x) : assemble p real b pk ct (V p.l z) W = some σ := by
  have pos : 0 < p.gamma1 - p.beta := by rcases hp with rfl | rfl | rfl <;> decide
  simp only [assembleT, now_eq, num_eq, piece_eq] at h
  obtain ⟨A, hA, h⟩ := matrix_spec h
  obtain ⟨c, C, hc, ec, h⟩ := ball_spec h
  replace hA := expandA_keeps _ _ _ hb _ hA
  replace hc := sampleInBall_keeps _ _ _ hb _ hc
  beta_reduce at hA hc
  simp only [tab_eq] at h
  have et := t1_eq (p := p) pk
  rw [← V_cut z]
  generalize cut p.l z = z at h ⊢
  obtain ⟨v, ev, hv⟩ := name_cut (Q := fun v => v = cut p.k fun i => inttN zetasN (subN (dot (fun s => A (p.l * i + s))
    (cut p.l fun i => nttN zetasN (z i)) p.l)
    (mulN C (nttN zetasN (mkq fun x => dig 10 (Pack.number (part pk (32 + 320 * i) 320)) x * 8192))))) _
    (by rw [V_intt, V_sub, V_dot, V_mul, V_cut, V_ntt, V_ntt, et]) rfl
  have eb (r : ℕ) (hr : r < p.k) (x : ℕ) (hx : x < 256) : bit (cut p.k (fun r =>
      mk 1 (fun x => (!Nat.beq (cell p.gamma2 (val (v r) x) % cells p) (w r x)).toNat) 256) r) x = (hintFor p W (V p.k v))[r][x] := by
    rw [cut_eq _ hr, bit_mk _ hx, val_V rfl r hr x hx]
    simp only [hintFor, Vector.getElem_zipWith, (round_spec hp _).1, hW r hr x hx]
    exact Bool.eq_iff_iff.2 (by rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, decide_eq_true_eq, ne_eq, Nat.cast_inj])
  rw [← hv, rows_eq _ _ eb, ← enc_eq _ (fun x => ((p.gamma1 : ℤ) - x).toNat) (centre (V p.l z)) _ fun r hr x hx => by
    rw [val_V rfl r hr x hx, (centre_spec _ _).2]; simp [centre]] at h
  simp only [Bool.and_eq_true, near_iff rfl pos, Nat.ble_eq, (hintBytes_eq _).1, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [(hintBytes_eq _).2 h3] at h4
  have back : Vector.zipWith (Vector.zipWith (useHint p)) (hintFor p W (V p.k v)) (V p.k v) = W :=
    Vector.ext fun r hr => Vector.ext fun x hx => by
      have := Nat.eq_of_beq_eq_true ((allN_iff _).1 ((allN_iff _).1 h2 r hr) x hx)
      rw [eb r hr x hx, val_V rfl r hr x hx, (round_spec hp _).2.1] at this
      rw [Vector.getElem_zipWith, Vector.getElem_zipWith, hW r hr x hx, ← this, Int.toNat_of_nonneg (useHint_nonneg hp ..)]
  simp only [assemble, show (pkDecode p pk).1 = part pk 0 32 from by rewrite [Fips204.pkDecode_fun]; rfl, hA, hc, ec, ← ev, back, if_neg (not_le.2 h1), weight,
    if_neg (not_lt.2 h3), ne_eq, not_true_eq_false, if_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ← h4]
  rw [Fips204.sigEncode_form, Fips204.bitPack_fun]; rfl

end Refine.Freshet.Run
