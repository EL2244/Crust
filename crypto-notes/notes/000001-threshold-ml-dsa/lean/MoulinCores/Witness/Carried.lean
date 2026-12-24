import MoulinCores.Proof.Honest.Again
import MoulinCores.Proof.Verdict
import MoulinCores.Proof.Coin.Tail

/-! # Witness: the tests pass together on carried items -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical Honest

theorem tight_draw {p : Profile} {v : Choices p} {H : Bytes → Out} {key : Key} {msg : Bytes} (ok : p.Ok) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4)
    (hk : KeyTest key.2.1) (hr : p.r = 11) (hr2 : p.r₂ = 10) (hT : p.T ≤ 25) (hb : ∀ i, p.below i + p.above i ≤ 512) (m : ℕ)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) : ∃ E ∈ (coin p.k).support, ∃ (U : Dither) (y' : Vec 6 ℤ),
    ∀ (n : ℕ) (V : Vault p), Rounded key (List.replicate m 0) V n → V.kits (0, 0) = ⟨v.pool, 0, E⟩ →
      V.nonces (1, 0) = ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩ → (V.tries (n, 0)).plan.nonce = (1, 0) →
      (V.tries (n, 0)).dither = U → (V.tries (n, 0)).noise = (0, y') →
      Pass H key msg V n ∧ scale (chal H key msg V n) (low key.pub.2) - (V.tries (n, 0)).noise.2 = 0 := by
  have fit := fit_sampleInBall _ hc
  have b1 := size_scale_challenge_int (H (commitment H key.pub.pk msg 0)) (size_low_le key.pub.2)
  have b2 := size_scale_challenge_int (H (commitment H key.pub.pk msg 0)) h2
  generalize hcd : sampleInBall (H (commitment H key.pub.pk msg 0)) = c at hc fit b1 b2
  obtain ⟨E, hE, hb'⟩ := coin_passes (verdict coinTail) ok.scale fit (shifts _ c h1 hk fit)
    ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩ rfl rfl v.pool
  refine ⟨E, hE, 0, scale c (low key.pub.2), fun n V hR a2 a3 a4 a5 a6 => ?_⟩
  obtain ⟨J, hJ, J1, J2⟩ : ∃ J : ℕ, (∀ i, p.moved (p.total (List.replicate m 0)) i = (J : Fq)) ∧ 261888 ≤ J ∧ J ≤ 310992 := by
    refine ⟨4092 * ((128 + p.T + 2) / 4 * 2 % 2048), fun i => ?_, by omega, by omega⟩
    simp only [Profile.moved, Profile.total, hr, hr2, List.map_replicate, Pi.zero_apply, ZMod.val_zero, Nat.zero_div, List.sum_replicate, smul_eq_mul,
      mul_zero, zero_add]
    norm_num [Common.q]
  have val (i) : ((V.low key (n, 0) c i).val : ℤ) = 16 * (scale c (low key.pub.2) i - scale c key.2.2 i + J) := by
    have e : V.low key (n, 0) c i = ((16 * (scale c (low key.pub.2) i - scale c key.2.2 i + J) : ℤ) : Fq) := by
      rw [low_eq hR, a5, a6, Common.image, modq_zero, app_zero, ← modq_scale]
      simp [hJ, modq, Dither.modq]
    have := abs_le.1 (size_le_iff_abs.1 b1 i); have := abs_le.1 (size_le_iff_abs.1 b2 i)
    rw [e, ZMod.val_intCast]
    have hq : ((Common.q : ℕ) : ℤ) = 8380417 := rfl
    refine Int.emod_eq_of_lt ?_ ?_ <;> push_cast at * <;> omega
  have ins (i) : p.Inside i (V.low key (n, 0) c i) := by
    have := val i; have := hb i
    have := abs_le.1 (size_le_iff_abs.1 b1 i); have := abs_le.1 (size_le_iff_abs.1 b2 i)
    constructor <;> simp only [Common.q] <;> push_cast at * <;> omega
  have arc : (V.tries (n, 0)).arc = 0 := funext fun i => by
    rw [hR.arc fit h2 (ins i), a5, ← Int.cast_natCast, val]; push_cast
    rw [show (16 : ZMod 16) = 0 from rfl]; simp
  have ec : chal H key msg V n = c := by rw [chal, arc, hcd]
  refine ⟨⟨ec ▸ hc, ?_, ?_, ?_⟩, by rw [ec, a6, sub_self]⟩
  · rw [ec]; exact ins
  · rw [ec, Vault.masked, a4]
    show (V.kits (0, 0)).Passes p.k (statistic p.k key.2.1 (V.nonces (1, 0)) c + (V.kits (0, 0)).mask)
    rw [a2, a3]; exact hb'
  · rw [sigOf, ec, arc, a6, ← hcd]; exact zero_signs h1 h2 H msg

theorem valid_parts {H : Bytes → Out} {pk : PK} {msg : Bytes} {σ : Sig} (h : Valid H pk msg σ) : size (centred σ.z) < 524288 - 196 ∧ weight σ.h ≤ 55 := by
  simp only [Valid, accepts, verify_fixed, pure_bind] at h
  have := of_eq_true (Prog.ret.inj h)
  exact ⟨this.1.1, this.2⟩
theorem small_cells {p : Profile} (hr : p.r = 11) (hr2 : p.r₂ = 10) (hT : p.T ≤ 25) {x : Vec 6 ℤ} (hx : x = 0) : 2 * size x + p.cellError < 2 * 261888 := by
  have ce : p.cellError = 4092 * (p.T + 2) + 3 * p.T + 2 := by rw [Profile.cellError, hr, hr2]; norm_num [Common.q]
  have hs : size x = 0 := hx ▸ size_zero
  rw [hs, ce]
  generalize p.T = T at hT
  calc 2 * 0 + (4092 * (T + 2) + 3 * T + 2) ≤ 2 * 0 + (4092 * (25 + 2) + 3 * 25 + 2) := by gcongr
    _ < 2 * 261888 := by norm_num

/-- All tests of part one of `ServesAgain` pass together at some end, after each low part of the first attempt, at cells of 11 bits. -/
theorem carried_tests_met (p : Profile) (H : Bytes → Out) (key : Key) (N : Counts) (v : Choices p) (opened : ℕ) (msg₀ msg : Bytes)
    (h : Runs key N v) (hN : 2 ≤ N.tries) (ψ₀ : Vec 6 Fq) (hr' : p.r = 11) (hr2 : p.r₂ = 10) (hT : p.T ≤ 25) (hb : ∀ i, p.below i + p.above i ≤ 512)
    (hc : ∀ m ∈ [msg₀, msg], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) :
    ∃ r ∈ (fixed H ((around ∅ N (again v opened msg₀ msg)).serve (keeper key) {})).support,
      let c₀ := sampleInBall (H (commitment H key.pub.pk msg₀ (r.2.tries (2, 0)).arc))
      let t := r.2.tries (4, 0); let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
      let σ := signature key.pub ct c t.arc (modq (t.noise.1 + scale c key.2.1))
      Admitted c₀ ∧ (∀ i, p.stage (p.slot i) < opened → r.2.low key (2, 0) c₀ i = ψ₀ i) ∧
      Admitted c ∧ (∀ i, p.Inside i (r.2.low key (4, 0) c i)) ∧
      (r.2.kits (0, 0)).Passes p.k (r.2.masked key (4, 0) { msg, chal := c, kit := (0, 0) }) ∧ size (centred σ.z) < 524288 - 196 ∧
      2 * size (scale c (low key.pub.2) - t.noise.2) + p.cellError < 2 * 261888 ∧ weight σ.h ≤ 55 := by
  obtain ⟨ends, reach⟩ := again_ends h hN H opened msg₀ msg
  obtain ⟨ok, -, -, -, h1, h2, hk⟩ := h
  have ne := crew_nonempty (v := v) ok
  have le := (crew_card (v := v) ok).le
  have kit {V : Vault p} {z} (hz : z ∈ (Vault.answer key (.kit (3, 0) v.pool) V).support) :
      z.2.tries = V.tries ∧ z.2.cores = V.cores ∧ z.2.nonces = V.nonces ∧ z.2.kits (0, 0) = V.kits (0, 0) := by
    obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact ⟨rfl, rfl, rfl, by simp⟩
  obtain ⟨E, hE, U, y', pass⟩ := tight_draw (v := v) ok h1 h2 hk hr' hr2 hT hb #(crew v) (hc msg (by simp))
  set c₀ := sampleInBall (H (commitment H key.pub.pk msg₀ 0)) with hc₀
  let J := p.total (List.replicate #(crew v) 0)
  let ξ₂ : Vec 6 Fq := U.modq + 16 * image key.1.2 (0, y')
  let ξ : Vec 6 Fq := fun i => if p.stage (p.slot i) < opened then ψ₀ i + 16 * scale c₀ (modq key.2.2) i - 16 * p.moved J i else ξ₂ i
  obtain ⟨ω, hω⟩ := (p.coins v.named ξ).support_nonempty
  obtain ⟨ω₂, hω₂⟩ := (p.coins v.named ξ₂).support_nonempty
  let n : Nonce := ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩
  let V₁ : Vault p := { kits := update (fun _ => ⟨0, 0, 0⟩) (0, 0) ⟨v.pool, 0, E⟩ }
  let V₂ : Vault p := { V₁ with nonces := update V₁.nonces (1, 0) n }
  have m₁ : ((), V₁) ∈ (lawWith (Vault.answer key) (call (Ask.kit (0, 0) v.pool)) {}).support := by
    rw [lawWith_call]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff _ _ _).2
      ⟨E, hE, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  have m₂ : (n.reply, V₂) ∈ (lawWith (Vault.answer key) (call (Ask.nonce (1, 0) v.cover)) V₁).support := by
    rw [lawWith_call]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, table_support.2 fun _ => by simp, (PMF.mem_support_bind_iff _ _ _).2
      ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  obtain ⟨x₃, m₃, a1, a2, a3, -⟩ := blocks_reach (v := v) (key := key) 2 (List.finRange p.slots) V₂ hω
  have core (b) : x₃.2.cores ((2, 0), b) = ⟨v.named, ξ, ω⟩ := a3 b (by simp)
  obtain ⟨x₄, m₄, b1, b2, b3, b4, b5, -⟩ := rounds_reach (v := v) (n := 2) (V := x₃.2) (born := fun _ => (2, 0))
    (U := fun i => p.lift v.named v.named J ξ ω i) ok ne ((funext fun i => by rw [residues, core]).trans (fit_noise key.1.2 _ ξ))
  have arc := rounds_arc _ x₄ m₄
  simp only [core, b1, b5] at arc
  obtain ⟨z, hz⟩ := (Vault.answer key (.kit (3, 0) v.pool) x₄.2).support_nonempty
  obtain ⟨x₅, m₅, c1, c2, c3, c4⟩ := blocks_reach (v := v) (key := key) 4 (fresh p opened) z.2 hω₂
  obtain ⟨x₆, m₆, d1, d2, d3, -, d5, d6⟩ := rounds_reach (v := v) (n := 4) (V := x₅.2) (born := bornAt opened) (U := U) (y' := y') ok ne
    (funext fun i => by
      rw [residues, bornAt]
      cases e : carried opened (p.slot i) with
      | none => rw [Option.getD_none, c3 _ (by simpa [fresh] using carried_none.1 e)]
      | some a =>
        obtain ⟨s, rfl⟩ := carried_eq.1 e
        rw [Option.getD_some, c4 _ (by simp), (kit hz).2.1, b4, core]; exact if_neg (not_lt.2 s))
  have b := rounds_rounded ok ne le _ x₆ m₆
  have ps := pass 4 x₆.2 (d1 ▸ b.1) (by rw [d2, c1, (kit hz).2.2.2, b2, a1]; simp [V₂, V₁]) (by rw [d3, c2, (kit hz).2.2.1, b3, a2]; simp [V₂, n])
    (by rw [b.2.1]; rfl) d5 d6
  obtain ⟨r, hr, e⟩ := reach x₄.2 x₆ ⟨⟨x₄.1, mem_lawWith_seq.2 ⟨_, m₁, mem_lawWith_seq.2 ⟨_, m₂, mem_lawWith_seq.2 ⟨_, m₃, m₄⟩⟩⟩⟩, z, hz,
    mem_lawWith_seq.2 ⟨_, m₅, m₆⟩⟩
  have t₀ : r.2.tries (2, 0) = x₄.2.tries (2, 0) := by rw [e, b.2.2 _ (by simp), blocks_keep _ _ _ x₅ m₅, (kit hz).1]
  have a₀ : (r.2.tries (2, 0)).arc = 0 := t₀ ▸ funext fun i => (arc i).2.trans (sub_self _)
  rw [← e] at ps
  obtain ⟨⟨p1, p2, p3, p4⟩, p5⟩ := ps
  refine ⟨r, hr, by rw [a₀]; exact hc msg₀ (by simp), fun i hi => ?_, p1, p2, p3, (valid_parts p4).1, small_cells hr' hr2 hT p5, (valid_parts p4).2⟩
  have : r.2.low key (2, 0) c₀ i = ψ₀ i := by
    simp only [Vault.low, t₀, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, (arc i).1, ξ, if_pos hi]; ring
  rw [a₀, this]

end MoulinCores.Witness
