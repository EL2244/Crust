import MoulinCores.Proof.Honest.After
import MoulinCores.Proof.Honest.Vault
import MoulinCores.Proof.Verdict

/-! # Honest parties sign -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
namespace Honest
variable {p : Profile} {v : Choices p} {H : Bytes → Out} {key : Key} {N : Counts} {msg : Bytes} {C : Finset p.Party}

variable (H key msg) in
/-- The filter, the window, the verdict and the format pass on the values in the vault. -/
def Pass (V : Vault p) (n : ℕ := 2) : Prop := Admitted (chal H key msg V n) ∧ (∀ i, p.Inside i (V.low key (n, 0) (chal H key msg V n) i)) ∧
  (V.kits (0, 0)).Passes p.k (V.masked key (n, 0) { msg, chal := chal H key msg V n, kit := (0, 0) }) ∧
  Valid H key.pub.pk msg (sigOf H key msg V n)

theorem second_ends {n : ℕ} {cd : p.Slot → Option Name} (ok : p.Ok) (hC : #C ≤ p.f) (hN : 1 ≤ N.tests) {B : Book p} (h : ReadyAt v n C cd key.pub B) (V : Vault p) :
    ∀ x ∈ (lawWith (host H key N C) (second (hon v C) n key.pub msg) (B, V)).support, x.2.2 = V ∧ msg ∈ x.2.1.signed ∧ B.signed ⊆ x.2.1.signed ∧
      (Pass H key msg V n → x.1 = some (sigOf H key msg V n)) := by
  intro x hx
  obtain ⟨B₂, o, s₂, ho, hs, h₂, fr, l₂⟩ := det_topAll (H := H) (key := key) (N := N) (C := C) (msg := msg) h (hon_nonempty ok hC) V
  rw [second, lawWith_seq, s₂] at hx
  replace hx := PMF.pure_bind _ _ ▸ hx
  simp only [ho] at hx
  have := keeps_rest _ B₂ V x hx
  refine ⟨this.1, this.2 hs, fun _ h => this.2 (fr.2.1 h), fun ⟨c1, c2, c3, c4⟩ => ?_⟩
  obtain ⟨B₃, s₃⟩ := det_rest ok hC hN h₂ l₂ c1 c2 c3 c4
  rw [s₃] at hx
  rw [(PMF.mem_support_pure_iff _ _).1 hx]

theorem det_key (ht : KeyTest key.2.1) : Det H key N C ({} : Vault p) (ask .key) {} { key := some key.pub, keyed := True } (some key.pub) := by
  refine .step ?_
  rw [Book.step, if_neg not_false, map_eq_pure_bind, law_vault (r := some key.pub) (congrArg (fun x => Pure.pure (x, _)) (if_pos ht))]
  rfl

theorem drive_law (ok : p.Ok) (hC : #C ≤ p.f) (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests) (hu : ∑ j ∈ hon v C, v.points.unit j = 1)
    (ht : KeyTest key.2.1) (H : Bytes → Out) (msg : Bytes) : ∃ tail : Vault p → PMF ((Option Sig × Book p) × Vault p),
    fixed H ((around C N (solo v C msg)).serve (keeper key) {}) =
      (lawWith (Vault.answer key) (prepare v (hon v C)) {}).bind (fun r => tail r.2) ∧
    ∀ V, ∀ r ∈ (tail V).support, r.2 = V ∧ msg ∈ r.1.2.signed ∧ (Pass H key msg V → r.1.1 = some (sigOf H key msg V)) := by
  obtain ⟨B₁, ⟨h₁, -⟩, s₁⟩ := seg_first (H := H) (key := key) (k := key.pub) hu (hon_nonempty ok hC) hN
  refine ⟨fun V => (lawWith (host H key N C) (second (hon v C) 2 key.pub msg) (B₁, V)).map fun r => ((r.1, r.2.1), r.2.2), ?_, fun V r hr => ?_⟩
  · rw [fixed_serve, around_eq, lawWith_serve]
    show (lawWith (host H key N C) _ _).map _ = _
    rw [solo, lawWith_seq, det_key ht]
    refine (congrArg _ (PMF.pure_bind _ _)).trans ?_
    dsimp only
    rw [lawWith_seq, s₁, PMF.bind_map, PMF.map_bind]
    rfl
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := second_ends ok hC hN' h₁.ready V x hx
    exact ⟨this.1, this.2.1, this.2.2.2⟩

theorem drive_empty (msg : Bytes) : solo v ∅ msg = coordinate v msg := by rw [solo, coordinate_eq, hon, sdiff_empty]

/-- **The form of a run.** The calls before the message draw the vault. The rest leaves it, signs the message in the book, and gives the
signature if all tests pass. -/
theorem run_law (h : Runs key N v) (H : Bytes → Out) (msg : Bytes) : ∃ tail : Vault p → PMF ((Option Sig × Book p) × Vault p),
    honestRun H key N v msg = (lawWith (Vault.answer key) (prepare v) {}).bind (fun r => tail r.2) ∧
    ∀ V, ∀ r ∈ (tail V).support, r.2 = V ∧ msg ∈ r.1.2.signed ∧ (Pass H key msg V → r.1.1 = some (sigOf H key msg V)) := by
  obtain ⟨ok, hN, hN', hu, -, -, ht⟩ := h
  have := drive_law (v := v) (C := ∅) ok (Nat.zero_le _) hN hN' (by rwa [hon, sdiff_empty]) ht H msg
  rwa [drive_empty, hon, sdiff_empty] at this

theorem low_eq {n : ℕ} {d : List (Vec 6 Fq)} {V : Vault p} (h : Rounded key d V n) (c : Chal) : V.low key (n, 0) c =
    16 * (image key.1.2 (V.tries (n, 0)).noise - scale c (modq key.2.2) - (d.sum - p.moved (p.total d))) + (V.tries (n, 0)).dither.modq := by
  rw [Vault.low, h.2.1]
  generalize scale c (modq key.2.2) = a, image key.1.2 (V.tries (n, 0)).noise = b, d.sum - p.moved (p.total d) = e
  ring

/-- With the nonce zero, some coin passes. -/
theorem coin_passes (hv : Verdict) {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hs : ShortShift (scale c s₁)) (n : Nonce)
    (hx : n.x = 0) (hn : n.reply = (fun i => (cross n.x s₁ i : Short)) - ∑ U, n.known U - n.hidden) (known : Pieces Fp) :
    ∃ E ∈ (coin k).support, (Kit.mk known 0 E).Passes k (statistic k s₁ n c + (Kit.mk known 0 E).mask) := by
  have θ : logRatio k (scale c s₁) n.x = -((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) / (18 * stepSize k ^ 2) := by simp [logRatio, hx]
  have h0 : (0 : ℝ) ≤ ((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) := Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : ((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) ≤ 843 ^ 2 := by
    have := hs.1; generalize ∑ i, scale c s₁ i ^ 2 = m at this ⊢; exact_mod_cast this
  have b0 : 0 < bits 16 := Real.rpow_pos_of_pos two_pos _
  have b1 : bits 16 ≤ 1 / 100 := by rw [bits, Real.rpow_neg two_pos.le]; norm_num
  have ε : testError < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have far : -farEnd k ≤ logRatio k (scale c s₁) n.x := by
    rw [θ, neg_div, neg_le_neg_iff, div_le_iff₀ (by rcases hk with rfl | rfl | rfl <;> norm_num [stepSize])]
    refine h1.trans ?_
    rcases hk with rfl | rfl | rfl <;> norm_num [farEnd, circle, level, stepSize] <;> nlinarith
  have top : logRatio k (scale c s₁) n.x ≤ level k - bits 16 := by
    rw [θ, neg_div]
    refine (neg_nonpos.2 (div_nonneg h0 (by positivity))).trans ?_
    rcases hk with rfl | rfl | rfl <;> norm_num [level, stepSize] <;> linarith
  have := ((hv k s₁ c n known 0 hk hc hs hn).2 far).2.1 top
  by_contra none
  have z : (coin k).toOuterMeasure {E | (Kit.mk known 0 E).Passes k (statistic k s₁ n c + (Kit.mk known 0 0).mask)} = 0 :=
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun E hE h => none ⟨E, hE, h⟩)
  rw [z] at this
  exact absurd this (not_le.2 (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (sub_pos.2 ε)))

/-- The response `c s₁` at `w₁ = 0` needs no hint, and the stock verifier accepts it. -/
theorem zero_signs (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (H : Bytes → Out) (msg : Bytes) :
    let ct := commitment H key.pub.pk msg 0; let c := sampleInBall (H ct)
    Valid H key.pub.pk msg (signature key.pub ct c 0 (modq (0 + scale c key.2.1))) := by
  intro ct c
  have gap := gap_of_response key.1.2 c 0 key.2
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add, image_zero] at gap
  set r := key.1.2.app (modq (scale c key.2.1)) - scale c (scaleUp (high (image key.1.2 key.2))) with hr
  have near : size (centred r) ≤ 196 + 200704 := by
    rw [zero_sub, neg_eq_iff_eq_neg] at gap
    rw [gap, size_neg]
    exact (size_sub _ _).trans (add_le_add ((size_centred_modq _).trans (size_scale_challenge_int _ h2)) (size_challenge_low _ _))
  have low0 : size (lowBits 0) = 0 := Nat.le_zero.1 (size_le_iff.2 fun i => (by decide +kernel : (decompose 0).2.natAbs ≤ 0))
  have high0 : highBits 0 = 0 := funext fun i => (by decide +kernel : useHint false 0 = 0)
  have hi : highBits r = 0 := by
    have := highBits_stable (w := 0) (s := r) (by omega)
    rwa [zero_add, high0] at this
  have e : signature key.pub ct c 0 (modq (0 + scale c key.2.1)) = ⟨ct, modq (scale c key.2.1), fun _ => false⟩ := by
    rw [zero_add, signature, show highBits (key.pub.1.2.app (modq (scale c key.2.1)) - scale c (scaleUp (high key.pub.2))) = 0 from hi]
    simp only [ne_eq, not_true_eq_false, decide_false]
  have w : w1At key.pub.pk ⟨ct, modq (scale c key.2.1), fun _ => false⟩ (H ct) = 0 :=
    (w1At_eq _ _ _).trans ((congrFun highBits_fun r).symm.trans hi)
  have s : size (centred (modq (scale c key.2.1))) ≤ 196 := (size_centred_modq _).trans (size_scale_challenge_int _ h1)
  rw [e]
  simp only [Valid, accepts, verify_fixed, pure_bind, w]
  exact congrArg pure (eq_true ⟨⟨by omega, rfl⟩, by simp [weight]⟩)

/-- Some coin, dither and noise make all tests pass, with the nonce zero and all terms zero. -/
theorem good_draw (hv : Verdict) (ok : p.Ok) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (hk : KeyTest key.2.1) (d : List (Vec 6 Fq))
    (hw : ∀ i, ∃ x, p.Inside i x)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) : ∃ E ∈ (coin p.k).support, ∃ (U : Dither) (y' : Vec 6 ℤ),
    ∀ (n : ℕ) (V : Vault p), Rounded key d V n → V.kits (0, 0) = ⟨v.pool, 0, E⟩ →
      V.nonces (1, 0) = ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩ → (V.tries (n, 0)).plan.nonce = (1, 0) →
      (V.tries (n, 0)).dither = U → (V.tries (n, 0)).noise = (0, y') → Pass H key msg V n := by
  choose x hx using hw
  have fit := fit_sampleInBall _ hc
  generalize hcd : sampleInBall (H (commitment H key.pub.pk msg 0)) = c at hc fit
  obtain ⟨E, hE, hb⟩ := coin_passes hv ok.scale fit (shifts _ c h1 hk fit)
    ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩ rfl rfl v.pool
  let U : Dither := fun i => (x i).val
  refine ⟨E, hE, U, centred ((fun i => (x i - U.modq i) * 16⁻¹) + scale c (modq key.2.2) + (d.sum - p.moved (p.total d))),
    fun n V hR a2 a3 a4 a5 a6 => ?_⟩
  have low : V.low key (n, 0) c = x := by
    rw [low_eq hR, a5, a6, Common.image, modq_centred, modq_zero, app_zero]
    funext i
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply, Pi.zero_apply]
    linear_combination (x i - U.modq i) * sixteen_inv
  have arc : (V.tries (n, 0)).arc = 0 := funext fun i => by rw [hR.arc fit h2 (low ▸ hx i), low, a5]; exact sub_self _
  have ec : chal H key msg V n = c := by rw [chal, arc, hcd]
  refine ⟨ec ▸ hc, ?_, ?_, ?_⟩
  · rw [ec, low]; exact hx
  · rw [ec, Vault.masked, a4]
    show (V.kits (0, 0)).Passes p.k (statistic p.k key.2.1 (V.nonces (1, 0)) c + (V.kits (0, 0)).mask)
    rw [a2, a3]; exact hb
  · rw [sigOf, ec, arc, a6, ← hcd]; exact zero_signs h1 h2 H msg
end Honest
open Honest

theorem signsWhen : SignsWhen := by
  intro p H key N v msg h r5 r13 r hr t ct c σ
  obtain ⟨tail, e, ht⟩ := run_law h H msg
  rw [e, PMF.mem_support_bind_iff] at hr
  obtain ⟨x, hx, hr⟩ := hr
  obtain ⟨e₁, e₂, e₃⟩ := ht _ r hr
  have hR := prepare_rounded h.1 x hx
  rw [← e₁] at hR e₃
  refine ⟨e₂, fun hc hw hb hz he hh => ?_⟩
  have valid : Valid H key.pub.pk msg σ := by
    refine completes H key msg t.arc t.noise t.dither _ _ (low_eq hR c) (fun i => hR.arc (fit_sampleInBall _ hc) h.2.2.2.2.2.1 (hw i)) hz ?_ hh
    have := (cells_le p x.1).2 r5 r13 hR.1
    have := size_add_le (centred (x.1.sum - p.moved (p.total x.1) + 261888)) (scale c (low key.pub.2) - t.noise.2)
    rw [sub_add_eq_add_sub, add_sub_assoc]
    exact this.trans_lt (by omega)
  exact ⟨e₃ ⟨hc, hw, hb, valid⟩, valid⟩

theorem maySign (hv : Verdict) : MaySign := by
  intro p H key N v msg h hw hc
  obtain ⟨tail, e, ht⟩ := run_law h H msg
  obtain ⟨ok, -, -, -, h1, h2, hk⟩ := h
  have ne := crew_nonempty (v := v) ok
  obtain ⟨E, hE, U, y', pass⟩ := good_draw (v := v) hv ok h1 h2 hk (List.replicate #(crew v) 0) hw hc
  obtain ⟨y, hy, a1, a2, a3, -, a5, a6⟩ := prepare_reaches (v := v) (key := key) ok ne hE U y'
  have hR := prepare_ends ok ne (crew_card ok).le y hy
  have := pass 2 y.2 (a1 ▸ hR.1) a2 a3 (congrArg (·.nonce) hR.2) a5 a6
  obtain ⟨r, hr⟩ := (tail y.2).support_nonempty
  obtain ⟨-, e₂, e₃⟩ := ht _ r hr
  exact ⟨r, by rw [e, PMF.mem_support_bind_iff]; exact ⟨y, hy, hr⟩, _, e₃ this, this.2.2.2, e₂⟩

end MoulinCores
