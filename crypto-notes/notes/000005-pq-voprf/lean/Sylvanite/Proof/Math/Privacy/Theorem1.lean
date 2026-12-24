import Sylvanite.Proof.Math.Privacy.Bounds
/-!
# One Blind attempt hides the client's points
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Matrix Params Math.Projection

variable {S : Suite} {X : S.cl.Sim} {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J']
  [DecidableEq J'] (F : ProjForm S X J J')

/-- The factor 1 + k / x by which a slot's decrypted value differs from γ. -/
noncomputable def gain (k : S.P.F) (xs : S.P.Slot → Option S.P.F) (j : S.P.Slot) : S.P.F :=
  1 + k * S.muOf xs 1 j

theorem add_muOf (k : S.P.F) (xs : S.P.Slot → Option S.P.F) (g : S.P.Slot → S.P.F) (j) :
    g j + k * S.muOf xs g j = gain k xs j * g j := by
  unfold gain Suite.muOf; split <;> simp; ring

theorem gain_ne_zero {k : S.P.F} {xs : S.P.Slot → Option S.P.F}
    (hx : ∀ j x, xs j = some x → x ≠ 0 ∧ k + x ≠ 0) (j) : gain k xs j ≠ 0 := by
  unfold gain Suite.muOf; split
  · rename_i x e
    obtain ⟨h1, h2⟩ := hx j x e
    intro h0; apply h2
    have : k + x = x * (1 + k * (1 / x)) := by field_simp; ring
    rw [this]; simpa using .inr (by simpa using h0)
  · simp

theorem gain_bijective {k : S.P.F} {xs : S.P.Slot → Option S.P.F}
    (hx : ∀ j x, xs j = some x → x ≠ 0 ∧ k + x ≠ 0) :
    Function.Bijective fun g : S.P.Slot → S.P.F => g + fun j => k * S.muOf xs g j := by
  have : (fun g : S.P.Slot → S.P.F => g + fun j => k * S.muOf xs g j) =
      Pi.map fun j a => gain k xs j * a := by
    funext g j; exact add_muOf k xs g j
  rw [this]
  exact Function.Bijective.piMap fun j => mulLeft_bijective₀ _ (gain_ne_zero hx j)

open Classical in
/-- The server's view, computed from the shifted noise, the challenge and the integer
projections. -/
noncomputable def render (ck : S.ClientKey) (tag : S.H.Tag) (h : Fin S.P.e → S.P.F)
    (s : Seen (Noise S.P) X.Chal J J') : Option (S.View X) :=
  if ∃ j, S.P.slots s.v.1 j = 0 then none else
  some (ctN ck.K s.v, s.ρ, F.φ ⟨ck.kid, tag, h, ctN ck.K s.v⟩ ck.K s.ρ
    (fun j => (s.z j : ZMod S.P.q)) (fun j => (s.z' j : ZMod S.P.q)), S.P.slots s.v.1)

/-- The abstract attempt that models Blind. -/
noncomputable def model (sβ sr sw sy sy' : ℝ) (ctr : PMF (Idx S.P S.P.Col → ℝ)) (K : S.P.FullKey)
    (w : S.P.PkWit) (h : Fin S.P.e → S.P.F) (xs : S.P.Slot → Option S.P.F) :
    PMF (Seen (Noise S.P) X.Chal J J') :=
  (attempt (tagged h) (coordN S.P) (widthN S.P sr sw) sβ sy sy' ctr
    ((slotsHom S.P).comp (AddMonoidHom.fst _ _)) X.Dchal (S.muOf xs)).map
  (seen F.R F.R' (shiftN w h) ((coeffs S.P _).toAddMonoidHom.comp (xiB w h))
    ((coeffs S.P _).toAddMonoidHom.comp (whB w h)) (fun v => coeffs S.P _ (xiN K v))
    fun v => coeffs S.P _ (whN K v))

theorem view_close_model {sβ sr sw sy sy' : ℝ} {ctr} {εw εβ εr εy : ℝ≥0∞}
    (hS : Samplers S sβ sr sw ctr εw εβ εr)
    (hm : Close εy (S.Dmask.map F.y) (idealMask J J' sy sy'))
    (hβ : 0 < sβ) (hr : 0 < sr) (hw : 0 < sw) {ck : S.ClientKey} (tag) {h} {w : S.P.PkWit}
    (hE : w.Encrypts ck.K) {xs}
    (hx : ∀ j x, xs j = some x → x ≠ 0 ∧ S.P.tagKey w.key h + x ≠ 0)
    {z : S.Enc → S.P.Slot → S.P.F}
    (hz : ∀ c x, c.β = blocks h x → S.P.slots x.1 = S.muOf xs (S.P.slots c.w) →
      z c = S.P.slots (c.w + (shiftN w h x).1)) :
    Close (εw + (εβ + (εr + εr)) + εy) (S.view X ck tag h xs z)
      ((model F sβ sr sw sy sy' ctr ck.K w h xs).map (render F ck tag h)) := by
  classical
  refine ((encCoins_close hS hβ h xs).bind_same _).trans ?_
  have h2 : ∀ i, 0 < Sum.elim (fun _ : Idx S.P (Fin S.P.n) => sr)
      (fun _ : Idx S.P (Fin S.P.n) => sr) i := by rintro (i | i) <;> simpa
  simp only [model, attempt, coins, coordN, widthN, idealCoins,
    gaussOn_prod _ _ (fun _ : Idx S.P (Fin S.P.m) => hw) h2,
    gaussOn_prod _ _ (fun _ : Idx S.P (Fin S.P.n) => hr) (fun _ : Idx S.P (Fin S.P.n) => hr)]
  simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_fst, slotsHom, AddMonoidHom.mk'_apply]
  rw [PMF.bind_comm ctr]
  refine Close.bind_left fun w₀ _ => ?_
  simp only [PMF.bind_comm _ ((tagged h).gauss sβ _ _)]
  have key : ∀ δ, ∀ x ∈ ((tagged h).gauss sβ δ (S.muOf xs (S.P.slots w₀))).support,
      S.P.slots x.1 = S.muOf xs (S.P.slots w₀) ∧
      ((∃ j, S.P.slots (w₀ + (shiftN w h x).1) j = 0) ↔ ∃ j, S.P.slots w₀ j = 0) := by
    intro δ x hxs
    have e : S.P.slots x.1 = _ := (tagged h).π_of_mem_support hβ δ hxs
    refine ⟨e, exists_congr fun j => ?_⟩
    rw [slots_add', slots_shiftN, e, Pi.add_apply, add_muOf, mul_eq_zero,
      or_iff_right (gain_ne_zero hx j)]
  split_ifs with h0
  · rw [PMF.pure_bind, ← PMF.bind_const ctr (PMF.pure none)]
    refine Close.bind_left fun δ _ => ?_
    rw [← PMF.bind_const ((tagged h).gauss sβ δ (S.muOf xs (S.P.slots w₀))) (PMF.pure none)]
    refine Close.bind_left fun x hxs => Close.of_eq ?_
    have := (key δ x hxs).2.2 h0
    simp [render, seen, this]
  · simp only [PMF.bind_bind, PMF.pure_bind]
    refine Close.bind_left fun δ _ => Close.bind_left fun x hxs => Close.bind_left fun r _ =>
      Close.bind_left fun e₀ _ => ?_
    have h1 := mt (key δ x hxs).2.1 h0
    have := hm.bind_same fun y => X.Dchal.map fun ρ => render F ck tag h
      (seen F.R F.R' (shiftN w h) ((coeffs S.P _).toAddMonoidHom.comp (xiB w h))
        ((coeffs S.P _).toAddMonoidHom.comp (whB w h)) (fun v => coeffs S.P _ (xiN ck.K v))
        (fun v => coeffs S.P _ (whN ck.K v)) ⟨(w₀, r, e₀), x, y.1, y.2, ρ⟩)
    simp only [idealMask, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind] at this
    convert this using 6 with m ρ
    have e1 := encrypt_eq h hE (w₀, r, e₀) x
    have e2 := xiQ_eq h hE (w₀, r, e₀) x
    have e3 := whQ_eq h hE (w₀, r, e₀) x
    simp only [witOf] at e1 e2 e3
    simp only [render, seen, Prod.fst_add, F.proj, Suite.Enc.ct, Suite.Enc.wit, e1, e2,
      e3, projQ_cast, hz ⟨w₀, blocks h x, r, e₀, m⟩ x rfl (key δ x hxs).1]
    exact (if_neg h1).symm

/-- The error of the privacy of one attempt: samplers (twice), smoothing, and the two projection tails. -/
noncomputable def thm1Err (P : Params) (J J' k k' : ℕ) (η s2 F2 u2 s2' F2' u2' : ℝ)
    (εs : ℝ≥0∞) : ℝ≥0∞ :=
  2 * εs + (ENNReal.ofReal (4 * (P.G * ((P.e + 1) * P.m * P.N)) * eps1 η) +
    (ENNReal.ofReal (binTail J k F2 s2 u2) + ENNReal.ofReal (binTail J' k' F2' s2' u2')))

/-- **Privacy of one attempt.** For every key with a witness that meets the bounds, every tag value and all
slot points x with x ≠ 0 and k + x ≠ 0, the view of one attempt is close to the view of an attempt
that uses no points at all. -/
theorem viewHides {sβ sr sw sy sy' η : ℝ} {ctr} {εw εβ εr εy : ℝ≥0∞}
    (hS : Samplers S sβ sr sw ctr εw εβ εr)
    (hm : Close εy (S.Dmask.map F.y) (idealMask J J' sy sy'))
    (hβ : 0 < sβ) (hr : 0 < sr) (hw : 0 < sw) (hy : 0 < sy) (hy' : 0 < sy')
    (hη : 0 < η) (hε : eps1 η ≤ 1) (hd : Even S.P.d)
    {τ2 : ℝ} (hτ : ∀ ω hω, ‖Neg.emb ω hω S.P.tz‖ ^ 2 ≤ τ2)
    {Good : S.P.PkWit → Prop} {a₁ a₂ Φ₁ Φ₂ : ℝ} (hG : ∀ w, Good w → KeyBounds w a₁ a₂ Φ₁ Φ₂)
    {u2 u2' : ℝ} (hu : 0 < u2) (hu' : 0 < u2')
    (budget : 1 / sβ ^ 2 + (a₁ / sr ^ 2 + a₂ / sw ^ 2) + u2 / sy ^ 2 + u2' / sy' ^ 2 ≤ 1 / η ^ 2)
    (k k' : ℕ) :
    S.ViewHides X Good (thm1Err S.P (Fintype.card J) (Fintype.card J') k k' η
      (a₁ + (1 + S.P.L ^ 2) * τ2 + S.P.e * (1 + S.P.d / 2 * S.P.Fh2))
      (S.P.G * S.P.N * (Φ₁ + (S.P.e + 1) * S.P.m * (1 + S.P.L ^ 2) * Neg.nsq S.P.t +
        S.P.e * S.P.m * (1 + S.P.Fh2))) u2
      a₂ (S.P.G * S.P.N * Φ₂) u2' (εw + (εβ + (εr + εr)) + εy)) := by
  intro ck tag h w xs hE hw' hh hx
  have hk := hG w hw'
  have h0 : ∀ j x, (fun _ => none : S.P.Slot → Option S.P.F) j = some x →
      x ≠ 0 ∧ S.P.tagKey w.key h + x ≠ 0 := fun _ _ e => by simp at e
  have c1 := view_close_model F hS hm hβ hr hw tag hE hx
    (z := fun c => S.P.slots fun γ => c.w γ + w.K *ᵥ c.β γ) fun c x e _ => by rw [e]; rfl
  have c3 := view_close_model F hS hm hβ hr hw tag hE h0 (z := fun c => S.P.slots c.w)
    fun c x _ e => by
      rw [slots_add', slots_shiftN, e]; funext j; simp [Suite.muOf]
  have c2 := (attempt_close (C := tagged h) (coord := coordN S.P) (s := widthN S.P sr sw)
    (ctr := ctr) (γ := (slotsHom S.P).comp (AddMonoidHom.fst _ _)) F.bin F.law F.law'
    (by rintro (i | i | i) <;> simp [widthN, *]) hβ hy hy' hη hε
    (fun v => coeffs S.P _ (xiN ck.K v)) (fun v => coeffs S.P _ (whN ck.K v))
    (noise_budget h hk) (bounded_xiB h hk hd hτ hh) (bounded_whB h hk) hu hu' budget
    (κ := fun μ j => S.P.tagKey w.key h * μ j) (slots_shiftN h) (gain_bijective hx)
    (gain_bijective h0) k k').map (render F ck tag h)
  refine ((c1.trans c2).trans c3.symm).mono (le_of_eq ?_)
  simp only [thm1Err, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end Sylvanite.Privacy
