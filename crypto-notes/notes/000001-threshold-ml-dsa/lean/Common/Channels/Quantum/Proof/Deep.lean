import Common.Channels.Quantum.Proof.Chain
import Common.Channels.Quantum.Proof.PassLayer
/-! # The step on fingerprints at bounded depth -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Common.Threshold Common.Hop Common.Hop.Rule

/-- The box of a second part that is a function of the first, for a caller that resists the game in root form. -/
theorem factors_near {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ p, Fintype (Z p)] [∀ p, Nonempty (Z p)]
    (s : X → P) (B : Caller fun x : X => Y × Z (s x)) {M : ℕ} {x e : ℝ} (le : M ≤ Fintype.card Y)
    (h : SmallRange.Resists (Frame.mark fun _ => true) (framed B) 1 0 M x e) :
    Near ((factoring Y Z s false).chance B) ((factoring Y Z s true).chance B) x e := by
  have rule' := h X P Y Z s (relayOf (sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id) ()) le
    (fits_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id B fun _ => rfl)
  have rule := run_relayOf (sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id) () B ▸ rule'
  have same (c : Bool) : (factoring Y Z s c).chance B =
      SmallRange.chance s c ((sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id).run B ()) := by
    cases c
    · exact ((fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1).trans (congrArg (fun p => (lazy _ p _ true).toReal)
        ((play_route call B _ (by simp)).trans (served_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id B
          fun c => call (R := fun x => Y × Z (s x)) c.point).symm))
    · exact ((fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1).trans (congrArg (fun p => (lazy _ p _ true).toReal)
        ((play_route (SmallRange.factored s) B _ (by simp)).trans (served_sending (RG := fun c : Probe X => Y × Z (s c.point))
          Probe.ask id B fun c => SmallRange.factored s c.point).symm))
  rw [same, same]; exact rule.2
/-- The rule passes through a layer. -/
theorem resists_layer {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {o o' c} {L : Layer I R α I' R' α'} {A n₀} (s₀ : L.σ)
    (h : L.Profile o o' c) (u : L.Own o (onBelow o') A n₀) {k n M x e}
    (r : SmallRange.Resists (Frame.mark o) (framed A) (c k) (n + k * n₀) M x e) :
    SmallRange.Resists (Frame.mark o') (framed (L.run A)) k n M x e := fun X P Y Z _ _ _ _ s W l f => by
  rw [show W.run (framed (L.run A)) = ((Pass.relay L s₀).comp W).run (framed A) by rw [run_comp, Pass.run_relay]]
  exact r X P Y Z s _ l (Pass.fits_layer s₀ h u W f)
theorem near_two {w y z u X X' E T : ℝ} (h : Near w y X E) (h' : Near y z X' 0) (hz : z ≤ u + T) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (e0 : 0 ≤ E) (x0 : 0 ≤ X') : Near w u (X + X') (T + E) := by
  unfold Near at *
  rw [add_zero] at h'
  have a : √z ≤ √(u + (T + E)) := Real.sqrt_le_sqrt (by linarith)
  have b : √(y + E) ≤ √(u + (T + E)) + X' := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := Real.sq_sqrt (show 0 ≤ u + (T + E) by linarith)
    have := pow_le_pow_left₀ (Real.sqrt_nonneg y) h' 2
    nlinarith [Real.sq_sqrt y0, Real.sq_sqrt z0, Real.sqrt_nonneg z]
  linarith
theorem deep_of_ends (ends : Ends) : Deep := by
  intro τ _ O α RO ρ P Γ M ν C win 𝒜 n q d h b v₀ hc hb E D
  obtain ⟨l, r⟩ := ends τ O α RO ρ P Γ M ν C win 𝒜.shadow _ n b v₀ ((meets _ _ _ _ quantumMove).2 𝒜 q d h hc)
    ⟨by convert hb.steps using 3 with w x, hb.acts⟩
  obtain ⟨⟨-, -, -, -, fr, -⟩, -, -, ⟨-, -, -, depth⟩, -⟩ := _root_.Quantum.allClaims
  obtain ⟨e, caps⟩ := fr _ _ _ _ 𝒜 quantumMove 1 q d h
  have rule := depth _ _ _ _ 1 q d h (caps hc) 1 (gameCalls ρ n b) (Fintype.card Γ.Fp) Fintype.card_pos
  rw [e] at rule
  obtain ⟨s₀⟩ := chan_nonempty (m := meetsF (Γ := Γ)) M C win ν .init n
  have near : Near (chanF M C win ν false n 𝒜.shadow) (chanF M C win ν true n 𝒜.shadow) (deepRoot Γ n q d h b) 0 :=
    factors_near stem _ le_rfl (resists_layer s₀ (chan_profile M C win ν _ n meetsF_once)
      (chan_own M C win ν _ n meetsF_costs hb.acts _) (by simpa [deepRoot] using rule))
  have := near_two l near r ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by simp only [Gains.quantum]; positivity)
    (by unfold deepRoot; positivity)
  simpa only [root, Gains.quantum, Nat.cast_one, one_mul, mul_one_div] using this
set_option exponentiation.threshold 600 in
theorem deepFigure_holds : DeepFigure := by
  intro τ _ ρ Γ n q d h b hT hR hF hN hb hn hd hq hh
  have calls : (gameCalls ρ n b : ℝ) ≤ 2 ^ 73 := by
    have : gameCalls ρ n b ≤ 2 ^ 64 * 512 := Nat.mul_le_mul hn (by omega)
    exact_mod_cast this.trans_eq (by norm_num)
  have depth : (d : ℝ) * q ≤ 2 ^ 224 := by exact_mod_cast (Nat.mul_le_mul hd hq).trans_eq (by norm_num)
  have q1 : (q : ℝ) ≤ 2 ^ 160 := by exact_mod_cast hq
  have h1 : (h : ℝ) ≤ 2 ^ 110 := by exact_mod_cast hh
  have tags : (n : ℝ) * ρ.N ≤ 2 ^ 72 := by exact_mod_cast (Nat.mul_le_mul hn hN).trans_eq (by norm_num)
  simp only [root, deepRoot, Gains.quantum, hT, hR, hF, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
  generalize gameCalls ρ n b = c at calls ⊢
  refine ⟨?_, le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 72 / 2 ^ 256 + (2 ^ 73 + 2 ^ 110) / 2 ^ 512) (by norm_num)⟩
  have hide : √((d : ℝ) * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 144 :=
    Real.sqrt_le_iff.2 ⟨by positivity, le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 224 * (1 / 2 ^ 512)) (by norm_num)⟩
  have layers : √((d : ℝ) * q) ≤ 2 ^ 112 := Real.sqrt_le_iff.2 ⟨by positivity, depth.trans (by norm_num)⟩
  have range : √(3 * (2 * (q : ℝ) + (c + h)) / 2 ^ 512) ≤ 5 / 2 ^ 177 :=
    Real.sqrt_le_iff.2 ⟨by positivity, le_trans (by gcongr : _ ≤ 3 * (2 * (2 : ℝ) ^ 160 + (2 ^ 73 + 2 ^ 110)) / 2 ^ 512) (by norm_num)⟩
  have := Real.pi_pos
  refine (add_le_add (mul_le_mul_of_nonneg_left hide zero_le_two) (?_ : _ ≤ 2 * 3.15 * (5 / 2 ^ 177) * (2 * 2 ^ 112 + (2 ^ 73 + 2 ^ 110) : ℝ))).trans
    (by norm_num)
  gcongr
  exact Real.pi_lt_d2.le
theorem deepLinear_holds : DeepLinear := fun L R x e R0 x0 hx e0 he h => by
  have a : √(R + e) ≤ √R + 1 / 2 ^ 91 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : e ≤ (1 / 2 ^ 91) ^ 2 := he.trans (by norm_num)
    nlinarith [Real.sq_sqrt R0, Real.sqrt_nonneg R]
  have b : L ≤ (√(R + e) + x) ^ 2 := (show L ≤ √L ^ 2 from by
    rcases le_total 0 L with p | p
    exacts [(Real.sq_sqrt p).ge, p.trans (sq_nonneg _)]).trans (pow_le_pow_left₀ (Real.sqrt_nonneg L) h 2)
  have c : √(R + e) * x ≤ (√R + 1 / 2 ^ 91) * (1 / 2 ^ 58) := mul_le_mul a hx x0 (by positivity)
  have s := Real.sq_sqrt (add_nonneg R0 e0)
  have t : x ^ 2 ≤ (1 / 2 ^ 58) ^ 2 := pow_le_pow_left₀ x0 hx 2
  have u : (1 / 2 ^ 183 + 2 * (1 / 2 ^ 91 * (1 / 2 ^ 58)) + (1 / 2 ^ 58) ^ 2 : ℝ) ≤ 1 / 2 ^ 115 := by norm_num
  have w : √R / 2 ^ 57 = 2 * (√R * (1 / 2 ^ 58)) := by ring
  nlinarith
end Common.Channels.Quantum
