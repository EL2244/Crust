import Rime.Mldsa87.Proof.CommitmentBox.Rule
import Rime.Mldsa87.Proof.CommitmentBox.TopJump
open Common Rime.Lemmas.Binding Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn]
theorem share_le (O : Opener ρ Cn) (hO : O.Ok) : O.share ≤ 1 := by
  have h : 0 < (1 - O.φ) ^ ρ.K := pow_pos (by linarith [hO.2.1]) _
  have q : 0 ≤ 1 - 1 / (2 : ℝ) ^ ρ.eb := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  simp only [Opener.share]; linarith [div_nonneg q h.le]
theorem sq_of_near {p q x e : ℝ} (hx : 0 ≤ x) (h : Near p q x e) : p ≤ (√(q + e) + x) ^ 2 := by
  rcases le_or_gt 0 p with hp | hp
  · have := pow_le_pow_left₀ (Real.sqrt_nonneg p) h 2
    rwa [Real.sq_sqrt hp] at this
  · exact hp.le.trans (sq_nonneg _)
theorem arith {after X nKl a a' s s' nv nv' u u' η c t err K2 c3 : ℝ} (h : after ≤ X + nKl) (ha : a ≤ a') (hs : s ≤ s')
    (hn : nv ≤ nv') (hu : u ≤ u') (h0 : 0 ≤ η) (h1 : η ≤ 1) (hc : 0 ≤ c) :
    after + (1 - η) * (c * (a + t + err) + η * s + nv + K2) + η * u + c3 ≤
      X + nKl + ((1 - η) * (c * (a' + t + err) + η * s' + nv' + K2) + η * u' + c3) := by
  have k1 : c * (a + t + err) ≤ c * (a' + t + err) := mul_le_mul_of_nonneg_left (by linarith) hc
  have k2 : η * s ≤ η * s' := mul_le_mul_of_nonneg_left hs h0
  have k3 : (1 - η) * (c * (a + t + err) + η * s + nv + K2) ≤ (1 - η) * (c * (a' + t + err) + η * s' + nv' + K2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k4 : η * u ≤ η * u' := mul_le_mul_of_nonneg_left hu h0
  linarith
theorem lost_eq (O : Opener ρ Cn) (B : Caller ρ n) : Tok.lostOne (setup O B) = O.lost := by
  unfold Tok.lostOne Opener.lost
  congr 1
  refine congrArg _ (funext fun d => ?_)
  by_cases h : O.serves d <;> simp [h, setup, Lemmas.Binding.ind, Common.ind, Hop.indB]
theorem jump_of (G : Given) (sounds : Sounds) (before : Before) (rules : Rules) (after : After) (gaps : Gaps) (mixes : Mixes) :
    Jump := by
  intro ρ n Cn _ _ O w B hS hO v g N hv hp hg hm hN h1 h2 r hr
  have hwb : ρ.wb ≤ 32 := hS.2.2.2.2.2.2.2.2.1
  have hη0 : 0 < O.share := hO.2.2
  have hη1 : O.share ≤ 1 := share_le O hO
  have hx : 0 ≤ xT O v g N := add_nonneg (hp 1 (N + 2) 0 _ (far_nonneg O)).1 ((hg 1 (N + 2)).2 _ (far_nonneg O)).1
  have he : 0 ≤ eT O v g N := add_nonneg (hp 1 (N + 2) 0 _ (far_nonneg O)).2.1 ((hg 1 (N + 2)).2 _ (far_nonneg O)).2.1
  have hrate : ∀ j ∈ r.I, 0 ≤ r.rate j ∧ r.rate j ≤ 1 := fun j hj =>
    ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_le_one (by positivity)).2 (by exact_mod_cast hr.2 j hj)⟩
  have T := G.token ρ O.gad w n Dig Cn Dig ℕ (setup O B) (g.mark 1 (N + 2)) (xT O v g N) (eT O v g N) r.err r.I r.rate r.u
    h1 h2 hη0 hη1 hO.1 hO.2.1.le he (fun A => sounds ρ n Cn O w B hS hO A) (fun A _ => rules ρ n Cn O w B hS hO v g N hv hp hg hm hN A)
    hr.1 hrate
  dsimp only at T
  obtain ⟨p, hpa, hnear⟩ := after ρ n Cn O w B hS hO v g N hv hp hg hm hN
  have haft := hpa.trans (add_le_add (sq_of_near hx hnear) le_rfl)
  have hsh : (Tok.hop O.gad w (setup O B)).share = 1 / 2 ^ ρ.wb := by
    have e : (univ.filter (setup O B).pass).card = (univ.filter fun ct : Dig => low ρ.wb ct = true).card := by
      exact congrArg card (Finset.filter_congr fun _ _ => Iff.rfl)
    exact (congrArg (fun c : ℕ => (c : ℝ) / Fintype.card Dig) e).trans (G.share ρ.wb hwb)
  have tU := termU G gaps mixes O w B hS hO
  have tN := termN G gaps mixes O w B hS hO
  have tA := termA G gaps mixes O w B hS hO h1 r hr.2
  have tS : max 0 (-∑ θ, ∑ θ', Tok.gaps w.one.P w.two.P (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ =>
        (Tok.hop O.gad w (setup O B)).testS A false θ θ' κ D)) + max 0 (∑ θ, ∑ θ', Tok.gaps w.one.P w.two.P
        (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (Tok.hop O.gad w (setup O B)).testS A true θ θ' κ D)) ≤ advS O w B := by
    have f := termS G gaps mixes O w B hS hO false
    have t := termS G gaps mixes O w B hS hO true
    have e : advS O w B = n ^ 2 * ρ.m * mlwe w.one.P w.two.P ((toMates n O w false).run B) +
        n ^ 2 * ρ.m * mlwe w.one.P w.two.P ((toMates n O w true).run B) := by
      simp only [advS, Fintype.sum_bool]; ring
    rw [e]
    exact add_le_add (max_le ((abs_nonneg _).trans f) ((neg_le_abs _).trans f)) (max_le ((abs_nonneg _).trans t) ((le_abs_self _).trans t))
  rw [hsh, lost_eq] at T
  have c1 : 0 ≤ 1 / 2 ^ ρ.wb / O.share := div_nonneg (by positivity) hη0.le
  refine (before ρ n Cn O w B hS hO).trans (T.1.trans ?_)
  unfold bound tok
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  clear T hpa hnear hv hp hg hm hN hrate he hx
  have key := arith (t := r.total / 2 ^ 3799) (err := r.err) (K2 := 2 * n * ((2 ^ 10 * n + 1) * xT O v g N ^ 2 + eT O v g N +
    ρ.K * O.lost)) (c3 := (3 * n + 1) / 2 ^ 3799) haft tA tS tN tU hη0.le hη1 c1
  exact key
end Rime.Mldsa87.Tokens
