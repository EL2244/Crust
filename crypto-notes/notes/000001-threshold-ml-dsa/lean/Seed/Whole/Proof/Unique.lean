import Seed.Whole.Proof.Bounds
/-! # Two openings of one row, layer by layer -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Seed.Session.Whole
open Classical Finset Common Seed.Session.Frame Seed.Session.Real
section Digests
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Dg Y L Sd Cn EK DK Ct : Type} {k : ℕ}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} [Fintype Pr] [Fintype F]
  [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y]
  [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  {N B : ℕ} {ε η γ : ℝ} {real : Bool}
theorem two_digests (hw : w.Ok N B ε η) (h1 : 2 * N < Fintype.card F) (h2 : Fintype.card Dg ≤ Fintype.card (Point p w.τ))
    (h3 : Fintype.card Dg ≤ Fintype.card (Col → F)) (𝒜 : Prog (Real.Call w Dg) (Real.Call.Reply Y) Unit) {q r : ℕ}
    (hq : 𝒜.Calls (fun _ => true) q) (hr : 𝒜.Calls IsRound r) : Real.play Safe real 𝒜 (fun _ z σ => TwoValues z σ) ≤
      (q + Fintype.card Pr * Fintype.card V * N ^ 2) * ε + split (Pr := Pr) N B η q + collide Dg N q r := by
  obtain ⟨c⟩ := exists_code (Dg := Dg) hw h1 h2 h3
  have k := ((Frame.claim (Y := Y) w N B ε η hw).1 (bared Safe) real (sim c 𝒜) q q
    (sim_calls hq fun _ _ _ _ _ _ => rfl) (sim_calls hq fun _ _ _ _ _ _ => rfl)).2.2.1
  refine (play_le hw 𝒜 hq hr _ (fun _ z σ => Frame.OtherValue z σ) fun _ _ _ _ _ _ _ _ _ _ mt ag _ h => ?_).trans
    (add_le_add k le_rfl)
  obtain ⟨t', a, v, y, y', d, ⟨I, J, ks, b1, b2, b3, b4⟩, I', J', ks', c1, c2, c3, c4⟩ := h
  obtain ⟨t, k1, rfl, k2⟩ := mt.fixed t' a
  simp only [Table.opened, (fields_dg ag k2 v).1, (fields_dg ag k2 v).2] at b3 b4 c3 c4
  by_contra n
  obtain ⟨D, hD, e⟩ := not_not.1 fun m => n ⟨t, k1, v, I, J, ks, b1, b2,
    fun j hj => ⟨(b3 j hj).1, fun a ha => mt.asked _ k2 _ ((b3 j hj).2 a ha)⟩, m⟩
  obtain ⟨D', hD', e'⟩ := not_not.1 fun m => n ⟨t, k1, v, I', J', ks', c1, c2,
    fun j hj => ⟨(c3 j hj).1, fun a ha => mt.asked _ k2 _ ((c3 j hj).2 a ha)⟩, m⟩
  obtain rfl : D = D' := Option.some.inj (hD.symm.trans hD')
  exact d ((b4.symm.trans e).trans (c4.symm.trans e').symm)
theorem two_kem {kem : Kem Sd Cn EK DK Ct K} (hw : w.Ok N B ε η) (hγ : Spread kem γ) (h1 : 2 * N < Fintype.card F)
    (h2 : Fintype.card Dg ≤ Fintype.card (Point p w.τ)) (h3 : Fintype.card Dg ≤ Fintype.card (Col → F))
    (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) Unit) {q c : ℕ} (hq : 𝒜.Calls (fun _ => true) q) (hc : 𝒜.Calls isRound c) :
    kPlay real kem 𝒜 (fun _ _ z σ => TwoValues z σ) ≤ (q + Fintype.card Pr * Fintype.card V * N ^ 2) * ε +
      split (Pr := Pr) N B η q + collide Dg N q c + added real kem N q c γ 𝒜 := by
  have z₀ : Real.Draws w Dg Y := Classical.choice inferInstance
  have a := (abs_le.1 (close_refusing (real := real) (fun s => (hw.setup.2.1 s).2.1) hγ 𝒜 q c hq hc
    (fun _ _ z σ => TwoValues z σ) fun _ _ _ _ => Iff.rfl)).2
  have e0 := hw.setup.1
  have e1 := hw.check.1
  refine (sub_le_iff_le_add'.1 a).trans (add_le_add ((Tree.mean_mono fun x => ?_).trans_eq (Tree.mean_const _)) le_rfl)
  split_ifs with e
  · exact (fibre_eq z₀ 𝒜 _).trans_le (two_digests (ok_mended hw e) h1 h2 h3 _
      (lift_calls kem real x z₀ (fun _ => rfl) 𝒜 q hq []) (lift_calls kem real x z₀ (fun u => by cases u <;> rfl) 𝒜 c hc []))
  · unfold split collide
    positivity
end Digests

variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK X O Rn Sg Dp Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg] [Fintype Dp] [Nonempty Dp] [Fintype X] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg)
  (kem : Kem Sd Cn EK DK Ct K)
theorem unique : Unique Y w Dg X Gs Lg sig kem := fun h real 𝒜 q hq => by
  have f := forged_le sig real kem h hq
  have hq' : (2 : ℝ) ^ 64 ≤ q := by exact_mod_cast hq.1
  have one : ∀ H, xPlay (hashing sig H) real kem (withHash H 𝒜) (fun _ _ z σ => TwoValues z σ) ≤ _ := fun H => by
    have q1 : (withHash H 𝒜).Calls (fun _ => true) q := calls_hash hq.2.1 (fun _ _ => rfl) H
    have q2 : (toSigned (withHash H 𝒜)).Calls (fun _ => true) (3 * q) :=
      toSigned_calls 1 3 (fun _ => by simp) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) q1
    have q3 : (unsign (hashing sig H) (toSigned (withHash H 𝒜))).Calls (fun _ => true) (6 * q) := by
      rw [show 6 * q = 2 * (3 * q) by omega]
      exact unsign_calls _ (by simp) (by simp) (by simp) (by simp) q2
    have c1 : (withHash H 𝒜).Calls (· matches .signed (.round ..)) (2 ^ 40) := calls_hash hq.2.2 (fun x a => by
      rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases a) H
    have c2 : (toSigned (withHash H 𝒜)).Calls (· matches .round ..) (2 ^ 40) := by
      rw [← one_mul (2 ^ 40)]
      refine toSigned_calls 0 1 (fun x => by cases x <;> simp) (fun x => by simp) (fun x _ => by simp) (by simp) c1
    have a := (abs_le.1 (expands (hashing sig H) kem _ real (withHash H 𝒜) (fun _ _ z σ => TwoValues z σ) 1 q h.once
      (q1.of_le fun _ _ => rfl))).2
    have b := (abs_le.1 (hcarries sig H real kem (toSigned (withHash H 𝒜)) fun _ _ z σ => TwoValues z σ)).2
    have c := two_kem (real := real) h.ok h.spread (by rw [h.field.1]; norm_num) h.fits.1 h.fits.2 _ q3 (unsign_one c2)
    have t := terms_le real kem h hq.1 (unsign (hashing sig H) (toSigned (withHash H 𝒜)))
      (hforge sig H real kem (toSigned (withHash H 𝒜)))
    have m : ((6 * q : ℕ) + Fintype.card Pr * Fintype.card V * (25 : ℕ) ^ 2) * (1 / 3329 ^ 21) +
        split (Pr := Pr) 25 3268760 (1 / 3329 ^ 36) (6 * q) ≤ checks V Pr q + q / 2 ^ 221 := by
      have : (5 : ℝ) * q * (1 / 3329 ^ 21) + 5 * q * 3268760 * (1 / 3329 ^ 36) ≤ q / 2 ^ 221 := by
        rw [show (5 : ℝ) * q * (1 / 3329 ^ 21) + 5 * q * 3268760 * (1 / 3329 ^ 36) =
          q * (5 * (1 / 3329 ^ 21) + 5 * 3268760 * (1 / 3329 ^ 36)) by ring, div_eq_mul_one_div (q : ℝ)]
        gcongr
        norm_num
      have p0 : (0 : ℝ) ≤ q / 2 ^ 256 := by positivity
      simp only [checks, split]
      push_cast
      linarith
    exact show _ ≤ _ + _ + (1302 * 2 ^ 20 * kem.fails + q / 2 ^ 221 + q ^ 2 / 2 ^ 369 - clash Dp 25 (3 * q) +
      q / 2 ^ 221) from le_trans (by linarith) ((add_le_add t (le_refl ((q : ℝ) / 2 ^ 221))).trans_eq (add_assoc ..))
  have := mean_le one
  have e : (q : ℝ) / 2 ^ 220 = 2 * (q / 2 ^ 221) := by ring
  simp only [play, schemes, hits]
  linarith
end Seed.Session.Whole
