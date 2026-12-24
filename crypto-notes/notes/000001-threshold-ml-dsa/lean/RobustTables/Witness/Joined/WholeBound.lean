import RobustTables.MainJoined
import RobustTables.Witness.Joined.Whole
import RobustTables.Witness.Joined.WholeRecords
import RobustTables.Witness.Whole.Bound

/-! # The bound on batches with joined accounts, in numbers on one instance -/
noncomputable section
namespace RobustTables.Whole.Knit.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra Checks Accounting Claim Quad Affine)
open RobustTables.Witness.Knitted (five_levels)
open Adaptive.Records (Scheme)
open Firm Batch
open Chain.Witness
set_option exponentiation.threshold 1100

/-- **One instance meets all premises with the joined account of a run as the rule, allows this account, and has the bound in numbers,** among 4 holders beside 1 and among 25 beside 8, for
each number `κ` of slots for nonces, each pair of sets, each scheme for claims and each list of bundles. The caps are `2^18` rows, 9 inputs, 5 levels, one dispute and 33 batches. With at
most `128 · 256` bundles a batch, the account on each record of the game is allowed. At the largest counts of `whole_numbers` the bound is the terms for signatures, `2^-92` and the last
term. The terms for signatures and the last term get no figure. That the sources of an account stand under the cap on batches is no part of the claim. -/
theorem met_and_allowed : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
    (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ Γ : Scheme,
      ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C') (J : Y.firm.Joint), Takes κ E X ∧ J.R = R ∧ J.Y.Γ = Γ ∧ J.Y.most = 1 ∧
        (J.Y.cap = 2 ^ 18 ∧ J.Y.wide = 9 ∧ J.Y.deep = 5) ∧ Chain.Tied E J.R X (bits 256) ∧ ∀ θ : Name → List J.Bundle, let K : Y.firm.Knit := ⟨J, Joint.joinedRun θ⟩
        K.Ok C ∧ ((∀ b, (θ b).length ≤ 128 * 256) → AllowsRecords E K X) ∧ ∀ code (N : ℕ) (A : KeyShown → Player E K (Bytes × Sig)) (y : ℝ), N ≤ 2 ^ 65 →
          (∀ w, (A w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 128) (2 ^ 120) (2 ^ 113) (2 ^ 120) (2 ^ 120)) →
          let n := 2 * ((K.Y.most + 2) * 2 ^ 120 + 33 * 2 ^ 120) + 3 * F.most * (2 ^ 113 + 33 * 2 ^ 120)
          let B := Firm.reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => Course.unshown C' (Chain.translate X code (unsworn X 33 (A w)))
          chance X N 33 code (drawn 17 d) A ≤ ∑ j, (K.Y.Γ.scheme Oracle.Val).euf (oracles E K (drawn 17 d)) (Scheme.forger (whole X N 33 code A) j) +
            bits 92 + 1.002 * (2 ^ (0.19 + y / 256) * max (latticeTerm (MoulinTables.forger C C'.1 N B) (2 ^ 128 + 1088 * n) (66 * n)) (bits y)) := by
  intro x hx κ low top
  obtain ⟨p, d, F, Y, R, i, k, e, m, all⟩ := whole_met x hx κ low top
  have hN : p.N ≤ 25 := by
    subst e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  refine ⟨p, d, F, Y, R, i, k, e, m, fun C C' sub Γ => ?_⟩
  obtain ⟨E, X, J, t, fits, tied, ok⟩ := all C C' sub Γ 64
  have ok' := shallow_ok ok fits.caps.2.2.2
  refine ⟨E, X, shallow J, t, fits.run, fits.scheme, fits.most, ⟨fits.caps.1, fits.caps.2.1, rfl⟩, tied, fun θ => ?_⟩
  have okK := (joinedRule p _ _ C _ m.ok ok').1 θ
  refine ⟨okK, fun few => allowsRecords X okK fun b j r len => ?_, fun code N A y hQ calls => ?_⟩
  · have deep : (shallow J).R.deep = 4 := by show J.R.deep = 4; rw [fits.run]; exact m.caps.2
    have cap : (shallow J).Y.cap = 2 ^ 18 := fits.caps.1
    have short : r.said.length ≤ 6 := by dsimp only at len; omega
    have := few b
    exact (Widening.allowed_wider (J := ⟨shallow J, Joint.joinedRun θ⟩) (Knots.allowed_of_room b j θ r m.ok ok' hN short (by omega) fits.caps.2.1.ge
      fun n hn pos => by
        have := five_levels pos (by omega : n < 8 ^ 5)
        rwa [← fits.caps.2.2.2] at this)).1
  have T := whole_numbers (X := X) (shallow J) hN m.sized.most.le fits.most.le m.sized.hash.1.ge t.sizes.1.ge t.sizes.2.1.ge t.sizes.2.2.ge
    (fun c => t.sizes.2.2.ge.trans (tied.joined.fields.2 c)) (show 2 ^ 256 ≤ J.R.least from fits.run ▸ m.least.1.ge) (show 2 ^ 512 ≤ Fintype.card J.R.Dg from fits.run ▸ m.digests.ge) fits.digests.1.ge fits.digests.2.ge
    (N := N) (h := 2 ^ 128) (h' := 2 ^ 128) (h'' := 2 ^ 128) (m := 2 ^ 120) (b' := 2 ^ 113) (a := 2 ^ 120) (g := 2 ^ 120) hQ le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (by rw [m.sized.most]; norm_num)
  have pos (z : ℝ) : 0 ≤ (2 : ℝ) ^ (0.19 + y / 256) * max z (bits y) :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le ((Real.rpow_pos_of_pos two_pos _).le.trans (le_max_right _ _))
  have B := (MainJoined.onJoinedWhole p F Y C C' E ⟨shallow J, Joint.joinedRun θ⟩ X code N 33 _ tied okK d A _ _ _ _ _ _ _ y m.chains.1 m.chains.2 hQ calls).2.1
  exact Whole.Witness.sum_le B T.1 T.2.1 (Batch.Witness.factors_le hN) (pos _)
/-- **The same instance, with the premises and the bound alone.** The printed caps name no block counts, so room for the account does not follow from this form. -/
theorem onJoinedWhole_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
    (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ Γ : Scheme,
      ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C') (J : Y.firm.Joint), Takes κ E X ∧ J.R = R ∧ J.Y.Γ = Γ ∧ J.Y.most = 1 ∧
        (J.Y.cap = 2 ^ 18 ∧ J.Y.wide = 9 ∧ J.Y.deep = 5) ∧ Chain.Tied E J.R X (bits 256) ∧ ∀ θ : Name → List J.Bundle, let K : Y.firm.Knit := ⟨J, Joint.joinedRun θ⟩
        K.Ok C ∧ ∀ code (N : ℕ) (A : KeyShown → Player E K (Bytes × Sig)) (y : ℝ), N ≤ 2 ^ 65 →
          (∀ w, (A w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 128) (2 ^ 120) (2 ^ 113) (2 ^ 120) (2 ^ 120)) →
          let n := 2 * ((K.Y.most + 2) * 2 ^ 120 + 33 * 2 ^ 120) + 3 * F.most * (2 ^ 113 + 33 * 2 ^ 120)
          let B := Firm.reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => Course.unshown C' (Chain.translate X code (unsworn X 33 (A w)))
          chance X N 33 code (drawn 17 d) A ≤ ∑ j, (K.Y.Γ.scheme Oracle.Val).euf (oracles E K (drawn 17 d)) (Scheme.forger (whole X N 33 code A) j) +
            bits 92 + 1.002 * (2 ^ (0.19 + y / 256) * max (latticeTerm (MoulinTables.forger C C'.1 N B) (2 ^ 128 + 1088 * n) (66 * n)) (bits y)) := by
  intro x hx κ low top
  obtain ⟨p, d, F, Y, R, i, k, e, m, all⟩ := met_and_allowed x hx κ low top
  refine ⟨p, d, F, Y, R, i, k, e, m, fun C C' sub Γ => ?_⟩
  obtain ⟨E, X, J, t, run, scheme, most, caps, tied, rest⟩ := all C C' sub Γ
  exact ⟨E, X, J, t, run, scheme, most, caps, tied, fun θ => ⟨(rest θ).1, (rest θ).2.2⟩⟩

end RobustTables.Whole.Knit.Witness
