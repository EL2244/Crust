import Sylvanite.Proof.Math.Quantum.PrfDefs
import Sylvanite.Proof.Math.Protocol.Omu.IdealAlg
/-! Symbols that the server has not revealed cannot be guessed. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
variable {S : Suite} {u : ℕ} {QR : Type}

/-- The symbols asked so far. -/
abbrev Asked (S : Suite) := Log S.SymQ fun _ => S.P.Mu

/-- The symbols `G` with those of key `i` replaced by `F`. -/
noncomputable def withKey (G : Syms S u) (i : Fin u) (F : S.SymQ → S.P.Mu) : Syms S u :=
  Function.update G i fun q => F q

/-- The symbols of key `i` that were asked are those in the server's list. -/
structure Tracks (i : Fin u) (η : Grp S u → S.H.RT) (s : St S u) (ρ : Asked S) : Prop where
  asked : ∀ h a, ρ.get (h, a) ≠ none →
    ∃ t, S.H.toH (η (i, t)) = some h ∧ s.rev.lookup ((i, t), a) ≠ none
  val : ∀ t a v, s.rev.lookup ((i, t), a) = some v →
    ∃ h m, S.H.toH (η (i, t)) = some h ∧ ρ.get (h, a) = some m ∧ v = m

/-- No other tag with a revealed point has the hash of `t`. -/
def Apart (i : Fin u) (η : Grp S u → S.H.RT) (s : St S u) (t : S.H.Tag) : Prop :=
  ∀ t' a, s.rev.lookup ((i, t'), a) ≠ none → S.H.toH (η (i, t)) ≠ none →
    S.H.toH (η (i, t')) = S.H.toH (η (i, t)) → t' = t

variable {i : Fin u} {η : Grp S u → S.H.RT} {s : St S u} {ρ : Asked S} {t : S.H.Tag}

theorem Tracks.fresh (hT : Tracks i η s ρ) (hA : Apart i η s t) {h a}
    (hh : S.H.toH (η (i, t)) = some h) (hn : s.rev.lookup ((i, t), a) = none) :
    ρ.get (h, a) = none := by
  by_contra hc
  obtain ⟨t', h1, h2⟩ := hT.asked h a hc
  cases hA t' a h2 (by simp [hh]) (h1.trans hh.symm)
  exact h2 hn

theorem pr_point {q : S.SymQ} (hq : ρ.get q = none) {φ : (S.SymQ → S.P.Mu) → Prop}
    (h : ∀ F v v', φ (Function.update F q v) →
      φ (Function.update F q v') → v = v') :
    Pr (PMF.uniformOfFintype (S.SymQ → S.P.Mu)) (fun F => φ (ρ.overlay F)) ≤ (S.P.l : ℝ≥0∞)⁻¹ := by
  have := Hidden.Valid.of_unique (M := fun _ : S.SymQ => S.P.Mu) (ρ := ρ.get) (φ := φ) q hq
    fun F _ => h F
  rwa [S.P.card_Mu] at this

/-- An input of H2 is correct and not shown with probability at most `1 / l`. -/
theorem h2_le (G : Syms S u) (hT : Tracks i η s ρ) (hA : Apart i η s t) (r : S.H.R1) (v : S.P.F) :
    Pr (PMF.uniformOfFintype (S.SymQ → S.P.Mu)) (fun F =>
      Correct (withKey G i (ρ.overlay F)) i (η (i, t)) r v ∧
        s.rev.lookup ((i, t), S.H.toX r) ≠ some v) ≤ (S.P.l : ℝ≥0∞)⁻¹ := by
  cases hh : S.H.toH (η (i, t)) with
  | none => exact (pr_eq_zero fun F _ e => by simp [Correct, hh] at e).le.trans zero_le
  | some h =>
    cases hr : s.rev.lookup ((i, t), S.H.toX r) with
    | some v' =>
      refine (pr_eq_zero fun F _ e => ?_).le.trans zero_le
      obtain ⟨h', m, h1, h2, rfl⟩ := hT.val _ _ _ hr
      obtain ⟨⟨-, -, h'', h3, rfl⟩, e⟩ := e
      cases h1.symm.trans h3
      simp [withKey, Log.overlay, h2] at e
    | none =>
      refine pr_point (φ := fun F => Correct (withKey G i F) i (η (i, t)) r v ∧ none ≠ some v)
        (hT.fresh hA hh hr) fun F m m' ⟨⟨_, _, h1, a1, e⟩, _⟩ ⟨⟨_, _, h2, a2, e'⟩, _⟩ => ?_
      cases hh.symm.trans a1; cases hh.symm.trans a2
      simp only [withKey, Function.update_self] at e e'
      exact Subtype.ext (e.symm.trans e')

/-- The check input of a pending session takes a given value with probability at most `1 / l`. -/
theorem hc_le (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) (K : Keys S u)
    (G : Syms S u) (hT : Tracks i η s ρ) {x : Sess S u} (hi : x.i = i) (hA : Apart i η s x.tag)
    (hh : S.H.toH (η (i, x.tag)) = some x.h) (hp : s.Pending x) (c : Q S QR) :
    Pr (PMF.uniformOfFintype (S.SymQ → S.P.Mu))
      (fun F => hcTrue K (withKey G i (ρ.overlay F)) x = c) ≤ (S.P.l : ℝ≥0∞)⁻¹ := by
  subst hi
  obtain ⟨-, j, hj, hz⟩ := hp
  simp only [St.known] at hj
  split_ifs at hj with hμ
  rw [Option.map_eq_none_iff] at hj
  refine pr_point (φ := fun F => hcTrue K (withKey G x.i F) x = c) (hT.fresh hA hh hj)
    fun F v v' e e' => ?_
  set a := x.γ (S.P.chk j) / x.μ (S.P.chk j)
  have hm : ∀ m : S.P.Mu, (m : S.P.F) ≠ 0 := fun m => S.P.ne_zero_of_pow_l m.2
  let z := fun (v : S.P.Mu) (k : Fin S.P.nChk) =>
    symOf (fun b => (Function.update F (x.h, a) v (x.h, b) : S.P.F)) (x.μ (S.P.chk k)) (x.γ (S.P.chk k))
  have e2 : S.P.fold (z v) = S.P.fold (z v') := by
    have := e.trans e'.symm
    simp only [hcTrue, hcIn, withKey, Function.update_self, Sum.inl.injEq, HQ.hc.injEq] at this
    exact this.2.2.2.2
  have up : ∀ k, z v k = z v' k * if decide (x.μ (S.P.chk k) ≠ 0 ∧
      x.γ (S.P.chk k) / x.μ (S.P.chk k) = a) then (v : S.P.F) / v' else 1 := fun k => by
    simp only [z, symOf]
    by_cases h0 : x.μ (S.P.chk k) = 0
    · simp [h0]
    by_cases ha : x.γ (S.P.chk k) / x.μ (S.P.chk k) = a
    · have := hm v'
      simp only [h0, if_false, ha, Function.update_self]; simp [h0]; field_simp
    · simp [h0, ha, Function.update_of_ne]
  have nz : S.P.fold (z v') (S.P.grpOf j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ ?_
    have := hz k (Finset.mem_filter.1 hk).2
    simp only [St.known] at this
    simp only [z, symOf]
    split_ifs at this ⊢ with h0
    · simpa using this
    · exact mul_ne_zero (pow_ne_zero _ h0) (hm _)
  have := congrFun e2 (S.P.grpOf j)
  rw [funext up, S.P.fold_mul, S.P.fold_bits, mul_eq_left₀ nz] at this
  have h2 : ((v : S.P.F) / v') ^ S.P.l = 1 := by rw [div_pow, v.2, v'.2, div_one]
  have h3 := pow_gcd_eq_one.2 ⟨this, h2⟩
  rw [hl _ ?_ ?_, pow_one, div_eq_one_iff_eq (hm v')] at h3
  · exact Subtype.ext h3
  · exact Finset.sum_pos (fun _ _ => by positivity)
      ⟨_, (S.P.mem_bitSet _ j).2 (by simpa [a] using hμ)⟩
  · refine Nat.geomSum_lt le_rfl fun k hk => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
    exact Nat.mod_lt _ S.P.hf

end Sylvanite.Suite.QPrf
