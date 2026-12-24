import Sylvanite.Spec.Math.Privacy.Concrete
import Sylvanite.Proof.Math.Privacy.Instances
import Sylvanite.Proof.Math.Protocol.ConcreteLaws
import Sylvanite.Proof.Math.Nizk.Client
import Sylvanite.Spec.Instance
import Sylvanite.Proof.Math.PkCert.Key
/-!
# Privacy of one attempt and the norm test for the samplers and the client proof of the specification
-/

namespace Sylvanite.Privacy

open scoped ENNReal
open Sample Nizk

variable {P : Params} {C : Sylvanite.Consts P} {pc : Privacy.Consts}

/-- The samplers' error for w, β, r and e₀, in units of 2^(-116). -/
def encUnits (C : Sylvanite.Consts P) : ℕ :=
  P.G * gaussUnits C.ladW (P.m * P.N) + (P.G * (P.e + 1) * cosetUnits C.ladβ (P.m * P.N) +
    (P.G * gaussUnits C.ladR (P.n * P.N) + P.G * gaussUnits C.ladR (P.n * P.N)))

/-- The samplers' error for the two masks, in units of 2^(-116). -/
def maskUnits (C : Sylvanite.Consts P) : ℕ := gaussUnits C.ladY0 C.J0 + gaussUnits C.ladY1 C.J1

theorem Matches.widths (hM : Matches C pc) :
    pc.Widths (width C.ladβ / 2 ^ C.κβ) (width C.ladR) (width C.ladW) (width C.ladY0)
      (width C.ladY1) := by
  have hb := hM.blind.β
  simp only [cosetOk, gaussOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  rw [hM.κ]
  exact pc.widths_of_ladders ⟨hb.1.1.1.1.1, hM.blind.r.lad_ok, hM.blind.w.lad_ok, hM.y0.lad_ok,
    hM.y1.lad_ok⟩ hM.W

theorem shortWhp_concrete (hF : pc.Fits P) (hM : Matches C pc) (N : Proofs P C.hashes) :
    (C.suite N).ShortWhp (1 / 2 ^ 126 + encUnits C / 2 ^ 116) := by
  have := shortWhp_of_fits (S := C.suite N) hF hM.widths (Sylvanite.Consts.samplers N hM.blind)
    (P.ctr_support _)
  simpa only [encUnits, Nat.cast_add, Nat.cast_mul, ENNReal.add_div] using this

theorem viewHides_concrete (hF : pc.Fits P) (hM : Matches C pc) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} (ok : c.Ok) (k : KeyCfg P)
    (h0 : c.J₀ = C.J0) (h1 : c.J₁ = C.J1) :
    (C.suite (proofs C.hashes c k)).ViewHides (ok.sim (H := C.hashes)) pc.Good
      (2 * ((encUnits C + maskUnits C : ℕ) / 2 ^ 116) + pc.err / 2 ^ 108) := by
  obtain ⟨id, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, J0, J1, Jg, reps, pd, a1, a2, a3, a4⟩ := C
  obtain rfl : c.J₀ = J0 := h0
  obtain rfl : c.J₁ = J1 := h1
  set C : Sylvanite.Consts P :=
    ⟨id, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, c.J₀, c.J₁, Jg, reps, pd, a1, a2, a3, a4⟩
  let _ : Algebra (ZMod (C.suite (proofs C.hashes c k)).P.q) K := ‹Algebra (ZMod P.q) K›
  have := viewHides_of_fits (S := C.suite (proofs C.hashes c k))
    (ok.projForm (S := C.suite (proofs C.hashes c k)) (C.suite (proofs C.hashes c k)).Dmask) hF
    ((Fintype.card_fin _).trans hM.J.1) ((Fintype.card_fin _).trans hM.J.2) hM.widths
    (Sylvanite.Consts.samplers _ hM.blind)
    (Sylvanite.Consts.Dmask_close (proofs C.hashes c k) hM.y0 hM.y1 _ fun _ _ _ _ => rfl)
  simp only [encUnits, maskUnits, Nat.cast_add, Nat.cast_mul, ENNReal.add_div] at this ⊢
  exact this

/-- The view distance and the failure probability of the norm test add up to at most 2^(-b). -/
theorem errors_le {b : ℕ}
    (h : (3 * (encUnits C + maskUnits C) + 256 * pc.err + 1) * 2 ^ b ≤ 2 ^ 116) :
    (2 * ((encUnits C + maskUnits C : ℕ) / 2 ^ 116) + pc.err / 2 ^ 108 : ℝ≥0∞) +
      (1 / 2 ^ 126 + encUnits C / 2 ^ 116) ≤ 1 / 2 ^ b := by
  have h1 : (((3 * (encUnits C + maskUnits C) + 256 * pc.err + 1) * 2 ^ b : ℕ) : ℝ) ≤ 2 ^ 116 := by
    exact_mod_cast h
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, ENNReal.toReal_one]
  push_cast at h1 ⊢
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have h3 : (0 : ℝ) ≤ maskUnits C * 2 ^ b := by positivity
  rw [le_div_iff₀ h2]
  linarith

end Sylvanite.Privacy
