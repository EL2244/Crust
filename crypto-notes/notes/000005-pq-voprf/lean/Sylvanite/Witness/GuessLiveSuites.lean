import Sylvanite.Spec.Suite
import Meta.Num
import Sylvanite.Witness.GuessLive
import Sylvanite.Witness.LiveSuites
/-! The guessing bound is met in each suite, with no hypothesis on the honest runs. -/
open ENNReal
namespace Sylvanite.Witness.Guess
open Final Final.Model Suites Witness.Live
set_option maxRecDepth 8000

/-- For a uniform password in any dictionary `d` of strings of one length, and up to 2^20 requests
on different candidates, the honest client wins the password game at `g` guesses, one for each
output, with probability at least `(1 - 2^-54) g / |d|`. -/
def Met {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) (n : ℕ) (tagged : Bool) : Prop :=
  ∀ (t : Bytes) (l : List (List Bytes)) (d : Finset Bytes) (hd : d.Nonempty) (len : ℕ),
    (∀ xs ∈ l, Allowed n tagged t xs) → l.length ≤ 2 ^ 20 → (∀ x ∈ d, x.length = len) →
    l.flatten.Nodup → (∀ x ∈ l.flatten, x ∈ d) →
    ((l.length * n : ℕ) : ℝ≥0∞) / d.card * (1 - 1 / 2 ^ 54) ≤
      (sch T).pwAdv (M := rom _ _) (l.length * n) ((l.length * n + 1 : ℕ) / d.card)
        (guesser (sch T) (PMF.uniformOfFinset d hd) t l)

theorem met_of {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {n tagged ε}
    (hL : T.Lens) (hK : T.cKey ≤ 2 ^ 41) (hn : P.nMain = n) (hn' : n ≤ 31) (hε : ε ≤ 1 / 2 ^ 75)
    (he : ∀ {t xs}, Allowed n tagged t xs →
      Pr (out (unif _) (once (sch T) t xs) []) (· = false) ≤ ε) : Met T n tagged := by
  intro t l d hd len ha hl hlen hnd hm
  have := Nat.mul_le_mul hl hn'
  refine guesser_ge T hL hK hε (fun xs h => he (ha xs h)) hd hlen hnd hm (by rw [hn]) ?_ ⟨hl, by omega⟩
  rw [List.length_flatten, List.map_congr_left fun xs h => (ha xs h).2.2.1]
  simp

/-- The one-byte passwords. -/
def oneByte : Finset Bytes := Finset.univ.image fun b : Fin 256 => [BitVec.ofFin b]
theorem oneByte_ne : oneByte.Nonempty := Finset.univ_nonempty.image _
/-- The first `n` one-byte passwords. -/
def firstBytes (n : ℕ) : List Bytes := (List.range n).map fun i => [BitVec.ofNat 8 i]

/-- A closed instance: one request under the empty tag, 256 passwords. -/
theorem Met.one {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {n tagged}
    (h : Met T n tagged) (hn : n ≤ 31) : (n : ℝ≥0∞) / 256 * (1 - 1 / 2 ^ 54) ≤
      (sch T).pwAdv (M := rom _ _) n ((n + 1 : ℕ) / 256)
        (guesser (sch T) (PMF.uniformOfFinset oneByte oneByte_ne) [] [firstBytes n]) := by
  have c : oneByte.card = 256 := by
    rw [oneByte, Finset.card_image_of_injective _ fun a b e => by simpa using e]; simp
  have := h [] [firstBytes n] oneByte oneByte_ne 1
    (by simp [Allowed, firstBytes]) (by simp) (by simp [oneByte])
    (by simpa using (show ∀ n ≤ 31, (firstBytes n).Nodup by decide +kernel) n hn)
    (by simp only [firstBytes, oneByte, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.mem_map, Finset.mem_image]
        rintro _ ⟨i, -, rfl⟩
        exact ⟨(BitVec.ofNat 8 i).toFin, Finset.mem_univ _, rfl⟩)
  simpa [c] using this

private theorem small {a b c : ℕ} (ha : 200 ≤ a) (hb : 76 ≤ b) (hc : 121 ≤ c) :
    (1 / 2 ^ a + 1 / 2 ^ b + (0 + 128 : ℕ) * (2 ^ c : ℝ≥0∞)⁻¹ + (2 ^ 42 : ℕ) ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 : ℝ≥0∞)
      ≤ 1 / 2 ^ 75 := by
  refine le_trans (b := (1 : ℝ≥0∞) / 2 ^ 200 + 1 / 2 ^ 76 + (0 + 128 : ℕ) * (2 ^ 121 : ℝ≥0∞)⁻¹
    + (2 ^ 42 : ℕ) ^ 2 / 2 ^ 200 + 1 / 2 ^ 200) (by gcongr <;> norm_num) ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num

protected theorem _root_.Sylvanite.SuiteId.met (s : SuiteId) : Met s.setting s.P.nMain s.tagged :=
  met_of _ s.lens (by cases s <;> decide +kernel) rfl (by cases s <;> decide)
    (small (by cases s <;> decide) (by cases s <;> decide) (by cases s <;> decide)) s.once

end Sylvanite.Witness.Guess
