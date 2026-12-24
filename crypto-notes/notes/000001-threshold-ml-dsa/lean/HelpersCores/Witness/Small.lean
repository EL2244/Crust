import HelpersCores.Main
import StagedHelpers.Witness.Games
/-! # The bound can lie below one -/
noncomputable section
namespace HelpersCores.Witness
open Classical Finset Function Common Common.KeyOnly Common.Regularity
open NunatakCores (Profile Parties)
open NunatakCores.Plain (Widths detach wrap prep)
open StagedHelpers.Witness
open scoped BigOperators
variable {p : Profile} {Γ : Parties} {L : Locks} {K : ℕ} [NeZero K]
theorem mlwe_zero (W : World) (χ : PMF Pair) (D : W.Distinguisher (Vec 6 Fq)) (h : ∀ a b, Leaves Not (D a b)) : W.mlwe χ D = 0 := by
  rw [World.mlwe, lwe, pr_leaves _ (leaves_seq _ fun a => leaves_seq _ fun _ => h a _), pr_leaves _ (leaves_seq _ fun a => leaves_seq _ fun _ => h a _), sub_zero]
/-- For each adversary whose output is blank, whatever it calls, the bracket is the term for the matrix and `Q/2^299`. -/
theorem bracket (w : Widths) (H : Bytes → Out) (E : Rho → Mat) (Q P : ℕ) (A : AnyNetwork p Γ L K) (h : ∀ pk, Leaves (·.2.2 = blank) (A pk)) :
    NunatakCores.Plain.bound w H E Q (around w H Q (anyKey w H E Q A)) P = Q * (𝔼 rho, min 1 (7 / 4 * fine (E rho))) + Q / 2 ^ 299 := by
  have h1 (k) : Leaves (·.2 = blank) (anyKey w H E Q A k) :=
    leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_bind (leaves_serve (h _) _ _) fun _ h => h
  have h2 (k) : Leaves (·.2 = blank) (around w H Q (anyKey w H E Q A) k) := leaves_run (h1 k) _ _
  have h3 (k) : Leaves (·.2 = blank) (wrap w H E Q (around w H Q (anyKey w H E Q A)) k) := leaves_run (h2 k) _ _
  have fails (pk : (Rho × Mat) × Vec 6 Fq) (m : Bytes) (F : Prop → Prop) (hF : ∀ v, F v → v) :
      Leaves Not (accepts (World.plain H E).hash 55 (.of pk.1 pk.2) m blank >>= fun v => (pure (F v) : (World.plain H E).Prog Prop)) := by
    erw [accepts_valid H pk (m, blank)]
    exact fun h => not_valid_blank H pk m (hF _ h)
  have d (c k) : (World.plain H E).mlwe w.mask (detach w H E Q (around w H Q (anyKey w H E Q A)) c k) = 0 :=
    mlwe_zero _ _ _ fun a b => leaves_seq _ fun s => leaves_bind (leaves_serve (h2 _) _ _) (by
      rintro ⟨⟨m, _⟩, st⟩ rfl
      exact fails (a, image a.2 s) m _ fun _ h => h.1)
  have t (k) : (World.plain H E).mlwe w.mask ((prep p w).test H E P (wrap w H E Q (around w H Q (anyKey w H E Q A))) k) = 0 :=
    mlwe_zero _ _ _ fun a b => leaves_seq _ fun s => leaves_bind (leaves_serve (h3 _) _ _) (by
      rintro ⟨⟨m, _⟩, st⟩ rfl
      exact fails (a, image a.2 s) m _ fun _ h => h.1)
  have e : (World.plain H E).euf65 true P ((prep p w).toStock H E P (wrap w H E Q (around w H Q (anyKey w H E Q A)))) = 0 := by
    refine pr_leaves _ (leaves_seq _ fun k => leaves_bind (leaves_serve (leaves_run (h3 _) _ _) _ _) ?_)
    rintro ⟨⟨m, _⟩, st⟩ rfl
    exact fails k.1 m _ fun _ h => h.1
  simp only [NunatakCores.Plain.bound, d, t, e]; simp
/-- **The bound can be small.** Under some ExpandA it is below `2^-100` at one key, `2^64` attempts and `2^128` calls, for each adversary whose output is blank. Such an adversary
loses, so this shows consistency alone. -/
theorem small (w : Widths) (H : Bytes → Out) (P : ℕ) (A : AnyNetwork p Γ L 1) (h : ∀ pk, Leaves (·.2.2 = blank) (A pk)) :
    ∃ E, ((1 : ℕ) : ℝ) * NunatakCores.Plain.bound w H E (2 ^ 64) (around w H (2 ^ 64) (anyKey w H E (2 ^ 64) A)) P +
      ((2 ^ 128 : ℕ) : ℝ) * (1 / q ^ 11) < 1 / 2 ^ 100 := by
  obtain ⟨E, hE⟩ := exists_expandA
  refine ⟨E, ?_⟩
  rw [bracket w H E _ P A h]
  have : (2 : ℝ) ^ (-394 : ℝ) ≤ 1 / 2 ^ 200 := by
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℝ) by rw [Real.rpow_neg (by norm_num), one_div]; norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have := hE.trans this
  set x := (𝔼 rho, min 1 (7 / 4 * fine (E rho)))
  have a : (2 : ℝ) ^ 64 / 2 ^ 299 ≤ 1 / 2 ^ 200 := by rw [show (299 : ℕ) = 64 + 235 from rfl, pow_add, div_mul_cancel_left₀ (by positivity)]; norm_num
  push_cast
  have b : (2 : ℝ) ^ 128 * (1 / (q : ℝ) ^ 11) ≤ 1 / 2 ^ 120 := by norm_num [q]
  have c : (2 : ℝ) ^ 64 * x ≤ 2 ^ 64 * (1 / 2 ^ 200) := by gcongr
  norm_num at *; linarith
end HelpersCores.Witness
