import LowerBounds.Rounds.Proof.Salt
import LowerBounds.Rounds.Witness.Remarks
/-! # A free salt: a witness and a control

In both toys a session echoes the hash value at its point. In the witness the factor picks the point among `G` public
commitments, and the salt enters nothing else. In the control the point names the salt, as when the challenge reads the
whole request. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (M W Y : Type) {R G : ℕ}

/-- The factor picks one of `G` public commitments. -/
def salted (R : ℕ) (pts : Fin G → W) : Salted Unit Unit M W Y Y (W × Y) R G where
  view _ := ()
  fmt _ := ⟨id, fun c z => if z.2 = c then some z.1 else none⟩
  session _ _ _ g row := some (row (pts g), pts g, row (pts g))

/-- The point names the salt. -/
def stamped (G : ℕ) (pts : Fin R → W) : Salted Unit Unit M W Y Y (W × Y) R G where
  view _ := ()
  fmt _ := ⟨id, fun c z => if z.2 = c then some z.1 else none⟩
  session _ _ s _ row := some (row (pts s), pts s, row (pts s))

variable [Fintype W] [Fintype Y] [Inhabited Y]

/-- **Witness.** A factor of 190 bits with a free salt falls under $2^{192}$ calls. -/
theorem salted_falls [Fintype M] (hY : Fintype.card Y = ballSize 49) (hG : G ≤ 2 ^ 190) (pts : Fin G → W) (g₀ : Fin G) :
    let m := requests 1 1 1 (ballSize 49)
    let m' := targets 1 1 1 (ballSize 49)
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    ∃ Λ : Lister ((salted M W Y G pts).ground g₀) 1 1,
      ((0 : ℕ) + G + m + m' : ℝ) < 2 ^ 192 * success Λ (plainOn fun _ => pts g₀) μ μ' := by
  intro m m' μ μ' hinj
  obtain ⟨Λ, -, h⟩ := free_salt65_proof _ _ M _ _ _ _ G 0 (salted M W Y G pts) g₀
    (fun _ => pts g₀) 1 μ μ' hinj
    (fun _ => near_balanced _ Y hY _) (Nat.zero_le _) (by norm_num)
    (fun ν s => by
      rw [pr_eq]
      exact le_avg fun x => (ind_pos ⟨(pts g₀, x.2 (pts g₀)), rfl, by simp [salted]⟩).ge)
    (by
      have : (G : ℝ) ≤ 2 ^ 190 := by exact_mod_cast hG
      rw [div_one]; exact this.trans (by norm_num))
  exact ⟨Λ, h⟩

/-- **Control.** If the point names the salt, a session ends at the listed point with chance at most `1 / G`, however many
salts are tried. -/
theorem stamped_control [Fintype M] (pts : Fin R → W) (hp : Injective pts) (g₀ : Fin G) (s₀ : Fin R) (ν : M) :
    ends (singleLister (stamped M W Y G pts) g₀ fun _ => pts s₀) (plainOn fun _ => pts s₀) ν ≤ 1 / G := by
  have : Nonempty (Fin G) := ⟨g₀⟩
  have one : avg (fun F : M → Fin R → Fin G => ind (g₀ = F ν s₀)) = 1 / (G : ℝ) := by
    rw [avg_eval ν fun f : Fin R → Fin G => ind (g₀ = f s₀), avg_eval s₀ fun g : Fin G => ind (g₀ = g)]
    simpa using avg_single g₀ fun _ : Fin G => (1 : ℝ)
  rw [ends, pr_eq, avg_prod, avg_prod, ← one]
  refine avg_le fun _ => avg_mono fun F => avg_le fun row => ind_mono ?_
  rintro ⟨w, ⟨z, ho, hc⟩, -, hw⟩
  have hw' : w = pts s₀ := by simpa [singleLister, single, Tree.run] using congrArg Prod.fst (List.mem_singleton.1 hw)
  obtain ⟨s, hs, hz⟩ := Option.bind_eq_some_iff.1 ho
  have e : z = (pts s, row (pts s)) := by
    simp only [stamped, Option.some.injEq, Prod.mk.injEq] at hz; exact hz.2.symm
  have hsw : pts s = w := by
    simp only [Salted.ground, stamped, e] at hc
    split_ifs at hc
    exact Option.some.inj hc
  rw [grind_run] at hs
  have := Fin.eq_true_of_find?_eq_some hs
  rw [hp (hsw.trans hw')] at this
  exact (of_decide_eq_true this).symm

end LowerBounds.Rounds.Witness
