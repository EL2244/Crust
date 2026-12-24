import RimeCapped.Levers.Witness.Any.Reads
import RimeCapped.Levers.Witness.Any.Samplers
import RimeCapped.Witness.Wins
/-! # A known hidden piece loses the game -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
open RimeCapped.Any (nearest Tag Masked)
open RimeCapped.Any.Wit (mean_pos)
variable {G : Sharing} {α σ : Type} {D : Draws G} {O : Ora D}

/-- The signature with z = 0 and no hint under the key t = 0. -/
def Ora.blank (O : Ora D) (a : Rho × Mat) (msg : Bytes) : Forgery := (msg, ⟨O.ct (O.mu (.of a 0) msg) 0, 0, fun _ => false⟩)
theorem can_blank {a : Rho × Mat} {msg new b} (c : Can O.rel (forged (Code.hash D) (.of a 0) (O.blank a msg) new) b) :
    b ↔ new (O.mu (.of a 0) msg) (O.mu (.of a 0) msg ++ w1Encode 0) := by
  have z : size (centred (0 : Vec 5 Fq)) < 524288 - 196 := by simp [size, Common.centred]
  rw [(is_forged O _ _ _).eq _ c]
  simp only [Ora.blank, w1At_blank, z, true_and]
theorem reads_blank (a : Rho × Mat) (msg : Bytes) : Reads O (blank D a msg) (O.blank a msg) :=
  (Reads.digest _ _).bind ((Reads.challengeOf _ _).bind (Reads.pure _))
/-- The blank signature is accepted at the input with w₁ = 0. -/
theorem verified_blank {v : View G Forgery} {msg new b} (e : v.out = O.blank v.a msg) (k : v.state.key = some 0)
    (c : Can O.rel (Verified D new v) b) : b ↔ new v (O.mu (.of v.a 0) msg ++ w1Encode 0) := by
  rw [Verified, k, Option.elim, e] at c
  exact can_blank c
theorem can_guess {a : Rho × Mat} {key : Key G} {msg y r}
    (c : Can O.rel ((guess D (key.piece G.C) msg (a, y)).serve (answer D a key) start) r) :
    r = (O.blank a msg, ⟨some 0, none, [], fun _ => .empty, [], []⟩) := by
  obtain ⟨u, d, c'⟩ := can_bind.1 (show Can O.rel (answer D a key (.deal (-image a.2 (nearest (key.piece G.C)))) start >>= fun u =>
    (blank D a msg).serve (answer D a key) u.2) r from c)
  obtain rfl : u = (some (image a.2 (nearest (key.piece G.C))), ⟨some 0, none, [], fun _ => .empty, [], []⟩) := by simpa [answer] using d
  exact (reads_blank a msg).eq _ _ _ _ c'
theorem law_sample (l : PMF σ) (f : σ → Code D α) :
    law (onH (sample l >>= f)) (fun _ => none) = l.bind fun a => law (onH (f a)) fun _ => none := rfl

theorem wins : Wins := fun G D w x msg => by
  have won (O : Ora D) (v : View G Forgery) b (e : v.key.piece G.C = x) (p : v.key.Passes v.checks)
      (c : Can O.rel ((guess D x msg (v.a, v.key.shown, v.checks)).serve (answer D v.a v.key) start) (v.out, v.state))
      (c' : Can O.rel (Verified D (fun v input => v.key.Passes v.checks ∧
        if w = .approval then v.out.1 ∉ v.state.approved else ¬ Released v.state.flags input) v) b) : b := by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (can_guess (e ▸ c))
    exact (verified_blank e₁ (by rw [e₂]) c').2 ⟨p, by simp [e₂, Released]⟩
  rw [tied]
  refine ⟨?_, fun e k => odds_one fun O _ v en b c => won O v b (piece_of_pure e en.1 _) (fun _ _ _ _ => k ..) en.2 c⟩
  rw [odds_eq, Pr]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [watch, law_sample, bind_apply']
  refine le_mean _ fun a _ => ?_
  rw [law_sample, bind_apply']
  refine mean_mono _ fun key _ => ?_
  rw [law_sample, bind_apply']
  refine mean_mono _ fun s _ => ?_
  by_cases h : key.piece G.C = x ∧ key.Passes s
  · refine (ind_le_one _).trans (ge_of_eq ((ENNReal.toReal_eq_one_iff _).1 (pr_one fun O _ b c => ?_)))
    obtain ⟨⟨o, u⟩, c, c'⟩ := can_bind.1 c
    exact won O ⟨a, key, s, o, u⟩ b h.1 h.2 c c'
  · rw [ind_neg h]; exact zero_le
theorem refused : Refused := fun G D ⟨i, hi, S, hS⟩ h w 𝒜 => by
  rw [tied]
  refine odds_zero fun O _ v _ c => ?_
  rw [Verified] at c
  rcases k : v.state.key with _ | t <;> rw [k, Option.elim] at c
  · exact (can_pure.1 c).mp trivial
  · exact h _ _ ((of_eq_true ((is_forged O _ _ _).eq _ c).symm).2.1 i hi S hS)
theorem guess_counted (D : Draws G) (x msg) : Counted D (guess D x msg) 4 1 := fun _ =>
  ⟨⟨zero_le, fun _ => ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
end RimeCapped.Levers.Any.Wit
