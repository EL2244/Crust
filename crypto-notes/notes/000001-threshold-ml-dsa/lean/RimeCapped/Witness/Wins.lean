import RimeCapped.Witness.Steps
import Common.Tools.Ring
/-! # A known piece loses the game -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {α σ : Type} {D : Draws ρ} {O : Ora D}

/-- The signature with z = 0 and no hint under the key t = 0. -/
def Ora.blank (O : Ora D) (a : Rho × Mat) (msg : Bytes) : Forgery := (msg, ⟨O.ct (O.mu (.of a 0) msg) 0, 0, fun _ => false⟩)
theorem w1At_blank (a : Rho × Mat) (ct : Bytes) (o : Out) : w1At (.of a 0) ⟨ct, 0, fun _ => false⟩ o = 0 := by
  have : scaleUp (high 0) = 0 := funext fun i => by simp [scaleUp, high_form, modpm]
  rw [w1At_eq]; funext i
  simp [PK.of, this, app_zero, scale_zero, useHint_form, decompose_form, modpm]
theorem can_blank {a : Rho × Mat} {msg new b} (c : Can O.rel (forged (Code.hash D) (.of a 0) (O.blank a msg) new) b) :
    b ↔ new (O.mu (.of a 0) msg) (O.mu (.of a 0) msg ++ w1Encode 0) := by
  have z : size (centred (0 : Vec 5 Fq)) < 524288 - 196 := by simp [size, centred]
  rw [(is_forged O _ _ _).eq _ c]
  simp only [Ora.blank, w1At_blank, z, true_and]
theorem reads_blank {H : (m : Move ρ) → σ → Code D (m.Reply D × σ)} {Rel} {P : Passing O H Rel} (a : Rho × Mat) (msg : Bytes) :
    Reads P (do pure (msg, ⟨(← challengeOf (hash D) (← digest (hash D) (.of a 0) msg) 0).1, 0, fun _ => false⟩) : Lead D Forgery)
      (O.blank a msg) := (Reads.digest _ _).bind ((Reads.challengeOf _ _).bind (Reads.pure _))
/-- Dealing minus the image of the piece makes the key 0. -/
theorem can_deal {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {f : Unit → Lead D α} {r}
    (c : Can O.rel ((discard (call (Move.deal (-image a.2 (whole x)))) >>= f).serve (answer D i a x) start) r) :
    Can O.rel ((f ()).serve (answer D i a x) ⟨some 0, none, [], .empty, [], []⟩) r := by
  obtain ⟨u, d, c'⟩ := can_bind.1 (show Can O.rel (answer D i a x (.deal (-image a.2 (whole x))) start >>= fun u =>
    (f ()).serve (answer D i a x) u.2) r from c)
  obtain rfl : u = (some (image a.2 (whole x)), ⟨some 0, none, [], .empty, [], []⟩) := by simpa [answer] using d
  exact c'
theorem can_guess {i : Fin ρ.T} {a : Rho × Mat} {x msg l r} (c : Can O.rel ((guess D x msg (a, l)).serve (answer D i a x) start) r) :
    r = (O.blank a msg, ⟨some 0, none, [], .empty, [], []⟩) :=
  let k := (reads_blank (P := passing_answer i a x) a msg).eq _ _ (can_deal c)
  Prod.ext k.1 k.2.symm

theorem law_sample (l : PMF σ) (f : σ → Code D α) :
    law (onH (sample l >>= f)) (fun _ => none) = l.bind fun a => law (onH (f a)) fun _ => none := rfl

theorem wins : Wins := fun ρ D i w x msg => by
  have won (O : Ora D) a l log o s b (c : Can O.rel ((guess D x msg (a, l)).serve (logged (answer D i a x)) (start, [])) (o, s, log))
      (c' : Can O.rel (Verified D (fun v input => if w = .approval then v.out.1 ∉ v.state.approved else input ∉ v.state.flagged)
        ⟨a, x, o, s, log⟩) b) : b := by
    cases can_guess (unlog c)
    exact (can_blank (new := fun _ input => if w = .approval then msg ∉ [] else input ∉ []) c').2 (by simp)
  rw [tied]
  refine ⟨?_, fun e k => odds_one (none_notMem_search fun o m => ?_) fun O _ v ⟨l, m, c⟩ b c' => ?_⟩
  · rw [odds_eq, Pr]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [watch, law_sample, bind_apply']
    refine le_mean _ fun a _ => ?_
    rw [law_sample, bind_apply', ← mean_ind]
    refine mean_mono _ fun o _ => ?_
    by_cases h : ∃ l, o = some (x, l)
    · obtain ⟨l, rfl⟩ := h
      refine (ind_le_one _).trans (ge_of_eq ((ENNReal.toReal_eq_one_iff _).1 (pr_one fun O _ b c => ?_)))
      obtain ⟨⟨o, s, log⟩, c, c'⟩ := can_bind.1 c
      exact won O a l log o s b c c'
    · rw [ind_neg h]; exact zero_le
  · rw [e] at m
    exact ⟨x, (PMF.mem_support_pure_iff _ _).1 m, k⟩
  · obtain ⟨a, y, o, s, log⟩ := v
    have m' := mem_search m
    rw [e] at m'
    cases (PMF.mem_support_pure_iff _ _).1 m'
    exact won O a l log o s b c c'
end RimeCapped.Wit
