import LatticeCommitment.Totals

/-! Closed instances: a process that adapts its second request, and a loop of three padded leaves. -/
open FiniteLaw

namespace LatticeCommitment

/-- The values 10 and -7 first, and then values that depend on one bit of the last answer. -/
def nextPart {T : Type*} (bit : T → Bool) : List T → List ℤ
  | [] => [10, -7]
  | t :: _ => if bit t then [1000, -997] else [5, 4]

/-- The process that follows this rule. -/
noncomputable def replying {T : Type*} (bit : T → Bool) : Process (ℕ × List T) T :=
  .ofRule (nextPart bit) (by rintro (_ | ⟨t, _⟩) <;> simp only [nextPart] <;> (try split_ifs) <;> simp)

/-- With a budget of four commitments it makes both requests and keeps both answers. -/
theorem replying_two {T : Type*} (bit : T → Bool) (answer : List ℤ → PMF T) :
    ((replying bit).run answer 2 (4, [])).map Prod.snd = (answer [10, -7]).bind fun t =>
      (answer (if bit t then [1000, -997] else [5, 4])).map fun t' => [t', t] :=
  Process.ofRule_two _ answer fun t => by simp only [nextPart]; split_ifs <;> simp

theorem replying_net {T : Type*} (bit : T → Bool) (s) : |((replying bit).request s).sum| ≤ 2 ^ 67 := by
  show |(if _ then nextPart bit s.2 else []).sum| ≤ _
  split_ifs
  · rcases s.2 with _ | ⟨t, _⟩ <;> simp only [nextPart] <;> (try split_ifs) <;> simp
  · simp

/-- In the smaller set there are a key, a sampler and conditional laws that meet the hypotheses of hiding_parts and
hiding_simulated, and the three bounds on hiding hold for this process over two rounds. -/
theorem hiding_met : ∃ (Kh : Key q₀ 2 173) (samp : ℤ → PMF (Fin 4 → ℤ)) (κ : ℕ → ℤ → _ → PMF (PartSum (Pos 173))),
    η (7.8 / √2) < 1 ∧ IsSampler 7.8 (1 / 2 ^ 1220) samp ∧
    (∀ u v, IsConditional (netLaw (keyMap Kh) 7.8 u v) (κ u v)) ∧
    (∀ bit, Near (1 / 2 ^ 130) ((replying bit).run (fun vs => partLaw (keyMap Kh) (vs.map samp)) 2 (4, []))
      ((replying bit).run (fun vs => attach (uniformList _ vs.length) (κ vs.length vs.sum)) 2 (4, []))) ∧
    (∀ bit, Near (1 / 2 ^ 130) ((replying bit).run (fun vs => partLaw (keyMap Kh) (vs.map samp)) 2 (4, []))
      ((replying bit).run (fun vs => partLaw (keyMap Kh) ((netAndZeros vs.length vs.sum).map samp)) 2 (4, []))) ∧
    ∀ bit, Near (1 / 2 ^ 130)
      ((replying bit).run (fun vs => (partLaw (keyMap Kh) (vs.map samp)).map Prod.fst) 2 (4, []))
      ((replying bit).run (fun vs => uniformList _ vs.length) 2 (4, [])) := by
  obtain ⟨Kh, hK⟩ : ∃ Kh : Key q₀ 2 173, δ (keyMap Kh) 7.8 ≤ 1 / 2 ^ 133 := by
    by_contra n
    have := δ_smaller
    simp only [prob, not_exists.1 n, not_false_eq_true, if_true, Fintype.expect_const] at this
    norm_num at this
  obtain ⟨samp, hs⟩ := samplers.1
  have hs : IsSampler 7.8 (1 / 2 ^ 1220) samp := fun v hv => ⟨(hs v hv).1, (hs v hv).2.mono τ₀_smaller⟩
  choose κ hκ using fun u v => exists_conditional (netLaw (keyMap Kh) 7.8 u v)
  have h := η_smaller.trans_lt (show _ < (1 : ℝ) by norm_num)
  have hτ : (1 : ℝ) / 2 ^ 1220 ≤ 1 / 2 ^ 140 := by gcongr <;> norm_num
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 1220 := by positivity
  have b : ∀ {T : Type} (bit : T → Bool), (((replying bit).budget (4, []) : ℕ) : ℝ) = 4 := fun _ => Nat.cast_ofNat
  refine ⟨Kh, samp, κ, h, hs, hκ, fun bit => (hiding_parts _ h hs h0 hκ _ 2 _).mono ?_,
    fun bit => (hiding_simulated _ h hs h0 _ (replying_net bit) 2 _).mono ?_,
    fun bit => (hiding_no_show _ samp _ 2 _).mono ?_⟩ <;> rw [b]
  · generalize (1 : ℝ) / 2 ^ 1220 = τ at *; linarith
  · generalize (1 : ℝ) / 2 ^ 1220 = τ at *; linarith
  · have e : 0 ≤ eps2 fun r => keyMap Kh (bits r) := SD_nonneg ..
    have := γ_nonneg 7.8
    unfold δ at hK; linarith

namespace Pads
variable {L C Z R : Type*}

/-- A loop of three leaves with values 10, -7 and 5 closes to 8, for any commitments, pads and randomness. -/
theorem loop_three (link : ZM → Z → L) (com : ZM × L × L → R → C) (s : Fin 3 → ZM) (ζ : Fin 3 → Z) (r : Fin 3 → R) :
    let w (i) : Leaf Z R := ⟨![10, -7, 5] i, s (i - 1), ζ (i - 1), s i, ζ i, r i⟩
    Valid link com 8 (fun i => com ((w i).msg link) (r i)) w ⟨fun i => (w i).msg link, r, Equiv.subRight 1⟩ :=
  (show ∑ i, ![10, -7, 5] i = (8 : ℤ) by decide) ▸
    pads_complete link com (v := ![10, -7, 5]) (by decide) (by decide) (by decide) s ζ r

/-- The hypotheses of pads_balance_binding hold together, for toy links and commitments that show their messages. -/
theorem binding_met (s : Fin 3 → ZM) (ζ : Fin 3 → Z) (r : Fin 3 → R) :
    (∀ (a : ZM) (z : Z) a' z', (a, z) = (a', z') → a = a') ∧
    (∀ (m : ZM × (ZM × Z) × ZM × Z) (u : R) m' u', (m, u) = (m', u') → m = m') ∧
    ∃ (cv : Fin 3 → _) (w : Fin 3 → Leaf Z R) (c : Close 3 (ZM × Z) R), Valid Prod.mk Prod.mk 8 cv w c ∧
      ∀ i, (w i).v = ![10, -7, 5] i ∧ (w i).sOut = s i :=
  ⟨fun _ _ _ _ e => congrArg Prod.fst e, fun _ _ _ _ e => congrArg Prod.fst e, _, _, _, loop_three _ _ s ζ r,
    fun _ => ⟨rfl, rfl⟩⟩
end Pads

#print axioms replying_two
#print axioms hiding_met
#print axioms Pads.loop_three
#print axioms Pads.binding_met
end LatticeCommitment
