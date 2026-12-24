import GyreHelped.Engine.Proof.Carry.Key.Defs
import GyreHelped.Engine.Proof.Carry.Step.Held
import GyreHelped.Engine.Proof.Check.Bind
/-! # The phases of key generation's plan

After the dealing and the take of the forms, key generation runs batch 1; once batch 1 passes with a result, the rest reads, in
order, the coin's list, the coin, an echo, the list of the test of form, the sealed lists of `ρ` and `t`, and then batch 2. Any
other input stops the plan (`rest_cases`). So a sealed list stands only after the test's list or after `ρ`'s sealed list, and opens
its values at degree `h` (`keySkel_sealed`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField}

section Nodes
variable {κ : ℕ} {S α β : Type}
theorem run_list_inv {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} {i : Input κ} {R : List (Input κ)}
    (h : (Plan.list v k).run (i :: R) ≠ .stop) : ∃ ps, i = .listed ps ∧ (Plan.list v k).run (i :: R) = (k ps).run R := by
  cases i <;> try exact absurd (run_stop R) h
  rename_i ps
  by_cases hl : ps.length = v.length
  · exact ⟨ps, rfl, by rw [Shape.run_cons]; simp only [Plan.after, if_pos hl]⟩
  · exact absurd (by rw [Shape.run_cons]; simp only [Plan.after, if_neg hl]; exact run_stop R) h
theorem run_sealed_inv {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} {i : Input κ} {R : List (Input κ)}
    (h : (Plan.sealed v k).run (i :: R) ≠ .stop) : ∃ ps, i = .sealed ps ∧ (Plan.sealed v k).run (i :: R) = (k ps).run R := by
  cases i <;> try exact absurd (run_stop R) h
  rename_i ps
  by_cases hl : ps.length = v.length
  · exact ⟨ps, rfl, by rw [Shape.run_cons]; simp only [Plan.after, if_pos hl]⟩
  · exact absurd (by rw [Shape.run_cons]; simp only [Plan.after, if_neg hl]; exact run_stop R) h
theorem run_coin_inv {t : Tag} {k : Ext Fq → Plan κ S α} {i : Input κ} {R : List (Input κ)}
    (h : (Plan.coin t k).run (i :: R) ≠ .stop) : ∃ c, i = .coin c ∧ (Plan.coin t k).run (i :: R) = (k c).run R := by
  cases i <;> try exact absurd (run_stop R) h
  exact ⟨_, rfl, rfl⟩
theorem run_echo_inv {k : Plan κ S α} {i : Input κ} {R : List (Input κ)}
    (h : (Plan.echo k).run (i :: R) ≠ .stop) : i = .echoed ∧ (Plan.echo k).run (i :: R) = k.run R := by
  cases i <;> try exact absurd (run_stop R) h
  exact ⟨rfl, rfl⟩
/-- A bound plan has passed the first plan at a prefix of its inputs, or runs as the first plan, which has not passed. -/
theorem bind_run_cases (c : Plan κ S α) (k : α → Plan κ S β) (U : List (Input κ)) :
    (∃ U₁ U₂ a, U = U₁ ++ U₂ ∧ c.run U₁ = .pass a ∧ (c.bind k).run U = (k a).run U₂) ∨
      ((c.bind k).run U = (c.run U).bind k ∧ ∀ a, c.run U ≠ .pass a) := by
  by_cases h : ∃ U₁ a, U₁ <+: U ∧ c.run U₁ = .pass a
  · obtain ⟨U₁, a, ⟨U₂, rfl⟩, ha⟩ := h
    exact Or.inl ⟨U₁, U₂, a, rfl, ha, Plan.run_bind_pass k c U₁ U₂ a ha⟩
  · push_neg at h
    exact Or.inr ⟨Plan.run_bind k c U fun V₀ e a hV => h V₀ a ((List.prefix_append _ _).trans hV), fun a => h U a List.prefix_rfl⟩
theorem bind_eq_sealed {c : Plan κ S α} {k : α → Plan κ S β} (hc : ∀ a, c ≠ .pass a) {v : List (S × ℕ)}
    {k' : List Fq[X] → Plan κ S β} (h : c.bind k = .sealed v k') : ∃ k₀, c = .sealed v k₀ := by
  cases c <;> simp only [Plan.bind, reduceCtorEq, Plan.sealed.injEq] at h
  · exact ⟨_, by rw [h.1]⟩
  · exact absurd rfl (hc _)
/-- A batch followed by a last echo and its end never stands at a sealed list. -/
theorem batch_bind_not_sealed [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ)
    (τ τ' : ℕ → S) (c : Circ g.κ S α) (f : α → β) (U : List (Input g.κ)) (v : List (S × ℕ))
    (k : List Fq[X] → Plan g.κ S β) : ((batch g pub n nC τ τ' c).bind fun x => .echo (.pass (f x))).run U ≠ .sealed v k := by
  intro h
  rcases bind_run_cases (batch g pub n nC τ τ' c) (fun x => .echo (.pass (f x))) U with ⟨U₁, U₂, a, -, -, e⟩ | ⟨e, hp⟩
  · rw [e] at h
    rcases U₂ with _ | ⟨i, U₂⟩
    · cases h
    · have hs : (Plan.echo (.pass (f a)) : Plan g.κ S β).run (i :: U₂) ≠ .stop := by rw [h]; simp
      rw [(run_echo_inv hs).2] at h
      rcases U₂ with _ | ⟨i', U₂⟩
      · cases h
      · have : (Plan.pass (f a) : Plan g.κ S β).run (i' :: U₂) = .stop := by
          rw [Shape.run_cons]; cases i' <;> exact run_stop U₂
        rw [this] at h; cases h
  · rw [e] at h
    obtain ⟨k₀, hk⟩ := bind_eq_sealed hp h
    exact Shape.batch_not_sealed g pub n nC τ τ' c hk
end Nodes

section Rest
variable {S : Type} [AddCommGroup S] [Module Fq S] {sl : Key.Slots L} {N M h : ℕ} {levels : List ℕ} {expandA : Rho → Mat}
  {pub : (Fin 1 → Fq) →ₗ[Fq] S} {F : Key.Forms S N M L.ℓ sl.d} {τ₂ τ₂' : ℕ → S} {o : Key.Out1 S}
/-- **The inputs that the rest of key generation reads** before it stops, and where it stands at a sealed list. -/
theorem rest_cases {R : List (Input 1)} (hR : (Key.rest sl N M h levels expandA pub F τ₂ τ₂' (some o)).run R ≠ .stop) :
    (R = [] ∨ (∃ pc, R = [.listed pc]) ∨ (∃ pc δ, R = [.listed pc, .coin δ]) ∨ (∃ pc δ, R = [.listed pc, .coin δ, .echoed]) ∨
      (∃ pc δ pf pr pt U, R = .listed pc :: .coin δ :: .echoed :: .listed pf :: .sealed pr :: .sealed pt :: U)) ∧
      (∀ v k, (Key.rest sl N M h levels expandA pub F τ₂ τ₂' (some o)).run R ≠ .sealed v k) ∨
    (∃ pc δ pf, R = [.listed pc, .coin δ, .echoed, .listed pf] ∧ ∃ k,
      (Key.rest sl N M h levels expandA pub F τ₂ τ₂' (some o)).run R = .sealed ((List.ofFn o.rho).map (·, h)) k) ∨
    ∃ pc δ pf pr, R = [.listed pc, .coin δ, .echoed, .listed pf, .sealed pr] ∧ ∃ k,
      (Key.rest sl N M h levels expandA pub F τ₂ τ₂' (some o)).run R =
        .sealed ((List.ofFn (Gyre.Circuit.matAct (expandA (Key.rhoOf (Key.atZero 32 pr))) o.s1 + o.s2)).map (·, h)) k := by
  unfold Key.rest Key.formPlan at hR ⊢
  dsimp only at hR ⊢
  rcases R with _ | ⟨i, R⟩
  · exact Or.inl ⟨Or.inl rfl, fun v k e => by cases e⟩
  obtain ⟨pc, rfl, e₁⟩ := run_list_inv hR
  rw [e₁] at hR ⊢
  rcases R with _ | ⟨i, R⟩
  · exact Or.inl ⟨Or.inr (Or.inl ⟨pc, rfl⟩), fun v k e => by cases e⟩
  obtain ⟨δ, rfl, e₂⟩ := run_coin_inv hR
  rw [e₂] at hR ⊢
  rcases R with _ | ⟨i, R⟩
  · exact Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨pc, δ, rfl⟩)), fun v k e => by cases e⟩
  obtain ⟨rfl, e₃⟩ := run_echo_inv hR
  rw [e₃] at hR ⊢
  rcases R with _ | ⟨i, R⟩
  · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, δ, rfl⟩))), fun v k e => by cases e⟩
  obtain ⟨pf, rfl, e₄⟩ := run_list_inv hR
  rw [e₄] at hR ⊢
  split_ifs at hR ⊢ with hf
  swap
  · exact absurd (run_stop R) hR
  rcases R with _ | ⟨i, R⟩
  · exact Or.inr (Or.inl ⟨pc, δ, pf, rfl, _, rfl⟩)
  obtain ⟨pr, rfl, e₅⟩ := run_sealed_inv hR
  rw [e₅] at hR ⊢
  split_ifs at hR ⊢ with hb
  swap
  · exact absurd (run_stop R) hR
  rcases R with _ | ⟨i, R⟩
  · exact Or.inr (Or.inr ⟨pc, δ, pf, pr, rfl, _, rfl⟩)
  obtain ⟨pt, rfl, e₆⟩ := run_sealed_inv hR
  rw [e₆]
  exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, δ, pf, pr, pt, R, rfl⟩))),
    fun v k => batch_bind_not_sealed (Key.geo M h) pub _ _ _ _ _ _ R v k⟩
end Rest

section Skeleton
variable (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The rest of key generation with no values. -/
def restSkel (p : Setup) : Option (Key.Out1 PUnit) → Plan 1 PUnit (Key.Held PUnit p.N L.ℓ sl.d) :=
  Key.rest sl p.N p.M p.h p.levels expandA 0 ⟨0, 0, 0, 0⟩ 0 0
theorem keySkel_run_two (U : List (Input 1)) :
    (keySkel expandA sl p).run (.dealt :: .taken :: U) = ((batch1Skel p).bind (restSkel expandA sl p)).run U := rfl
/-- After batch 1's passing inputs, key generation runs the rest. -/
theorem keySkel_run_rest {U : List (Input 1)} {o : Option (Key.Out1 PUnit)} (h : (batch1Skel p).run U = .pass o)
    (R : List (Input 1)) : (keySkel expandA sl p).run (.dealt :: .taken :: (U ++ R)) = (restSkel expandA sl p o).run R := by
  rw [keySkel_run_two, Plan.run_bind_pass _ _ U R o h]
/-- A view on which key generation has not stopped is empty, the dealing, or begins with the dealing and the take. -/
theorem keySkel_head {W : List (Input 1)} (h : (keySkel expandA sl p).run W ≠ .stop) :
    W = [] ∨ W = [.dealt] ∨ ∃ U, W = .dealt :: .taken :: U := by
  unfold keySkel Key.plan at h
  rcases W with _ | ⟨i, W⟩
  · exact Or.inl rfl
  cases i <;> try exact absurd (run_stop W) h
  rcases W with _ | ⟨i, W⟩
  · exact Or.inr (Or.inl rfl)
  cases i <;> try exact absurd (run_stop W) h
  exact Or.inr (Or.inr ⟨W, rfl⟩)
/-- **Where key generation stands at a sealed list**: after batch 1's last echo, the coin's list, the coin, the echo and the test's
list (for `ρ`, 32 values), or after `ρ`'s sealed list too (for `t`, 1,536 values); each value opens at degree `h`. -/
theorem keySkel_sealed {V : List (Input 1)} {v : List (PUnit × ℕ)} {k : List Fq[X] → Plan 1 PUnit (Key.Held PUnit p.N L.ℓ sl.d)}
    (h : (keySkel expandA sl p).run V = .sealed v k) :
    (∀ x ∈ v, x.2 = p.h) ∧ ∃ U₁ o pc δ pf, (batch1Skel p).run (U₁ ++ [.echoed]) = .pass (some o) ∧
      ((V = .dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf]) ∧ v.length = 32) ∨
        ∃ pr, V = .dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf, .sealed pr]) ∧
          v.length = 6 * 256) := by
  have hs : (keySkel expandA sl p).run V ≠ .stop := by rw [h]; simp
  rcases keySkel_head expandA sl hs with rfl | rfl | ⟨U, rfl⟩
  · cases h
  · cases h
  rw [keySkel_run_two] at h hs
  rcases bind_run_cases (batch1Skel p) (restSkel expandA sl p) U with ⟨U₁, R, a, rfl, ha, e⟩ | ⟨e, hp⟩
  swap
  · rw [e] at h
    obtain ⟨k₀, hk⟩ := bind_eq_sealed hp h
    exact absurd hk (Shape.batch_not_sealed (Key.geo p.M p.h) _ _ _ _ _ _)
  rw [e] at h hs
  obtain ⟨U₀, rfl, -⟩ := Shape.batch_pass_echo (Key.geo p.M p.h) _ _ _ _ _ _ ha
  cases a with
  | none => exact absurd (run_stop R) hs
  | some o =>
    rcases rest_cases hs with ⟨-, hn⟩ | ⟨pc, δ, pf, rfl, k', hk⟩ | ⟨pc, δ, pf, pr, rfl, k', hk⟩
    · exact absurd h (hn v k)
    · have ev := (Plan.sealed.inj (h.symm.trans hk)).1
      refine ⟨fun x hx => ?_, U₀, o, pc, δ, pf, ha, Or.inl ⟨by simp, by rw [ev, List.length_map, List.length_ofFn]⟩⟩
      rw [ev] at hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      rfl
    · have ev := (Plan.sealed.inj (h.symm.trans hk)).1
      refine ⟨fun x hx => ?_, U₀, o, pc, δ, pf, ha, Or.inr ⟨pr, by simp, by rw [ev, List.length_map, List.length_ofFn]⟩⟩
      rw [ev] at hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      rfl
end Skeleton
end GyreHelped.Engine
