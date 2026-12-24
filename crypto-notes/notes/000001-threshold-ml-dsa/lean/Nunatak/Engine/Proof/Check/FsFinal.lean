import Nunatak.Engine.Proof.Check.FsBasic
/-! # Fiat-Shamir: a false statement that the verifiers accept leaves the table bad

After the verifiers' eighteen calls the table holds the second verifier's chain of level 5. If the first verifier's last
coin call is another call, two last points agree: a collision. Otherwise the two verifiers read the same coins, and along the
chain of a false statement some coin left a doomed state, or the test fails. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common
open scoped ENNReal

section Final
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

/-- Six digests as a sequence, the first after the sixth. -/
def gN (gs : Fin 6 → Dg) : ℕ → Dg := fun i => if h : i < 6 then gs ⟨i, h⟩ else gs 0

/-- Five points as a sequence, then zeros. -/
def zN (p : Fin 5 → E) : ℕ → E := fun i => if h : i < 5 then p ⟨i, h⟩ else 0

/-- Five levels as a sequence, then zeros. -/
def mN (ms : Fin 5 → ℕ → E) : ℕ → ℕ → E := fun i => if h : i < 5 then ms ⟨i, h⟩ else fun _ => 0

theorem zN_fin (p : Fin 5 → E) : (fun i : Fin 5 => zN p i) = p := funext fun i => by simp [zN, i.isLt]
theorem mN_fin (ms : Fin 5 → ℕ → E) : (fun i : Fin 5 => mN ms i) = ms := funext fun i => by simp [mN, i.isLt]

/-- What the coin calls of `fsCoins` leave in the table. -/
theorem fsCoins_table (nd : ℕ → E) (nr : ℕ) (gs : Fin 6 → Dg) (T : Tab (FsAns X E Dg nr))
    (q : ((Fin nr → E) × (Fin 5 → E)) × Tab (FsAns X E Dg nr))
    (hq : q ∈ (lawWith (ro (fsLaw nr nd)) (fsCoins nr gs) T).support) :
    ∀ (R : Tab (FsAns X E Dg nr)), (∀ z v, q.2 z = some v → R z = some v) →
      (∃ z, coinAt R (gsOf (gN gs) 0) [] = some (q.1.1, z)) ∧
      ∀ k, 1 ≤ k → k ≤ 5 → ∃ w', coinAt R (gsOf (gN gs) k) (csOf (weights q.1.1 0) (zN q.1.2) k) =
        some (w', zN q.1.2 (k - 1)) := by
  intro R hR
  simp only [fsCoins] at hq
  obtain ⟨a₀, e₀, hq⟩ := mem_call_bind _ hq
  obtain ⟨a₁, e₁, hq⟩ := mem_call_bind _ hq
  obtain ⟨a₂, e₂, hq⟩ := mem_call_bind _ hq
  obtain ⟨a₃, e₃, hq⟩ := mem_call_bind _ hq
  obtain ⟨a₄, e₄, hq⟩ := mem_call_bind _ hq
  obtain ⟨a₅, e₅, hq⟩ := mem_call_bind _ hq
  rw [mem_lawWith_pure] at hq
  subst hq
  refine ⟨⟨a₀.2, hR _ _ e₀⟩, fun k h1 h5 => ?_⟩
  interval_cases k
  · exact ⟨a₁.1, hR _ _ e₁⟩
  · exact ⟨a₂.1, hR _ _ e₂⟩
  · exact ⟨a₃.1, hR _ _ e₃⟩
  · exact ⟨a₄.1, hR _ _ e₄⟩
  · exact ⟨a₅.1, hR _ _ e₅⟩

theorem inT_mono {nr : ℕ} {T : Tab (FsAns X E Dg nr)} {ℓ ℓ' : ℕ} (h : ℓ' ≤ ℓ) {x : X} {ms : ℕ → ℕ → E} {g : ℕ → Dg}
    {w : Fin nr → E} {zs : ℕ → E} (hc : InT nr T ℓ x ms g w zs) : InT nr T ℓ' x ms g w zs :=
  ⟨hc.1, fun i hi => hc.2.1 i (by omega), hc.2.2.1, fun k h1 hk => hc.2.2.2 k h1 (by omega)⟩

end Final

section Final2
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

/-- Two runs of `fsCoins` on the same digests whose calls stand in one table read the same coins. -/
theorem coins_eq {nr : ℕ} {R : Tab (FsAns X E Dg nr)} {g : ℕ → Dg} {c c' : (Fin nr → E) × (Fin 5 → E)}
    (h : (∃ z, coinAt R (gsOf g 0) [] = some (c.1, z)) ∧
      ∀ k, 1 ≤ k → k ≤ 5 → ∃ w', coinAt R (gsOf g k) (csOf (weights c.1 0) (zN c.2) k) = some (w', zN c.2 (k - 1)))
    (h' : (∃ z, coinAt R (gsOf g 0) [] = some (c'.1, z)) ∧
      ∀ k, 1 ≤ k → k ≤ 5 → ∃ w', coinAt R (gsOf g k) (csOf (weights c'.1 0) (zN c'.2) k) = some (w', zN c'.2 (k - 1))) :
    c = c' := by
  obtain ⟨⟨z, e⟩, hk⟩ := h
  obtain ⟨⟨z', e'⟩, hk'⟩ := h'
  have hw : c.1 = c'.1 := by rw [e] at e'; simp only [Option.some.injEq, Prod.mk.injEq] at e'; exact e'.1
  have hz : ∀ k, k < 5 → zN c.2 k = zN c'.2 k := by
    intro k hk5
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨w₁, e₁⟩ := hk (k + 1) (by omega) (by omega)
      obtain ⟨w₂, e₂⟩ := hk' (k + 1) (by omega) (by omega)
      have hcs : csOf (weights c.1 0) (zN c.2) (k + 1) = csOf (weights c'.1 0) (zN c'.2) (k + 1) := by
        simp only [csOf, hw, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        congr 1
        refine List.map_congr_left fun i hi => ?_
        simp only [List.mem_range] at hi
        exact ih i (by omega) (by omega)
      rw [hcs, e₂] at e₁
      simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_sub_cancel] at e₁
      exact e₁.2.symm
  refine Prod.ext hw (funext fun i => ?_)
  have := hz i i.isLt
  simpa [zN, i.isLt] using this

/-- The verifiers' part leaves the table bad if they accept a false statement. -/
theorem check_bad (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (x : X) (ms : Fin 5 → ℕ → E)
    (gs₁ : Fin 6 → Dg) (T₀ : Tab (FsAns X E Dg pr.length)) (q : Prop × Tab (FsAns X E Dg pr.length))
    (hq : q ∈ (lawWith (ro (fsLaw pr.length nd)) (fsCheck φ nd pr inst x ms gs₁) T₀).support) (hacc : q.1)
    (hf : ¬ Holds pr (inst x).u (inst x).v (inst x).l₁ (inst x).l₂) : Bad φ nd pr inst q.2 := by
  simp only [fsCheck] at hq
  obtain ⟨g₀, e₀, hq⟩ := mem_call_bind _ hq
  obtain ⟨g₁, e₁, hq⟩ := mem_call_bind _ hq
  obtain ⟨g₂, e₂, hq⟩ := mem_call_bind _ hq
  obtain ⟨g₃, e₃, hq⟩ := mem_call_bind _ hq
  obtain ⟨g₄, e₄, hq⟩ := mem_call_bind _ hq
  obtain ⟨g₅, e₅, hq⟩ := mem_call_bind _ hq
  rw [mem_lawWith_seq] at hq
  obtain ⟨q₂, hq₂, hq⟩ := hq
  rw [mem_lawWith_seq] at hq
  obtain ⟨q₁, hq₁, hq⟩ := hq
  rw [mem_lawWith_pure] at hq
  have hkeep : ∀ z v, q₂.2 z = some v → q.2 z = some v := fun z v hv => by
    rw [hq]; exact ro_keeps _ _ hv q₁ hq₁
  have hc₂ := fsCoins_table nd pr.length (![g₀, g₁, g₂, g₃, g₄, g₅] : Fin 6 → Dg) _ q₂ hq₂ q.2 hkeep
  have hc₁ := fsCoins_table nd pr.length gs₁ _ q₁ hq₁ q.2 (fun z v hv => by rw [hq]; exact hv)
  rw [hq] at hacc
  obtain ⟨hgs, -, htest⟩ := hacc
  rw [hgs] at hc₁
  have hc := coins_eq hc₁ hc₂
  rw [hc] at htest
  set w := q₂.1.1
  set p := q₂.1.2
  have hin : InT pr.length q.2 5 x (mN ms) (gN (![g₀, g₁, g₂, g₃, g₄, g₅] : Fin 6 → Dg)) w (zN p) := by
    refine ⟨e₀, fun i hi => ?_, hc₂.1, hc₂.2⟩
    interval_cases i
    · exact e₁
    · exact e₂
    · exact e₃
    · exact e₄
    · exact e₅
  set D : ℕ → Prop := fun j => Doomed φ nd pr (inst x).u (inst x).v (inst x).l₁ (inst x).l₂ (weights w) (inst x).st₁
    (inst x).pv (fun i => mN ms i) (fun i => zN p i) j with hD
  have h5 : ¬ D 5 := by
    simp only [hD, Doomed, mN_fin, zN_fin, not_not]
    exact htest
  right
  by_cases h0 : D 0
  · obtain ⟨j, hj, hdj, hdj1⟩ : ∃ j < 5, D j ∧ ¬ D (j + 1) := by
      by_contra hno
      push_neg at hno
      have : ∀ j, j ≤ 5 → D j := fun j hj => by
        induction j with
        | zero => exact h0
        | succ j ih => exact hno j (by omega) (ih (by omega))
      exact h5 (this 5 le_rfl)
    exact ⟨j + 1, by omega, x, mN ms, _, w, zN p, inT_mono (by omega) hin, hf, Or.inr hdj, hdj1⟩
  · exact ⟨0, by omega, x, mN ms, _, w, zN p, inT_mono (by omega) hin, hf, Or.inl rfl, h0⟩

/-- A run of the game that the prover wins leaves the table bad. -/
theorem game_bad (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E)
    (P : Prog (FsCall X E Dg) (FsAns X E Dg pr.length) (X × (Fin 5 → ℕ → E) × (Fin 6 → Dg)))
    (T₀ : Tab (FsAns X E Dg pr.length)) (r : Prop × Tab (FsAns X E Dg pr.length))
    (hr : r ∈ (lawWith (ro (fsLaw pr.length nd)) (fsGame φ nd pr inst P) T₀).support) (hwin : r.1) :
    Bad φ nd pr inst r.2 := by
  simp only [fsGame] at hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨o, -, hr⟩ := hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨q, hq, hr⟩ := hr
  rw [mem_lawWith_pure] at hr
  subst hr
  exact check_bad φ nd pr inst _ _ _ _ q hq hwin.1 hwin.2

end Final2
end Nunatak.Engine.Check
