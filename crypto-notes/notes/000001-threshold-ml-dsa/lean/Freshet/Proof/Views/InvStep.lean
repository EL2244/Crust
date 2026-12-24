import Freshet.Proof.Views.InvFinalize
/-! # Two locks: the invariant along every run

Each move keeps a good state good while its flag stays down (`good_step`), so the invariant holds along every run of the
flagged host (`inv_keeps`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

theorem leaves_key (a : Rho × Mat) (κ : ℕ) (b : Pair) (κ' : ℕ) (r : ZMod 512) (o : Vec 6 Fq) (s : State St) :
    Leaves (fun y => y.2 = s ∨ ∃ k : Key St, y.2 = withKey κ' k s ∧ s.keys κ' = none ∧ (κ' = κ → k.s = b))
      (stepPre St a κ b (.key κ' r o) s) := by
  simp only [stepPre]
  split_ifs with e
  · subst e; simp only [keyWith]; split_ifs with hc
    · exact leaves_bind_all _ fun co => leaves_pure (Or.inr ⟨_, rfl, hc.2, fun _ => rfl⟩)
    · exact leaves_pure (Or.inl rfl)
  · simp only [step]; split_ifs with hc
    · exact leaves_bind_all _ fun sh => leaves_bind_all _ fun co =>
        leaves_pure (Or.inr ⟨_, rfl, hc.2, fun h => absurd h e⟩)
    · exact leaves_pure (Or.inl rfl)

theorem leaves_table (a : Rho × Mat) (κ : ℕ) (b : Pair) (κ' : ℕ) (g : Fin St.L → ZMod 512) (s : State St) :
    Leaves (fun y => y.2 = s ∨ ∃ ys co, y.2 = withNonces κ' (noncesOf ys g co) s ∧ (s.keys κ').isSome)
      (stepPre St a κ b (.table κ' g) s) := by
  simp only [stepPre, step]; split_ifs with hc
  · exact leaves_bind_all _ fun ys => leaves_bind_all _ fun co => leaves_pure (Or.inr ⟨ys, co, rfl, hc.1⟩)
  · exact leaves_pure (Or.inl rfl)

theorem leaves_entry (a : Rho × Mat) (κ : ℕ) (b : Pair) (i : Fin St.N) (κ' : ℕ) (e : Bytes)
    (ents : ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) (s : State St) :
    Leaves (fun y => y.2 = s ∨ ∃ tab, y.2 = withTab i κ' (tab, ents κ') s ∧ (s.nonces κ' 0).isSome ∧ s.tabs i κ' = none ∧
      Rising (ents κ')) (stepPre St a κ b (.entry i κ' e ents) s) := by
  simp only [stepPre, step]; split_ifs with hc
  · exact leaves_bind_all _ fun tab => leaves_pure (Or.inr ⟨tab, rfl, hc.2.1, hc.2.2.1, hc.2.2.2⟩)
  · exact leaves_pure (Or.inl rfl)

theorem leaves_deal (a : Rho × Mat) (κ : ℕ) (b : Pair) (v : ℕ) (ψ : Fin 4 → Fin (St.N - St.f) → Fin (St.f + 1) → St.F)
    (s : State St) :
    Leaves (fun y => y.2 = s ∨ ∃ P, y.2 = withLock v P s ∧ s.locks v = none) (stepPre St a κ b (.deal v ψ) s) := by
  simp only [stepPre, step]; split_ifs with hc
  · exact leaves_bind_all _ fun φ => leaves_pure (Or.inr ⟨_, rfl, hc⟩)
  · exact leaves_pure (Or.inl rfl)

theorem leaves_same (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (s : State St)
    (hx : (∃ z, x = .hash z) ∨ (∃ z, x = .oracle z)) : Leaves (fun y => y.2 = s) (stepPre St a κ b x s) := by
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact leaves_map _ fun _ => rfl

/-- **A move whose flag stays down keeps a good state good.** -/
theorem good_step (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (s : State St) (T : PTab St)
    (hG : Good a κ b s T) (y : (x.Reply × State St) × PTab St)
    (hy : y ∈ (lawWith (ro Point.law) (step1Pre St a κ b x s) T).support) (hbs : ¬ badStep x s T y.1.2 y.2) :
    Good a κ b y.1.2 y.2 := by
  have hE := ro_extends Point.law _ T y hy
  have lv : ∀ {P : State St → Prop}, Leaves (fun r => P r.2) (stepPre St a κ b x s) → P y.1.2 := fun h =>
    lawWith_leaves (step1Pre_leaves h) T y hy
  cases x with
  | hash z => exact good_same hG (lv (P := fun st => st = s) (leaves_same a κ b _ s (Or.inl ⟨z, rfl⟩))) hE
  | oracle z => exact good_same hG (lv (P := fun st => st = s) (leaves_same a κ b _ s (Or.inr ⟨z, rfl⟩))) hE
  | key κ' r o =>
    rcases lv (P := fun st => st = s ∨ ∃ k : Key St, st = withKey κ' k s ∧ s.keys κ' = none ∧ (κ' = κ → k.s = b))
      (leaves_key a κ b κ' r o s) with h | ⟨k, h, hn, hk⟩
    · exact good_same hG h hE
    · rw [h]; exact (good_withKey hV hG κ' k hn hk).mono hE
  | table κ' g =>
    rcases lv (P := fun st => st = s ∨ ∃ ys co, st = withNonces κ' (noncesOf ys g co) s ∧ (s.keys κ').isSome)
      (leaves_table a κ b κ' g s) with h | ⟨ys, co, h, hk⟩
    · exact good_same hG h hE
    · rw [h]; exact (good_withNonces hV hG κ' ys g co hk).mono hE
  | entry i κ' e ents =>
    rcases lv (P := fun st => st = s ∨ ∃ tab, st = withTab i κ' (tab, ents κ') s ∧ (s.nonces κ' 0).isSome ∧
        s.tabs i κ' = none ∧ Rising (ents κ')) (leaves_entry a κ b i κ' e ents s) with h | ⟨tab, h, hn, ht, hr⟩
    · exact good_same hG h hE
    · rw [h]; exact (good_withTab hV hG i κ' tab (ents κ') hn ht hr).mono hE
  | deal v ψ =>
    rcases lv (P := fun st => st = s ∨ ∃ P, st = withLock v P s ∧ s.locks v = none) (leaves_deal a κ b v ψ s)
      with h | ⟨P, h, hl⟩
    · exact good_same hG h hE
    · rw [h]; exact (good_withLock hV hG v P hl).mono hE
  | notarize i v M => exact good_notarize hV a κ b i v M s T hG y hy hbs
  | finalize i v M φ listed chks => exact good_finalize hV a κ b i v M φ listed chks s T hG y hy hbs

/-- **The invariant holds along every run of the flagged host.** -/
theorem inv_keeps (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (j : J1 St) (hj : Inv a κ b j) :
    ∀ r ∈ (hostPre St a κ b x j).support, Inv a κ b r.2 := by
  intro r hr
  simp only [hostPre, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  rcases hj with hbad | hG
  · exact Or.inl (Or.inl hbad)
  · by_cases hbs : badStep x j.1 j.2.1 y.1.2 y.2
    · exact Or.inl (Or.inr hbs)
    · exact Or.inr (good_step hV a κ b x j.1 j.2.1 hG y hy hbs)
end Freshet.Views
