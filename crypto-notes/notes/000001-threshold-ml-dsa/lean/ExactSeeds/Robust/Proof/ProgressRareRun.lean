import ExactSeeds.Robust.Proof.ProgressRareOdds
import ExactSeeds.Robust.Proof.TopCallsFront
import ExactSeeds.Robust.Proof.AccountsCalls
/-! Progress: along a whole game the table stays calm, but for the cost of its calls and offers. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Rare
open Classical Finset Function Common Engine Setup
open RobustTools (Checks)
open Shares (Rg)
open scoped ENNReal
variable {X : Setup} {μ known : X.G.Streams} {Q : ℕ} {α : Type}

theorem priced : Priced (fun _ => true) 1 (X.Γ.N + 1) (X.G.depth + 2) (holders X μ) where
  rules y x := Prog.Calls.map (by
    rw [Acc.memory_eq]
    exact via_quiet (fun z => z.elim) _)
  sends _ _ _ _ _ := trivial
  commits _ _ _ _ _ := .ite (code_calls (k := 1) (fun _ => .call_one _) (commitTo_calls _ _ _ _ _)).map trivial
  reveals _ _ _ _ := trivial
  passes _ _ _ _ := ((code_calls (k := 1) (fun _ => .call_one _) (test_calls ..)).mono (by rw [Fintype.card_fin, one_mul])).map
  proves _ _ _ S _ c := Prog.Calls.map (.ite ((talk_calls (k := 1) S (fun _ _ _ => .call_one _) (fun _ => by exact trivial) _ _ _).mono
    (by have := c.2.1; omega)) trivial)
  answers _ _ _ _ _ := trivial
theorem ask_calls (q : X.G.Ask X.ρ) (s : Real X) : (real X μ (.inr q) s).Calls (fun _ => true) (X.Γ.N + X.G.depth + 4) := by
  refine (front_price (k := fun _ => 1) (b := 1) (d := 1) (·.elim) (fun _ => .call_one _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ => by exact trivial) priced _ s).mono ?_
  cases q <;> simp only [price] <;> omega
theorem note_drawn {q : X.G.Ask X.ρ} (n : ∀ y, q ≠ .offer y) (L : Trace X) (y) : (L.note q y).drawn = L.drawn := by
  unfold Trace.note
  split <;> first | rfl | exact (n _ rfl).elim
/-- A first part that spoils the table with chance at most `ε`, and a second part. -/
theorem bind_le {β : Type} {p : Prog X.G.Hash Hash.Ans β} {f : β → Prog X.G.Hash Hash.Ans α} {T : X.Tb} {A : β × X.Tb → Prop}
    {B : α × X.Tb → Prop} {ε b : ℝ≥0∞} (h₁ : mean (lawWith (ro X.G.uniform) p T) (fun r => ind (¬ A r)) ≤ ε)
    (h₂ : ∀ r ∈ (lawWith (ro X.G.uniform) p T).support, A r → mean (lawWith (ro X.G.uniform) (f r.1) r.2) (fun r => ind (B r)) ≤ b) :
    mean (lawWith (ro X.G.uniform) (p >>= f) T) (fun r => ind (B r)) ≤ ε + b := by
  rw [mean_lawWith_seq, add_comm]
  refine (mean_le_add_bad _ (g' := fun _ => b) (B := fun r => ¬ A r) (fun r => mean_le _ fun _ _ => ind_le_one _)
    fun r hr k => h₂ r hr (not_not.1 k)).trans (add_le_add (mean_const ..).le h₁)

theorem run_le (B : Planner X α) {L : Trace X} {s : Real X} {T : X.Tb} {h k : ℕ}
    (hh : (B.serve (watch X) L).Calls (fun | .inl (.inr _) => true | _ => false) h) (hk : (B.serve (watch X) L).Calls Sum.isRight k)
    (g : Good known L.drawn T) (sz : Tab.size T + (h + k * (X.Γ.N + X.G.depth + 4) : ℕ) ≤ Q) (ln : L.drawn.length + k ≤ Q) :
    mean (lawWith (ro X.G.uniform) ((B.serve (watch X) L).serve (real X μ) s) T) (fun r => ind (¬ Good known r.1.1.2.drawn r.2)) ≤
      (h + k * (X.Γ.N + X.G.depth + 4) : ℕ) * perCall X Q + k * perOffer X Q := by
  induction B generalizing L s T h k with
  | ret a => exact (mean_pure _ _).le.trans ((ind_neg (not_not.2 g)).le.trans zero_le)
  | draw l f ih => exact (mean_bind ..).le.trans (mean_le _ fun b _ => ih b (hh b) (hk b) g sz ln)
  | ask x f ih =>
    rcases x with ((e | z) | q) | p
    · exact e.elim
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from hh.1)
      have c : (real X μ (.inl (.inr z)) s).Calls (fun _ => true) 1 := Prog.Calls.map (.call_one _)
      refine (bind_le (p := real X μ (.inl (.inr z)) s) (f := fun r => ((f r.1).serve (watch X) L).serve (real X μ) r.2)
        (A := fun r => Good known L.drawn r.2) (calls_le c g (le_trans (add_le_add le_rfl (by exact_mod_cast by omega)) sz))
        fun r hr a => ih r.1.1 (h := h) (k := k) (hh.2 r.1.1) (hk.2 r.1.1) a ?_ ln).trans (le_of_eq (by push_cast; ring))
      refine le_trans (add_le_add (ro_table_grows _ c.law (fun _ => rfl) T r hr) le_rfl) (le_trans (le_of_eq ?_) sz)
      push_cast; ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k from hk.1)
      have c := ask_calls (μ := μ) q s
      have sz' : Tab.size T + (X.Γ.N + X.G.depth + 4 : ℕ) ≤ Q :=
        le_trans (add_le_add le_rfl (by exact_mod_cast by rw [Nat.succ_mul]; omega)) sz
      have one : mean (lawWith (ro X.G.uniform) (real X μ (.inr q) s) T) (fun r => ind (¬ (Good known (L.note q r.1.1).drawn r.2 ∧
          (L.note q r.1.1).drawn.length ≤ L.drawn.length + 1))) ≤ (X.Γ.N + X.G.depth + 4 : ℕ) * perCall X Q + perOffer X Q := by
        by_cases o : ∃ y, q = .offer y
        · obtain ⟨y, rfl⟩ := o
          obtain ⟨m, x⟩ := s
          refine le_trans ?_ le_add_self
          simp only [real, front]
          split_ifs
          · exact (mean_pure _ _).le.trans ((ind_neg (not_not.2 ⟨g, Nat.le_succ _⟩)).le.trans zero_le)
          · rw [mean_lawWith_map, mean_lawWith_sample]
            exact (mean_ind_mono _ fun d _ n a => n ⟨a, le_rfl⟩).trans (offer_le g (le_self_add.trans sz) (by omega) L.plan)
        · simp only [note_drawn fun y e => o ⟨y, e⟩, Nat.le_succ, and_true]
          exact (calls_le c g sz').trans le_self_add
      refine (bind_le (p := real X μ (.inr q) s) (f := fun r => ((f r.1).serve (watch X) (L.note q r.1)).serve (real X μ) r.2) one
        fun r hr a => ih r.1.1 (h := h) (k := k) (hh.2 r.1.1) (hk.2 r.1.1) a.1 ?_ (by have := a.2; omega)).trans
        (le_of_eq (by push_cast; ring))
      refine le_trans (add_le_add (ro_table_grows _ c.law (fun _ => rfl) T r hr) le_rfl) (le_trans (le_of_eq ?_) sz)
      push_cast; ring
    · exact ih () (L := { L with plan := p }) hh hk g sz ln
end ExactSeeds.Robust.Proof.Progress.Rare
