import Nunatak.Engine.Proof.Check.FsBound
/-! # Sound under Fiat-Shamir

The potential (the bad set and the pending guesses) starts at 0 on the empty table and rises by at most
`roundBound + 1/|E| + 1/(|E| - 2^16) + 2n/|Dg|` at each of the `n = Q + 18` calls; a won game ends on a bad table. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common
open scoped ENNReal

section Top
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

theorem calls_call_bind {α : Type} {o : FsCall X E Dg → Bool} {nr : ℕ} {z : FsCall X E Dg}
    {k : FsAns X E Dg nr z → Prog (FsCall X E Dg) (FsAns X E Dg nr) α} {m : ℕ} (h : ∀ a, (k a).Calls o m) :
    (call z >>= k).Calls o (m + 1) :=
  Prog.Calls.bind_le (Prog.Calls.call_one z) h (by omega)

theorem fsCoins_calls (o : FsCall X E Dg → Bool) (nr : ℕ) (gs : Fin 6 → Dg) :
    (fsCoins (X := X) (E := E) nr gs).Calls o 6 := by
  unfold fsCoins
  exact calls_call_bind (m := 5) fun _ => calls_call_bind (m := 4) fun _ => calls_call_bind (m := 3) fun _ =>
    calls_call_bind (m := 2) fun _ => calls_call_bind (m := 1) fun _ => calls_call_bind (m := 0) fun _ =>
      Prog.Calls.pure _ 0

theorem fsGame_calls (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E)
    (P : Prog (FsCall X E Dg) (FsAns X E Dg pr.length) (X × (Fin 5 → ℕ → E) × (Fin 6 → Dg))) (Q : ℕ)
    (hP : Prog.Calls (fun _ => true) P Q) : Prog.Calls (fun _ => true) (fsGame φ nd pr inst P) (Q + 18) := by
  unfold fsGame
  refine Prog.Calls.bind_le (a := Q) (b := 18) hP (fun out => ?_) le_rfl
  refine Prog.Calls.bind_le (a := 18) (b := 0) ?_ (fun _ => Prog.Calls.pure _ 0) (by norm_num)
  unfold fsCheck
  refine calls_call_bind (m := 17) fun _ => calls_call_bind (m := 16) fun _ => calls_call_bind (m := 15) fun _ =>
    calls_call_bind (m := 14) fun _ => calls_call_bind (m := 13) fun _ => calls_call_bind (m := 12) fun _ => ?_
  exact Prog.Calls.bind_le (a := 6) (b := 6) (fsCoins_calls _ _ _) (fun _ =>
    Prog.Calls.bind_le (a := 6) (b := 0) (fsCoins_calls _ _ _) (fun _ => Prog.Calls.pure _ 0) (by norm_num)) (by norm_num)

theorem psi_empty (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) :
    Psi φ nd pr inst (fun _ => none : Tab (FsAns X E Dg pr.length)) = 0 := by
  have hB : ¬ Bad φ nd pr inst (fun _ => none : Tab (FsAns X E Dg pr.length)) := by
    intro hb
    rcases hb with ⟨y, y', d, hne, e1, e2⟩ | ⟨ℓ, hℓ, x, ms, g, w, zs, hin, hb⟩
    · simp [digAt] at e1
    · have := hin.1; simp [digAt] at this
  have hH : pendH (fun _ => none : Tab (FsAns X E Dg pr.length)) = ∅ := by
    ext p; simp only [pendH, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => h.1 rfl
  have hZ : pendZ (fun _ => none : Tab (FsAns X E Dg pr.length)) = ∅ := by
    ext p; simp only [pendZ, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => h.1 rfl
  unfold Psi
  rw [ind_neg hB, hH, hZ]
  simp only [Set.encard_empty, ENat.toENNReal_zero, ENNReal.zero_div, add_zero]

theorem fiatShamir : FiatShamir := by
  intro E K _ _ _ φ hφ nd hnd hE pr hfit X Dg _ _ inst Q P hP
  set ν := fsLaw (X := X) (Dg := Dg) pr.length nd
  set S : ℕ := Q + 18
  set N : ℝ≥0∞ := ((Fintype.card E - 2 ^ 16 : ℕ) : ℝ≥0∞)
  set δ : ℝ≥0∞ := roundBound E pr.sum + 1 / Fintype.card E + 1 / N + 2 * (S : ℝ≥0∞) / Fintype.card Dg
  have hcalls := (fsGame_calls φ nd pr inst P Q hP).law
  rw [Env.law_true]
  show mean (PMF.pure fun _ => none) (fun s => mean (lawWith (ro ν) (fsGame φ nd pr inst P) s) fun r => ind r.1) ≤ _
  rw [mean_pure]
  have hstep : ∀ (x : FsCall X E Dg) (T : Tab (FsAns X E Dg pr.length)) (n : ℕ), (true : Bool).toNat ≤ n →
      Tab.size T + n ≤ S → mean (ro ν x T) (fun r => Psi φ nd pr inst r.2) ≤
        Psi φ nd pr inst T + ((true : Bool).toNat : ℕ) * δ := by
    intro x T n hn hs
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    have hsz : (Tab.size T : ℝ≥0∞) ≤ S := by
      have : Tab.size T ≤ (S : ℕ∞) := le_trans (le_self_add : Tab.size T ≤ Tab.size T + (n : ℕ∞)) hs
      exact_mod_cast ENat.toENNReal_le.2 this
    rcases h : T x with _ | v
    · rw [ro_none ν h, mean_map]
      cases x with
      | dig y =>
        have hd := dig_step φ nd pr inst T y h
        show mean (unif Dg) (fun d => Psi φ nd pr inst (updDig T y d)) ≤ _
        simp only [Psi, pendH_updDig, pendZ_updDig]
        rw [mean_add_const, mean_add_const]
        calc mean (unif Dg) (fun d => ind (Bad φ nd pr inst (updDig T y d))) + ((pendH T).encard : ℝ≥0∞) / ↑(Fintype.card E) +
              ((pendZ T).encard : ℝ≥0∞) / N
            ≤ ind (Bad φ nd pr inst T) + 2 * (Tab.size T : ℝ≥0∞) / Fintype.card Dg +
              ((pendH T).encard : ℝ≥0∞) / ↑(Fintype.card E) + ((pendZ T).encard : ℝ≥0∞) / N := by gcongr
          _ ≤ ind (Bad φ nd pr inst T) + ((pendH T).encard : ℝ≥0∞) / ↑(Fintype.card E) + ((pendZ T).encard : ℝ≥0∞) / N +
              δ := by
            rw [show ind (Bad φ nd pr inst T) + 2 * (Tab.size T : ℝ≥0∞) / Fintype.card Dg +
              ((pendH T).encard : ℝ≥0∞) / ↑(Fintype.card E) + ((pendZ T).encard : ℝ≥0∞) / N =
              ind (Bad φ nd pr inst T) + ((pendH T).encard : ℝ≥0∞) / ↑(Fintype.card E) + ((pendZ T).encard : ℝ≥0∞) / N +
              2 * (Tab.size T : ℝ≥0∞) / Fintype.card Dg by ring]
            gcongr
            show 2 * (Tab.size T : ℝ≥0∞) / Fintype.card Dg ≤
              roundBound E pr.sum + 1 / Fintype.card E + 1 / N + 2 * (S : ℝ≥0∞) / Fintype.card Dg
            exact le_trans (ENNReal.div_le_div_right (by gcongr : 2 * (Tab.size T : ℝ≥0∞) ≤ 2 * (S : ℝ≥0∞)) _) le_add_self
      | coin gs cs =>
        have hc := coin_step φ hφ nd hnd hE pr hfit inst T gs cs h
        refine hc.trans ?_
        gcongr
        exact le_self_add
    · rw [ro_some ν h, mean_pure]
      exact le_self_add
  have hbound := mean_lawWith_le_calls (h := ro ν) (Ψ := Psi φ nd pr inst) (δ := δ)
    (Inv := fun n (T : Tab (FsAns X E Dg pr.length)) => Tab.size T + n ≤ S) (c := fun _ => true) (o := fun _ => true)
    (fun x T n hn hs r hr => by
      have := ro_size ν hr
      simp only [Bool.toNat_true] at hn ⊢
      calc Tab.size r.2 + ((n - 1 : ℕ) : ℕ∞) ≤ Tab.size T + 1 + ((n - 1 : ℕ) : ℕ∞) := by gcongr
        _ = Tab.size T + (n : ℕ∞) := by rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hn]
        _ ≤ S := hs)
    hstep hcalls hcalls (s := fun _ => none) (by simp [Tab.size, Tab.dom, S])
  calc mean (lawWith (ro ν) (fsGame φ nd pr inst P) fun _ => none) (fun r => ind r.1)
      ≤ mean (lawWith (ro ν) (fsGame φ nd pr inst P) fun _ => none) (fun r => Psi φ nd pr inst r.2) := by
        refine mean_mono _ fun r hr => ?_
        by_cases hw : r.1
        · rw [ind_pos hw]
          have := game_bad φ nd pr inst P _ r hr hw
          unfold Psi; rw [ind_pos this, add_assoc]; exact le_self_add
        · rw [ind_neg hw]; exact zero_le
    _ ≤ Psi φ nd pr inst (fun _ => none) + (S : ℝ≥0∞) * δ := hbound
    _ = fsBound E Dg pr.sum Q := by
        rw [psi_empty, zero_add]
        simp only [fsBound, δ, S, N, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
        ring

end Top
end Nunatak.Engine.Check
