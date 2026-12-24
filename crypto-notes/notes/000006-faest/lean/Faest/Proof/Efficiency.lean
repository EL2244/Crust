import Faest.Proof.EufAux
import Faest.Proof.SimCount
import Faest.Proof.ProbSim
import Faest.Proof.Params
/-! The reductions make few queries and test few keys. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}

section generic
variable {S : Sig} {ro : Query → Prog S C.Ans} {P : Query → Bool}

theorem all_run_log {α : Type} {p : Prog C.O α} {n} (hp : AtMost (S := C.O) P p n) (st : St C) :
    All (fun r => r.2.log.countP P ≤ st.log.countP P + n ∧ r.2.recs = st.recs) (C.run ro p st) := by
  unfold run
  induction p generalizing st n with
  | pure a => exact ⟨Nat.le_add_right .., rfl⟩
  | unif m k ih => exact fun i => ih i (hp i) st
  | query q k ih =>
    rw [simulate_query, all_bind]
    have hk : ∀ r, AtMost (S := C.O) P (k r) (n - if P q then 1 else 0) ∧ (P q = true → 1 ≤ n) := by
      intro r; unfold AtMost at hp; split at hp
      · rename_i h; simp [h, hp.1, hp.2 r]
      · rename_i h; simp [h, hp r]
    unfold logged; split
    · exact (ih _ (hk _).1 st).mono fun r hr => ⟨by have := hr.1; omega, hr.2⟩
    · rw [all_bind]
      refine all_of_forall (fun a => ?_) _
      refine (ih a (hk a).1 _).mono fun r hr => ⟨?_, hr.2⟩
      have h1 := hr.1; have h2 := (hk a).2
      simp only [List.countP_cons] at h1
      by_cases h : P q = true
      · simp only [h, ite_true] at h1; have := h2 h; omega
      · simp only [h] at h1; simp at h1; omega

theorem all_simSign_log {pk body} {n20 b : Nat}
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (hb : ∀ mu δ c1 c2 st, All (fun r : Transcript C × St C =>
      r.2.log.countP P ≤ st.log.countP P + b ∧ r.2.recs = st.recs) (body mu δ c1 c2 st)) (msg rho st) :
    All (fun r => r.2.log.countP P ≤ st.log.countP P + (n20 + b) ∧
      r.2.recs.length ≤ st.recs.length + 1) (C.simSign ro pk body msg rho st) := by
  unfold simSign
  simp only [bind_eq, pure_eq]
  refine (all_run_log (h20 _) st).bind fun r hr => ?_
  split
  · exact ⟨by have := hr.1; simp only; omega, by simp [hr.2]⟩
  · refine all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ =>
      all_bind.2 (all_of_forall (fun _ => ?_) _)) _)) _)
    refine (hb ..).bind fun r' hr' => ?_
    have h1 := hr'.1; have h2 := hr'.2; have := hr.1
    simp only at h1 h2
    exact ⟨by simp only; omega, by simp [h2, hr.2]⟩

theorem all_simRun_log {pk body} {n20 b nv n qs : Nat}
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (hb : ∀ mu δ c1 c2 st, All (fun r : Transcript C × St C =>
      r.2.log.countP P ≤ st.log.countP P + b ∧ r.2.recs = st.recs) (body mu δ c1 c2 st))
    (hv : ∀ msg σ, AtMost (S := C.O) P (C.verify pk msg σ) nv)
    {A : C.Forger} {p₁ : AdvQ C → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q)
    (h₁ : AtMost (S := C.AdvSig) p₁ (A pk) n) (h₂ : AtMost (S := C.AdvSig) C.isSign (A pk) qs) :
    All (fun r => r.2.log.countP P ≤ n + (n20 + b) * qs + nv ∧ r.2.recs.length ≤ qs)
      (C.simRun ro pk body A) := by
  unfold simRun
  simp only [bind_eq, pure_eq]
  have := budget_simulate (S := C.AdvSig) (h := C.simOracles ro pk body)
    (fun (i : Bool) => if i then C.isSign else p₁)
    (fun st m => st.log.countP P + m false + (n20 + b) * m true ≤ n + (n20 + b) * qs ∧
      st.recs.length + m true ≤ qs)
    (fun q st m hI hm => by
      cases q with
      | ro q =>
        have hq := all_run_log (ro := ro) (atMost_ask (S := C.O) (p := P) q) st
        rw [run, simulate_ask (S := C.O) (C.logged ro) q st] at hq
        refine hq.mono fun r hr => ?_
        have h0 := hm false
        simp only [decBudget, isSign, hp₁, ite_true, Bool.false_eq_true, ite_false] at h0 ⊢
        obtain ⟨h1, h2⟩ := hr
        rw [h2]
        by_cases h : P q = true
        · have := h0 h; simp only [h, ite_true] at h1 ⊢; omega
        · simp only [h] at h1 ⊢; simp at h1 ⊢; omega
      | sign msg rho =>
        refine (all_simSign_log (ro := ro) h20 hb msg rho st).mono fun r hr => ?_
        have h0 := hm true rfl
        simp only [decBudget, isSign, ite_true, Bool.false_eq_true, ite_false]
        obtain ⟨k, hk⟩ : ∃ k, m true = k + 1 := ⟨m true - 1, by omega⟩
        rw [hk, Nat.mul_succ] at hI
        simp only [hk, Nat.add_sub_cancel]
        have := hr.1; have := hr.2
        split <;> omega)
    (A := A pk) (n := fun i => if i then qs else n) (fun i => by cases i <;> simpa) (s := {})
    (by simp)
  refine this.bind fun r ⟨m, hr⟩ => (all_run_log (hv ..) _).bind fun r' hr' => ?_
  have := hr'.1
  exact ⟨by simp only; omega, by simp only [hr'.2]; omega⟩
end generic

/-- Log and record sizes after the simulated game. -/
theorem simGame_log {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) (t : Tag) :
    All (fun r => r.2.log.countP (hasTag t) ≤ C.costGame q qs t ∧ r.2.recs.length ≤ qs)
      (C.simGame A pk) := by
  unfold simGame costGame
  exact all_simRun_log (S := C.O) (ro := ask (S := C.O)) (P := hasTag t)
    (fun inp => atMost_hash .H20 inp _)
    (fun mu δ c1 c2 st => all_run_log (S := C.O) (ro := ask (S := C.O)) (atMost_simBody pk mu δ c1 c2) st)
    (fun m σ => atMost_verify pk m σ) (p₁ := C.isRO t) (fun _ => rfl) ((hA pk).1 t) (hA pk).2

/-! ### The distinguisher for A2* -/

theorem treeAdv_trees {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    AtMost (S := C.TreeSig) C.isTree (C.treeAdv A) qs := by
  unfold treeAdv
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map ?_ _
  have hro : ∀ x : Query, AtMost (S := C.TreeSig) C.isTree (ask (S := C.TreeSig) (.ro x))
      (if (fun _ => false) x then 1 else 0) := fun x => atMost_ask (S := C.TreeSig) (p := C.isTree) (.ro x)
  have := atMost_simRun (S := C.TreeSig) (ro := fun x => ask (S := C.TreeSig) (.ro x)) (p' := C.isTree)
    (P := fun _ => false) (pk := kp.2) (n20 := 0) (b := 1) (nv := 0) (n := 0) hro
    (body := fun mu δ ch1 ch2 st => (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
      C.run (fun x => ask (S := C.TreeSig) (.ro x)) (C.treeBody kp.1 kp.2 mu δ ch1 ch2 o) st)
    (fun _ => atMost_false _ _)
    (fun mu δ _ _ st => (atMost_ask (S := C.TreeSig) (p := C.isTree) (.tree mu δ)).bind (m := 0)
      fun _ => atMost_run hro (atMost_false _ _) st)
    (fun _ _ => atMost_false _ _) (p₁ := fun _ => false) (fun _ => rfl) (atMost_false _ _) (hA kp.2).2
  simpa using this

theorem treeAdv_ro {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (t : Tag) :
    AtMost (S := C.TreeSig) (isTreeRO t) (C.treeAdv A) (C.qhat q qs t) := by
  unfold treeAdv
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map ?_ _
  have hro : ∀ x : Query, AtMost (S := C.TreeSig) (isTreeRO t) (ask (S := C.TreeSig) (.ro x))
      (if hasTag t x then 1 else 0) := fun x => atMost_ask (S := C.TreeSig) (p := isTreeRO t) (.ro x)
  refine AtMost.mono ?_ (costGame_le q qs t)
  unfold costGame
  exact atMost_simRun (S := C.TreeSig) (ro := fun x => ask (S := C.TreeSig) (.ro x)) (p' := isTreeRO t)
    (P := hasTag t) (pk := kp.2) hro
    (body := fun mu δ ch1 ch2 st => (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
      C.run (fun x => ask (S := C.TreeSig) (.ro x)) (C.treeBody kp.1 kp.2 mu δ ch1 ch2 o) st)
    (fun inp => atMost_hash .H20 inp _)
    (fun mu δ c1 c2 st => AtMost.bind0 (atMost_ask (S := C.TreeSig) (p := isTreeRO t) (.tree mu δ))
      fun o => atMost_run hro (atMost_treeBody kp.1 kp.2 mu δ c1 c2 o) st)
    (fun m σ => atMost_verify kp.2 m σ) (p₁ := C.isRO t) (fun _ => rfl) ((hA kp.2).1 t) (hA kp.2).2

/-! ### The adversary for A3 -/

theorem injAdv_QB {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    C.QB (C.injAdv A) (C.qhat q qs) := fun t => by
  unfold injAdv
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.mono ?_ (costGame_add_le q qs t)
  exact (atMost_simGame hA kp.2 t).bind fun r => (atMost_reopen kp.2 r.1.1 r.1.2.1).map _

/-! ### The inverter -/

/-- Exact number of candidate keys. -/
theorem candidates_length (log : List Query) (ms : List (Masks C)) :
    (C.candidates log ms).length = log.countP (hasTag .H3) +
      ((log.filter (hasTag .H5)).map fun q => ms.countP (·.iv == ofBits 128 q.inp)).sum := by
  unfold candidates
  induction log with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    obtain ⟨t, inp⟩ := q
    cases t <;> simp [hasTag, List.countP_eq_length_filter] <;> omega

theorem candidates_length_le (log : List Query) (ms : List (Masks C)) :
    (C.candidates log ms).length ≤ log.countP (hasTag .H3) + log.countP (hasTag .H5) * ms.length := by
  rw [candidates_length, List.countP_eq_length_filter (p := hasTag .H5)]
  refine Nat.add_le_add_left ?_ _
  generalize log.filter (hasTag .H5) = l
  induction l with
  | nil => simp
  | cons q l ih =>
    have := List.countP_le_length (p := fun m : Masks C => m.iv == ofBits 128 q.inp) (l := ms)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

end Ctx
end Faest
