import Model.Lighter.StPlantA
/-! Phases plant fresh values. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
namespace Sp
theorem close_inv {Q A α σ : Type} (Inv : σ → Nat → Prop) (c₁ c₂ : Q → Nat) (Φ : σ → Nat → Nat → Rat)
    (hΦ : ∀ s n m, 0 ≤ Φ s n m) {st₁ st₂ : Step σ Q A}
    (h : ∀ s q n m, Inv s m → c₁ q ≤ n → c₂ q ≤ m → ∃ δ, Close δ (st₁ s q) (st₂ s q) ∧ δ ≤ Φ s n m ∧
      ∀ r, (st₁ s q).Supp r → Inv r.2 (m - c₂ q) ∧ δ + Φ r.2 (n - c₁ q) (m - c₂ q) ≤ Φ s n m)
    (T : Prog Q A α) (n m : Nat) (h₁ : Budget c₁ T n) (h₂ : Budget c₂ T m) (s : σ) (hs : Inv s m) :
    Close (Φ s n m) (T.run st₁ s) (T.run st₂ s) := by
  induction T generalizing n m s with
  | ret x => exact (Close.refl _).mono (hΦ s n m)
  | ask q k ih =>
    obtain ⟨δ, hc, hδ, hr⟩ := h s q n m hs h₁.1 h₂.1
    have := hc.bind (δ' := Φ s n m - δ) (by grind)
      (fun r hs => (ih r.1 _ _ (h₁.2 r.1) (h₂.2 r.1) r.2 (hr r hs).1).mono (by have := (hr r hs).2; grind))
    exact this.mono (by grind)
  | coin d k ih => exact Close.mix d (hΦ s n m) (fun x hx => ih x n m (h₁ x hx) (h₂ x hx) s hs)
theorem filter_lt {N : Type} {j : Nat × Nat} {n : N} : ∀ {p : Pool N}, p.lookup j = some n → (p.filter (·.1 ≠ j)).length + 1 ≤ p.length
  | [], h => by cases h
  | (a, b) :: p, h => by
    by_cases e : a = j
    · have := List.length_filter_le (fun x : (Nat × Nat) × N => decide (x.1 ≠ j)) p
      rw [List.filter_cons_of_neg (by simp [e])]
      simp only [List.length_cons]; omega
    · have e' : (j == a) = false := by simpa using fun g : j = a => e g.symm
      rw [List.lookup_cons, e'] at h
      have := filter_lt h
      rw [List.filter_cons_of_pos (by simp [e])]
      simp only [List.length_cons]; omega
theorem take_len {N : Type} : ∀ (l : List (Nat × Nat)) (p : Pool N) {ns : List N} {p' : Pool N}, takeAll l p = some (ns, p') →
    p'.length + l.length ≤ p.length
  | [], _, _, _, h => by cases h; simp
  | j :: l, p, ns, p', h => by
    rw [takeAll] at h
    obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    cases h4
    have := take_len l _ (ns := r.1) (p' := r.2) h3
    have := filter_lt h1
    simp only [List.length_cons]; omega
def pend : Phase → Nat
  | .fixed l => l.length - 1
  | .tested l _ => l.length - 1
  | .done => 0
theorem sum_set : ∀ (l : List Phase) (p : Nat) {a : Phase} (b : Phase), l[p]? = some a → ((l.set p b).map pend).sum + pend a = (l.map pend).sum + pend b
  | [], _, _, _, h => by cases h
  | c :: l, 0, a, b, h => by cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
  | c :: l, p + 1, a, b, h => by
    have := sum_set l p b (a := a) h
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
/-- A bound on the number of phases that can still begin without a new block. -/
def left (σ : PS Nonce Phase) : Nat := σ.pool.length + (σ.phases.map pend).sum
noncomputable def hot (σ : PS Nonce Phase) : CallS → Nat
  | .phase _ l => if (takeAll (l.map fun p => (p.1, p.2.1)) σ.pool).isSome ∧ 1 ≤ l.length ∧ l.length ≤ 20 then 1 else 0
  | _ => 0
def Good (σ : PS Nonce Phase) (q : CallS) (σ' : PS Nonce Phase) : Prop := σ'.low.blocks = [] ∧ σ'.blocks ≤ σ.blocks + q.isSample ∧
  left σ' + hot σ q ≤ left σ + 32 * q.isSample ∧ σ'.low.tbl.length ≤ σ.low.tbl.length + q.isHash + 640 * hot σ q
theorem good_same {σ : PS Nonce Phase} {q : CallS} (h : σ.low.blocks = []) (h0 : hot σ q = 0) : Good σ q σ :=
  ⟨h, by omega, by omega, by omega⟩
theorem low_step {σ : St} (h : σ.blocks = []) {c : Call} (hc : c.isSample = 0) {r : Ans × St} (hr : (K.step sb A k σ c).Supp r) :
    r.2.blocks = [] ∧ r.2.tbl.length ≤ σ.tbl.length + c.isHash := by
  have g : ∀ i a, St.get σ i a = .done := fun i a => by unfold St.get; rw [h]; split <;> rfl
  cases c with
  | hash x => obtain ⟨u, hu, e⟩ := supp_map hr; rw [e]; exact ⟨h, lazy_length hu⟩
  | key => rw [supp_pure hr]; split <;> exact ⟨h, Nat.le_add_right _ _⟩
  | convert V => rw [supp_pure hr]; split <;> exact ⟨h, Nat.le_add_right _ _⟩
  | sample => cases hc
  | opn i a μ wa => simp only [step, g] at hr; rw [supp_pure hr]; exact ⟨h, Nat.le_add_right _ _⟩
  | test i a c => simp only [step, g] at hr; rw [supp_pure hr]; exact ⟨h, Nat.le_add_right _ _⟩
  | release i a => simp only [step, g] at hr; rw [supp_pure hr]; exact ⟨h, Nat.le_add_right _ _⟩
theorem base_other {re : Bool} (σ : PS Nonce Phase) {c : Call} (hc : c.isSample = 0) :
    K.stepP sb A k re σ (.base c) = (K.step sb A k σ.low c).map fun r => (.base r.1, { σ with low := r.2 }) := by
  cases c with
  | sample => cases hc
  | _ => rfl
theorem facts (hK : K.Fit) {σ : PS Nonce Phase} (hs : σ.low.blocks = []) (q : CallS) {r : AnsS × PS Nonce Phase}
    (h : (K.stepP sb A k false σ q).Supp r) : Good σ q r.2 := by
  cases q with
  | base c =>
    by_cases hc : c.isSample = 0
    · rw [base_other σ hc] at h
      obtain ⟨u, hu, e⟩ := supp_map h
      have := low_step hs hc hu
      rw [e]
      exact ⟨this.1, Nat.le_add_right _ _, Nat.le_add_right _ _, this.2⟩
    · cases c with
      | sample row f xa void =>
        simp only [stepP] at h; split at h
        · split at h
          · rw [if_neg (by simp)] at h
            obtain ⟨x, _, h⟩ := supp_bind h
            obtain ⟨y, _, e⟩ := supp_map h
            rw [e]
            refine ⟨hs, Nat.le_refl _, ?_, Nat.le_add_right _ _⟩
            simp only [left, hot, CallS.isSample, Call.isSample, List.length_append, List.length_map, List.length_range]; omega
          · rw [supp_pure h]; exact good_same hs rfl
        · rw [supp_pure h]; exact good_same hs rfl
      | _ => exact absurd rfl hc
  | phase μ l =>
    simp only [stepP] at h; split at h
    · rename_i ns pool ht
      split at h
      · rename_i hl
        simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨u, hu, e⟩ := supp_map h
        have h1 : hot σ (.phase μ l) = 1 := by simp only [hot, ht, Option.isSome_some, hl, and_self, if_true]
        have h2 := run_lazy_length _ _ (choose_budget hK μ _) _ hu
        have h3 := take_len _ _ ht
        simp only [List.length_map, List.length_zip] at h2 h3
        rw [e]
        refine ⟨hs, Nat.le_add_right _ _, ?_, ?_⟩
        · rw [h1]
          simp only [left, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          split <;> simp only [pend, List.length_zip, List.length_map] <;> omega
        · rw [h1]; show u.2.length ≤ _; omega
      · rename_i hl
        rw [supp_pure h]; exact good_same hs (by simp only [hot]; exact if_neg fun g => hl g.2)
    · rename_i ht
      rw [supp_pure h]; exact good_same hs (by simp only [hot, ht]; simp)
  | test p =>
    simp only [stepP] at h; split at h
    · rename_i l hp
      obtain ⟨u, _, e⟩ := supp_map h
      have := sum_set _ p (.tested l (u.map (·.2))) hp
      rw [e]
      refine ⟨hs, Nat.le_add_right _ _, ?_, Nat.le_add_right _ _⟩
      simp only [left, hot, pend] at this ⊢; omega
    · rw [supp_pure h]; exact good_same hs rfl
  | release p =>
    simp only [stepP] at h; split at h
    · rename_i l o hp
      have := sum_set _ p .done hp
      rw [supp_pure h]
      refine ⟨hs, Nat.le_add_right _ _, ?_, Nat.le_add_right _ _⟩
      simp only [left, hot, pend, backOf, List.length_append, List.length_map, List.length_drop] at this ⊢; omega
    · rw [supp_pure h]; exact good_same hs rfl
theorem hot_le (σ : PS Nonce Phase) (q : CallS) : hot σ q ≤ left σ := by
  cases q with
  | phase μ l =>
    simp only [hot]; split
    · rename_i h
      obtain ⟨⟨ns, p⟩, e⟩ := Option.isSome_iff_exists.1 h.1
      have := take_len _ _ e
      simp only [List.length_map] at this
      unfold left; omega
    · omega
  | _ => exact Nat.zero_le _
theorem step_close (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hU : K.Uniq A) (hA : K.Apart A) (σ : PS Nonce Phase) (q : CallS)
    (hb : σ.blocks + q.isSample ≤ 2 ^ 61) : Close (((hot σ q * (20 * (σ.low.tbl.length + 640 * hot σ q)) : Nat) : Rat) * (1 / 2 ^ 512))
      (K.stepP sb A k false σ q) (K.stepP sb A k true σ q) := by
  have h0 : (0 : Rat) ≤ ((hot σ q * (20 * (σ.low.tbl.length + 640 * hot σ q)) : Nat) : Rat) * (1 / 2 ^ 512) := Rat.mul_nonneg Rat.natCast_nonneg p512
  cases q with
  | base c =>
    cases c with
    | sample row f xa void =>
      have : ¬ 2 ^ 61 ≤ σ.blocks := by simp only [CallS.isSample, Call.isSample] at hb; omega
      simp only [stepP, this, and_false]
      exact (Close.refl _).mono h0
    | _ => exact (Close.refl _).mono h0
  | phase μ l =>
    simp only [stepP]; split
    · rename_i ns pool ht
      split
      · rename_i hl
        have h1 : hot σ (.phase μ l) = 1 := by simp only [hot, ht, Option.isSome_some, hl, and_self, if_true]
        simp only [Bool.false_eq_true, if_false, if_true]
        intro g hg
        rw [E_map, E_map, h1]
        refine Rat.le_trans (choose_close hK hF hL hU hA μ (σ.low.tbl.length + 640) _ _ (by simp only [List.length_map, List.length_zip]; omega) _
          fun r => hg _) (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 ?_) p512))
        rw [Nat.one_mul, Nat.mul_one]
        exact Nat.mul_le_mul_right _ (by simp only [List.length_map, List.length_zip]; omega)
      · exact (Close.refl _).mono h0
    · exact (Close.refl _).mono h0
  | _ => exact (Close.refl _).mono h0
theorem num : ((2 ^ 66 * 2 ^ 134 : Nat) : Rat) * (1 / 2 ^ 512) ≤ 1 / 2 ^ 310 := by decide +kernel
end Sp
theorem hop_fresh (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hU : K.Uniq A) (hA : K.Apart A) (ζ : Int) {T : Prog CallS AnsS Sol} {q Q : Nat}
    (hq : q ≤ 2 ^ 129) (hQ : Q ≤ 2 ^ 61) (h1 : Prog.Budget CallS.isHash T q) (h2 : Prog.Budget CallS.isSample T Q) :
    K.winP sb A k false ζ T ≤ K.winP sb A k true ζ T + 1 / 2 ^ 310 := by
  have h := Sp.close_inv (fun (σ : PS Nonce Phase) m => σ.low.blocks = [] ∧ σ.blocks + m ≤ 2 ^ 61) CallS.isHash CallS.isSample
    (fun σ n m => (((Sp.left σ + 32 * m) * (20 * (σ.low.tbl.length + n + 640 * (Sp.left σ + 32 * m))) : Nat) : Rat) * (1 / 2 ^ 512))
    (fun _ _ _ => Rat.mul_nonneg Rat.natCast_nonneg p512) (st₁ := K.stepP sb A k false) (st₂ := K.stepP sb A k true)
    (fun σ c n m hs a1 a2 => ⟨_, Sp.step_close hK hF hL hU hA σ c (by omega), ?_, fun r hr => ?_⟩) T q Q h1 h2 .init ⟨rfl, by show 0 + Q ≤ _; omega⟩
  · refine Rat.le_trans (h _ fun r => K.fin_test sb A ζ _ r.1 r.2.low.tbl r.2.low.used) (Rat.add_le_add_left.2 (Rat.le_trans ?_ Sp.num))
    refine Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.mul_le_mul ?_ ?_)) p512
    · show 0 + 32 * Q ≤ _; omega
    · show 20 * (0 + q + 640 * (0 + 32 * Q)) ≤ _; omega
  · have := Sp.hot_le σ c
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.mul_le_mul (by omega) (by omega))) p512
  · obtain ⟨g1, g2, g3, g4⟩ := Sp.facts hK hs.1 c hr
    have := Sp.hot_le σ c
    exact ⟨⟨g1, by omega⟩, Pl.cast_key p512 (Pl.nat_key (by omega) (by omega) (by omega))⟩
end Lighter.Layer
