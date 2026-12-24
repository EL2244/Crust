import Aggregate.Outer.Proof.Decoder.KoetterRank

open Polynomial Finset
open scoped Classical

namespace Aggregate.Iop.Koetter

variable {K : Type} [Field K] {D B M : ℕ}

structure Lin (v : K[X][X] → K) : Prop where
  add : ∀ P Q, v (P + Q) = v P + v Q
  smul : ∀ a Q, v (C (C a) * Q) = a * v Q

theorem Lin.zero {v : K[X][X] → K} (h : Lin v) : v 0 = 0 := by simpa using h.smul 0 0

theorem Lin.sub {v : K[X][X] → K} (h : Lin v) (P Q : K[X][X]) : v (P - Q) = v P - v Q := by
  have := h.add (P - Q) Q
  rw [sub_add_cancel] at this
  rw [this]; ring

structure Closed (S : K[X][X] → Prop) : Prop where
  sub : ∀ P Q, S P → S Q → S (P - Q)
  mul : ∀ (p : K[X]) Q, S Q → S (C p * Q)

theorem val_mul {S : K[X][X] → Prop} (hS : Closed S) {v : K[X][X] → K} (hv : Lin v) {x : K}
    (hx : ∀ Q, S Q → v (C (X - C x) * Q) = 0) (p : K[X]) {Q : K[X][X]} (hQ : S Q) :
    v (C p * Q) = p.eval x * v Q := by
  have e : p = (X - C x) * (p /ₘ (X - C x)) + C (p.eval x) := by
    have := modByMonic_add_div p (X - C x)
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    rw [add_comm]; exact this.symm
  have e2 : C p * Q = C (X - C x) * (C (p /ₘ (X - C x)) * Q) + C (C (p.eval x)) * Q := by
    conv_lhs => rw [e]
    rw [map_add, map_mul]; ring
  rw [e2, hv.add, hv.smul, hx _ (hS.mul _ _ hQ), zero_add]

theorem Closed.next {S : K[X][X] → Prop} (hS : Closed S) {v : K[X][X] → K} (hv : Lin v) {x : K}
    (hx : ∀ Q, S Q → v (C (X - C x) * Q) = 0) : Closed fun Q => S Q ∧ v Q = 0 where
  sub P Q hP hQ := ⟨hS.sub _ _ hP.1 hQ.1, by rw [hv.sub, hP.2, hQ.2, sub_zero]⟩
  mul p Q hQ := ⟨hS.mul _ _ hQ.1, by rw [val_mul hS hv hx p hQ.1, hQ.2, mul_zero]⟩

def Inv (D B M : ℕ) (S : K[X][X] → Prop) (g : Fin (B + 1) → K[X][X]) : Prop :=
  ∀ j, g j ≠ 0 ∧ (g j).natDegree ≤ B ∧ rank D B (g j) % (B + 1) = j ∧ (Live D B M (g j) → S (g j)) ∧
    ∀ h, S h → h ≠ 0 → h.natDegree ≤ B → rank D B h % (B + 1) = j → Live D B M h →
      rank D B (g j) ≤ rank D B h

theorem small_val {S : K[X][X] → Prop} (hS : Closed S) {v : K[X][X] → K} (hv : Lin v) {x : K}
    (hx : ∀ Q, S Q → v (C (X - C x) * Q) = 0) {g : Fin (B + 1) → K[X][X]} (hg : Inv D B M S g) {r : ℕ}
    (hr : r ≤ M * (B + 1)) (hmin : ∀ j, rank D B (g j) < r → v (g j) = 0) :
    ∀ n f, rank D B f = n → S f → f.natDegree ≤ B → n < r → v f = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn hf hd hlt
    by_cases h0 : f = 0
    · rw [h0, hv.zero]
    let p : Fin (B + 1) := ⟨rank D B f % (B + 1), Nat.mod_lt _ (Nat.succ_pos B)⟩
    obtain ⟨g0, gd, gm, gs, gmin⟩ := hg p
    have hle : rank D B (g p) ≤ rank D B f := gmin f hf h0 hd rfl (by unfold Live; omega)
    have hlive : Live D B M (g p) := by unfold Live; omega
    obtain ⟨c, e, -, -, hred⟩ := reduce (D := D) h0 g0 hd gd gm.symm hle
    have hT : v (C (C c * X ^ e) * g p) = 0 := by
      rw [val_mul hS hv hx _ (gs hlive), hmin p (by omega), mul_zero]
    have hR : v (f - C (C c * X ^ e) * g p) = 0 := by
      rcases hred with h | h
      · rw [h, hv.zero]
      · exact ih _ (hn ▸ h) _ rfl (hS.sub _ _ hf (hS.mul _ _ (gs hlive)))
          ((natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_le _ _).trans gd))) (by omega)
    rwa [hv.sub, hT, sub_zero] at hR

theorem rank_const {a : K} (ha : a ≠ 0) {Q : K[X][X]} (hQ : Q ≠ 0) : rank D B (C (C a) * Q) = rank D B Q := by
  rw [rank_mul (C_ne_zero.2 ha) hQ, natDegree_C, zero_mul, add_zero]

theorem Inv.step {S : K[X][X] → Prop} (hS : Closed S) {v : K[X][X] → K} (hv : Lin v) {x : K}
    (hx : ∀ Q, S Q → v (C (X - C x) * Q) = 0) {g : Fin (B + 1) → K[X][X]} (hg : Inv D B M S g) :
    Inv D B M (fun Q => S Q ∧ v Q = 0) (Koetter.step D B M g (x, v)) := by
  unfold Koetter.step
  dsimp only
  split_ifs with hJ
  swap
  · intro j
    obtain ⟨g0, gd, gm, gs, gmin⟩ := hg j
    refine ⟨g0, gd, gm, fun hl => ⟨gs hl, ?_⟩, fun h hh => gmin h hh.1⟩
    by_contra hne
    exact hJ ⟨j, mem_filter.2 ⟨mem_univ _, hl, hne⟩⟩
  obtain ⟨hsJ, hsmin⟩ := (Finset.exists_min_image _ (fun j => rank D B (g j)) hJ).choose_spec
  set s := (Finset.exists_min_image _ (fun j => rank D B (g j)) hJ).choose
  obtain ⟨-, sl, sv⟩ := mem_filter.1 hsJ
  obtain ⟨s0, sd, sm, ss, smin⟩ := hg s
  intro j
  obtain ⟨g0, gd, gm, gs, gmin⟩ := hg j
  by_cases hjs : j = s
  · rw [hjs]
    simp only [if_true]
    have hX : (X - C x : K[X]) ≠ 0 := X_sub_C_ne_zero x
    have hrk : rank D B (C (X - C x) * g s) = rank D B (g s) + (B + 1) := by
      rw [rank_mul hX s0, natDegree_X_sub_C, one_mul]
    refine ⟨mul_ne_zero (C_ne_zero.2 hX) s0, (natDegree_C_mul_le _ _).trans sd, by
      rw [hrk, Nat.add_mod_right, sm], fun _ => ⟨hS.mul _ _ (ss sl), hx _ (ss sl)⟩, ?_⟩
    rintro h ⟨hh, hv0⟩ h0 hd hm hl
    have hle := smin h hh h0 hd hm hl
    obtain ⟨c, e, hc, hre, hred⟩ := reduce (D := D) h0 s0 hd sd (hm.trans sm.symm) hle
    rw [hrk]
    rcases Nat.eq_zero_or_pos e with he | he
    · exfalso
      subst he
      have hR : v (h - C (C c * X ^ 0) * g s) = 0 := by
        rcases hred with h1 | h1
        · rw [h1, hv.zero]
        · refine small_val hS hv hx hg (r := rank D B (g s)) (le_of_lt sl) (fun i hi => ?_) _ _ rfl
            (hS.sub _ _ hh (hS.mul _ _ (ss sl)))
            ((natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_le _ _).trans sd))) (by omega)
          by_contra hne
          have := hsmin i (mem_filter.2 ⟨mem_univ _, lt_trans hi sl, hne⟩)
          omega
      rw [hv.sub, hv0, pow_zero, mul_one, hv.smul, zero_sub, neg_eq_zero] at hR
      exact mul_ne_zero hc sv hR
    · have := Nat.mul_le_mul_right (B + 1) he
      omega
  simp only [if_neg hjs]
  split_ifs with hj
  · obtain ⟨-, jl, jv⟩ := mem_filter.1 hj
    have hlt : rank D B (g s) < rank D B (g j) := by
      refine lt_of_le_of_ne (hsmin j hj) fun e => hjs (Fin.ext ?_)
      rw [← gm, ← sm, e]
    obtain ⟨e1, e2⟩ := rank_sub_of_lt (D := D) (B := B) (P := C (C (v (g s))) * g j) (Q := C (C (v (g j))) * g s)
      (by rwa [rank_const sv g0, rank_const jv s0])
    rw [rank_const sv g0] at e1
    refine ⟨e2, (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans gd)
      ((natDegree_C_mul_le _ _).trans sd)), by rw [e1, gm], fun _ =>
      ⟨hS.sub _ _ (hS.mul _ _ (gs jl)) (hS.mul _ _ (ss sl)), by rw [hv.sub, hv.smul, hv.smul]; ring⟩,
      fun h hh h0 hd hm hl => e1 ▸ gmin h hh.1 h0 hd hm hl⟩
  · refine ⟨g0, gd, gm, fun hl => ⟨gs hl, ?_⟩, fun h hh => gmin h hh.1⟩
    by_contra hne
    exact hj (mem_filter.2 ⟨mem_univ _, hl, hne⟩)

theorem Inv.start : Inv D B M (fun _ => True) fun j : Fin (B + 1) => (X : K[X][X]) ^ (j : ℕ) := by
  intro j
  have hj : (j : ℕ) ≤ B := Nat.lt_succ_iff.1 j.2
  have hr : rank D B ((X : K[X][X]) ^ (j : ℕ)) = D * j * (B + 1) + j := by
    unfold rank
    rw [support_X_pow, sup_singleton]
    simp
  refine ⟨pow_ne_zero _ X_ne_zero, by simpa using hj, by rw [hr, Nat.mul_add_mod_of_lt j.2], fun _ => trivial, ?_⟩
  intro h _ h0 hd hm _
  obtain ⟨i, hi, e⟩ := exists_lead (D := D) (B := B) h0
  rw [e, term_mod ((le_natDegree_of_ne_zero hi).trans hd)] at hm
  rw [hr, e, hm]
  unfold term
  gcongr
  omega

def Chain : (K[X][X] → Prop) → List (K × (K[X][X] → K)) → Prop
  | _, [] => True
  | S, c :: cs => Lin c.2 ∧ (∀ Q, S Q → c.2 (C (X - C c.1) * Q) = 0) ∧ Chain (fun Q => S Q ∧ c.2 Q = 0) cs

theorem Chain.mono : ∀ {cs : List (K × (K[X][X] → K))} {S S' : K[X][X] → Prop},
    (∀ Q, S' Q → S Q) → Chain S cs → Chain S' cs
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, hc => ⟨hc.1, fun Q hQ => hc.2.1 Q (h Q hQ),
      Chain.mono (fun Q hQ => ⟨h Q hQ.1, hQ.2⟩) hc.2.2⟩

theorem Chain.append : ∀ {l₁ l₂ : List (K × (K[X][X] → K))} {S : K[X][X] → Prop},
    Chain S l₁ → Chain (fun Q => S Q ∧ ∀ c ∈ l₁, c.2 Q = 0) l₂ → Chain S (l₁ ++ l₂)
  | [], _, _, _, h => Chain.mono (fun _ hQ => ⟨hQ, by simp⟩) h
  | c :: _, _, _, h₁, h₂ => ⟨h₁.1, h₁.2.1, Chain.append h₁.2.2 (Chain.mono (fun Q hQ => ⟨hQ.1.1, by
      intro c' hc'
      rcases List.mem_cons.1 hc' with e | e
      · rw [e]; exact hQ.1.2
      · exact hQ.2 c' e⟩) h₂)⟩

theorem Chain.flatMap {A : Type} (f : A → List (K × (K[X][X] → K))) (hf : ∀ a, Chain (fun _ => True) (f a)) :
    ∀ l : List A, Chain (fun _ => True) (l.flatMap f)
  | [] => trivial
  | a :: l => by
    rw [List.flatMap_cons]
    exact Chain.append (hf a) (Chain.mono (fun _ _ => trivial) (Chain.flatMap f hf l))

theorem Inv.congr {S S' : K[X][X] → Prop} (h : ∀ Q, S Q ↔ S' Q) {g : Fin (B + 1) → K[X][X]}
    (hg : Inv D B M S g) : Inv D B M S' g := by
  rwa [← (funext fun Q => propext (h Q) : S = S')]

theorem Inv.foldl : ∀ (cs : List (K × (K[X][X] → K))) {S : K[X][X] → Prop} {g : Fin (B + 1) → K[X][X]},
    Closed S → Chain S cs → Inv D B M S g →
    Inv D B M (fun Q => S Q ∧ ∀ c ∈ cs, c.2 Q = 0) (cs.foldl (Koetter.step D B M) g)
  | [], _, _, _, _, hg => hg.congr (by simp)
  | c :: cs, _, _, hS, hc, hg => by
    rw [List.foldl_cons]
    exact (Inv.foldl cs (hS.next hc.1 hc.2.1) hc.2.2 (hg.step hS hc.1 hc.2.1)).congr
      (by intro Q; simp [and_assoc])

end Aggregate.Iop.Koetter
