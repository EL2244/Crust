import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Fidelity.Link
import Aggregate.Circuit.Statement.Fidelity.PathMeaning
import Aggregate.Circuit.Statement.Fidelity.TreeMeaning
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk

open Finset Aggregate.Circuit.Rounds

namespace Aggregate.Iop.Fidelity.Link

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem keep_turns {ι α : Type} {f : α → ι → M R α} (h : ∀ a i, Spec X σ (f a i) fun _ => True)
    (l : List ι) (a : α) : Spec X σ (turns f l a) fun _ => True := by
  induction l generalizing a with
  | nil => exact Spec.pure fun _ => trivial
  | cons i l ih => exact (bindM (h a i) fun b => ih b).mono fun _ _ _ => trivial

theorem v_halve (v : List (Lc R)) (x : Lc R) : Spec X σ (halve X.O v x) (List.Forall₂
    (fun p c => Walk.val φ σ c = Walk.val φ σ x * (Walk.val φ σ (p.getD 0 []) + Walk.val φ σ (p.getD 1 [])) +
      Walk.val φ σ (p.getD 0 [])) (chunks 2 v.length v)) :=
  spec_seq _ _ _ fun _ _ => (v_mulAdd (φ := φ) _ _ _).mono fun _ _ h => by rw [h, val_add]

theorem v_mle4 (x nu : List (Lc R)) : Spec X σ (mle X.O x nu) fun c =>
    x.length = 4 → nu.length = 2 →
      Walk.val φ σ c = ∑ b : Fin 4, eqv 2 (pv φ σ (ofList nu)) b * Walk.val φ σ (x.getD b []) := by
  by_cases hn : nu.length = 2
  · obtain ⟨n0, n1, rfl⟩ := List.length_eq_two.1 hn
    refine (bindM (bindM (v_halve (φ := φ) x n0) fun w => bindM (v_halve (φ := φ) w n1) fun u => pureM u)
      fun w => pureM (w.getLastD [])).mono ?_
    rintro - _ ⟨_, ⟨w, h1, u, h2, rfl⟩, rfl⟩ hx -
    match x, hx with
    | [a, b, c, d], _ =>
      simp only [chunks, List.length_cons, List.length_nil, List.isEmpty_cons, List.isEmpty_nil,
        List.take, List.drop, Bool.false_eq_true, if_false, if_true, List.forall₂_cons_left_iff,
        List.forall₂_nil_left_iff] at h1
      obtain ⟨p, _, hp, ⟨q, _, hq, rfl, rfl⟩, rfl⟩ := h1
      simp only [chunks, List.length_cons, List.length_nil, List.isEmpty_cons, List.isEmpty_nil,
        List.take, List.drop, Bool.false_eq_true, if_false, if_true, List.forall₂_cons_left_iff,
        List.forall₂_nil_left_iff] at h2
      obtain ⟨o, _, ho, rfl, rfl⟩ := h2
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hp hq ho
      have two := two_E X φ
      simp [Fin.sum_univ_four, eqv, prod_range_succ, pv, ofList, ho, hp, hq, Nat.testBit]
      ring
  · exact (bindM (keep_turns (fun a i => (v_halve (φ := φ) a i).mono fun _ _ _ => trivial) nu x)
      fun w => pureM (w.getLastD [])).mono fun _ _ _ _ h => absurd h hn

theorem v_sides (side v0 x y v1 want : Lc R) : Spec X σ (sides X.O side v0 x y v1 want) fun _ =>
    Walk.val φ σ want = (1 + Walk.val φ σ side) * Walk.val φ σ v0 +
      Walk.val φ σ side * (1 + Walk.val φ σ x) * (1 + Walk.val φ σ y) * Walk.val φ σ v1 := by
  refine (bindM (v_prod (φ := φ) _) fun b => v_assertMul (φ := φ) side _ _).mono ?_
  rintro - h1 ⟨b, hb, h⟩
  simp only [val_add, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, val_compl h1] at hb h
  rw [hb] at h
  linear_combination -h - Walk.val φ σ v0 * two_E X φ

theorem v_tableRows (rb : Pt R) (x : List (Lc R)) (claim : Lc R) :
    Spec X σ (tableRows X.O rb x claim) fun _ =>
      ∏ b : Fin 4, (1 + Walk.val φ σ (rb b) * Walk.val φ σ (x.getD b [])) = Walk.val φ σ claim := by
  refine (bindM (spec_seq _ (fun b c => Walk.val φ σ c = Walk.val φ σ (rb b) * Walk.val φ σ (x.getD b []) +
    Walk.val φ σ (one X.O)) _ fun b _ => v_mulAdd (φ := φ) _ _ _) fun f =>
    bindM (v_mul (φ := φ) _ _) fun a => bindM (v_mul (φ := φ) _ _) fun b =>
    v_assertMul (φ := φ) a b claim).mono ?_
  rintro - h1 ⟨f, hf, a, ha, b, hb, h⟩
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, val_one h1] at hf
  obtain ⟨f0, _, e0, ⟨f1, _, e1, ⟨f2, _, e2, ⟨f3, _, e3, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hf
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb
  rw [← h, ha, hb, e0, e1, e2, e3, Fin.prod_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

theorem t_reads_each (H : Steps X σ) (c : ℕ → ℕ) (l : List ℕ) :
    SpecT X σ (seqT (fun i => do lift (flush X.O); readEs X.O (c i)) l) fun m w m' =>
      w.flatten.length = (l.map c).sum ∧ Reads X σ m w.flatten m' := by
  induction l with
  | nil => exact monoT (pureT _) fun _ _ _ _ h => by rw [h.1, h.2]; exact ⟨rfl, .nil _⟩
  | cons i l ih =>
    refine monoT (bindT (bindT (liftT spec_flush) fun _ => t_readEs H (c i)) fun a =>
      bindT ih fun r => pureT (a :: r)) ?_
    rintro - m _ _ ⟨a, m₁, ⟨_, _, ⟨-, rfl⟩, ha, h1⟩, r, m₂, ⟨hl, h2⟩, rfl, rfl⟩
    exact ⟨by simp only [List.flatten_cons, List.length_append, ha, hl, List.map_cons, List.sum_cons],
      h1.append h2⟩

theorem t_readSlots (H : Steps X σ) :
    SpecT X σ (readSlots X.O) fun m l m' => l.length = 25 ∧ Reads X σ m l m' := by
  refine monoT (bindT (bindT (t_reads_each H (fun i => min 4 (25 - i * 4)) (List.range 7)) fun r =>
    bindT (liftT spec_flush) fun _ => pureT r) fun w => pureT w.flatten) ?_
  rintro - m _ _ ⟨_, _, ⟨w, m₁, ⟨hl, h⟩, _, _, ⟨-, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
  exact ⟨hl.trans (by decide), h⟩

theorem charTwo (X : Model K R) (φ : R →ₐ[K] E) : CharP E 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (two_E X φ)

theorem sq_add (X : Model K R) (φ : R →ₐ[K] E) (a b : E) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have := two_E X φ; linear_combination (a * b) * this

theorem sq_inj (X : Model K R) (φ : R →ₐ[K] E) {a b : E} (h : a ^ 2 = b ^ 2) : a = b := by
  have : (a + b) ^ 2 = 0 := by rw [sq_add X φ, h]; linear_combination (b ^ 2) * two_E X φ
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linear_combination this - b * two_E X φ

section Roots
variable [Fintype E]

theorem sqrt_sq (X : Model K R) (φ : R →ₐ[K] E) (x : E) : XLink.sqrt x ^ 2 = x := by
  have := charTwo X φ
  obtain ⟨n, -, hn⟩ := FiniteField.card E 2
  have h2 : Fintype.card E / 2 * 2 = Fintype.card E := by
    rw [hn]; obtain ⟨k, hk⟩ : ∃ k, (n : ℕ) = k + 1 := ⟨n - 1, by have := n.pos; omega⟩
    rw [hk, pow_succ]; omega
  rw [XLink.sqrt, ← pow_mul, h2, FiniteField.pow_card]

theorem sqrt_eq (X : Model K R) (φ : R →ₐ[K] E) {a b : E} (h : a ^ 2 = b) : a = XLink.sqrt b :=
  sq_inj X φ (by rw [h, sqrt_sq X φ])

theorem sqrt_one_add (X : Model K R) (φ : R →ₐ[K] E) (x : E) :
    XLink.sqrt (1 + x) = 1 + XLink.sqrt x :=
  (sqrt_eq X φ (by rw [sq_add X φ, sqrt_sq X φ, one_pow])).symm

theorem iter_sqrt_one_add (X : Model K R) (φ : R →ₐ[K] E) (e : ℕ) (x : E) :
    XLink.sqrt^[e] (1 + x) = 1 + XLink.sqrt^[e] x := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sqrt_one_add X φ, ih]

theorem v_sqrtHint (v : Lc R) :
    Spec X σ (sqrtHint X.O v) fun r => Walk.val φ σ r = XLink.sqrt (Walk.val φ σ v) :=
  (spec_sqrtHint v).mono fun _ _ h => sqrt_eq X φ (by
    rw [Walk.val, Walk.val, ← map_pow, (h _).2 rfl])

theorem v_ladder (n : ℕ) (x : Lc R) : Spec X σ (ladder X.O n x) fun l =>
    l.length = n ∧ ∀ e < n, Walk.val φ σ (l.getD e []) = XLink.sqrt^[e] (Walk.val φ σ x) := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    match n with
    | 0 => exact Spec.pure fun _ => ⟨rfl, by simp⟩
    | 1 => exact Spec.pure fun _ => ⟨rfl, fun e he => by
        obtain rfl : e = 0 := by omega
        rfl⟩
    | n + 2 =>
      refine (bindM (v_sqrtHint (φ := φ) x) fun s => bindM (ih (n + 1) (by omega) s) fun l =>
        pureM (x :: l)).mono ?_
      rintro - - ⟨s, hs, l, ⟨hl, he⟩, rfl⟩
      refine ⟨by simp [hl], fun e he' => ?_⟩
      cases e with
      | zero => rfl
      | succ e =>
        rw [List.getD_cons_succ, he e (by omega), hs, ← Function.iterate_succ_apply]

end Roots

theorem range_at {n i : ℕ} {done rest : List ℕ} (e : List.range n = done ++ i :: rest) :
    i = done.length ∧ i < n := by
  have hl : done.length < n := by have := congrArg List.length e; simp at this; omega
  have := congrArg (fun l => l[done.length]?) e
  simp only [List.getElem?_range hl, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.some.injEq] at this
  omega

theorem fold_range {α : Type} (f : α → ℕ → M R α) (I : ℕ → α → Prop) (n : ℕ) (a : α)
    (h : ∀ i < n, ∀ b, Spec X σ (f b i) fun c => I i b → I (i + 1) c) :
    Spec X σ (eachFold X.O (List.range n) a f) fun r => I 0 a → I n r :=
  (spec_eachFold f (fun done b => I done.length b) (List.range n) a fun done i rest b e => by
    obtain ⟨rfl, hi⟩ := range_at e
    simpa using h _ hi b).mono fun _ _ hr => by simpa using hr

theorem v_powers (h : Lc R) (n : ℕ) : Spec X σ (turns (fun a _ => sq X.O a) (List.range n) h)
    fun c => Walk.val φ σ c = Walk.val φ σ h ^ 2 ^ n :=
  (spec_turns _ (fun done a => Walk.val φ σ a = Walk.val φ σ h ^ 2 ^ done.length) (List.range n)
    (fun done i rest b _ => (v_sq (φ := φ) b).mono fun _ _ hc hb => by
      rw [hc, hb, List.length_append, List.length_singleton, ← pow_mul, ← pow_succ])
    (List.range n) [] h rfl).mono fun _ _ hr => by simpa using hr (by simp)

theorem v_turn [Fintype E] (g : Lc R) (z : Pt R) : Spec X σ (eachFold X.O (List.range 23) (z 23)
    fun claim i => do
      let s ← sqrtHint X.O claim
      mulAdd X.O g s (z (22 - i))) fun c => Walk.val φ σ c = XLink.horner (Walk.val φ σ g) (pv φ σ z) 23 := by
  refine (fold_range _ (fun i c => Walk.val φ σ c = XLink.horner (Walk.val φ σ g) (pv φ σ z) i) 23 _
    fun i _ b => ?_).mono fun _ _ h => h rfl
  refine (bindM (v_sqrtHint (φ := φ) b) fun s => v_mulAdd (φ := φ) g s _).mono ?_
  rintro c - ⟨s, hs, hc⟩ hb
  rw [hc, hs, hb, XLink.horner, add_comm]; rfl

theorem v_horner [Fintype E] (g h : Lc R) (y : List (Lc R)) : Spec X σ (horner X.O g h y) fun c =>
    Walk.val φ σ c = XLink.horner (Walk.val φ σ g) (Function.update (pv φ σ (ofList y)) 5
      (Walk.val φ σ (y.getD 5 []) + Walk.val φ σ h ^ 32 * Walk.val φ σ (y.getD 24 []))) 23 := by
  refine (bindM (v_powers (φ := φ) h 5) fun hh => bindM (v_mul (φ := φ) hh (y.getD 24 [])) fun t =>
    v_turn (φ := φ) g (Tree.put (ofList y) 5 (add X.O (y.getD 5 []) t))).mono ?_
  rintro c - ⟨hh, h1, t, h2, hc⟩
  rw [hc, pv_put, val_add, h2, h1]; rfl

theorem v_running (l : List (Lc R)) (w : Lc R) : Spec X σ (running X.O l w) fun r =>
    r.length = l.length + 1 ∧ ∀ e ≤ l.length,
      Walk.val φ σ (r.getD e []) = Walk.val φ σ w * ∏ i ∈ range e, Walk.val φ σ (l.getD i []) := by
  induction l generalizing w with
  | nil => exact Spec.pure fun _ => ⟨rfl, fun e he => by
      obtain rfl : e = 0 := by simpa using he
      simp⟩
  | cons x l ih =>
    refine (bindM (v_mul (φ := φ) w x) fun t => bindM (ih t) fun r => pureM (w :: r)).mono ?_
    rintro - - ⟨t, ht, r, ⟨hl, hr⟩, rfl⟩
    refine ⟨by simp [hl], fun e he => ?_⟩
    cases e with
    | zero => simp
    | succ e =>
      rw [List.getD_cons_succ, hr e (by simpa using he), ht, prod_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

theorem getD_of_forall₂ {α : Type} {P : ℕ → α → Prop} {n : ℕ} {l : List α} (d : α)
    (h : List.Forall₂ P (List.range n) l) : l.length = n ∧ ∀ e < n, P e (l.getD e d) := by
  have hl : l.length = n := by simpa using h.length_eq.symm
  refine ⟨hl, fun e he => ?_⟩
  have := (List.forall₂_iff_get.1 h).2 e (by simpa using he) (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show e < l.length by omega)] using this

noncomputable def factor [Fintype E] (pr pt : ℕ → E) (e k : ℕ) : E := 1 + XLink.sqrt^[e] (pr k) + pt k

def Rungs [Fintype E] (φ : R →ₐ[K] E) (σ : ℕ → K) (g : E) (pr pt : ℕ → E) (ks : List ℕ)
    (w : List (Lc R)) : Prop :=
  w.length = 24 ∧ ∀ e < 24, Walk.val φ σ (w.getD e []) =
    (∏ i ∈ range e, XLink.sqrt^[i] g) * (ks.map (factor pr pt e)).prod

theorem v_first [Fintype E] (g : Lc R) (r pt : Pt R) (w : List (Lc R)) :
    Spec X σ (rung X.O g r pt w none) (Rungs φ σ (Walk.val φ σ g) (pv φ σ r) (pv φ σ pt) []) := by
  refine (bindM (v_ladder (φ := φ) 24 g) fun l => bindM (v_mul (φ := φ) (one X.O) (one X.O)) fun w0 =>
    v_running (φ := φ) (l.take 23) w0).mono ?_
  rintro c h1 ⟨l, ⟨hl, he⟩, w0, h0, hc, hr⟩
  have ht : (l.take 23).length = 23 := by simp [hl]
  refine ⟨by omega, fun e he' => ?_⟩
  rw [hr e (by omega), h0, val_one h1, one_mul, one_mul, List.map_nil, List.prod_nil, mul_one]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [← he i (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega)]

theorem v_next [Fintype E] (g : Lc R) (r pt : Pt R) (w : List (Lc R)) (k : ℕ) :
    Spec X σ (rung X.O g r pt w (some k)) fun c => ∀ ks,
      Rungs φ σ (Walk.val φ σ g) (pv φ σ r) (pv φ σ pt) ks w →
        Rungs φ σ (Walk.val φ σ g) (pv φ σ r) (pv φ σ pt) (ks ++ [k]) c := by
  refine (bindM (v_ladder (φ := φ) 24 (compl X.O (r k))) fun l => spec_seq _
    (fun e c => Walk.val φ σ c = Walk.val φ σ (w.getD e []) * Walk.val φ σ (add X.O (l.getD e []) (pt k))) _
    fun e _ => v_mul (φ := φ) _ _).mono ?_
  rintro c h1 ⟨l, ⟨-, he⟩, hc⟩ ks hw
  obtain ⟨hl, hc⟩ := getD_of_forall₂ [] hc
  refine ⟨hl, fun e he' => ?_⟩
  rw [hc e he', hw.2 e he', val_add, he e he', val_compl h1, iter_sqrt_one_add X φ, List.map_append,
    List.prod_append, mul_assoc]
  simp [factor, pv]

theorem v_rungs [Fintype E] (g : Lc R) (r pt : Pt R) (ks : List ℕ) :
    Spec X σ (eachFold X.O (none :: ks.map some) [] (rung X.O g r pt))
      (Rungs φ σ (Walk.val φ σ g) (pv φ σ r) (pv φ σ pt) ks) := by
  refine (spec_eachFold _ (fun done w => done ≠ [] →
    Rungs φ σ (Walk.val φ σ g) (pv φ σ r) (pv φ σ pt) (done.filterMap id) w) _ _
    fun done i rest b e => ?_).mono fun _ _ h => by simpa using h (fun h => absurd rfl h) (by simp)
  cases done with
  | nil =>
    obtain rfl : i = none := by simpa using (List.cons.inj e).1.symm
    exact (v_first (φ := φ) g r pt b).mono fun _ _ h _ _ => h
  | cons d done =>
    have : i ∈ ks.map some := by rw [(List.cons.inj e).2]; simp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 this
    exact (v_next (φ := φ) g r pt b k).mono fun _ _ h hb _ => by
      rw [List.filterMap_append]; exact h _ (hb (by simp))

theorem v_slots (P : RoundClaims X σ) (v : List (Lc R)) (p : Pt R) :
    Spec X σ (slots X.O v (Tree.toList 5 p)) fun c => v.length = 25 →
      Walk.val φ σ c = ∑ o ∈ range 25, eqv 5 (pv φ σ p) o * Walk.val φ σ (v.getD o []) := by
  refine (P.foldList _ _).mono fun c _ h hv => ?_
  have hp : (Tree.toList 5 p).length = 5 := by simp [Tree.toList]
  rw [Walk.val, h.2, hp, map_sum]
  refine (sum_subset (s₁ := range 25) (range_subset_range.2 (by norm_num)) fun j _ hj => ?_).symm.trans
    (sum_congr rfl fun j hj => ?_)
  · have : 25 ≤ j := by simpa using hj
    rw [evs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate]
    split_ifs <;> simp
  · have := mem_range.1 hj
    rw [map_mul, map_eqv, evs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
    congr 1

theorem v_twist [Fintype E] (P : RoundClaims X σ) (g h : Lc R) (y0 : List (Lc R))
    (fs r pt sp : Pt R) (value claim p a : Lc R) :
    Spec X σ (twist X.O g h y0 fs r pt sp value claim p a) fun _ => y0.length = 25 →
      Walk.val φ σ value + 1 = ∑ o : Fin 25, eqv 5 (pv φ σ fs) o * Walk.val φ σ (y0.getD o []) ∧
      Walk.val φ σ claim = XLink.wp (Walk.val φ σ g) (Walk.val φ σ h) (pv φ σ r) (pv φ σ pt) (pv φ σ sp) *
        Walk.val φ σ a * (Walk.val φ σ p + 1) := by
  refine (bindM (v_rungs (φ := φ) g r pt [5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12]) fun w =>
    bindM (v_mul (φ := φ) h (w.getD 5 [])) fun t =>
    bindM (spec_each _ (fun (x : List (Lc R) × Pt R) c => x.1.length = 25 →
      Walk.val φ σ c = ∑ o ∈ range 25, eqv 5 (pv φ σ x.2) o * Walk.val φ σ (x.1.getD o []))
      [(y0, fs), (w ++ [t], sp)] fun x _ => v_slots P x.1 x.2) fun two =>
    bindM (v_assertEq (φ := φ) (two.getD 0 []) (compl X.O value)) fun _ =>
    bindM (v_mul (φ := φ) (two.getD 1 []) a) fun u =>
    v_assertMul (φ := φ) u (compl X.O p) claim).mono ?_
  rintro - h1 ⟨w, ⟨hl, hw⟩, t, ht, two, h2, _, he, u, hu, hc⟩ hy
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h2
  obtain ⟨s0, _, e0, ⟨s1, _, e1, rfl, rfl⟩, rfl⟩ := h2
  simp only [List.getD_cons_zero, List.getD_cons_succ] at he hu
  rw [val_compl h1] at he hc
  refine ⟨?_, ?_⟩
  · rw [add_comm, ← he, e0 hy]
    exact (Fin.sum_univ_eq_sum_range (fun o => eqv 5 (pv φ σ fs) o * Walk.val φ σ (y0.getD o [])) 25).symm
  · rw [← hc, hu, e1 (by simp [hl]), add_comm 1]
    congr 2
    refine sum_congr rfl fun o ho => ?_
    have ho' := mem_range.1 ho
    have all (e : ℕ) : ([5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12].map
        (factor (pv φ σ r) (pv φ σ pt) e)).prod = ∏ k ∈ range 13, factor (pv φ σ r) (pv φ σ pt) e k := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, prod_range_succ,
        prod_range_zero]
      ring
    rw [mul_assoc, List.getD_eq_getElem?_getD]
    congr 1
    by_cases h24 : o = 24
    · subst h24
      rw [List.getElem?_append_right (by omega), hl]
      show Walk.val φ σ t = _
      rw [ht, hw 5 (by norm_num), all, XLink.cs, if_neg (by norm_num), ← mul_assoc, mul_comm (Walk.val φ σ h)]
      rfl
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hw o (by omega), all,
        XLink.cs, if_pos (by omega), ex, if_neg h24]
      rfl

theorem v_merged (n : ℕ) (tp rt : Pt R) (dv : Lc R) : Spec X σ (merged X.O n tp rt dv) fun o =>
    ∀ tp' rt' : ℕ → E, Ag φ σ (n + 6) tp' tp → Ag φ σ (n + 6) rt' rt →
      ∏ k ∈ range (n + 6), (1 + tp' k + rt' k) ≠ 0 ∧
      Tree.St φ σ (n + 2) o (Walk.val φ σ dv * (∏ k ∈ range (n + 6), (1 + tp' k + rt' k))⁻¹,
        XLink.cat n (fun k => tp' k * rt' k * (1 + tp' k + rt' k)⁻¹)
          (XLink.frm (n + 4) fun k => tp' k * rt' k * (1 + tp' k + rt' k)⁻¹)) := by
  let I (i : ℕ) (s : Lc R × Pt R) : Prop :=
    Walk.val φ σ s.1 = ∏ k ∈ range i, (1 + Walk.val φ σ (tp k) + Walk.val φ σ (rt k)) ∧ ∀ k < i,
      Walk.val φ σ (s.2 k) * (1 + Walk.val φ σ (tp k) + Walk.val φ σ (rt k)) = Walk.val φ σ (tp k) * Walk.val φ σ (rt k)
  have step : ∀ i < n + 6, ∀ b, Spec X σ (mergeAt X.O tp rt b i) fun c => I i b → I (i + 1) c := by
    intro i _ b
    refine (bindM (v_mul (φ := φ) (tp i) (rt i)) fun m => bindM spec_hintE fun o =>
      bindM (v_assertMul (φ := φ) o (eq1 X.O (tp i) (rt i)) m) fun _ =>
      bindM (v_mul (φ := φ) b.1 (eq1 X.O (tp i) (rt i))) fun k => pureM (k, Tree.put b.2 i o)).mono ?_
    rintro - h1 ⟨m, hm, o, -, _, ho, k, hk, rfl⟩ ⟨e1, e2⟩
    rw [val_eq1 h1] at ho hk
    refine ⟨by rw [hk, e1, prod_range_succ], fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; simp only [Tree.put, if_true]; rw [ho, hm]
    · simp only [Tree.put, if_neg hji]; exact e2 j (by omega)
  refine (bindM (fold_range _ I (n + 6) (one X.O, fun _ => []) step) fun s =>
    bindM (v_inv (φ := φ) s.1) fun _ => bindM spec_hintE fun claim =>
    bindM (v_assertMul (φ := φ) claim s.1 dv) fun _ =>
    pureM (claim, cat n s.2 (frm (n + 4) s.2))).mono ?_
  rintro - h1 ⟨s, hs, _, h0, claim, -, _, hc, rfl⟩ tp' rt' a1 a2
  obtain ⟨e1, e2⟩ := hs ⟨by simp [val_one h1], fun k hk => by omega⟩
  have e : ∏ k ∈ range (n + 6), (1 + tp' k + rt' k) = Walk.val φ σ s.1 := by
    rw [e1]; exact prod_congr rfl fun k hk => by rw [a1 k (mem_range.1 hk), a2 k (mem_range.1 hk)]
  have q : ∀ k < n + 6, tp' k * rt' k * (1 + tp' k + rt' k)⁻¹ = Walk.val φ σ (s.2 k) := fun k hk => by
    have := prod_ne_zero_iff.1 (e1 ▸ h0) k (mem_range.2 hk)
    rw [a1 k hk, a2 k hk, ← e2 k hk, mul_inv_cancel_right₀ this]
  refine ⟨e ▸ h0, by rw [e, ← hc, mul_inv_cancel_right₀ h0], fun k hk => ?_⟩
  simp only [XLink.cat, XLink.frm, cat, frm]
  split_ifs with h
  · exact q k (by omega)
  · exact q _ (by omega)

end Aggregate.Iop.Fidelity.Link
