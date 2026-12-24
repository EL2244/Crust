import DepthBound.Later
import DepthBound.SaltLinks
/-! Theorem 2 for attackers with diagonal queries. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit W M K : Type} {h R : ℕ} [Fintype Pos] [Fintype X] [Fintype Y] [Nonempty Y] [Fintype W]
  {F : Format Pos X Sym Dg Y h R} {B : ∀ r, F.Pre r → Finset Y} (C : Core W X Y) {T D L Q n : ℕ} {p ε δ : ℝ}
  (fl : F.Flat p) (small : T * p ≤ 1 / 2 ^ 20) (q : ∀ w, ∑ s ∈ range C.S, C.wid s w ≤ T)

variable {mem : W → M} (Λ : Ledger mem C.stage K (Record Pos X Y Last) n δ) (σ : Salting F K) (P : Iop F Last Wit)
/-- The record π, appended at stage s, is under a live salt that was drawn at stage s0. -/
def Live (D s : ℕ) (π : Record Pos X Y Last) (m : M) (s0 : ℕ) : Prop :=
  ∃ l ρ, Λ.salt l m = some (s0, ρ) ∧ s0 ≤ s ∧ s ≤ s0 + D ∧ σ.Under π ρ
/-- The records whose earliest live salt was drawn in slab i, the stages iD to (i + 1)D − 1. -/
def slab (D i : ℕ) (m : M) : Finset (Σ _ : ℕ, Record Pos X Y Last) :=
  ((range (C.S + 1)).sigma fun s => Λ.recs s m).filter fun a => σ.Accepting P a.2 ∧
    ∃ s0, Live C Λ σ D a.1 a.2 m s0 ∧ (∀ s' < s0, ¬ Live C Λ σ D a.1 a.2 m s') ∧ s0 / D = i
/-- The filter of slab i at stage s: an input of the walk holds a salt drawn from stage iD to stage s. -/
def recent (D i s : ℕ) (w : W) (S : X → Prop) : Prop :=
  ∃ l s0 ρ x, Λ.salt l (mem w) = some (s0, ρ) ∧ s0 ≤ s ∧ i * D ≤ s0 ∧ S x ∧ σ.fld x = ρ

section plain
omit [Fintype Pos] [Fintype X] [Fintype Y] [Nonempty Y]
theorem slab_time (D0 : 0 < D) {i m a} (k : a ∈ slab C Λ σ P D i m) : a.1 ≤ min ((i + 2) * D - 1) C.S := by
  obtain ⟨j, -, s0, ⟨_, _, _, _, le, _⟩, -, rfl⟩ := mem_filter.1 k
  have := mem_range.1 (mem_sigma.1 j).1
  have := Nat.lt_div_mul_add (a := s0) D0
  rw [add_mul]; omega
theorem slab_kept (D0 : 0 < D) (i : ℕ) : C.Kept (min ((i + 2) * D - 1) C.S) fun w => slab C Λ σ P D i (mem w) := by
  intro t lt w' w k
  have live : ∀ s < t, ∀ π s0, Live C Λ σ D s π (mem w') s0 ↔ Live C Λ σ D s π (mem w) s0 := fun s hs π s0 =>
    exists₂_congr fun l ρ => and_congr_left fun a => Λ.keep_salt t w' w k l s0 (a.1.trans_lt hs) ρ
  have e : ∀ a : Σ _ : ℕ, Record Pos X Y Last, a.1 < t → (a ∈ slab C Λ σ P D i (mem w') ↔ a ∈ slab C Λ σ P D i (mem w)) :=
    fun a hs => by simp only [slab, mem_filter, mem_sigma, Λ.keep_recs t w' w k _ hs, live _ hs]
  exact Finset.ext fun a => ⟨fun c => (e a ((slab_time C Λ σ P D0 c).trans_lt lt)).1 c,
    fun c => (e a ((slab_time C Λ σ P D0 c).trans_lt lt)).2 c⟩
theorem slab_sum (rq : Λ.Records C.S Q) (I : Finset ℕ) (m : M) : ∑ i ∈ I, (slab C Λ σ P D i m).card ≤ Q := by
  rw [← card_biUnion (t := fun i => slab C Λ σ P D i m) fun i _ j _ ne => disjoint_filter.2 fun a _ ⟨_, s, l, f, e⟩ ⟨_, s', l', f', e'⟩ => ne (by
    rw [← e, ← e', le_antisymm (not_lt.1 fun c => f s' c l') (not_lt.1 fun c => f' s c l)])]
  refine (card_le_card (biUnion_subset.2 fun i _ => filter_subset _ _)).trans ?_
  rw [card_sigma]; exact rq m
theorem two_slabs (D0 : 0 < D) (I : Finset ℕ) (S : ℕ) {f : ℕ → ℝ} (f0 : ∀ s, 0 ≤ f s) :
    ∑ i ∈ I, ∑ s ∈ Ico (min (i * D) S) (min ((i + 2) * D - 1) S), f s ≤ 2 * ∑ s ∈ range S, f s := by
  rw [sum_comm' (t' := range S) (s' := fun s => I.filter fun i => s ∈ Ico (min (i * D) S) (min ((i + 2) * D - 1) S))
    fun i s => by simp only [mem_filter, mem_Ico, mem_range]; constructor <;> intro a <;> simp only [a, true_and, and_true]
                  omega, mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (f0 s)
  have : (I.filter fun i => s ∈ Ico (min (i * D) S) (min ((i + 2) * D - 1) S)) ⊆ {s / D, s / D - 1} := fun i hi => by
    have a := mem_Ico.1 (mem_filter.1 hi).2
    have := mem_range.1 hs
    have b : i ≤ s / D := (Nat.le_div_iff_mul_le D0).2 (by omega)
    have c : s / D < i + 2 := (Nat.div_lt_iff_lt_mul D0).2 (by omega)
    simp only [mem_insert, mem_singleton]; omega
  exact_mod_cast (card_le_card this).trans card_le_two
end plain

omit [Fintype Pos] [Fintype X] in
theorem recent_hit {D i s : ℕ} {w : W} {Γ : DB X Y} {r} {N : X → Pos → Dg → Prop} (g : G F B N (recent C Λ σ D i s w) r Γ)
    (n : ¬ Hit C Λ σ s (w, Γ)) : ∃ z, F.pos z = F.e r ∧ F.Complete N Γ z ∧ (∃ l s0 ρ x, Λ.salt l (mem w) = some (s0, ρ) ∧
      s0 < s ∧ i * D ≤ s0 ∧ F.Reach N Γ z x ∧ σ.fld x = ρ) ∧
      ∃ y, Γ z = some y ∧ y ∈ B r (F.pre r (F.syms N Γ z) (F.chals N Γ z (Classical.arbitrary Y))) := by
  obtain ⟨z, a, b, ⟨l, s0, ρ, x, c, le, d, k, e⟩, y, f⟩ := g
  refine ⟨z, a, b, ⟨l, s0, ρ, x, c, le.lt_of_ne fun j => n ⟨l, ρ, x, j ▸ c, ?_, e⟩, d, k, e⟩, y, f⟩
  cases k with
  | top => simp [f.1]
  | down _ u _ => simp [u]

variable {ct : Pos → Y → Y} (ht : ∀ a y, F.dig (ct a y) = F.dig y)
include fl small q ht in
/-- While the salts of slab i are live. -/
theorem window (l : (P.wide ct).Lucky ε B) (D0 : 0 < D) (i : ℕ) {T' : ℝ}
    (hT : ∑ s ∈ Ico (min (i * D) C.S) (min ((i + 2) * D - 1) C.S), C.fex (fun s b => ¬ Hit C Λ σ s b)
      (fun _ b => ¬ CL F b.2) (fun _ _ _ => 0) s 0 (fun w _ => C.wid s w) ≤ T') :
    nm (cut (fun b => ∃ a ∈ slab C Λ σ P D i (mem b.1), FF P σ.Names ct a.2 b.2) (clean C Λ σ (min ((i + 2) * D - 1) C.S)))
      ≤ √(6 * (2 * D : ℕ) * T' * ε) + √((6.03 * Fintype.card Pos + 21 * (h - 1 : ℕ)) * (2 * D : ℕ) * T' * T * p) := by
  refine le_trans (Real.le_sqrt_of_sq_le (cut_union univ fun b ne ⟨a, ha, f⟩ => ?_))
    (rounds_flow C fl small q σ.links l.few _ _ (s0 := min (i * D) C.S) (by rw [add_mul]; omega) (min_le_right _ _)
      (recent C Λ σ D i) (fun r b ne g => ?_) (fun s _ r w' w Γ k n g => ?_) (fun s d _ => s = i * D + d)
      (fun _ _ _ _ _ _ _ => rfl) (fun s hs _ _ => ⟨s - i * D, ?_⟩) (fun _ _ _ _ a b => by omega)
      (fun _ _ _ _ a b => a.trans b.symm) hT)
  · have t := slab_time C Λ σ P D0 ha
    obtain ⟨-, acc, s0, ⟨j, ρ, c, le, -, k, k1, k2, k3, k4⟩, -, e⟩ := mem_filter.1 ha
    obtain ⟨r, g⟩ := (fail_bad_short ht σ.links l acc.opens f.2 f.1 (Φ := recent C Λ σ D i (min ((i + 2) * D - 1) C.S) b.1)
      fun S hS => ⟨j, s0, ρ, _, c, le.trans t, e ▸ Nat.div_mul_le_self s0 D, hS _ k3 (σ.c_below k1 k2), k4⟩).resolve_left
      (flow_cl C _ _ b ne)
    exact ⟨r, mem_univ _, g⟩
  · obtain ⟨_, -, -, ⟨_, s0, _, _, -, a, c, -⟩, -⟩ := recent_hit C Λ σ g (C.flow_on _ _ _ b ne)
    omega
  · obtain ⟨z, a, b, ⟨j, s0, ρ, x, c, lt, d⟩, e⟩ := recent_hit C Λ σ g n
    exact ⟨z, a, b, ⟨j, s0, ρ, x, (Λ.keep_salt _ w' w k j s0 lt ρ).1 c, Nat.le_of_lt_succ lt, d⟩, e⟩
  · have := mem_Ico.1 hs
    rw [add_mul] at this
    omega

variable (δ0 : 0 ≤ δ) (d : ∀ w, ((range C.S).filter fun s => C.wid s w ≠ 0).card ≤ L)
include fl small q ht d in
/-- Adding up the slabs. -/
theorem slabs_le (l : (P.wide ct).Lucky ε B) (D0 : 0 < D) (rq : Λ.Records C.S Q) :
    nm (cut (fun b => ∃ i : Fin (C.S + 1), ∃ a ∈ slab C Λ σ P D i (mem b.1), FF P σ.Names ct a.2 b.2) (clean C Λ σ C.S))
      ≤ √(24 * D * T * ε) + √(4 * (6.03 * Fintype.card Pos + 27 * h) * D * T ^ 2 * p)
        + √((6.03 * Fintype.card Pos + 27 * h) * Q * L * T * p) := by
  have p0 := fl.nonneg
  have e0 := eps_nonneg l.few
  let ex : ℕ → (W → ℝ) → ℝ := fun s f =>
    C.fex (fun s b => ¬ Hit C Λ σ s b) (fun _ b => ¬ CL F b.2) (fun _ _ _ => 0) s 0 fun w _ => f w
  have ex0 : ∀ s (f : W → ℝ), (∀ w, 0 ≤ f w) → 0 ≤ ex s f := fun s f f0 =>
    sum_nonneg fun b _ => mul_nonneg (f0 _) (sq_nonneg _)
  let t1 : ℕ → ℝ := fun i => ∑ s ∈ Ico (min (i * D) C.S) (min ((i + 2) * D - 1) C.S), ex s fun w => C.wid s w
  let t2 : ℕ → ℝ := fun i => ∑ s ∈ Ico (min ((i + 2) * D - 1) C.S) C.S,
    ex s fun w => (slab C Λ σ P D i (mem w)).card * C.wid s w
  have t10 : ∀ i, 0 ≤ t1 i := fun i => sum_nonneg fun s _ => ex0 _ _ fun _ => Nat.cast_nonneg _
  have t20 : ∀ i, 0 ≤ t2 i := fun i => sum_nonneg fun s _ => ex0 _ _ fun _ => by positivity
  have tot : ∑ s ∈ range C.S, ex s (fun w => C.wid s w) ≤ T := C.fex_budget _ _ _ C.S (f := fun s w => C.wid s w)
    (fun _ _ => Nat.cast_nonneg _) (fun s t lt w' w k => by simp only [C.keep t w' w k s lt])
    (fun w => by exact_mod_cast q w) (Nat.cast_nonneg _)
  have s1 : ∑ i : Fin (C.S + 1), t1 i ≤ 2 * T := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (two_slabs D0 _ _ fun s => ex0 _ _ fun _ => Nat.cast_nonneg _).trans (by linarith)
  have s2 : ∑ i : Fin (C.S + 1), t2 i ≤ Q * T := by
    rw [Fin.sum_univ_eq_sum_range]
    refine (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (t := range C.S)
      (fun s hs => mem_range.2 (mem_Ico.1 hs).2) fun s _ _ => ex0 _ _ fun _ => by positivity).trans ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum fun s _ => ?_) ((mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left tot (Nat.cast_nonneg Q)))
    simp only [ex, Core.fex, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [← sum_mul, ← sum_mul, ← mul_assoc]
    gcongr
    exact_mod_cast slab_sum C Λ σ P rq _ _
  have h1 : (21 * (h - 1 : ℕ) : ℝ) ≤ 27 * h := by exact_mod_cast (by omega : 21 * (h - 1) ≤ 27 * h)
  refine (Real.le_sqrt_of_sq_le (cut_union univ fun b _ ⟨i, k⟩ => ⟨i, mem_univ _, k⟩)).trans
    ((l2_triangle (univ : Finset Bool) (A := fun i : Fin (C.S + 1) => √(6 * (2 * D : ℕ) * t1 i * ε))
      (b := fun γ i => if γ then √((6.03 * Fintype.card Pos + 21 * (h - 1 : ℕ)) * (2 * D : ℕ) * t1 i * T * p)
        else √((6.03 * Fintype.card Pos + 27 * h) * L * p * t2 i)) (fun _ => nm_nonneg _) fun i => ?_).trans ?_)
  · refine (later C _ _ fl small q d σ.links ht P (fun w => slab C Λ σ P D i (mem w)) Sigma.snd (min_le_right _ _)
      (slab_kept C Λ σ P D0 i)).trans ?_
    rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, ← add_assoc]
    exact add_le_add (window C fl small q Λ σ P ht l D0 i le_rfl) le_rfl
  · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    rw [← add_assoc, sum_congr rfl fun i _ => Real.sq_sqrt (by have := t10 i; positivity),
      sum_congr rfl fun i _ => Real.sq_sqrt (by have := t10 i; positivity),
      sum_congr rfl fun i _ => Real.sq_sqrt (by have := t20 i; positivity)]
    simp only [← sum_mul, ← mul_sum]
    have : 0 ≤ ∑ i : Fin (C.S + 1), t1 i := sum_nonneg fun i _ => t10 i
    push_cast
    refine add_le_add (add_le_add (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)) (Real.sqrt_le_sqrt ?_)
    · calc _ ≤ 6 * (2 * D) * (2 * T) * ε := by gcongr
        _ = _ := by ring
    · calc _ ≤ (6.03 * Fintype.card Pos + 27 * h) * (2 * D) * (2 * T) * T * p := by gcongr
        _ = _ := by ring
    · calc _ ≤ (6.03 * Fintype.card Pos + 27 * h) * L * p * (Q * T) := by gcongr
        _ = _ := by ring

include fl small q ht δ0 d in
theorem core_salted {P : Iop F Last Wit} (re : (P.wide ct).RoundErrors ε) (D0 : 0 < D) (rq : Λ.Records C.S Q)
    (log : M → Finset (X × Y)) (lc : ∀ m, (log m).card ≤ T)
    (tr : ∀ H w, C.final H w ≠ 0 → ∀ q ∈ log (mem w), F.short ct H q.1 = q.2) :
    compressed C.final (fun w Γ => Λ.Lost σ P C.S D (log (mem w)) (mem w) (F.shortDB ct Γ))
      ≤ boundS (Fintype.card Pos) h D T L Q n ε p δ := by
  obtain ⟨B, l⟩ := re
  let Z : W × DB X Y → Prop := fun b => ∃ i : Fin (C.S + 1), ∃ a ∈ slab C Λ σ P D i (mem b.1), FF P σ.Names ct a.2 b.2
  refine (compressed_or _ (E1 := fun w Γ => Z (w, Γ)) (E2 := fun w Γ => ∃ q ∈ log (mem w), F.shortDB ct Γ q.1 ≠ some q.2)
    fun w Γ k => or_iff_not_imp_right.2 fun n => ?_).trans
    (add_le_add ?_ (missing_le C fl ht (fun w => log (mem w)) (fun w => lc _) tr))
  · obtain ⟨s, le, π, m, a, lg, ⟨j, s0, ρ, lv⟩, f⟩ := k
    have ex : ∃ s0, Live C Λ σ D s π (mem w) s0 := ⟨s0, j, ρ, lv⟩
    have sp := Nat.find_spec ex
    refine ⟨⟨Nat.find ex / D, ?_⟩, ⟨s, π⟩, mem_filter.2 ⟨mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le le), m⟩, a, _, sp,
      fun _ => Nat.find_min ex, rfl⟩, f, fun b hb => by_contra fun c => n ⟨_, lg b hb, c⟩⟩
    obtain ⟨_, _, -, k, -⟩ := sp
    exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (k.trans le))
  · rw [compressed_eq]
    refine pow_le_pow_left₀ (nm_nonneg _) ?_ 2
    rw [← add_sub_cancel (clean C Λ σ C.S) fun b : W × DB X Y => amp C.final b.1 b.2, cut_add]
    have a := slabs_le C fl small q Λ σ P ht d l D0 rq
    have b := (cut_le Z _).trans (removed C fl q Λ σ δ0 d)
    linarith [nm_add (cut Z (clean C Λ σ C.S)) (cut Z ((fun b : W × DB X Y => amp C.final b.1 b.2) - clean C Λ σ C.S))]

end DepthBound
