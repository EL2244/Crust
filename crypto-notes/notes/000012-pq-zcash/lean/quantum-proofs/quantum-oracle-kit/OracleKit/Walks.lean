import OracleKit.Blocks
/-! The common part of the proofs of (F) and (F*): a complete walk loses a cell. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y Dg : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem exists_suffix {α : Type} : ∀ (l : List α) {j : ℕ}, j < l.length → ∃ i ρ, ρ.length = j ∧ i :: ρ <:+ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, j, h => by
    by_cases e : l.length = j
    · exact ⟨a, l, e, List.suffix_refl _⟩
    · obtain ⟨i, ρ, k, s⟩ := exists_suffix l (j := j) (by simp at h; omega)
      exact ⟨i, ρ, k, s.trans (List.suffix_cons _ _)⟩

namespace Walk
variable (k : Walk X Y Dg)
/-- At most one eligible cell has the digest that the walk names. -/
def Det (Γ : DB X Y) : Prop := ∀ l v El x x', k.Finds Γ l → k.nxt l = some (v, El) → x ∈ El → x' ∈ El →
  In (k.dig · = v) (Γ x) → In (k.dig · = v) (Γ x') → x = x'
/-- The first j inputs that the walk finds. -/
def pre (j : ℕ) (Γ : DB X Y) : Option (List X) := if h : ∃ l, k.Finds Γ l ∧ l.length = j then some h.choose else none
/-- The number of queried cells that are eligible after the inputs ρ. -/
def elig (A : Finset X) (ρ : Option (List X)) : ℕ := #(((ρ.bind k.nxt).elim ∅ Prod.snd) ∩ A)
/-- The walks in Γ and Γ' share j inputs, and Γ lacks the next one of Γ'. -/
def Div (j : ℕ) (Γ Γ' : DB X Y) : Prop := ∃ ρ i, ρ.length = j ∧ k.Finds Γ ρ ∧ k.Finds Γ' (i :: ρ) ∧ ¬ k.Finds Γ (i :: ρ)
/-- The walk in Γ stops after j inputs. -/
def Stop (j : ℕ) (Γ : DB X Y) : Prop := ∃ ρ, ρ.length = j ∧ k.Finds Γ ρ ∧ ∀ i, ¬ k.Finds Γ (i :: ρ)

section
omit [Fintype X] [Fintype Y] [AddCommGroup Y]
variable {k} {Γ Γ' : DB X Y}
theorem finds_cons {i : X} {ρ : List X} : k.Finds Γ (i :: ρ) ↔
    k.Finds Γ ρ ∧ ∃ v El, k.nxt ρ = some (v, El) ∧ i ∈ El ∧ In (k.dig · = v) (Γ i) :=
  ⟨fun h => by cases h with | cons a b c d => exact ⟨a, _, _, b, c, d⟩, fun ⟨a, _, _, b, c, d⟩ => .cons a b c d⟩
theorem Finds.suffix {l l' : List X} (h : k.Finds Γ l) (s : l' <:+ l) : k.Finds Γ l' := by
  induction h with
  | nil => rw [List.suffix_nil.1 s]; exact .nil
  | cons a b c d ih => exact (List.suffix_cons_iff.1 s).elim (fun e => e ▸ .cons a b c d) ih
theorem Det.uniq (d : k.Det Γ) {l : List X} (h : k.Finds Γ l) : ∀ {l'}, k.Finds Γ l' → l.length = l'.length → l = l' := by
  induction h with
  | nil => exact fun _ e => (List.length_eq_zero_iff.1 e.symm).symm
  | cons a b c e ih =>
    intro l' h' len
    cases h' with
    | nil => simp at len
    | cons a' b' c' e' =>
      obtain rfl := ih a' (by simpa using len)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (b.symm.trans b'))
      rw [d _ _ _ _ _ a b c c' e e']
theorem Det.pre (d : k.Det Γ) {l : List X} (h : k.Finds Γ l) : k.pre l.length Γ = some l := by
  have e : ∃ l', k.Finds Γ l' ∧ l'.length = l.length := ⟨l, h, rfl⟩
  rw [Walk.pre, dif_pos e, d.uniq e.choose_spec.1 h e.choose_spec.2]
theorem pre_some {j : ℕ} {l : List X} (h : k.pre j Γ = some l) : k.Finds Γ l ∧ l.length = j := by
  unfold Walk.pre at h; split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec
theorem div_exists {l : List X} (h : k.Finds Γ' l) (n : ¬ k.Finds Γ l) : ∃ j < l.length, k.Div j Γ Γ' := by
  induction h with
  | nil => exact absurd .nil n
  | @cons l v El x a b c d ih =>
    by_cases f : k.Finds Γ l
    · exact ⟨l.length, by simp, l, x, rfl, f, .cons a b c d, n⟩
    · obtain ⟨j, lt, e⟩ := ih f
      exact ⟨j, by simp; omega, e⟩
theorem div_uniq (d : k.Det Γ') {j j' : ℕ} (a : k.Div j Γ Γ') (b : k.Div j' Γ Γ') : j = j' := by
  have key : ∀ {j j'}, k.Div j Γ Γ' → k.Div j' Γ Γ' → ¬ j < j' := by
    rintro _ _ ⟨ρ, i, rfl, -, f, n⟩ ⟨ρ', i', rfl, g, f', -⟩ lt
    obtain ⟨i2, ρ2, e, s⟩ := exists_suffix ρ' lt
    exact n (d.uniq ((finds_cons.1 f').1.suffix s) f (by simp [e]) ▸ g.suffix s)
  exact le_antisymm (not_lt.1 (key b a)) (not_lt.1 (key a b))
theorem stop_uniq (d : k.Det Γ) {j j' : ℕ} (a : k.Stop j Γ) (b : k.Stop j' Γ) : j = j' := by
  have key : ∀ {j j'}, k.Stop j Γ → k.Stop j' Γ → ¬ j < j' := by
    rintro _ _ ⟨ρ, rfl, f, n⟩ ⟨ρ', rfl, g, -⟩ lt
    obtain ⟨i2, ρ2, e, s⟩ := exists_suffix ρ' lt
    have f2 := g.suffix s
    exact n i2 (d.uniq (finds_cons.1 f2).1 f e ▸ f2)
  exact le_antisymm (not_lt.1 (key b a)) (not_lt.1 (key a b))
end

variable {A : Finset X} {u : X → Matrix (Option Y) (Option Y) ℂ} {p : ℝ} (g : ∀ x, Good (u x)) (flat : Flat k.dig p)
  (p0 : 0 ≤ p)
/-- The entries at which the walks part after j inputs. -/
def part (j : ℕ) (T : Matrix (DB X Y) (DB X Y) ℂ) := sch (fun Γ Γ' => k.Det Γ ∧ k.Det Γ' ∧ k.Div j Γ Γ') T
omit [AddCommGroup Y] in
theorem part_key {j : ℕ} {T : Matrix (DB X Y) (DB X Y) ℂ} (Γ Γ') (z : k.part j T Γ Γ' ≠ 0) : k.pre j Γ = k.pre j Γ' := by
  obtain ⟨d, d', ρ, i, rfl, f, f', -⟩ := (sch_ne z).1
  rw [d.pre f, d'.pre (finds_cons.1 f').1]
include g flat p0 in
theorem part_le (j : ℕ) (o : Option (List X)) :
    Lk (fun _ => True) (k.part j (bat A u)) (fun Γ => k.Det Γ ∧ k.pre j Γ = o) √(6 * p * k.elig A o) ∧
    Lk (¬ k.Stop j ·) (k.part j (bat A u)) (fun Γ => k.Det Γ ∧ k.pre j Γ = o) √((6 * p * k.elig A o) ^ 2) := by
  have c : ∀ x ∈ A, Con (u x) := fun x _ => (g x).con
  have s0 := Real.sqrt_nonneg (6 * p)
  have ex : ∀ Γ Γ', k.part j (bat A u) Γ Γ' ≠ 0 → k.pre j Γ' = o → ∃ ρ v El i, o = some ρ ∧ k.nxt ρ = some (v, El) ∧
      i ∈ El ∩ A ∧ In (k.dig · = v) (Γ' i) := fun Γ Γ' z e => by
    obtain ⟨⟨d, d', ρ, i, rfl, f, f', n⟩, t⟩ := sch_ne z
    obtain ⟨f2, v, El, a, b, m⟩ := finds_cons.1 f'
    exact ⟨ρ, v, El, i, e ▸ d'.pre f2, a, mem_inter.2 ⟨b, by_contra fun x =>
      n (.cons f a b (bat_off t i x ▸ m))⟩, m⟩
  by_cases z : ∃ ρ v El, o = some ρ ∧ k.nxt ρ = some (v, El)
  swap
  · constructor <;> refine (lk_zero fun Γ Γ' t a _ => ?_).le (Real.sqrt_nonneg _) <;>
    · obtain ⟨ρ, v, El, _, a, b, -⟩ := ex Γ Γ' t a.2
      exact z ⟨ρ, v, El, a, b⟩
  obtain ⟨ρ, v, El, rfl, hn⟩ := z
  have el : k.elig A (some ρ) = #(El ∩ A) := by simp [elig, hn]
  have t := flat v
  let C : DB X Y → Prop := fun Γ => (k.Det Γ ∧ k.pre j Γ = some ρ) ∧ ∃ i ∈ El ∩ A, In (k.dig · = v) (Γ i)
  have res : ∀ Γ Γ', k.part j (bat A u) Γ Γ' ≠ 0 → k.Det Γ' ∧ k.pre j Γ' = some ρ →
      ∃ i ∈ El ∩ A, In (k.dig · = v) (Γ' i) := fun Γ Γ' z a => by
    obtain ⟨_, _, _, i, e, b, m⟩ := ex Γ Γ' z a.2
    obtain rfl := Option.some.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hn.symm.trans b))
    exact ⟨i, m⟩
  have uq : ∀ Γ, C Γ → ∀ i ∈ El ∩ A, ∀ i' ∈ El ∩ A, In (k.dig · = v) (Γ i) → In (k.dig · = v) (Γ i') → i = i' :=
    fun Γ a i hi i' hi' => a.1.1 ρ v El i i' (pre_some a.1.2).1 hn (mem_inter.1 hi).1 (mem_inter.1 hi').1
  have iff : ∀ i ∈ El ∩ A, ∀ Γ Γ', C Γ' ∧ In (k.dig · = v) (Γ' i) → ((k.Det Γ ∧ k.Det Γ' ∧ k.Div j Γ Γ') ↔
      k.Det Γ ∧ k.Finds Γ ρ ∧ ¬ In (k.dig · = v) (Γ i)) := fun i hi Γ Γ' a => by
    obtain ⟨f, len⟩ := pre_some a.1.1.2
    have f' : k.Finds Γ' (i :: ρ) := .cons f hn (mem_inter.1 hi).1 a.2
    refine ⟨fun ⟨d, d', ρ', i', e, h, h', n⟩ => ?_, fun ⟨d, h, n⟩ => ⟨d, a.1.1.1, ρ, i, len, h, f', fun x => ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (d'.uniq h' f' (by simp [e, len]))
      exact ⟨d, h, fun m => n (.cons h hn (mem_inter.1 hi).1 m)⟩
    · obtain ⟨-, _, _, b, -, m⟩ := finds_cons.1 x
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hn.symm.trans b))
      exact n m
  rw [el]
  constructor
  · refine lk_restrict (Real.sqrt_nonneg _) (fun Γ Γ' z a _ => res Γ Γ' z a) ?_
    have := lk_cols (P := fun _ => True) (T := k.part j (bat A u)) (Q := C) (El ∩ A)
      (Qi := fun i Γ => In (k.dig · = v) (Γ i)) (a := fun _ => 6 * p) (fun _ => by positivity) (fun _ a => a.2) uq
      fun i hi => lk_sch (fun Γ Γ' _ a _ => iff i hi Γ Γ' a)
        ((lk_bat_one c (mem_inter.1 hi).2 s0 ((g i).leave _ p t)).mono (fun _ _ _ _ a => a.2.2.2) fun _ a => a.2)
    rwa [sum_const, nsmul_eq_mul, mul_comm] at this
  · rw [Real.sqrt_sq (by positivity), mul_comm]
    refine lk_restrict (by positivity) (fun Γ Γ' z a _ => res Γ Γ' z a) ?_
    refine Lk.mono (P' := fun Γ => ∃ l ∈ El ∩ A, In (k.dig · = v) (Γ l)) (Q' := C) ?_ (fun Γ Γ' z a ns => ?_) fun _ a => a
    · refine lk_grid (El ∩ A) (Pi := fun l Γ => In (k.dig · = v) (Γ l)) (Qi := fun i Γ => In (k.dig · = v) (Γ i))
        (by positivity) (fun _ a => a) (fun _ a => a.2) uq fun l hl i hi => lk_sch (fun Γ Γ' _ a _ => iff i hi Γ Γ' a) ?_
      by_cases e : l = i
      · exact (lk_zero fun _ _ _ _ a => a.2.2.2 (e ▸ a.1)).le (by positivity)
      have := lk_bat_two c (mem_inter.1 hl).2 (mem_inter.1 hi).2 e s0 s0 ((g l).enter _ p t) ((g i).leave _ p t)
      rw [Real.mul_self_sqrt (by positivity)] at this
      exact this.mono (fun _ _ _ _ a => ⟨a.1, a.2.2.2⟩) fun Γ a => ⟨fun b => e (uq Γ a.1 l hl i hi b a.2), a.2⟩
    · obtain ⟨i, hi, m⟩ := a.2
      obtain ⟨r, t⟩ := sch_ne z
      obtain ⟨d, f, n⟩ := (iff i hi Γ Γ' ⟨a, m⟩).1 r
      obtain ⟨l, fl⟩ : ∃ l, k.Finds Γ (l :: ρ) := by_contra fun x => ns ⟨ρ, (pre_some a.1.2).2, f, not_exists.1 x⟩
      obtain ⟨-, _, _, b, hl, ml⟩ := finds_cons.1 fl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hn.symm.trans b))
      refine ⟨l, mem_inter.2 ⟨hl, by_contra fun x => n ?_⟩, ml⟩
      rwa [a.1.1 ρ _ _ i l (pre_some a.1.2).1 hn (mem_inter.1 hi).1 hl m (bat_off t l x ▸ ml)]

include g flat p0 in
theorem lose {P C : DB X Y → Prop} {L : ℕ} (hP : ∀ Γ, P Γ → k.Det Γ)
    (hC : ∀ Γ', C Γ' → k.Det Γ' ∧ ∃ l, k.Finds Γ' l ∧ l.length ≤ L ∧ ∀ Γ, Off A Γ' Γ → P Γ → ¬ k.Finds Γ l)
    {v : DB X Y → ℂ} (hv : On C v) : nm (cut P (bat A u *ᵥ v))
      ≤ √(∑ j ∈ range L, ∑ Γ, 6 * p * k.elig A (k.pre j Γ) * ‖v Γ‖ ^ 2)
        + ∑ j ∈ range L, √(∑ Γ, (6 * p * k.elig A (k.pre j Γ)) ^ 2 * ‖v Γ‖ ^ 2) := by
  have hv' : On k.Det v := fun Γ z => (hC Γ (hv Γ z)).1
  rw [cut_congr (U := ∑ j ∈ range L, k.part j (bat A u)) hv fun Γ Γ' a b => ?_]
  swap
  · rw [Matrix.sum_apply]
    by_cases z : bat A u Γ Γ' = 0
    · simp [part, sch, z]
    obtain ⟨d, l, f, len, n⟩ := hC Γ' b
    obtain ⟨j, lt, dv⟩ := div_exists f (n Γ (bat_off z) a)
    rw [sum_eq_single_of_mem (f := fun c => k.part c (bat A u) Γ Γ') j (mem_range.2 (by omega)) fun j' _ ne =>
      by_contra fun r => ne (div_uniq d (sch_ne r).1.2.2 dv)]
    exact (if_pos ⟨hP Γ a, d, dv⟩).symm
  have e : ∀ j, cut P (k.part j (bat A u) *ᵥ v) = cut (fun Γ => P Γ ∧ k.Stop j Γ) (k.part j (bat A u) *ᵥ v)
      + cut (fun Γ => P Γ ∧ ¬ k.Stop j Γ) (k.part j (bat A u) *ᵥ v) := fun j => by
    funext b; by_cases a : P b <;> by_cases a' : k.Stop j b <;> simp [cut, a, a']
  rw [Matrix.sum_mulVec, cut_sum, sum_congr rfl fun j _ => e j, sum_add_distrib]
  refine (nm_add _ _).trans (add_le_add (Real.le_sqrt_of_sq_le ?_) ((nm_sum _ _).trans (sum_le_sum fun j _ => ?_)))
  · refine (nm_sum_disj _ (fun j => cut_on _ _) fun Γ j j' a b => stop_uniq (hP Γ a.1) a.2 b.2).trans
      (sum_le_sum fun j _ => le_trans (pow_le_pow_left₀ (nm_nonneg _) (cut_mono fun _ _ _ => trivial) 2) ?_)
    exact blocks (k.pre j) k.part_key (fun o => 6 * p * k.elig A o) (fun _ => by positivity)
      (fun o => (k.part_le g flat p0 j o).1) hv'
  · refine (cut_mono fun _ _ a => a.2).trans (Real.le_sqrt_of_sq_le ?_)
    exact blocks (k.pre j) k.part_key (fun o => (6 * p * k.elig A o) ^ 2) (fun _ => by positivity)
      (fun o => (k.part_le g flat p0 j o).2) hv'
end Walk

end OracleKit
