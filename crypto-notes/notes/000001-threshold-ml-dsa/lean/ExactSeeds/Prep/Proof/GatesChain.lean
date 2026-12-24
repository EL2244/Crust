import ExactSeeds.Prep.Proof.Gates
import ExactSeeds.Prep.Statement.Sized
import ExactSeeds.Proof.LinesFold
/-! # Gates for the chains of a code and for the folds -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Lines Sizes
open scoped BigOperators

variable {W : World} {S : Finset (Gate W)} {τ : ℕ}

section Chains
variable {ι : Type}
/-- The number of steps of a chain. -/
def steps : Chain ι → ℕ | .col _ => 0 | .add a b => steps a + steps b + 1 | .neg a | .two a => steps a
theorem steps_le {c e : Chain ι} (h : c ∈ adders e) : steps c ≤ steps e := by
  induction e with
  | col d => exact absurd h (notMem_empty _)
  | add a b ha hb =>
    rcases mem_insert.1 h with rfl | h
    · rfl
    · rcases mem_union.1 h with h | h
      exacts [(ha h).trans (by rw [steps]; omega), (hb h).trans (by rw [steps]; omega)]
  | neg a ha => exact ha h
  | two a ha => exact ha h
/-- Each member is an adder, and the set holds the adders under it. -/
def Whole (A : Finset (Chain ι)) : Prop := ∀ c ∈ A, ∃ a b, c = .add a b ∧ adders a ∪ adders b ⊆ A
theorem whole_adders (e : Chain ι) : Whole (adders e) := by
  induction e with
  | col d => exact fun _ h => absurd h (notMem_empty _)
  | add a b ha hb =>
    intro c h
    rcases mem_insert.1 h with rfl | h
    · exact ⟨a, b, rfl, subset_insert ..⟩
    · rcases mem_union.1 h with h | h
      · obtain ⟨x, y, e, s⟩ := ha c h
        exact ⟨x, y, e, s.trans (subset_union_left.trans (subset_insert ..))⟩
      · obtain ⟨x, y, e, s⟩ := hb c h
        exact ⟨x, y, e, s.trans (subset_union_right.trans (subset_insert ..))⟩
  | neg a ha => exact ha
  | two a ha => exact ha

variable {w : ℕ} {v : W.Ω → ι → ℕ → Bit}
/-- A chain is linear in the columns and in the digits of its adders. -/
theorem skew_bits (hv : ∀ d, ∀ i < w, Known S (τ + i) (v · d i)) (c : Chain ι)
    (h : ∀ a ∈ adders c, Skew S τ fun ω => a.bits w (v ω)) : Skew S τ fun ω => c.bits w (v ω) := by
  induction c with
  | col d => exact fun i => .cond (hv d i) fun _ => .zero
  | add a b => exact h _ (mem_insert_self ..)
  | neg a ha => exact fun i => .cond (fun _ => (ha h i).one_add) fun _ => .zero
  | two a ha => exact fun i => .cond (fun _ => .zero) fun _ => (ha h (i - 1)).mono (by omega)
variable [Fintype ι]
/-- One adder. -/
theorem one_adder {a b : Chain ι} (ha : Skew S τ fun ω => a.bits w (v ω)) (hb : Skew S τ fun ω => b.bits w (v ω)) :
    let n := ((a.add b).most w).size - 1
    Builds S (n, n) (Skew · τ fun ω => (a.add b).bits w (v ω)) := by
  intro n
  choose x hx lx _ using fun ω => Proof.rows w ι a (v ω)
  choose y hy ly _ using fun ω => Proof.rows w ι b (v ω)
  simp only [hx, hy] at ha hb
  refine (adder n ha hb .zero fun ω => ?_).imp fun T _ h i => (h i).congr fun ω => ?_
  · have : x ω + y ω < 2 ^ ((a.add b).most w).size := (Nat.add_le_add (lx ω) (ly ω)).trans_lt (Nat.lt_size_self _)
    exact this.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  · show Lines.add (a.bits w (v ω)) (b.bits w (v ω)) 0 i = _
    rw [hx, hy, Proof.add_bit]
/-- All adders of a set, from the short ones up. -/
theorem whole (hv : ∀ d, ∀ i < w, Known S (τ + i) (v · d i)) (A : Finset (Chain ι)) (hA : Whole A) :
    Builds S (∑ c ∈ A, ((c.most w).size - 1, (c.most w).size - 1)) fun T => ∀ c ∈ A, Skew T τ fun ω => c.bits w (v ω) := by
  induction A using Finset.induction_on_max_value steps with
  | empty => exact .pure fun _ _ _ h => absurd h (notMem_empty _)
  | insert c A hc top ih =>
    have under {x a b : Chain ι} (le : steps x ≤ steps c) (e : x = .add a b) (s : adders a ∪ adders b ⊆ insert c A) :
        adders a ∪ adders b ⊆ A := fun y hy => (mem_insert.1 (s hy)).resolve_left fun e' => by
      subst e e'
      rw [steps] at le
      rcases mem_union.1 hy with h | h <;> have := steps_le h <;> omega
    obtain ⟨a, b, rfl, s⟩ := hA c (mem_insert_self ..)
    have s := under le_rfl rfl s
    rw [sum_insert hc, add_comm]
    refine ((ih fun x hx => ?_).seq fun T sub h => one_adder
      (skew_bits (fun d i hi => (hv d i hi).up sub) a fun y hy => h y (s (mem_union_left _ hy)))
      (skew_bits (fun d i hi => (hv d i hi).up sub) b fun y hy => h y (s (mem_union_right _ hy)))).imp
      fun T _ h => (forall_mem_insert ..).2 ⟨h.2, h.1⟩
    obtain ⟨a', b', e, s'⟩ := hA x (mem_insert_of_mem hx)
    exact ⟨a', b', e, under (top x hx) e s'⟩
end Chains

/-- The digits of all rows of a code, with each adder built once. -/
theorem chains {κ ι : Type} [Fintype κ] [Fintype ι] (chain : κ → Chain ι) (w : ℕ) {v : W.Ω → ι → ℕ → Bit}
    (hv : ∀ d, ∀ i < w, Known S (τ + i) (v · d i)) :
    Builds S (carries chain w, carries chain w) fun T => ∀ i, Skew T τ fun ω => (chain i).bits w (v ω) := by
  have sub (i) : adders (chain i) ⊆ univ.biUnion fun i => adders (chain i) := subset_biUnion_of_mem (fun i => adders (chain i)) (mem_univ i)
  refine ((whole hv (univ.biUnion fun i => adders (chain i)) fun c hc => ?_).mono ?_).imp fun T s h i =>
    skew_bits (fun d i hi => (hv d i hi).up s) _ fun a ha => h a (sub i ha)
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hc
    obtain ⟨a, b, e, s⟩ := whole_adders _ c hi
    exact ⟨a, b, e, s.trans (sub i)⟩
  · exact ⟨(Prod.fst_sum ..).le, (Prod.snd_sum ..).le⟩
/-- The fold modulo `q`, up to digit 20. -/
theorem foldLarge {t : W.Ω → ℕ → Bit} (ht : Skew S τ t) : Builds S (20, 20) fun T =>
    (∀ i < 20, Known T (τ + 43) fun ω => foldQ (t ω) i) ∧
      Known T (τ + 43) fun ω => t ω 20 + carry (below 23 (t ω)) (summandQ (t ω)) 0 20 := by
  have hx : Skew S (τ + 23) fun ω => below 23 (t ω) := fun i => .cond (fun _ => (ht i).mono (by omega)) fun _ => .zero
  have hy : Skew S (τ + 23) fun ω => summandQ (t ω) := fun i =>
    .cond (fun _ => ((ht (23 + i)).mono (by omega)).one_add) fun _ => (ht (23 + (i - 13))).mono (by omega)
  refine (ripple 20 (fun i _ => hx i) (fun i _ => hy i) .zero).imp fun T s h => ⟨fun i hi => ?_, ?_⟩
  · exact ((((hx i).up s).add ((hy i).up s)).add (h i hi.le)).mono (by omega)
  · exact (((ht 20).up s).mono (by omega)).add (h 20 le_rfl)
theorem bit_odd (x i : ℕ) : bit (2 * x + 1) i = if i = 0 then 1 else bit x (i - 1) := by
  cases i with
  | zero => exact Proof.bit_eq_one.2 (by omega)
  | succ i => rw [if_neg i.succ_ne_zero, add_comm i, ← Proof.bit_div, show (2 * x + 1) / 2 ^ 1 = x by omega, Nat.add_sub_cancel_left]
/-- The fold modulo `p`, by two ripples. -/
theorem foldSmall {x : W.Ω → ℕ} (hx : Skew S τ fun ω => bit (x ω)) (le : ∀ ω, x ω / 2 ^ 10 ≤ 19) :
    Builds S (15, 15) (Skew · (τ + 10) fun ω => bit (fold 10 3 (x ω))) := by
  have one : (1 : Bit).val = 1 := rfl
  have hq : Skew S (τ + 10) fun ω => bit (x ω / 2 ^ 10) := fun i =>
    ((hx (10 + i)).mono (by omega)).congr fun ω => Proof.bit_div ..
  have hq' : Skew S (τ + 10) fun ω => bit (2 * (x ω / 2 ^ 10) + 1) := fun i =>
    (Known.cond (fun _ => .one) fun _ => (hq (i - 1)).mono (by omega)).congr fun ω => bit_odd ..
  have hl : Skew S (τ + 10) fun ω => bit (x ω % 2 ^ 10) := fun i =>
    (Known.cond (fun _ => (hx i).mono (by omega)) fun _ => .zero).congr fun ω => congrFun (Proof.bit_mod ..) i
  refine ((adder 5 hq' hq .one fun ω => ?_).bind fun T s h => adder 10 (hl.up s) h .one fun ω => ?_).imp
    fun T _ h i => (h i).congr fun ω => congrArg (bit · i) ?_
  all_goals have := le ω
  all_goals simp only [one, Lines.fold]
  all_goals omega
end ExactSeeds.Prep.Gates
