import ExactSeeds.Prep.Proof.WiredAdd
import ExactSeeds.Prep.Proof.GatesChain
/-! # Written chains and folds -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open scoped BigOperators

variable {V A : Type} {W : World V A} {τ m : ℕ}
section Chains
variable {ι : Type}
/-- Each member of the list is an adder, and the adders under it stand after it. -/
def Ordered : List (Chain ι) → Prop
  | [] => True
  | c :: l => (∃ a b, c = .add a b ∧ ∀ x ∈ adderList a ++ adderList b, x ∈ l) ∧ Ordered l
theorem Ordered.append {l l' : List (Chain ι)} (h : Ordered l) (h' : Ordered l') : Ordered (l ++ l') := by
  induction l with
  | nil => exact h'
  | cons c l ih =>
    obtain ⟨⟨a, b, e, s⟩, t⟩ := h
    exact ⟨⟨a, b, e, fun x hx => List.mem_append_left _ (s x hx)⟩, ih t⟩
theorem ordered_adderList (c : Chain ι) : Ordered (adderList c) := by
  induction c with
  | col d => trivial
  | add a b ha hb => exact ⟨⟨a, b, rfl, fun _ h => h⟩, ha.append hb⟩
  | neg a ha => exact ha
  | two a ha => exact ha
theorem ordered_flatMap (rows : List (Chain ι)) : Ordered (rows.flatMap adderList) := by
  induction rows with
  | nil => trivial
  | cons c l ih => exact (ordered_adderList c).append ih
theorem Ordered.dedup [DecidableEq ι] {l : List (Chain ι)} (h : Ordered l) : Ordered l.dedup := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    obtain ⟨⟨a, b, e, s⟩, t⟩ := h
    by_cases hc : c ∈ l
    · rw [List.dedup_cons_of_mem hc]
      exact ih t
    · rw [List.dedup_cons_of_notMem hc]
      exact ⟨⟨a, b, e, fun x hx => List.mem_dedup.2 (s x hx)⟩, ih t⟩
theorem terms_le {x c : Chain ι} (h : x ∈ adderList c) : terms x ≤ terms c := by
  induction c with
  | col d => exact absurd h List.not_mem_nil
  | add a b ha hb =>
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · rcases List.mem_append.1 h with h | h
      exacts [(ha h).trans (by rw [terms]; omega), (hb h).trans (by rw [terms]; omega)]
  | neg a ha => exact ha h
  | two a ha => exact ha h
theorem mem_adderList {a c : Chain ι} : c ∈ adderList a ↔ c ∈ Sizes.adders a := by
  induction a <;> simp [adderList, Sizes.adders, *]

variable {w : ℕ} {v : ι → Row V A} {u : W.Ω → ι → ℕ → Bit} (hv : ∀ d, ∀ i < w, Holds W (τ + i) 1 (v d i) (u · d i))
include hv in
/-- A chain is linear in the columns and in the digits of its adders. -/
theorem digits_ok {k : Chain ι → Row V A} (c : Chain ι)
    (h : ∀ x ∈ adderList c, Skew W τ (terms x) (k x) fun ω => x.bits w (u ω)) :
    Skew W τ (terms c) (digits w v k c) fun ω => c.bits w (u ω) := by
  induction c with
  | col d => exact Skew.below w (hv d)
  | add a b => exact h _ List.mem_cons_self
  | neg a ha => exact Skew.below _ fun i _ => (ha h i).one_add
  | two a ha => exact fun i => .cond (fun _ => .zero) fun _ => (ha h (i - 1)).le ⟨by omega, le_rfl⟩
include hv in
theorem adders_ok [Fintype ι] [DecidableEq ι] (l : List (Chain ι)) (hl : Ordered l) (le : ∀ c ∈ l, terms c ≤ W.cap) :
    Builds W (adders w v l) fun k => ∀ c ∈ l, Skew W τ (terms c) (k c) fun ω => c.bits w (u ω) := by
  induction l with
  | nil => exact .pure fun _ h => absurd h List.not_mem_nil
  | cons c l ih =>
    obtain ⟨⟨a, b, rfl, s⟩, t⟩ := hl
    refine (ih t fun x hx => le x (List.mem_cons_of_mem _ hx)).bind fun k hk => ?_
    have ha := digits_ok hv a fun x hx => hk x (s x (List.mem_append_left _ hx))
    have hb := digits_ok hv b fun x hx => hk x (s x (List.mem_append_right _ hx))
    choose x hx lx _ using fun ω => Proof.rows w ι a (u ω)
    choose y hy ly _ using fun ω => Proof.rows w ι b (u ω)
    simp only [hx, hy] at ha hb
    have cap : terms a + terms b + 1 ≤ W.cap := le _ List.mem_cons_self
    refine (adder_ok (mc := 0) _ ha hb .zero fun ω => ?_).bind fun z hz => .pure fun c hc => ?_
    · have : x ω + y ω < 2 ^ ((a.add b).most w).size := (Nat.add_le_add (lx ω) (ly ω)).trans_lt (Nat.lt_size_self _)
      exact this.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    · by_cases e : c = a.add b
      · subst e
        rw [update_self]
        refine fun i => (hz i).congr fun ω => ?_
        show Lines.add (a.bits w (u ω)) (b.bits w (u ω)) 0 i = _
        rw [hx, hy, Proof.add_bit]
      · rw [update_of_ne e]
        exact hk c ((List.mem_cons.1 hc).resolve_left e)
theorem adders_cost [DecidableEq ι] (l : List (Chain ι)) :
    Costs (adders w v l) (l.map fun c => ((c.most w).size - 1, (c.most w).size - 1)).sum := by
  induction l with
  | nil => exact .pure
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, add_comm]
    cases c with
    | add a b => exact ih.bind fun _ => (adder_cost _).last
    | _ => exact ih.mono le_self_add
end Chains

theorem chains_ok {ι : Type} [Fintype ι] [DecidableEq ι] (rows : List (Chain ι)) (w L : ℕ) {v : ι → Row V A} {u : W.Ω → ι → ℕ → Bit}
    (hv : ∀ d, ∀ i < w, Holds W (τ + i) 1 (v d i) (u · d i)) (few : ∀ c ∈ rows, terms c ≤ L) (le : L ≤ W.cap := by omega) :
    Builds W (chains rows w v) fun r => ∀ c ∈ rows, Skew W τ L (r c) fun ω => c.bits w (u ω) := by
  refine (adders_ok hv _ (ordered_flatMap rows).dedup fun x hx => ?_).bind fun k hk => .pure fun c hc =>
    (digits_ok hv c fun x hx => hk x (List.mem_dedup.2 (List.mem_flatMap.2 ⟨c, hc, hx⟩))).le ⟨le_rfl, few c hc⟩
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hx)
  exact (terms_le hx).trans ((few c hc).trans le)
theorem chains_cost {κ ι : Type} [Fintype κ] [DecidableEq ι] (chain : κ → Chain ι) {rows : List (Chain ι)} (h : ∀ c, c ∈ rows ↔ ∃ i, chain i = c)
    (w : ℕ) (v : ι → Row V A) : Costs (chains rows w v) (Sizes.carries chain w, Sizes.carries chain w) := by
  refine (adders_cost _).last.mono (le_of_eq ?_)
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  refine Prod.ext ((Prod.fst_sum ..).trans ?_) ((Prod.snd_sum ..).trans ?_) <;>
    exact sum_congr (Finset.ext fun c => by simp [mem_adderList, h]) fun _ _ => rfl
theorem foldLarge_ok {t : Row V A} {s : W.Ω → ℕ → Bit} (ht : Skew W τ m t s) (le : m + 1 ≤ W.cap := by omega) :
    Builds W (foldLarge t) fun r => (∀ i < 20, Holds W (τ + 43) (2 * m + 1) (r.1 i) fun ω => foldQ (s ω) i) ∧
      Holds W (τ + 43) (m + 1) r.2 fun ω => s ω 20 + carry (Lines.below 23 (s ω)) (summandQ (s ω)) 0 20 := by
  have hx : Skew W (τ + 23) m (below 23 t) fun ω => Lines.below 23 (s ω) := Skew.below 23 fun i _ => (ht i).le
  have hy : Skew W (τ + 23) m (fun i => if i < 13 then 1 + t (23 + i) else t (23 + (i - 13))) fun ω => summandQ (s ω) := fun i =>
    .cond (fun _ => (ht (23 + i)).one_add.le) fun _ => (ht (23 + (i - 13))).le
  exact (carries_ok (mc := 0) 20 (fun i _ => hx i) (fun i _ => hy i) .zero).bind fun k hk =>
    .pure ⟨fun i hi => (((hx i).add (hy i)).add (hk.1 i hi.le)).le, ((ht 20).add (hk.1 20 le_rfl)).le⟩
theorem foldLarge_cost (t : Row V A) : Costs (foldLarge t) (20, 20) := (carries_cost 20).last
theorem foldSmall_ok {x : Row V A} {s : W.Ω → ℕ} (hx : Skew W τ m x fun ω => bit (s ω)) (hs : ∀ ω, s ω / 2 ^ 10 ≤ 19)
    (le : 2 * m + 2 ≤ W.cap := by omega) :
    Builds W (foldSmall x) (Skew W (τ + 10) (3 * m + 2) · fun ω => bit (fold 10 3 (s ω))) := by
  have one : (1 : Bit).val = 1 := rfl
  have hq : Skew W (τ + 10) m (fun i => x (10 + i)) fun ω => bit (s ω / 2 ^ 10) := fun i =>
    (hx (10 + i)).le.congr fun ω => Proof.bit_div ..
  have hq' : Skew W (τ + 10) m (fun i => if i = 0 then 1 else x (10 + (i - 1))) fun ω => bit (2 * (s ω / 2 ^ 10) + 1) := fun i =>
    (Holds.cond (fun _ => .one) fun _ => (hq (i - 1)).le).congr fun ω => Gates.bit_odd ..
  have hl : Skew W (τ + 10) m (below 10 x) fun ω => bit (s ω % 2 ^ 10) := fun i =>
    (Skew.below (τ := τ + 10) 10 (fun i _ => (hx i).le) i).congr fun ω => congrFun (Proof.bit_mod ..) i
  refine (adder_ok (mc := 0) 5 hq' hq .one fun ω => ?_).bind fun y hy => (adder_ok (mc := 0) 10 hl hy .one fun ω => ?_).imp
    fun z hz i => (hz i).le.congr fun ω => congrArg (bit · i) ?_
  all_goals have := hs ω
  all_goals simp only [one, Lines.fold]
  all_goals omega
theorem foldSmall_cost (x : Row V A) : Costs (foldSmall x) (15, 15) := (adder_cost 5).bind fun _ => adder_cost 10
end ExactSeeds.Prep.Wiring
