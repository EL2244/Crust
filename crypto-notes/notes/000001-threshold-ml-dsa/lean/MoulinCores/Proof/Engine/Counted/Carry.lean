import MoulinCores.Proof.Engine.Counted.Kept
import MoulinCores.Proof.Engine.CoreCircuit

/-! # The circuit of an attempt: carries of groups, and columns of full adders -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Classical Circuits
namespace CarryGates
section Columns
variable {Pub V : Type} {π : Pub} {x : V → Bit} {T : V → Prop}
theorem sum_take_succ {A M : Type} [Zero A] [AddCommMonoid M] (f : A → M) (h : f 0 = 0) (l : List A) (j : ℕ) :
    ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f (l.getD j 0) := by
  rw [List.take_add_one, List.map_append, List.sum_append, List.getD_eq_getElem?_getD]
  cases l[j]? <;> simp [h]
variable (col : List (Lin Pub V))
/-- The running sum, and the two further bits of adder `k`. -/
def run (k : ℕ) : Lin Pub V := (col.take (2 * k + 1)).sum
def full (k : ℕ) : Quad Pub V := .maj (run col k) (col.getD (2 * k + 1) 0) (col.getD (2 * k + 2) 0)
/-- The sum of all majorities of a column, as one form. -/
def merged : Quad Pub V := ⟨(List.range (col.length / 2)).map fun k =>
  (run col k + col.getD (2 * k + 2) 0, col.getD (2 * k + 1) 0 + col.getD (2 * k + 2) 0), ((List.range (col.length / 2)).map fun k => col.getD (2 * k + 2) 0).sum⟩
theorem count_take (k : ℕ) : ((col.take (2 * k + 1)).map fun a => (a.value π x).val).sum =
    ((run col k).value π x).val + 2 * ∑ j ∈ range k, ((full col j).value π x).val := by
  induction k with
  | zero =>
    rw [run, Lin.value_sum, sum_take_succ _ (by simp), sum_take_succ (fun a : Lin Pub V => a.value π x) Lin.value_zero]; simp
  | succ k ih =>
    have e : (run col (k + 1)).value π x = (run col k).value π x + (col.getD (2 * k + 1) 0).value π x + (col.getD (2 * k + 2) 0).value π x := by
      rw [run, run, Lin.value_sum, Lin.value_sum, show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring, sum_take_succ (fun a : Lin Pub V => a.value π x) Lin.value_zero,
        sum_take_succ (fun a : Lin Pub V => a.value π x) Lin.value_zero]
    rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring, sum_take_succ _ (by simp), sum_take_succ _ (by simp), ih, sum_range_succ, e, full,
      Quad.value_maj]
    have : ∀ a b c : Bit, a.val + b.val + c.val = (a + b + c).val + 2 * (a * b + (a + b) * c).val := by decide
    have := this ((run col k).value π x) ((col.getD (2 * k + 1) 0).value π x) ((col.getD (2 * k + 2) 0).value π x)
    omega
/-- The bits of a column count its sum once and each majority twice. -/
theorem count : (col.map fun a => (a.value π x).val).sum =
    (col.sum.value π x).val + 2 * ∑ j ∈ range (col.length / 2), ((full col j).value π x).val := by
  have := count_take (π := π) (x := x) col (col.length / 2)
  rwa [run, List.take_of_length_le (by omega)] at this
theorem value_merged : (merged col).value π x = ∑ j ∈ range (col.length / 2), (full col j).value π x := by
  simp only [merged, Quad.value, Lin.value_sum, List.map_map, Function.comp_def, full, Quad.maj, Quad.mul, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, sum_add_distrib]
  rfl
theorem len_three (k : ℕ) : (run col k).len + (col.getD (2 * k + 1) 0).len + (col.getD (2 * k + 2) 0).len ≤ col.sum.len := by
  rw [run, Lin.len_sum, ← sum_take_succ Lin.len rfl, ← sum_take_succ Lin.len rfl, Lin.len_sum]
  exact List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) fun _ _ => Nat.zero_le _
variable {col}
theorem small_full {k n j} (hk : 1 ≤ k) (h : col.sum.len ≤ n) : (full col j).Small k n :=
  Quad.small_maj hk (by have := len_three col j; omega) (by have := len_three col j; omega)
theorem getD_all {P : Lin Pub V → Prop} (h0 : P 0) (h : ∀ a ∈ col, P a) (j) : P (col.getD j 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : col[j]? with
  | none => exact h0
  | some a => exact h a (List.mem_of_getElem? e)
theorem len_le (h : ∀ a ∈ col, a.len ≤ 1) : col.sum.len ≤ col.length := by
  rw [Lin.len_sum]; simpa using List.sum_le_card_nsmul (col.map Lin.len) 1 (by simpa using h)
theorem small_merged {k n} (hk : col.length / 2 ≤ k) (h : ∀ a ∈ col, a.len ≤ 1) (hn : col.length ≤ n) : (merged col).Small k n := by
  have := len_le h
  refine ⟨by simpa [merged] using hk, fun t ht => ?_, (len_le fun a ha => ?_).trans (by simp; omega)⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
    have := len_three col j
    simp only [Lin.small_iff, Lin.len_add]; omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact getD_all (P := (·.len ≤ 1)) (Nat.zero_le _) h _
theorem reads_run (h : ∀ a ∈ col, a.Reads T) (j) : (run col j).Reads T := Lin.reads_sum fun a ha => h a (List.mem_of_mem_take ha)
theorem reads_full (h : ∀ a ∈ col, a.Reads T) (j) : (full col j).Reads T :=
  Quad.reads_maj (reads_run h j) (getD_all Lin.reads_zero h _) (getD_all Lin.reads_zero h _)
theorem reads_merged (h : ∀ a ∈ col, a.Reads T) : (merged col).Reads T := by
  have g (j) : (col.getD j 0).Reads T := getD_all Lin.reads_zero h j
  refine ⟨fun t ht => ?_, Lin.reads_sum fun a ha => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
    exact ⟨Lin.reads_add.2 ⟨reads_run h j, g _⟩, Lin.reads_add.2 ⟨g _, g _⟩⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; exact g _
theorem val_sum (k : ℕ) (b : ℕ → Bit) : (∑ j ∈ range k, b j).val = (∑ j ∈ range k, (b j).val) % 2 := by
  rw [← ZMod.val_natCast]; simp
end Columns

variable (cuts : List ℕ) (n : ℕ)
abbrev first : ℕ := (n + 2) / 2
abbrev second : ℕ := (n + 1 + first n) / 2
/-- Carries of groups, the adders of two columns, and the carry into the last digit. -/
abbrev Gate := Fin (cuts.length - 1) ⊕ Fin (first n) ⊕ Fin (second n) ⊕ Unit
abbrev In := Fin (keptCount cuts) ⊕ Fin n × Fin 4
abbrev L := Lin ℕ (In cuts n ⊕ Gate cuts n)
def kept (k : Kept' cuts) : L cuts n := .var (.inl (.inl (keptName cuts k)))
/-- A function of the digits of a group and of the digits of `J` beside them. -/
def onGroup (f : ℕ → ℕ → Prop) (γ : ℕ) : L cuts n := if h : γ < cuts.length then
  anyLin (a := cuts[(⟨γ, h⟩ : Fin _)]) (fun J y => if f (number y + J / 2 ^ offset cuts γ % 2 ^ cuts[γ]) (2 ^ cuts[γ]) then 1 else 0)
    fun S => if hS : S.Nonempty then kept cuts n (.inr ⟨⟨γ, h⟩, S, hS⟩) else .con 1 else 0
def gen := onGroup cuts n fun s m => m ≤ s
def prop := onGroup cuts n fun s m => s + 1 = m
/-- The carry out of the first groups. -/
def out : ℕ → L cuts n
  | 0 => 0
  | 1 => gen cuts n 0
  | γ + 2 => if h : γ < cuts.length - 1 then .var (.inr (.inl ⟨γ, h⟩)) else 0
def dith (i : Fin 4) : List (L cuts n) := (List.finRange n).map fun h => .var (.inl (.inr (h, i)))
def col : Fin 4 → List (L cuts n)
  | 0 => kept cuts n (.inl 0) :: out cuts n cuts.length :: dith cuts n 0
  | 1 => kept cuts n (.inl 1) :: (dith cuts n 1 ++ (List.finRange _).map fun j => .var (.inr (.inr (.inl j))))
  | 2 => kept cuts n (.inl 2) :: (dith cuts n 2 ++ (List.finRange _).map fun j => .var (.inr (.inr (.inr (.inl j)))))
  | 3 => kept cuts n (.inl 3) :: (dith cuts n 3 ++ [.var (.inr (.inr (.inr (.inr ()))))])
def layer : Gate cuts n → ℕ
  | .inl γ => γ + 1 | .inr (.inl _) => cuts.length - 1 + 1 | .inr (.inr (.inl _)) => cuts.length - 1 + 2 | .inr (.inr (.inr _)) => cuts.length - 1 + 3
@[reducible] def circuit : Circuit ℕ (In cuts n) where
  Gate := Gate cuts n
  layer := layer cuts n
  depth := cuts.length - 1 + 3
  form
    | .inl γ => .mul (prop cuts n (γ + 1)) (out cuts n (γ + 1)) (gen cuts n (γ + 1))
    | .inr (.inl j) => full (col cuts n 0) j
    | .inr (.inr (.inl j)) => full (col cuts n 1) j
    | .inr (.inr (.inr _)) => merged (col cuts n 2)

variable {cuts n}
theorem reads_onGroup (f γ r) : (onGroup cuts n f γ).Reads (Under (layer cuts n) r) := by
  unfold onGroup; split_ifs
  · refine reads_anyLin fun S => ?_
    split_ifs
    exacts [(Lin.reads_var _).2 trivial, Lin.reads_con _]
  · exact Lin.reads_zero
theorem out_two (γ) : out cuts n (γ + 2) = if h : γ < cuts.length - 1 then .var (.inr (.inl ⟨γ, h⟩)) else 0 := rfl
theorem reads_out {γ r} (h : γ ≤ r) : (out cuts n γ).Reads (Under (layer cuts n) r) := by
  match γ with
  | 0 => exact Lin.reads_zero
  | 1 => exact reads_onGroup (fun s m => m ≤ s) 0 r
  | γ + 2 =>
    rw [out_two]; split_ifs
    exacts [(Lin.reads_var _).2 (show γ + 1 < r by omega), Lin.reads_zero]
theorem len_onGroup (f γ) : (onGroup cuts n f γ).len ≤ 2 ^ cuts.foldr max 0 := by
  unfold onGroup; split_ifs with h
  · refine (len_anyLin_le (by simp) fun S => ?_).trans ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right two_pos ?_))
    · split_ifs
      exacts [le_rfl, Nat.zero_le _]
    · exact List.le_max_of_le (List.getElem_mem h) le_rfl
  · exact Nat.zero_le _
theorem len_out (γ) : (out cuts n γ).len ≤ 2 ^ cuts.foldr max 0 := by
  match γ with
  | 0 => exact Nat.zero_le _
  | 1 => exact len_onGroup (fun s m => m ≤ s) 0
  | γ + 2 =>
    rw [out_two]; split_ifs
    exacts [Nat.one_le_two_pow, Nat.zero_le _]
theorem length_col : (col cuts n 0).length = n + 2 ∧ (col cuts n 1).length = n + 1 + first n ∧ (col cuts n 2).length = n + 1 + second n ∧
    (col cuts n 3).length = n + 2 := by
  simp only [col, dith, List.length_cons, List.length_append, List.length_map, List.length_finRange, List.length_nil]
  exact ⟨trivial, by omega, by omega, trivial⟩
theorem one_col {i : Fin 4} (hi : i ≠ 0) : ∀ a ∈ col cuts n i, a.len ≤ 1 := by
  fin_cases i
  · exact absurd rfl hi
  all_goals simp [col, dith, kept, or_imp, forall_and]
theorem len_col (i : Fin 4) : (col cuts n i).sum.len ≤ 2 ^ cuts.foldr max 0 + 2 * n + 4 := by
  obtain ⟨-, a, b, c⟩ := length_col (cuts := cuts) (n := n)
  unfold second first at *
  have w := Nat.zero_le (2 ^ cuts.foldr max 0)
  fin_cases i
  · have := len_out (cuts := cuts) (n := n) cuts.length
    have d : (dith cuts n 0).sum.len ≤ n := (len_le (by simp [dith])).trans (by simp [dith])
    show (kept cuts n (.inl 0) + (out cuts n cuts.length + (dith cuts n 0).sum)).len ≤ _
    rw [Lin.len_add, Lin.len_add, kept, Lin.len_var]; omega
  · exact (len_le (one_col (i := 1) (by decide))).trans (by rw [a]; omega)
  · exact (len_le (one_col (i := 2) (by decide))).trans (by rw [b]; omega)
  · exact (len_le (one_col (i := 3) (by decide))).trans (by rw [c]; omega)
theorem layered : (circuit cuts n).Layered := by
  rintro (γ | j | j | j)
  · exact ⟨Nat.succ_pos _, by have := γ.2; show γ.val + 1 ≤ cuts.length - 1 + 3; omega,
      Quad.reads_mul.2 ⟨reads_onGroup _ _ _, reads_out le_rfl, reads_onGroup _ _ _⟩⟩
  · refine ⟨Nat.succ_pos _, Nat.add_le_add_left (by decide) _, reads_full (fun a ha => ?_) _⟩
    simp only [col, dith, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | rfl | ⟨h, -, rfl⟩
    exacts [(Lin.reads_var _).2 trivial, reads_out (show _ ≤ cuts.length - 1 + 1 by omega), (Lin.reads_var _).2 trivial]
  · refine ⟨Nat.succ_pos _, Nat.add_le_add_left (by decide) _, reads_full (fun a ha => ?_) _⟩
    simp only [col, dith, List.mem_cons, List.mem_map, List.mem_append] at ha
    rcases ha with rfl | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
    exacts [(Lin.reads_var _).2 trivial, (Lin.reads_var _).2 trivial, (Lin.reads_var _).2 (Nat.lt_succ_self _)]
  · refine ⟨Nat.succ_pos _, le_rfl, reads_merged fun a ha => ?_⟩
    simp only [col, dith, List.mem_cons, List.mem_map, List.mem_append] at ha
    rcases ha with rfl | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
    exacts [(Lin.reads_var _).2 trivial, (Lin.reads_var _).2 trivial, (Lin.reads_var _).2 (Nat.lt_succ_self _)]
theorem within : (circuit cuts n).Within (cuts.length - 1 + topGates n) (cuts.length + 3) (n + 1) (2 ^ cuts.foldr max 0 + 2 * n + 4) := by
  refine ⟨by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, topGates, second, first]; omega, Nat.add_le_add_right (Nat.sub_le _ _) _, ?_⟩
  rintro (γ | j | j | j)
  · exact Quad.small_mul (Nat.succ_pos _) ((len_onGroup _ _).trans (by omega)) ((len_out _).trans (by omega)) ((len_onGroup _ _).trans (by omega))
  · exact small_full (Nat.succ_pos _) (len_col 0)
  · exact small_full (Nat.succ_pos _) (len_col 1)
  · have := (length_col (cuts := cuts) (n := n)).2.2.1
    unfold second first at this
    have w := Nat.zero_le (2 ^ cuts.foldr max 0)
    exact small_merged (by omega) (one_col (by decide)) (by omega)

section Values
variable {t : Fin 4 → Bit} {m J : ℕ} {x : In cuts n ⊕ Gate cuts n → Bit} (hk : ∀ k, x (.inl (.inl (keptName cuts k))) = keptOf cuts t m k)
  (hg : ∀ g, x (.inr g) = ((circuit cuts n).form g).value J x)
include hk
theorem value_onGroup (f) {γ} (h : γ < cuts.length) : (onGroup cuts n f γ).value J x =
    if f (m / 2 ^ offset cuts γ % 2 ^ cuts[γ] + J / 2 ^ offset cuts γ % 2 ^ cuts[γ]) (2 ^ cuts[γ]) then 1 else 0 := by
  rw [onGroup, dif_pos h, value_anyLin (y := fun i => bitAt m (offset cuts γ + i)) fun S => ?_]
  · simp only [← CoreGates.bitAt_div]
    rw [number_fun (bitAt (m / 2 ^ offset cuts γ)), low_bitAt]; rfl
  · split_ifs with hS
    · rw [kept, Lin.value_var, hk]; rfl
    · rw [not_nonempty_iff_eq_empty.1 hS]; simp
include hg
theorem value_out (γ) (h : γ ≤ cuts.length) : carryOut cuts m J 0 =
    carryOut (cuts.drop γ) (m / 2 ^ offset cuts γ) (J / 2 ^ offset cuts γ) ((out cuts n γ).value J x).val := by
  induction γ with
  | zero => simp [offset, out]
  | succ γ ih =>
    have e : (out cuts n (γ + 1)).value J x = (prop cuts n γ).value J x * (out cuts n γ).value J x + (gen cuts n γ).value J x := by
      rcases γ with _ | γ
      · simp [out]
      · rw [out_two, dif_pos (by omega), Lin.value_var, hg]; exact Quad.value_mul
    have o : offset cuts (γ + 1) = offset cuts γ + cuts[γ] := List.sum_take_succ _ _ h
    rw [ih (by omega), List.drop_eq_getElem_cons h, carryOut, o, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e, prop, gen,
      value_onGroup hk _ h, value_onGroup hk _ h]
    congr 1
    generalize (out cuts n γ).value J x = c
    split_ifs
    · omega
    all_goals revert c; decide
end Values
end CarryGates
open CarryGates

theorem carryCircuit : CarryCircuit := fun cuts n => ⟨circuit cuts n, fun i => (col cuts n i).sum, layered, within, len_col, fun t m J u => by
  set x := (circuit cuts n).wires J (Sum.elim (keptOf cuts t m ∘ (keptName cuts).symm) fun y => u y.1 y.2)
  have hk (k) : x (.inl (.inl (keptName cuts k))) = keptOf cuts t m k := congrArg (keptOf cuts t m) ((keptName cuts).symm_apply_apply k)
  have hg := Circuit.gate_value (layered (cuts := cuts) (n := n)) J (Sum.elim (keptOf cuts t m ∘ (keptName cuts).symm) fun y => u y.1 y.2)
  have hc := value_out hk hg cuts.length le_rfl
  rw [List.drop_length, carryOut] at hc
  obtain ⟨l₀, l₁, l₂, -⟩ := length_col (cuts := cuts) (n := n)
  have top (i) : (kept cuts n (.inl i)).value J x = t i := (Lin.value_var _).trans (hk _)
  have d (i) : ((dith cuts n i).map fun a => (a.value J x).val).sum = ∑ h, (u h i).val := by
    rw [dith, List.map_map, Fin.sum_univ_def]; exact congrArg List.sum (List.map_congr_left fun h _ => congrArg ZMod.val (Lin.value_var _))
  have g {k} (name : Fin k → Gate cuts n) (φ : ℕ → Quad ℕ _) (e : ∀ j, (circuit cuts n).form (name j) = φ j) :
      (((List.finRange k).map fun j => (.var (.inr (name j)) : L cuts n)).map fun a => (a.value J x).val).sum = ∑ j ∈ range k, ((φ j).value J x).val := by
    rw [List.map_map, sum_range, Fin.sum_univ_def]
    exact congrArg List.sum (List.map_congr_left fun j _ => congrArg ZMod.val ((Lin.value_var _).trans (e j ▸ hg _)))
  have c₀ := count (π := J) (x := x) (col cuts n 0)
  have c₁ := count (π := J) (x := x) (col cuts n 1)
  have c₂ := count (π := J) (x := x) (col cuts n 2)
  have c₃ := count (π := J) (x := x) (col cuts n 3)
  have z : (x (.inr (.inr (.inr (.inr ()))))).val = (∑ j ∈ range ((col cuts n 2).length / 2), ((full (col cuts n 2) j).value J x).val) % 2 := by
    rw [← val_sum, ← value_merged]; exact congrArg ZMod.val (hg _)
  rw [l₀] at c₀; rw [l₁] at c₁
  conv_lhs at c₀ => rw [col, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, top, d, ← hc]
  conv_lhs at c₁ => rw [col, List.map_cons, List.map_append, List.sum_cons, List.sum_append, top, d, g _ (full (col cuts n 0)) fun _ => rfl]
  conv_lhs at c₂ => rw [col, List.map_cons, List.map_append, List.sum_cons, List.sum_append, top, d, g _ (full (col cuts n 1)) fun _ => rfl]
  conv_lhs at c₃ => rw [col, List.map_cons, List.map_append, List.sum_cons, List.sum_append, top, d, List.map_singleton, List.sum_singleton,
    Lin.value_var, z]
  refine (ZMod.natCast_eq_natCast_iff' _ _ 16).2 ?_
  simp only [number, Fin.sum_univ_four, sum_add_distrib, ← mul_sum, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  unfold second first at *
  omega⟩

end MoulinCores.Run
