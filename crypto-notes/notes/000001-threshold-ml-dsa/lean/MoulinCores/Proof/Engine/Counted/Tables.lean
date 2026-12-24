import MoulinCores.Proof.Engine.Counted.Basic

/-! # Chains of carries and alias tables, as written forms -/
noncomputable section
namespace MoulinCores.Run.Tables
open Common Finset Classical Circuits
variable {Pub V : Type} {π : Pub} {x : V → Bit} {U : V → Prop} {n t a : ℕ}

/-- The carry into column `i`: zero, or a gate. -/
def link (name : Fin t → V) (i : ℕ) : Lin Pub V := if h : 1 ≤ i ∧ i ≤ t then .var (name ⟨i - 1, by omega⟩) else 0
theorem value_link {name : Fin t → V} {f : ℕ → Bit} (h0 : f 0 = 0)
    (h : ∀ i : Fin t, (link name i).value π x = f i → x (name i) = f (i + 1)) : ∀ i ≤ t, (link name i).value π x = f i
  | 0, _ => by rw [link, dif_neg (by omega), h0, Lin.value_zero]
  | i + 1, hi => by
    rw [link, dif_pos ⟨by omega, hi⟩, Lin.value_var]
    exact h ⟨i, hi⟩ (value_link h0 h i (by omega))
theorem reads_link {name : Fin t → V} {i} (h : ∀ j : Fin t, j.val + 1 = i → U (name j)) : (link (Pub := Pub) name i).Reads U := by
  unfold link; split_ifs with z
  exacts [(Lin.reads_var _).2 (h _ (by show i - 1 + 1 = i; omega)), Lin.reads_zero]
theorem len_link (name : Fin t → V) (i) : (link (Pub := Pub) name i).len ≤ 1 := by unfold link; split_ifs <;> simp
/-- Named bits, filled with zeros. -/
def filled (name : Fin t → V) (i : ℕ) : Lin Pub V := if h : i < t then .var (name ⟨i, h⟩) else 0
theorem value_filled (name : Fin t → V) (i) : (filled name i).value π x = pad (fun j => x (name j)) i := by
  unfold filled pad; split_ifs <;> simp
theorem reads_filled {name : Fin t → V} (h : ∀ j, U (name j)) (i) : (filled (Pub := Pub) name i).Reads U := by
  unfold filled; split_ifs
  exacts [(Lin.reads_var _).2 (h _), Lin.reads_zero]
theorem len_filled (name : Fin t → V) (i) : (filled (Pub := Pub) name i).len ≤ 1 := by unfold filled; split_ifs <;> simp

/-- One carry of the comparison of the bits `cmp` with `K`. -/
def belowForm (cmp name : Fin t → V) (K : ℕ → Lin Pub V) (i : ℕ) : Quad Pub V := .mul (filled cmp i + K i) (K i + link name i) (link name i)
theorem value_below {cmp name : Fin t → V} {K : ℕ → Lin Pub V} {κ : ℕ → Bit} (hK : ∀ i, (K i).value π x = κ i)
    (h : ∀ i : Fin t, x (name i) = (belowForm cmp name K i).value π x) :
    ∀ i ≤ t, (link name i).value π x = below (pad fun j => x (cmp j)) κ i :=
  value_link rfl fun i e => by
    rw [h, belowForm, Quad.value_mul, Lin.value_add, Lin.value_add, e, hK, value_filled, below, add_comm]
theorem reads_below {cmp name : Fin t → V} {K : ℕ → Lin Pub V} {i} (h₁ : ∀ j, U (cmp j)) (h₂ : (K i).Reads U)
    (h₃ : ∀ j : Fin t, j.val + 1 = i → U (name j)) : (belowForm cmp name K i).Reads U :=
  Quad.reads_mul.2 ⟨Lin.reads_add.2 ⟨reads_filled h₁ i, h₂⟩, Lin.reads_add.2 ⟨h₂, reads_link h₃⟩, reads_link h₃⟩
theorem small_below {cmp name : Fin t → V} {K : ℕ → Lin Pub V} {i m} (h : (K i).len + 1 ≤ m) : (belowForm cmp name K i).Small 1 m := by
  have := len_filled (Pub := Pub) cmp i; have := len_link (Pub := Pub) name i
  exact Quad.small_mul le_rfl (by rw [Lin.len_add]; omega) (by rw [Lin.len_add]; omega) (by omega)

/-- The names of the bits and gates of one draw from a table. -/
structure Names (V : Type) (a t : ℕ) where (idx : Fin a → V) (cmp : Fin t → V) (prod : Big a → V) (carry : Fin t → V)
namespace Names
variable (N : Names V a t) (T : Table n t)
def bits : Fin a → Lin Pub V := fun i => .var (N.idx i)
/-- A function of the index. -/
def look (f : (Fin a → Bit) → Bit) : Lin Pub V := anyLin (fun _ => f) (prodLin N.bits N.prod)
def prodForm (S : Big a) : Quad Pub V := Run.prodForm N.bits N.prod S
def carryForm (i : ℕ) : Quad Pub V := belowForm N.cmp N.carry (fun i => N.look fun y => bitAt (T.keep (.ofNat _ (number y))) i) i
def chosenForm (s : Lin Pub V) (i : Fin a) : Quad Pub V :=
  let o : Lin Pub V := N.look fun y => bitAt (T.other (.ofNat _ (number y))) i
  .mul (link N.carry t) (.var (N.idx i) + o) (o + s)
variable {N T}
theorem value_look (hp : ∀ S, x (N.prod S) = (N.prodForm S).value π x) (f) : (N.look f).value π x = f fun i => x (N.idx i) :=
  value_anyLin fun S => (value_prodLin hp S).trans (prod_congr rfl fun _ _ => Lin.value_var _)
theorem value_chosen (hp : ∀ S, x (N.prod S) = (N.prodForm S).value π x) (hc : ∀ i : Fin t, x (N.carry i) = (N.carryForm T i).value π x)
    (s : Lin Pub V) (i) : (N.chosenForm T s i).value π x = T.chosen (fun j => x (N.idx j), fun j => x (N.cmp j)) i + s.value π x := by
  have c := value_below (fun i => value_look hp _) hc t le_rfl
  simp only [chosenForm, Quad.value_mul, Lin.value_add, Lin.value_var, value_look hp, c, Table.chosen, Table.carries]
  ring
theorem reads_look (h₁ : ∀ i, U (N.idx i)) (h₂ : ∀ S, U (N.prod S)) (f) : (N.look (Pub := Pub) f).Reads U :=
  reads_anyLin fun _ => reads_prodLin (fun i => (Lin.reads_var _).2 (h₁ i)) fun _ => h₂ _
theorem reads_prod (h₁ : ∀ i, U (N.idx i)) {S : Big a} (h₂ : ∀ S' : Big a, #S'.1 < #S.1 → U (N.prod S')) : (N.prodForm (Pub := Pub) S).Reads U :=
  reads_prodForm (fun i => (Lin.reads_var _).2 (h₁ i)) h₂
theorem reads_carry (h₁ : ∀ i, U (N.idx i)) (h₂ : ∀ S, U (N.prod S)) (h₃ : ∀ j, U (N.cmp j)) {i}
    (h₄ : ∀ j : Fin t, j.val + 1 = i → U (N.carry j)) : (N.carryForm (Pub := Pub) T i).Reads U := reads_below h₃ (reads_look h₁ h₂ _) h₄
theorem reads_chosen (h₁ : ∀ i, U (N.idx i)) (h₂ : ∀ S, U (N.prod S)) (h₄ : ∀ j, U (N.carry j)) {s : Lin Pub V} (hs : s.Reads U) (i) :
    (N.chosenForm T s i).Reads U :=
  Quad.reads_mul.2 ⟨reads_link fun j _ => h₄ j, Lin.reads_add.2 ⟨(Lin.reads_var _).2 (h₁ i), reads_look h₁ h₂ _⟩,
    Lin.reads_add.2 ⟨reads_look h₁ h₂ _, hs⟩⟩
theorem len_look (f) : (N.look (Pub := Pub) f).len + 1 ≤ 2 ^ a := by
  have : (N.look (Pub := Pub) f).len ≤ 2 ^ a - 1 :=
    len_anyLin_le (by simp [prodLin]) (len_prodLin le_rfl fun _ => (Lin.len_var _).le)
  have := Nat.one_le_two_pow (n := a); omega
theorem small_prod (S) : (N.prodForm (Pub := Pub) S).Small 1 (2 ^ a) :=
  small_prodForm le_rfl Nat.one_le_two_pow (fun _ => (Lin.len_var _).trans_le Nat.one_le_two_pow) S
theorem small_carry (i) : (N.carryForm (Pub := Pub) T i).Small 1 (2 ^ a) := small_below (len_look _)
theorem small_chosen {s : Lin Pub V} (hs : s.len ≤ 1) (i) : (N.chosenForm T s i).Small 1 (2 ^ a) := by
  have := len_look (Pub := Pub) (N := N) fun y => bitAt (T.other (.ofNat _ (number y))) i
  exact Quad.small_mul le_rfl ((len_link ..).trans Nat.one_le_two_pow) (by rw [Lin.len_add, Lin.len_var]; omega) (by rw [Lin.len_add]; omega)
end Names
theorem Big.le (S : Big a) : 2 ≤ #S.1 ∧ #S.1 ≤ a := ⟨S.2, (card_le_univ _).trans_eq (Fintype.card_fin a)⟩

end MoulinCores.Run.Tables
