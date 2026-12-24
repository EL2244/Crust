import Model.RO.Box
import Model.PF.Prod
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.PF
attribute [local irreducible] unifT

noncomputable def I (p : Prop) : Rat := if p then 1 else 0
theorem I_pos {p : Prop} (h : p) : I p = 1 := if_pos h
theorem I_neg {p : Prop} (h : ¬ p) : I p = 0 := if_neg h
theorem I_nonneg (p : Prop) : 0 ≤ I p := by unfold I; split <;> decide
theorem I_eq (p : Prop) [Decidable p] : I p = ind (decide p) := by by_cases h : p <;> simp [I, h]
noncomputable def P {α : Type} (d : Dist α) (p : α → Prop) : Rat := d.E fun a => I (p a)

def pre (m : Nat) (hm : m ≤ 2 ^ 25) (b : Big) : Fin m → Fin 256 := fun i => b.1 ⟨i.val, by omega⟩
theorem take_length (b : Big) (m : Nat) : (b.take m).length = m := by simp [Big.take, tab]
theorem bytesOf_pre (m : Nat) (hm : m ≤ 2 ^ 25) (b : Big) : bytesOf (pre m hm b) = b.take m := by
  apply List.ext_getElem
  · simp [bytesOf, Big.take, tab]
  · intro i h1 h2
    have hi : i < m := by simpa [bytesOf] using h1
    simp only [bytesOf, Big.take, tab, List.getElem_map, List.getElem_finRange, List.getElem_range, pre, Big.byte]
    rw [dif_pos (by omega)]; rfl
theorem bytesOf_y (b : Big) : bytesOf b.y = b.take 64 := bytesOf_pre 64 (by decide) b
theorem bytesOf_inj {m : Nat} {x y : Fin m → Fin 256} (h : bytesOf x = bytesOf y) : x = y := by
  funext i
  have := congrArg (fun l => l[i.val]?) h
  simp only [bytesOf, List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by simp)] at this
  simp only [List.getElem_finRange, Option.map_some, Option.some.injEq] at this
  exact Fin.ext this
theorem bytesOf_length {m : Nat} (x : Fin m → Fin 256) : (bytesOf x).length = m := by simp [bytesOf]

instance : Nonempty Big := ⟨(fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)⟩
theorem big_mass : (unifT Big).mass = 1 := unifT_mass

theorem fin_add_inj {a b c : Fin 256} (h : a + c = b + c) : a = b := by
  have := congrArg Fin.val h; simp only [Fin.val_add] at this; apply Fin.ext; omega
theorem E_pre (m : Nat) (hm : m ≤ 2 ^ 25) (g : (Fin m → Fin 256) → Rat) :
    (unifT Big).E (fun b => g (pre m hm b)) = (unifT (Fin m → Fin 256)).E g := by
  let σ : (Fin m → Fin 256) → Big → Big := fun d b =>
    (fun i => if h : i.val < m then b.1 i + d ⟨i.val, h⟩ else b.1 i, b.2)
  have hσ : ∀ d a b, σ d a = σ d b → a = b := fun d a b h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun i => ?_) h2
    have := congrFun h1 i
    by_cases c : i.val < m
    · simp only [σ, c, dif_pos] at this; exact fin_add_inj this
    · simpa [σ, c] using this
  have e1 : ∀ d : Fin m → Fin 256, (unifT Big).E (fun b => g (pre m hm b)) = (unifT Big).E (fun b => g fun i => pre m hm b i + d i) := fun d => by
    rw [← unifT_inj (σ d) (hσ d) (fun b => g (pre m hm b))]
    exact E_congr _ fun b => congrArg g (funext fun i => by simp [pre, σ, i.isLt])
  have e2 : ∀ c : Fin m → Fin 256, (unifT (Fin m → Fin 256)).E (fun d => g fun i => c i + d i) = (unifT (Fin m → Fin 256)).E g :=
    fun c => unifT_inj (fun d i => c i + d i) (fun a b h => funext fun i => by
      have := congrArg Fin.val (congrFun h i); simp only [Fin.val_add] at this; apply Fin.ext; omega) g
  calc (unifT Big).E (fun b => g (pre m hm b))
      = (unifT (Fin m → Fin 256)).E (fun _ => (unifT Big).E (fun b => g (pre m hm b))) := (E_one unifT_mass _).symm
    _ = (unifT (Fin m → Fin 256)).E (fun d => (unifT Big).E (fun b => g fun i => pre m hm b i + d i)) := E_congr _ e1
    _ = (unifT Big).E (fun b => (unifT (Fin m → Fin 256)).E (fun d => g fun i => pre m hm b i + d i)) := E_comm _ _ _
    _ = (unifT Big).E (fun _ => (unifT (Fin m → Fin 256)).E g) := E_congr _ fun b => e2 _
    _ = _ := E_one big_mass _
theorem E_y (g : Y → Rat) : (unifT Big).E (fun b => g b.y) = (unifT Y).E g := E_pre 64 (by decide) g

theorem P_mono {α : Type} (d : Dist α) {p q : α → Prop} (h : ∀ a, p a → q a) : P d p ≤ P d q :=
  E_mono _ fun a => by
    by_cases c : p a
    · rw [I_pos c, I_pos (h a c)]; exact Rat.le_refl
    · rw [I_neg c]; exact I_nonneg _
theorem P_or {α : Type} (d : Dist α) (p q : α → Prop) : P d (fun a => p a ∨ q a) ≤ P d p + P d q := by
  unfold P; rw [← E_add]
  exact E_mono _ fun a => by
    have := I_nonneg (p a); have := I_nonneg (q a)
    by_cases c : p a
    · rw [I_pos (Or.inl c), I_pos c]; grind
    · by_cases c' : q a
      · rw [I_pos (Or.inr c'), I_pos c']; grind
      · rw [I_neg (fun h => h.elim c c')]; grind
theorem P_false {α : Type} (d : Dist α) {p : α → Prop} (h : ∀ a, ¬ p a) : P d p = 0 := by
  unfold P; rw [E_congr _ (g := fun _ => 0) fun a => I_neg (h a), E_zero]
theorem P_exists {α ι : Type} (d : Dist α) (l : List ι) (p : ι → α → Prop) {w : Rat}
    (h : ∀ i ∈ l, P d (p i) ≤ w) : P d (fun a => ∃ i ∈ l, p i a) ≤ l.length * w := by
  induction l with
  | nil => rw [P_false _ (by simp)]; simp
  | cons i l ih =>
    have h1 := P_or d (p i) (fun a => ∃ j ∈ l, p j a)
    have h2 := P_mono d (p := fun a => ∃ j ∈ i :: l, p j a) (q := fun a => p i a ∨ ∃ j ∈ l, p j a) fun a h => by simpa using h
    have h3 := h i (by simp); have h4 := ih fun j hj => h j (by simp [hj])
    simp only [List.length_cons, Rat.natCast_add]; grind
theorem point_fun (m : Nat) (x : Fin m → Fin 256) : P (unifT (Fin m → Fin 256)) (fun y => y = x) = 1 / 2 ^ (8 * m) := by
  have := Pr_unifT (α := Fin m → Fin 256) (fun y => y = x)
  rw [cnt_eq_one, card_fun, card_fin, card_fin, show 256 ^ m = 2 ^ (8 * m) by rw [Nat.pow_mul]] at this
  unfold P; rw [E_congr _ fun y => @I_eq (y = x) (propDecidable _)]
  exact this.trans (by simp)
theorem w_nonneg (k : Nat) : (0 : Rat) ≤ 1 / 2 ^ k := div_nonneg' (by decide) (Rat.pow_nonneg (by decide))
theorem bytes_point (m : Nat) (z : Bytes) : P (unifT (Fin m → Fin 256)) (fun y => bytesOf y = z) ≤ 1 / 2 ^ (8 * m) := by
  by_cases h : ∃ x : Fin m → Fin 256, bytesOf x = z
  · obtain ⟨x, rfl⟩ := h
    rw [← point_fun m x]
    exact P_mono _ fun y => bytesOf_inj
  · rw [P_false _ fun y e => h ⟨y, e⟩]; exact w_nonneg _
theorem take_point (m : Nat) (hm : m ≤ 2 ^ 25) (z : Bytes) : P (unifT Big) (fun b => b.take m = z) ≤ 1 / 2 ^ (8 * m) := by
  have := E_pre m hm (fun y => I (bytesOf y = z))
  simp only [bytesOf_pre] at this
  unfold P; rw [this]; exact bytes_point m z
theorem P_mem_y (l : List Y) : P (unifT Y) (fun y => y ∈ l) ≤ l.length * (1 / 2 ^ 512) := by
  refine Rat.le_trans (P_mono _ (q := fun y => ∃ x ∈ l, y = x) fun y h => ⟨y, h, rfl⟩) (P_exists _ l _ fun x _ => ?_)
  exact le_of_eq' (point_fun 64 x)

section slots
variable {J : Type}
noncomputable def slots (u : List J) : Dist (J → Big) := prodF (fun _ => unifT Big) (fun _ => Classical.ofNonempty) u
theorem slots_mass (u : List J) : (slots u).mass = 1 := prodF_mass _ (fun _ => big_mass) u
theorem slots_cons (j : J) (u : List J) (F : (J → Big) → Rat) :
    (slots (j :: u)).E F = (unifT Big).E fun b => (slots u).E fun G => F (setAt G j b) := by
  simp only [slots, prodF, E_bind, E_map]
theorem slots_resample {j : J} {u : List J} (hj : j ∈ u) (F : (J → Big) → Rat) :
    (slots u).E F = (unifT Big).E fun b => (slots u).E fun G => F (setAt G j b) := by
  induction u generalizing F with
  | nil => simp at hj
  | cons i u ih =>
    by_cases e : i = j
    · subst e
      rw [slots_cons]
      exact E_congr _ fun b => by
        rw [slots_cons]; simp only [setAt_setAt]; exact (E_one big_mass _).symm
    · have hj' : j ∈ u := by simpa [Ne.symm e] using hj
      rw [slots_cons]
      rw [E_congr _ fun x => ih hj' _, E_comm]
      exact E_congr _ fun b => by
        rw [slots_cons]; exact E_congr _ fun x => E_congr _ fun G => by rw [setAt_comm _ e]
theorem slots_hit {j : J} {u : List J} (hj : j ∈ u) (m : Nat) (hm : m ≤ 2 ^ 25) (p : (J → Big) → Prop)
    (h : ∀ G, ∃ z, ∀ b, p (setAt G j b) → b.take m = z) : P (slots u) p ≤ 1 / 2 ^ (8 * m) := by
  unfold P
  rw [slots_resample hj, E_comm]
  refine Rat.le_trans (E_mono _ (g := fun _ => 1 / 2 ^ (8 * m)) fun G => ?_) (le_of_eq' (E_one (slots_mass u) _))
  obtain ⟨z, hz⟩ := h G
  exact Rat.le_trans (P_mono _ (p := fun b => p (setAt G j b)) hz) (take_point m hm z)
end slots

theorem xorB_length (a b : Bytes) : (xorB a b).length = min a.length b.length := by simp [xorB]
theorem xorB_comm (a b : Bytes) : xorB a b = xorB b a := by
  unfold xorB; rw [List.zipWith_comm]; congr 1; funext x y; exact Nat.xor_comm _ _
theorem xorB_cancel {a a' b : Bytes} (h1 : a.length = b.length) (h2 : a'.length = b.length) (h : xorB a b = xorB a' b) : a = a' := by
  apply List.ext_getElem (by omega)
  intro i hi hi'
  have := congrArg (fun l => l[i]?) h
  simp only [xorB, List.getElem?_zipWith] at this
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (show i < b.length by omega)] at this
  simp only [Option.some.injEq] at this
  have := congrArg (· ^^^ b[i]'(by omega)) this
  simpa [Nat.xor_assoc] using this

end E2E.SB
