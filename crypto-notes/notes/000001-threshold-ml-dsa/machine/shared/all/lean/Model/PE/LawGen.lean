import Model.PE.Defs
namespace E2E.PE
open MM Skel Skel.Dist Classical

theorem lsum_perm' {α : Type} {l m : List α} (h : l.Perm m) (g : α → Rat) : Skel.lsum l g = Skel.lsum m g := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [Skel.lsum_cons, ih]
  | swap x y l => simp only [Skel.lsum_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem unifT_bij {α β : Type} [FinT α] [FinT β] (f : α → β) (g : β → α) (h1 : ∀ a, g (f a) = a) (h2 : ∀ b, f (g b) = b)
    (G : β → Rat) : (unifT α).E (fun a => G (f a)) = (unifT β).E G := by
  rw [unifT_E, unifT_E, card_eq_of_inv f g h1 h2, ← Skel.lsum_map (univ α) f G]
  congr 1
  refine lsum_perm' ((List.perm_ext_iff_of_nodup ?_ nodup_univ).2 fun b => ⟨fun _ => mem_univ b, fun _ => ?_⟩) G
  · exact nodup_map_of_injOn f nodup_univ fun a _ b _ e => by rw [← h1 a, e, h1]
  · exact List.mem_map.2 ⟨g b, mem_univ _, h2 b⟩

theorem unifT_fin (n : Nat) (G : Nat → Rat) : (unifT (Fin n)).E (fun x => G x.val) = (unifNat n).E G := by
  unfold unifT unifNat
  rw [E_unif, E_unif, ← Skel.lsum_map (univ (Fin n)) Fin.val G]
  show _ * Skel.lsum ((List.finRange n).map Fin.val) G = _
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [e, List.length_range]
  show ((List.finRange n).length : Rat)⁻¹ * _ = _
  rw [List.length_finRange]
theorem unifT_bool (G : Bool → Rat) : (unifT Bool).E G = fairBit.E G := rfl

section prod
variable {γ : Type}
theorem prodF_snoc (k : Nat → Dist γ) (e₀ : Nat → γ) {u : List Nat} {j : Nat} (hj : j ∉ u) (G : (Nat → γ) → Rat) :
    (prodF k e₀ (u ++ [j])).E G = (prodF k e₀ u).E fun e => (k j).E fun x => G (setAt e j x) := by
  induction u generalizing G with
  | nil => simp only [List.nil_append, prodF, E_bind, E_map, E_pure]
  | cons i u ih =>
    have h1 : j ∉ u := fun x => hj (List.mem_cons_of_mem _ x)
    have h2 : j ≠ i := fun x => hj (x ▸ List.mem_cons_self)
    simp only [List.cons_append, prodF, E_bind, E_map, ih h1]
    exact E_congr _ fun x => E_congr _ fun e => E_congr _ fun y => by rw [setAt_comm _ h2]
theorem prodF_succ (k : Nat → Dist γ) (e₀ : Nat → γ) (n : Nat) (G : (Nat → γ) → Rat) :
    (prodF k e₀ (List.range (n + 1))).E G = (prodF k e₀ (List.range n)).E fun e => (k n).E fun x => G (setAt e n x) := by
  rw [List.range_succ]; exact prodF_snoc k e₀ (by simp) G
def Dep {δ : Type} (m : Nat) (G : (Nat → γ) → δ) : Prop := ∀ e e', (∀ i, i < m → e i = e' i) → G e = G e'
theorem prodF_default (k : Nat → Dist γ) (e₀ e₁ : Nat → γ) (u : List Nat) (G : (Nat → γ) → Rat)
    (hG : ∀ e e', (∀ i ∈ u, e i = e' i) → G e = G e') : (prodF k e₀ u).E G = (prodF k e₁ u).E G := by
  induction u generalizing G with
  | nil => simp only [prodF, E_pure]; exact hG _ _ fun _ h => by cases h
  | cons j u ih =>
    simp only [prodF, E_bind, E_map]
    refine E_congr _ fun x => ih _ fun e e' h => hG _ _ fun i hi => ?_
    by_cases c : i = j
    · subst c; simp
    · rw [setAt_ne _ _ c, setAt_ne _ _ c]; exact h i ((List.mem_cons.1 hi).resolve_left c)
theorem prodF_drop {d : Dist γ} (hd : d.mass = 1) (e₀ e₁ : Nat → γ) {m n : Nat} (h : m ≤ n) (G : (Nat → γ) → Rat)
    (hG : Dep m G) : (prodF (fun _ => d) e₀ (List.range n)).E G = (prodF (fun _ => d) e₁ (List.range m)).E G := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact prodF_default _ _ _ _ _ fun e e' x => hG e e' fun i hi => by omega
  | succ n ih =>
    by_cases c : m = n + 1
    · subst c; exact prodF_default _ _ _ _ _ fun e e' x => hG e e' fun i hi => x i (List.mem_range.2 hi)
    · rw [prodF_succ, ← ih (by omega)]
      refine E_congr _ fun e => ?_
      rw [E_congr (g := fun _ => G e) _ fun x => hG _ _ fun i hi => setAt_ne _ _ (by omega), E_const, hd, Rat.one_mul]

variable {α : Type} [FinT α] [Nonempty α]
def snocF {n : Nat} (x : (Fin n → α) × α) : Fin (n + 1) → α := fun i => if h : i.val < n then x.1 ⟨i, h⟩ else x.2
theorem unifT_fun (n : Nat) (m : Nat → α → γ) (k : Nat → Dist γ) (e₀ : Nat → γ)
    (h : ∀ i, i < n → ∀ G, (unifT α).E (fun x => G (m i x)) = (k i).E G) (G : (Nat → γ) → Rat) :
    (unifT (Fin n → α)).E (fun g => G fun i => if h : i < n then m i (g ⟨i, h⟩) else e₀ i)
      = (prodF k e₀ (List.range n)).E G := by
  induction n generalizing G with
  | zero =>
    rw [E_congr (g := fun _ => G e₀) _ fun g => congrArg G (funext fun i => dif_neg (by omega)), E_const, unifT_mass,
      Rat.one_mul]
    simp only [List.range_zero, prodF, E_pure]
  | succ n ih =>
    rw [prodF_succ, ← ih (fun i hi => h i (by omega)),
      ← unifT_bij (β := Fin (n + 1) → α) snocF (fun g => (fun i => g ⟨i, by omega⟩, g ⟨n, by omega⟩))
        (fun x => Prod.ext (funext fun i => dif_pos i.isLt) (dif_neg (Nat.lt_irrefl n)))
        (fun g => funext fun i => by
          unfold snocF; split
          · rfl
          · exact congrArg g (Fin.ext (by have := i.isLt; simp only; omega))), unifT_prod]
    refine E_congr _ fun a => ?_
    rw [← h n (by omega)]
    refine E_congr _ fun x => congrArg G (funext fun i => ?_)
    unfold setAt snocF
    by_cases c : i = n
    · subst c; simp
    · by_cases c2 : i < n
      · simp [c, c2, show i < n + 1 by omega]
      · simp [c, c2, show ¬ i < n + 1 by omega]
theorem unifT_draws {m n : Nat} (hm : m ≤ n) (φ : α → γ) (z : α) {d : Dist γ} (e₀ : γ)
    (h : ∀ G, (unifT α).E (fun x => G (φ x)) = d.E G) (G : (Nat → γ) → Rat) (hG : Dep m G) :
    (unifT (Fin n → α)).E (fun g => G fun i => φ (ofFin g z i)) = (draws d e₀ m).E G := by
  have hd : d.mass = 1 := by unfold mass; rw [← h]; exact unifT_mass α
  unfold draws
  rw [← prodF_drop hd (fun _ => φ z) _ hm G hG, ← unifT_fun n (fun _ => φ) _ _ fun _ _ => h]
  exact E_congr _ fun g => congrArg G (funext fun i => by unfold ofFin; split <;> rfl)
theorem unifT_draws' (n : Nat) (φ : α → γ) (z : α) {d : Dist γ}
    (h : ∀ G, (unifT α).E (fun x => G (φ x)) = d.E G) (G : (Nat → γ) → Rat) :
    (unifT (Fin n → α)).E (fun g => G fun i => φ (ofFin g z i)) = (draws d (φ z) n).E G := by
  unfold draws
  rw [← unifT_fun n (fun _ => φ) _ _ fun _ _ => h]
  exact E_congr _ fun g => congrArg G (funext fun i => by unfold ofFin; split <;> rfl)
theorem idx_lt {a b i t : Nat} (hi : i < a) (ht : t < b) : b * i + t < a * b :=
  calc b * i + t < b * (i + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ b * a := Nat.mul_le_mul_left b hi
    _ = a * b := Nat.mul_comm b a
theorem unifT_groups {N a b : Nat} (hN : N = a * b) (z : α) (ψ : (Nat → α) → γ) (hψ : Dep b ψ) {d : Dist γ} (e₀ : γ)
    (h : ∀ G, (unifT (Fin b → α)).E (fun w => G (ψ (ofFin w z))) = d.E G) (G : (Nat → γ) → Rat) :
    (unifT (Fin N → α)).E (fun g => G fun i => if i < a then ψ (fun t => ofFin g z (b * i + t)) else e₀)
      = (draws d e₀ a).E G := by
  subst hN
  unfold draws
  rw [← unifT_fun a (fun _ (w : Fin b → α) => ψ (ofFin w z)) _ _ fun _ _ => h,
    ← unifT_bij (α := Fin (a * b) → α) (β := Fin a → Fin b → α) (fun g i t => g ⟨b * i + t, idx_lt i.isLt t.isLt⟩)
      (fun w x => w ⟨x / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm a b))⟩
        ⟨x % b, Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => by have := x.isLt; simp [e] at this)⟩)
      (fun g => funext fun x => congrArg g (Fin.ext (Nat.div_add_mod x b)))
      (fun w => funext fun i => funext fun t => by
        have hb : 0 < b := Nat.zero_lt_of_lt t.isLt
        have e1 : (b * i + t) / b = i := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt]; rfl
        have e2 : (b * i + t) % b = t := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        simp only [e1, e2])]
  refine E_congr _ fun g => congrArg G (funext fun i => ?_)
  by_cases c : i < a
  · rw [if_pos c, dif_pos c]
    exact hψ _ _ fun t ht => by unfold ofFin; rw [dif_pos (idx_lt c ht), dif_pos ht]
  · rw [if_neg c, dif_neg c]
end prod

theorem unifT_num (n : Nat) (G : Nat → Rat) :
    (unifT (Fin n → Bool)).E (fun w => G (Sig.Circ.numN (ofFin w false) n)) = (unifNat (2 ^ n)).E G := by
  rw [← unifT_fin]
  exact unifT_bij (α := Fin n → Bool) (β := Fin (2 ^ n)) (fun w => ⟨Sig.Circ.numN (ofFin w false) n, Sig.Circ.numN_lt _ _⟩)
    (fun x t => x.val.testBit t) (fun w => funext fun t => by
      show (Sig.Circ.numN (ofFin w false) n).testBit t = w t
      rw [Sig.Circ.testBit_numN _ _ _ t.isLt]; exact dif_pos t.isLt)
    (fun x => Fin.ext (by
      show Sig.Circ.numN (ofFin (fun t : Fin n => x.val.testBit t) false) n = x.val
      rw [Sig.Circ.numN_congr (b := ofFin (fun t : Fin n => x.val.testBit t) false) (b' := fun j => x.val.testBit j)
        fun j hj => dif_pos hj, Sig.Circ.numN_testBit,
        Nat.mod_eq_of_lt x.isLt])) fun x => G x.val
theorem unifT_trits (G : Nat → Rat) :
    (unifT (Fin 2 → Fin 3)).E (fun w => G (3 * (ofFin w 0 0).val + (ofFin w 0 1).val)) = (unifNat 9).E G := by
  rw [← unifT_fin]
  exact unifT_bij (α := Fin 2 → Fin 3) (β := Fin 9) (fun w => ⟨3 * (w 0).val + (w 1).val, by omega⟩)
    (fun x t => if t = 0 then ⟨x / 3, by omega⟩ else ⟨x % 3, by omega⟩) (fun w => funext fun t => by
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl <;> apply Fin.ext <;> simp <;> omega)
    (fun x => Fin.ext (by simp; omega)) fun x => G x.val

end E2E.PE
