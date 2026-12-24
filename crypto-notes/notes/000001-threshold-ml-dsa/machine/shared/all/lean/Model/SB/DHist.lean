import Model.SB.J
import Model.SB.Prob
namespace E2E.SB.D
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1}

section value
variable {σ α : Type} {st : Step σ (KemQ K.toKem) (KemA K.toKem)}
noncomputable def V (st : Step σ (KemQ K.toKem) (KemA K.toKem)) (T : KP K α) (k : σ) (Ψ : α × σ → Rat) : Rat := (T.run st k).E Ψ
theorem V_ret (x : α) (k : σ) (Ψ : α × σ → Rat) : V st (.ret x) k Ψ = Ψ (x, k) := by simp only [V, Prog.run, E_pure]
theorem V_coin {B : Type} (d : Dist B) (f : B → KP K α) (k : σ) (Ψ : α × σ → Rat) :
    V st (.coin d f) k Ψ = d.E fun b => V st (f b) k Ψ := by simp only [V, Prog.run, E_bind]
theorem V_ask (q : KemQ K.toKem) (f : KemA K.toKem → KP K α) (k : σ) (Ψ : α × σ → Rat) :
    V st (.ask q f) k Ψ = (st k q).E fun r => V st (f r.1) r.2 Ψ := by simp only [V, Prog.run, E_bind]
theorem V_fail (k : σ) (Ψ : α × σ → Rat) : V st (Prog.fail : KP K α) k Ψ = 0 := by simp [V, Prog.fail, Prog.run]
theorem V_nn (T : KP K α) (k : σ) {Ψ : α × σ → Rat} (h : ∀ y, 0 ≤ Ψ y) : 0 ≤ V st T k Ψ := E_nonneg _ h
theorem V_le (T : KP K α) (k : σ) {Ψ : α × σ → Rat} (h : ∀ y, Ψ y ≤ 1) : V st T k Ψ ≤ 1 := E_le_const _ (by decide) fun y _ => h y
theorem unifT_big : unifT Big = unif (univ Big) := by unfold unifT; rfl
end value

theorem look_cons {X A : Type} [DecidableEq X] (x' x : X) (y : A) (τ : Table X A) :
    look ((x', y) :: τ) x = if x' = x then some y else look τ x := rfl
theorem look_keep {X A : Type} [DecidableEq X] {τ : Table X A} {c x : X} {b y : A} (h0 : look τ c = none) (h : look τ x = some y) :
    look ((c, b) :: τ) x = some y := by
  rw [look_cons, if_neg fun e => by rw [e, h] at h0; cases h0]; exact h
theorem E_add_le {α : Type} (d : Dist α) (X : α → Rat) {B : Rat} (hB : 0 ≤ B) : d.E (fun a => X a + B) ≤ d.E X + B := by
  rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const d hB fun _ _ => Rat.le_refl)
theorem E_le_add {β : Type} (d : Dist β) {A Z : β → Rat} {B : Rat} (hB : 0 ≤ B) (h : ∀ b, d.Supp b → A b ≤ Z b + B) :
    d.E A ≤ d.E Z + B := Rat.le_trans (E_mono_supp h) (E_add_le d Z hB)
theorem abort_le {β : Type} (d : Dist β) (bad : β → Prop) [dec : ∀ b, Decidable (bad b)] {A Z : β → Rat} {B : Rat} (hB : 0 ≤ B)
    (h1 : ∀ b, A b ≤ 1) (h : ∀ b, d.Supp b → ¬ bad b → A b ≤ Z b + B) :
    d.E A ≤ d.E (fun b => if bad b then 0 else Z b) + B + P d bad := by
  have := E_le_add d (A := A) (Z := fun b => (if bad b then 0 else Z b) + I (bad b)) hB fun b hb => by
    by_cases c : bad b
    · rw [if_pos c, I_pos c]; have := h1 b; grind
    · rw [if_neg c, I_neg c]; have := h b hb c; grind
  rw [E_add] at this; unfold P; grind
theorem cast_le {a b : Nat} (h : a ≤ b) {w : Rat} (hw : 0 ≤ w) : (a : Rat) * w ≤ b * w :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) hw
theorem cast_nn (a : Nat) {w : Rat} (hw : 0 ≤ w) : 0 ≤ (a : Rat) * w := Rat.mul_nonneg Rat.natCast_nonneg hw
@[irreducible] def ww : Rat := 1 / 2 ^ 512
theorem ww_eq : ww = 1 / 2 ^ 512 := by unfold ww; rfl
theorem ww_nn : 0 ≤ ww := ww_eq ▸ w_nonneg 512
theorem seen_le (l : List Y) {n : Nat} (h : l.length ≤ n) : P (unifT Big) (fun b => b.y ∈ l) ≤ n * ww := by
  have h1 : P (unifT Big) (fun b => b.y ∈ l) = P (unifT Y) (· ∈ l) := E_y fun y => I (y ∈ l)
  rw [h1, ww_eq]; exact Rat.le_trans (P_mem_y l) (cast_le h (w_nonneg 512))

theorem name_lt {s : ISt K} {a : Nat} (h : a < s.names.length) : s.name a = s.names[a] := by
  unfold ISt.name; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem name_mem {s : ISt K} {a : Nat} (h : a < s.names.length) : s.name a ∈ s.names := name_lt h ▸ List.getElem_mem h
def isH : BA K → Bool | .h _ => true | .ct .. => true | _ => false
theorem makers_cons (q : BQ K) (a : BA K) (h : BH K) : makers ((q, a) :: h) = makers h ++ if isH a then [q] else [] := by
  cases a <;> rfl
structure HF (Sh : HK → KN K → Prop) (h : BH K) (l : List (KN K)) : Prop where
  len : (makers h).length = l.length
  shape : ∀ a kd, kindAt h a = some kd → Sh kd (l.getD a (.val []))
variable {Sh : HK → KN K → Prop} {h : BH K} {l : List (KN K)} {q : BQ K} {a : BA K}
theorem HF.lt (H : HF Sh h l) {i : Nat} {kd : HK} (hk : kindAt h i = some kd) : i < l.length := by
  rw [← H.len]
  apply Classical.byContradiction; intro c
  unfold kindAt at hk; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
theorem HF.same (H : HF Sh h l) (ha : isH a = false) : HF Sh ((q, a) :: h) l := by
  have e : makers ((q, a) :: h) = makers h := by rw [makers_cons, ha]; exact List.append_nil _
  exact ⟨e ▸ H.len, fun i kd hk => H.shape i kd (by unfold kindAt at hk ⊢; rwa [e] at hk)⟩
theorem HF.one (H : HF Sh h l) (ha : isH a = true) {n : KN K} (hn : ∀ kd, q.hk = some kd → Sh kd n) :
    HF Sh ((q, a) :: h) (l ++ [n]) := by
  have e : makers ((q, a) :: h) = makers h ++ [q] := by rw [makers_cons, ha]; rfl
  have hl := H.len
  refine ⟨by rw [e]; simp [hl], fun i kd hk => ?_⟩
  unfold kindAt at hk; rw [e] at hk
  by_cases c : i < (makers h).length
  · rw [List.getElem?_append_left c] at hk
    have := H.shape i kd hk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  · by_cases c' : i = (makers h).length
    · subst c'
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hk
      rw [List.getD_eq_getElem?_getD, hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact hn kd hk
    · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
theorem HF.nil : HF Sh ([] : BH K) [] := ⟨rfl, fun i kd hk => by simp [kindAt, makers] at hk⟩
def treeK : HK → Bool | .hedge => true | .dr => true | .sv => true | _ => false
theorem makes_kind {c : KCall K} {o x : HK} (h : c.makes = some (x, o)) :
    (x = .pair ∧ (o = .run ∨ o = .tag)) ∨ (treeK x = true ∧ treeK o = true ∧ treeCall c) ∨
      (x = .sv ∧ o = .seed ∧ ∃ th i n, c = .seed th i n) := by
  cases c <;> simp only [KCall.makes, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp [treeK, treeCall]
theorem tree_not_val {n : KN K} (h : isTree n) (v : Bytes) : n ≠ .val v := fun e => by subst e; exact h

end E2E.SB.D
