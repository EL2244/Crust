import Rime.Mldsa87.Model.Functions
namespace Rime.Mldsa87.Constants.Stock
open Function
def act (p : Equiv.Perm (Fin 15)) (x : ℕ) : ℕ := if h : x < 15 then (p ⟨x, h⟩).val else x
def relabel (σ : ℕ → Equiv.Perm (Fin 15)) (l : List ℕ) : List ℕ := l.mapIdx fun i x => act (σ i) x
theorem relabel_length (σ l) : (relabel σ l).length = l.length := List.length_mapIdx
theorem relabel_append (σ u v) : relabel σ (u ++ v) = relabel σ u ++ relabel (fun i => σ (i + u.length)) v :=
  List.mapIdx_append
theorem relabel_getD (σ) {l : List ℕ} {j} (h : j < l.length) : (relabel σ l).getD j 0 = act (σ j) (l.getD j 0) := by
  simp [relabel, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem h]
def Even {β : Type} (F : β → List ℕ) : Prop := ∀ σ, ∃ f : β → β, Injective f ∧ ∀ b, F (f b) = relabel σ (F b)
variable {β γ : Type} {F : β → List ℕ} {G : γ → List ℕ}
theorem Even.of_equiv (h : Even F) (φ : γ ≃ β) (e : ∀ c, G c = F (φ c)) : Even G := fun σ =>
  let ⟨f, fi, hf⟩ := h σ
  ⟨fun c => φ.symm (f (φ c)), φ.symm.injective.comp (fi.comp φ.injective), fun c => by simp [e, hf]⟩
theorem Even.prod (hF : Even F) (hG : Even G) : Even fun p : β × γ => F p.1 ++ G p.2 := by
  intro σ
  obtain ⟨f, fi, hf⟩ := hF σ
  choose g gi hg using fun k : ℕ => hG fun i => σ (i + k)
  refine ⟨fun p => (f p.1, g (F p.1).length p.2), ?_, fun p => by simp only [hf, hg, relabel_append]⟩
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain rfl := fi h.1
  rw [gi _ h.2]
theorem Even.pi (hF : Even F) : ∀ n, Even fun s : Fin n → β => (List.ofFn s).flatMap F
  | 0 => fun _ => ⟨id, injective_id, fun s => by simp [relabel]⟩
  | n + 1 => (hF.prod (hF.pi n)).of_equiv (Fin.consEquiv fun _ => β).symm fun s => by
    rw [List.ofFn_succ, List.flatMap_cons]; rfl
def half (h : Fin 16) : List ℕ := [h.val].filter (· < 15)
theorem even_half : Even half := by
  intro σ
  refine ⟨fun x => if h : x.val < 15 then ⟨(σ 0 ⟨x, h⟩).val, by omega⟩ else x, fun x y e => ?_, fun x => ?_⟩
  · by_cases hx : x.val < 15 <;> by_cases hy : y.val < 15 <;> simp only [hx, hy, dite_true, dite_false] at e
    · exact Fin.ext (Fin.mk.inj ((σ 0).injective (Fin.ext (Fin.mk.inj e))))
    · have := congrArg Fin.val e
      have := (σ 0 ⟨x, hx⟩).2
      simp only at *; omega
    · have := congrArg Fin.val e
      have := (σ 0 ⟨y, hy⟩).2
      simp only at *; omega
    · exact e
  · by_cases hx : x.val < 15
    · simp [half, hx, relabel, act, (σ 0 ⟨x, hx⟩).2]
    · simp [half, hx, relabel]
def byte (x : Fin 256) : List ℕ := [x.val % 16, x.val / 16].filter (· < 15)
theorem even_byte : Even byte :=
  (even_half.prod even_half).of_equiv
    ((finCongr (by norm_num : 256 = 16 * 16)).trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))) fun x => by
    rw [half, half, ← List.filter_append]; rfl
def quad (B : Fin 4 → Block) : List ℕ := (List.ofFn B).flatMap fun x => (List.ofFn x).flatMap byte
theorem even_quad : Even quad := (even_byte.pi 136).pi 4
def blocks (X : Strings) (m : ℕ) (b : Fin 4) : Block := X (.ofNat _ (4 * m + b))
theorem kept_eq (X : Strings) (m : ℕ) : X.kept m = quad (blocks X m) := by
  rw [Strings.kept, List.filter_flatMap, List.flatMap_assoc, quad, List.ofFn_eq_map, List.flatMap_map]
  rfl
def lift (e : ℕ → (Fin 4 → Block) → Fin 4 → Block) (X : Strings) : Strings := fun i =>
  if i.val < 60 then e (i.val / 4) (blocks X (i.val / 4)) (.ofNat _ i.val) else X i
theorem blocks_lift (e) (X : Strings) {m} (hm : m < 15) : blocks (lift e X) m = e m (blocks X m) := by
  funext b
  have hb := b.2
  have h1 : (Fin.ofNat 448 (4 * m + b)).val = 4 * m + b := Nat.mod_eq_of_lt (by omega)
  have h2 : (4 * m + b) / 4 = m := by omega
  have h3 : Fin.ofNat 4 (4 * m + b) = b := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  rw [blocks, lift, h1, if_pos (by omega), h2, h3]
theorem lift_injective {e} (he : ∀ m, Injective (e m)) : Injective (lift e) := by
  intro X Y h
  funext i
  by_cases hi : i.val < 60
  · have hm : i.val / 4 < 15 := by omega
    have h1 := he _ ((blocks_lift e X hm).symm.trans (h ▸ blocks_lift e Y hm))
    have h2 : Fin.ofNat 448 (4 * (i.val / 4) + (Fin.ofNat 4 i.val).val) = i :=
      Fin.ext (by simp only [Fin.val_ofNat]; omega)
    simpa only [blocks, h2] using congrFun h1 (.ofNat _ i.val)
  · simpa only [lift, hi, if_false] using congrFun h i
theorem even_kept (σ : ℕ → ℕ → Equiv.Perm (Fin 15)) :
    ∃ f : Strings → Strings, Injective f ∧ ∀ X, ∀ m < 15, (f X).kept m = relabel (σ m) (X.kept m) := by
  choose e ei he using fun m => even_quad (σ m)
  exact ⟨lift e, lift_injective ei, fun X m hm => by rw [kept_eq, kept_eq, blocks_lift e X hm, he]⟩
end Rime.Mldsa87.Constants.Stock
