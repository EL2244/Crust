import Faest.Proof.TreeAnc
/-! Tree expansion, openings, and the shape of the leaf lists. -/
namespace Faest
namespace Ctx
variable {C : Ctx}

theorem getD_setIfInBounds {α : Type} (k : Array α) (i j : Nat) (v d : α) :
    (k.setIfInBounds i v).getD j d = if i = j ∧ i < k.size then v else k.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < k.size
    · simp [h2]
    · simp [h2]
  · simp [h]

/-- The key of node `β > 0` derived from the key `p` of its parent. -/
def childKey (C : Ctx) (iv : BitVec 128) (β : Nat) (p : C.Key) : C.Key :=
  (C.prg p iv ((β - 1) / 2) (2 * C.P.lam)).extractLsb' (if β % 2 = 1 then 0 else C.P.lam) C.P.lam

private def step (iv : BitVec 128) (S : Nat → Bool) (k : Array C.Key) (α : Nat) : Array C.Key :=
  if S α then k else
    let s := C.prg (k.getD α 0) iv α (2 * C.P.lam)
    (k.setIfInBounds (2 * α + 1) (s.extractLsb' 0 _)).setIfInBounds (2 * α + 2)
      (s.extractLsb' C.P.lam _)

private theorem expand_inv (iv : BitVec 128) (S : Nat → Bool) (k : Array C.Key) (n : Nat) :
    ((List.range n).foldl (step iv S) k).size = k.size ∧ ∀ β,
      ((List.range n).foldl (step iv S) k).getD β 0 =
        if 0 < β ∧ β < k.size ∧ (β - 1) / 2 < n ∧ S ((β - 1) / 2) = false then
          C.childKey iv β (((List.range n).foldl (step iv S) k).getD ((β - 1) / 2) 0)
        else k.getD β 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    generalize (List.range n).foldl (step iv S) k = K at ih
    obtain ⟨hs, ih⟩ := ih
    simp only [List.foldl_cons, List.foldl_nil]
    cases hS : S n
    · have hget : ∀ β, (step iv S K n).getD β 0 =
          if (β = 2 * n + 1 ∨ β = 2 * n + 2) ∧ β < k.size then C.childKey iv β (K.getD n 0)
          else K.getD β 0 := by
        intro β
        simp only [step, hS, Bool.false_eq_true, ite_false, getD_setIfInBounds,
          Array.size_setIfInBounds, hs, childKey]
        by_cases h2 : β = 2 * n + 2
        · subst h2
          by_cases h3 : 2 * n + 2 < k.size
          · rw [ite_eq_left ⟨rfl, h3⟩, ite_eq_left ⟨.inr rfl, h3⟩, ite_eq_right (by omega),
              show (2 * n + 2 - 1) / 2 = n by omega]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        · by_cases h1 : β = 2 * n + 1
          · subst h1
            by_cases h3 : 2 * n + 1 < k.size
            · rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, h3⟩, ite_eq_left ⟨.inl rfl, h3⟩, ite_eq_left (by omega),
                show (2 * n + 1 - 1) / 2 = n by omega]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨by simp [step, hS, hs], fun β => ?_⟩
      rw [hget β, hget ((β - 1) / 2)]
      by_cases hb : (β = 2 * n + 1 ∨ β = 2 * n + 2)
      · have hp : (β - 1) / 2 = n := by omega
        rw [hp]
        by_cases h3 : β < k.size
        · rw [ite_eq_left ⟨hb, h3⟩, ite_eq_left ⟨by omega, h3, by omega, hS⟩, ite_eq_right (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ih β, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ih β]
        by_cases hc : 0 < β ∧ β < k.size ∧ (β - 1) / 2 < n ∧ S ((β - 1) / 2) = false
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, by omega, hc.2.2.2⟩, ite_eq_right (by omega)]
        · rw [ite_eq_right hc, ite_eq_right]
          rintro ⟨a, b, c, d⟩
          exact hc ⟨a, b, by omega, d⟩
    · have : step iv S K n = K := by simp [step, hS]
      rw [this]
      refine ⟨hs, fun β => ?_⟩
      rw [ih β]
      by_cases hc : 0 < β ∧ β < k.size ∧ (β - 1) / 2 < n ∧ S ((β - 1) / 2) = false
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, by omega, hc.2.2.2⟩]
      · rw [ite_eq_right hc, ite_eq_right]
        rintro ⟨a, b, c, d⟩
        by_cases e : (β - 1) / 2 = n
        · rw [e, hS] at d; cases d
        · exact hc ⟨a, b, by omega, d⟩

theorem expandTree_getD (iv : BitVec 128) (S : Nat → Bool) (k : Array C.Key) (β : Nat) :
    (C.expandTree iv S k).getD β 0 =
      if 0 < β ∧ β < k.size ∧ (β - 1) / 2 < C.P.L - 1 ∧ S ((β - 1) / 2) = false then
        C.childKey iv β ((C.expandTree iv S k).getD ((β - 1) / 2) 0)
      else k.getD β 0 := (expand_inv iv S k _).2 β

@[simp] theorem noKeys_size : C.noKeys.size = 2 * C.P.L - 1 := by simp [noKeys]

@[simp] theorem noKeys_getD (β : Nat) : C.noKeys.getD β 0 = 0 := by
  simp only [noKeys, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl

/-- All node keys, from the root `r`. -/
abbrev fullKeys (C : Ctx) (iv : BitVec 128) (r : C.Key) : Array C.Key :=
  C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)

theorem fullKeys_zero (hP : ParamsOK C.P) (iv : BitVec 128) (r : C.Key) :
    (C.fullKeys iv r).getD 0 0 = r := by
  have := Params.L_ge hP
  have := hP.tau_ge
  rw [expandTree_getD, ite_eq_right (by omega), getD_setIfInBounds, ite_eq_left ⟨rfl, by simp; omega⟩]

theorem fullKeys_child (iv : BitVec 128) (r : C.Key) {β : Nat} (h0 : 0 < β)
    (h : β < 2 * C.P.L - 1) :
    (C.fullKeys iv r).getD β 0 = C.childKey iv β ((C.fullKeys iv r).getD ((β - 1) / 2) 0) := by
  rw [expandTree_getD, ite_eq_left ⟨h0, by simpa using h, by omega, rfl⟩]

private theorem zip_take {α β : Type} (l : List α) (n : List β) : l.zip (n.take l.length) = l.zip n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => cases n <;> simp [ih]

private theorem fold_set_size (ps : List (Nat × C.Key)) (k : Array C.Key) :
    (ps.foldl (fun k an => k.setIfInBounds an.1 an.2) k).size = k.size := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, ih]; simp

private theorem fold_set_notMem (l : List Nat) (n : List C.Key) (k : Array C.Key) {β : Nat}
    (h : β ∉ l) :
    ((l.zip n).foldl (fun k an => k.setIfInBounds an.1 an.2) k).getD β 0 = k.getD β 0 := by
  induction l generalizing n k with
  | nil => simp
  | cons a l ih =>
    cases n with
    | nil => simp
    | cons v n =>
      simp only [List.mem_cons, not_or] at h
      rw [List.zip_cons_cons, List.foldl_cons, ih n _ h.2, getD_setIfInBounds,
        ite_eq_right (fun e => h.1 e.1.symm)]

private theorem fold_set_mem (l : List Nat) (hl : l.Nodup) (n : List C.Key) (k : Array C.Key)
    {t : Nat} (ht : t < l.length) (hn : t < n.length) (hk : l[t] < k.size) :
    ((l.zip n).foldl (fun k an => k.setIfInBounds an.1 an.2) k).getD l[t] 0 = n[t] := by
  induction l generalizing n k t with
  | nil => simp at ht
  | cons a l ih =>
    cases n with
    | nil => simp at hn
    | cons v n =>
      rw [List.nodup_cons] at hl
      rw [List.zip_cons_cons, List.foldl_cons]
      cases t with
      | zero =>
        simp only [List.getElem_cons_zero] at hk ⊢
        rw [fold_set_notMem l n _ hl.1, getD_setIfInBounds, ite_eq_left ⟨rfl, hk⟩]
      | succ t =>
        simp only [List.getElem_cons_succ] at hk ⊢
        exact ih hl.2 n _ (by simpa using ht) (by simpa using hn) (by simpa using hk)

theorem openedKeys_take (iv : BitVec 128) (δ : C.Chal) (nodes : List C.Key) :
    C.openedKeys iv δ (nodes.take (C.revealed δ).length) = C.openedKeys iv δ nodes := by
  rw [openedKeys, zip_take]; rfl

theorem openedKeys_congr (iv : BitVec 128) (δ : C.Chal) {n n' : List C.Key}
    (h : n.take (C.revealed δ).length = n'.take (C.revealed δ).length) :
    C.openedKeys iv δ n = C.openedKeys iv δ n' := by
  rw [← openedKeys_take iv δ n, h, openedKeys_take]

/-- A revealed node has the key given in the opening. -/
theorem openedKeys_revealed (iv : BitVec 128) (δ : C.Chal) (nodes : List C.Key) {t : Nat}
    (ht : t < (C.revealed δ).length) (hn : t < nodes.length) :
    (C.openedKeys iv δ nodes).getD (C.revealed δ)[t] 0 = nodes[t] := by
  have hm := (mem_revealed δ _).1 (List.getElem_mem ht)
  rw [openedKeys, expandTree_getD, ite_eq_right (by rw [hm.2.2.2]; simp)]
  exact fold_set_mem _ (revealed_nodup δ) _ _ ht hn (by simpa using hm.2.1)

/-- A node below a non-hidden node is derived from its parent. -/
theorem openedKeys_child (iv : BitVec 128) (δ : C.Chal) (nodes : List C.Key) {β : Nat}
    (h0 : 0 < β) (h : β < 2 * C.P.L - 1) (hp : C.hidden δ ((β - 1) / 2) = false) :
    (C.openedKeys iv δ nodes).getD β 0 =
      C.childKey iv β ((C.openedKeys iv δ nodes).getD ((β - 1) / 2) 0) := by
  rw [openedKeys, expandTree_getD, ite_eq_left ⟨h0, by simpa [fold_set_size] using h, by omega, hp⟩]

/-- The honest opening (followed by anything) gives the signer's keys on all non-hidden nodes. -/
theorem openedKeys_honest (hP : ParamsOK C.P) (iv : BitVec 128) (r : C.Key) (δ : C.Chal)
    {nodes : List C.Key} (hn : nodes.take (C.revealed δ).length =
      (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0)
    {β : Nat} (h : β < 2 * C.P.L - 1) (hh : C.hidden δ β = false) :
    (C.openedKeys iv δ nodes).getD β 0 = (C.fullKeys iv r).getD β 0 := by
  rw [← openedKeys_take, hn]
  induction β using Nat.strongRecOn with
  | _ β ih =>
    have h0 : β ≠ 0 := by rintro rfl; rw [hidden_zero hP] at hh; cases hh
    cases hp : C.hidden δ ((β - 1) / 2)
    · rw [openedKeys_child iv δ _ (by omega) h hp, fullKeys_child iv r (by omega) h,
        ih _ (by omega) (by omega) hp]
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ((mem_revealed δ β).2 ⟨by omega, h, hh, hp⟩)
      rw [openedKeys_revealed iv δ _ ht (by simpa using ht)]; simp

end Ctx
end Faest
