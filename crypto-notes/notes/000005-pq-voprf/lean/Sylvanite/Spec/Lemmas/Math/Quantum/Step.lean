import Sylvanite.Spec.Lemmas.Math.Quantum.Block
import Sylvanite.Spec.Lemmas.Math.Quantum.Hybrid
import Sylvanite.Spec.Lemmas.Math.Quantum.Dephase
import Sylvanite.Spec.Lemmas.Math.Quantum.Den
/-!
Facts about the steps `cread`, `co`, `cmeas` and `coX`: `wp` formulas, `Sub`, and bounds on `Supp` growth; also
`ValidAt` and its preservation under `onW`, `cquery` and reads.
-/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
  {β : Type} {L : Log Q R} {ψ : Vec (Bas R M)}
theorem cread_of_some {q r} (h : L.get q = some r) : cread (M := M) q L = .pure (r, L) := by
  simp only [cread, h]

theorem cread_in (x : M.D) (h : L.get x.1 = none) : cread x.1 L =
    (fun r => (r, ⟨x.1, r⟩ :: L)) <$> measure fun r => take x r ∘ₗ swap x := by
  simp only [cread, h, dif_pos x.2]

theorem cread_out {q} (hq : q ∉ M.D) (h : L.get q = none) : cread (M := M) q L =
    (fun r => (r, ⟨q, r⟩ :: L)) <$> Comp.coin (unif R q) := by
  simp only [cread, h, dif_neg hq]

theorem wp_cread_in (x : M.D) (h : L.get x.1 = none) (F) :
    wp (cread x.1 L) F ψ = ∑ r, F (r, ⟨x.1, r⟩ :: L) (take x r (swap x ψ)) := by
  rw [cread_in x h, wp_map, wp_measure]; rfl

theorem wp_cread_out {q} (hq : q ∉ M.D) (h : L.get q = none) (F) :
    wp (cread q L) F ψ = Ex (unif R q) fun r => F (r, ⟨q, r⟩ :: L) ψ := by
  rw [cread_out hq h, wp_map, wp_coin]

theorem always_cread {q} {P : R q × Log Q R → Vec (Bas R M) → Prop}
    (old : ∀ r, L.get q = some r → P (r, L) ψ)
    (inD : ∀ (h : q ∈ M.D) r, L.get q = none → P (r, ⟨q, r⟩ :: L) (take ⟨q, h⟩ r (swap ⟨q, h⟩ ψ)))
    (outD : q ∉ M.D → ∀ r, L.get q = none → P (r, ⟨q, r⟩ :: L) ψ) : Always (cread q L) P ψ := by
  cases h : L.get q with
  | some r => rw [cread_of_some h]; exact old r h
  | none =>
    by_cases hq : q ∈ M.D
    · rw [cread_in ⟨q, hq⟩ h]; exact fun j => inD hq _ h
    · rw [cread_out hq h]; exact fun r _ => outD hq r h

theorem wp_co_query (q : Query R M) (F) :
    wp (co (.inl (.query q)) L) F ψ = F ((), L) (cquery L q ψ) := Fin.sum_univ_one _

theorem wp_co_ask (q : Q) (F) : wp (co (.inr (.ask q)) L) F ψ = wp (cread q L) F ψ := rfl

open Classical in
theorem wp_cmeas (g : Part R → β) (F) : wp (cmeas g L) F ψ =
    ∑ i ∈ Finset.univ.image fun db : Db R M => g (view L db),
      F i (proj (fun b => g (view L b.2) = i) ψ) := by
  rw [cmeas, wp_map, wp_measure]
  exact Finset.sum_coe_sort _ fun i => F i (proj (fun b : Bas R M => g (view L b.2) = i) ψ)

open Classical in
theorem wsq_cmeas (g : Part R → β) (m) : ∑ i ∈ Finset.univ.image fun db : Db R M => g (view L db),
    wsq m (proj (fun b => g (view L b.2) = i) ψ) = wsq m ψ := by
  simp only [wsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (g (view L b.2))]
  · simp [proj_apply]
  · intro i _ hi; simp [proj_apply, hi.symm]
  · simp

theorem wsq_read_le (x : M.D) {m : Bas R M → ℝ≥0∞} (hm : ∀ b o, m (put b x o) = m b) :
    ∑ r, wsq m (take x r (swap x ψ)) ≤ wsq m ψ := by
  rw [← wsq_swap x hm ψ, ← wsq_take x hm (swap x ψ)]; exact le_self_add

/-! ### Weight -/

theorem cread_sub (q : Q) (L : Log Q R) : Sub (cread (M := M) q L) := by
  cases h : L.get q with
  | some r => rw [cread_of_some h]; exact .pure _
  | none =>
    by_cases hq : q ∈ M.D
    · rw [cread_in ⟨q, hq⟩ h]
      refine .query _ _ (fun ψ => ?_) fun _ => .pure _
      have := wsq_read_le (ψ := ψ) ⟨q, hq⟩ (m := fun _ => 1) fun _ _ => rfl
      simp only [wsq_one] at this
      exact ((Fintype.equivFin _).symm.sum_comp fun r =>
        nsq (take ⟨q, hq⟩ r (swap ⟨q, hq⟩ ψ))).trans_le this
    · rw [cread_out hq h]; exact .sample _ _ fun _ => .pure _

theorem co_sub (x : Op R M ⊕ AP R) (L : Log Q R) : Sub (co x L) := by
  rcases x with (I | q) | (q | ⟨q, r⟩)
  · refine .query _ _ (fun ψ => ?_) fun _ => .pure _
    simpa only [wsq_one] using (wsq_onW (m := fun _ => 1) I ψ).le
  · exact .query _ _ (fun ψ => by simp [nsq_cquery]) fun _ => .pure _
  · exact cread_sub q L
  · exact .pure _

theorem cmeas_sub (g : Part R → β) (L : Log Q R) : Sub (cmeas (M := M) g L) := by
  classical
  refine .query _ _ (fun ψ => ?_) fun _ => .pure _
  have := wsq_cmeas (L := L) (ψ := ψ) g fun _ => 1
  simp only [wsq_one] at this
  rw [← this, ← Finset.sum_coe_sort (Finset.univ.image _)]
  exact ((Fintype.equivFin _).symm.sum_comp fun i : (Finset.univ.image fun db : Db R M =>
    g (view L db)) => nsq (proj (fun b : Bas R M => g (view L b.2) = i.1) ψ)).le

theorem coX_sub (x : (Op R M ⊕ AP R) ⊕ (Part R → β)) (L : Log Q R) : Sub (coX x L) := by
  rcases x with x | g
  · exact co_sub x L
  · exact (cmeas_sub g L).bind fun _ => .pure _

theorem nsq_start : nsq (start R M) = 1 := by
  classical
  rw [nsq, Fintype.sum_prod_type_right, Finset.sum_eq_single fun _ => none]
  · have := nsq_eq_ofReal M.init.1
    rw [M.init.2, ofReal_one] at this
    simpa [start, nsq] using this
  · intro db _ h; simp [start, h]
  · simp

/-! ### Validity -/

/-- Register `x` has no weight on `⊥` once decompressed. -/
def ValidAt (x : M.D) (ψ : Vec (Bas R M)) : Prop := ∀ b : Bas R M, b.2 x = none → swap x ψ b = 0

theorem validAt_empty {x : M.D} (h : ∀ b, b.2 x ≠ none → ψ b = 0) : ValidAt x ψ := fun b hb => by
  rw [← put_of_eq hb, swap_empty h]; rfl

theorem ValidAt.onW {x : M.D} (h : ValidAt x ψ) (K) : ValidAt x (onW K ψ) := fun b hb => by
  rw [swap_onW]; exact Finset.sum_eq_zero fun w _ => by rw [h (w, b.2) hb, mul_zero]

theorem ValidAt.cquery {x : M.D} (h : ValidAt x ψ) (L q) : ValidAt x (cquery L q ψ) := fun b hb => by
  by_cases e : target L q b.1 = some x
  · rw [swap_congr fun o => cquery_of_some (b := put b x o) e ψ, swap_swap, ctrl_apply]
    exact h _ hb
  · rw [swap_cquery e, cquery_congr (φ := 0) fun b' _ h' => h b' ((h' x e).trans hb), map_zero]; rfl

theorem ValidAt.read {x y : M.D} (h : ValidAt x ψ) (e : y ≠ x) (r) :
    ValidAt x (take y r (swap y ψ)) := fun b hb => by
  rw [← take_swap_of_ne e, swap_comm, take_apply, swap_congr (φ := 0) fun o =>
    h _ (by simpa [update_of_ne e.symm] using hb), map_zero]
  simp

/-! ### Size -/

variable (rel : Q → Prop)

theorem size_mono {db db' : Db R M} (h : ∀ y, db y ≠ none → db' y ≠ none) :
    size rel L db ≤ size rel L db' := by
  unfold size
  refine Nat.add_le_add_left (Finset.card_le_card fun y hy => ?_) _
  simp only [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.1, hy.2.2.1, h y hy.2.2.2⟩

open Classical in
theorem size_le_erase (x : M.D) (db : Db R M) :
    size rel L db ≤ size rel L (update db x none) + if rel x.1 then 1 else 0 := by
  unfold size
  rw [add_assoc]
  gcongr
  split_ifs with hx
  · refine le_trans (Finset.card_le_card fun y hy => ?_) (Finset.card_insert_le x _)
    by_cases e : y = x
    · simp [e]
    · simpa [e, update_of_ne e] using hy
  · refine Finset.card_le_card fun y hy => ?_
    have e : y ≠ x := fun e => hx (e ▸ (Finset.mem_filter.1 hy).2.1)
    simpa [update_of_ne e] using hy

theorem size_erase_le (x : M.D) (db : Db R M) : size rel L (update db x none) ≤ size rel L db :=
  size_mono rel fun y hy => by
    by_cases e : y = x
    · subst e; simp at hy
    · rwa [update_of_ne e] at hy

open Classical in
theorem size_cons (q r) (db : Db R M) :
    size rel (⟨q, r⟩ :: L) db ≤ size rel L db + if rel q then 1 else 0 := by
  unfold size
  rw [add_right_comm]
  refine Nat.add_le_add ?_ (Finset.card_le_card fun y hy => ?_)
  · by_cases h : rel q <;> simp [List.filter_cons, h]
  · by_cases e : y.1 = q
    · subst e; simp at hy
    · simpa only [Finset.mem_filter, Log.get_cons_ne e] using hy

/-- The size without the register that `b` would read. -/
noncomputable def sizeOff (L : Log Q R) (q : Query R M) (b : Bas R M) : ℕ :=
  size rel L ((target L q b.1).elim b.2 fun x => update b.2 x none)

theorem sizeOff_le (q : Query R M) (b) : sizeOff rel L q b ≤ size rel L b.2 := by
  unfold sizeOff; cases target L q b.1 <;> simp [size_erase_le]

theorem le_sizeOff (q : Query R M) (b) : size rel L b.2 ≤ sizeOff rel L q b + 1 := by
  unfold sizeOff
  cases target L q b.1 with
  | none => simp
  | some x => exact (size_le_erase rel x _).trans (by split_ifs <;> simp)

theorem sizeOff_congr {q : Query R M} {b b' : Bas R M} (h : q.at' b'.1 = q.at' b.1)
    (h' : ∀ y, target L q b.1 ≠ some y → b'.2 y = b.2 y) :
    sizeOff rel L q b' = sizeOff rel L q b := by
  unfold sizeOff
  rw [target_congr h fun _ _ => rfl]
  congr 1
  funext y
  cases e : target L q b.1 with
  | none => exact h' y (by simp [e])
  | some x =>
    by_cases ey : y = x
    · subst ey; simp
    · simp [update_of_ne ey, h' y (by simp [e, Ne.symm ey])]

variable {rel} {s : ℕ}

theorem Supp.mono {s'} (h : Supp rel s L ψ) (hs : s ≤ s') : Supp rel s' L ψ :=
  fun b hb => (h b hb).trans hs

theorem Supp.proj (h : Supp rel s L ψ) (p) : Supp rel s L (proj p ψ) := fun b hb => h b fun e => by
  classical
  simp [proj_apply, e] at hb

theorem Supp.onW (h : Supp rel s L ψ) (K) : Supp rel s L (onW K ψ) := fun b hb => by
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact h (w, b.2) (right_ne_zero_of_mul hw)

theorem Supp.cquery (h : Supp rel s L ψ) (q) : Supp rel (s + 1) L (cquery L q ψ) := fun b hb => by
  by_contra hs
  refine hb ((cquery_congr (φ := 0) fun b' h₁ h₂ => by_contra fun e => hs ?_).trans (by simp))
  have := h b' e
  have := sizeOff_le rel (L := L) q b'
  have := le_sizeOff rel (L := L) q b
  have := sizeOff_congr rel h₁ h₂
  omega

open Classical in
theorem Supp.cons (h : Supp rel s L ψ) (q r) :
    Supp rel (s + if rel q then 1 else 0) (⟨q, r⟩ :: L) ψ := fun b hb =>
  (size_cons rel q r _).trans (Nat.add_le_add_right (h b hb) _)

theorem Supp.read (h : Supp rel s L ψ) (x : M.D) (r) : Supp rel s L (take x r (swap x ψ)) :=
  fun b hb => by
  by_contra hs
  cases e : b.2 x with
  | some _ => simp [take_apply, e] at hb
  | none =>
    refine hb ?_
    rw [take_apply, swap_congr (φ := 0) fun o => by_contra fun e' => hs <|
      le_trans (size_mono rel fun y hy => ?_) (h _ e')]
    · simp
    · have : y ≠ x := fun ey => hy (ey ▸ e)
      simpa [update_of_ne this] using hy

/-- A counted call adds at most one known input. -/
theorem co_supp (rel : Q → Prop) (x : Op R M ⊕ AP R) {s L} {ψ : Vec (Bas R M)} (h : Supp rel s L ψ) :
    Always (co x L) (fun o => Supp rel (s + wq rel x) o.2) ψ := by
  rcases x with (I | q) | (q | ⟨q, r⟩)
  · exact fun j => h.onW _
  · exact fun _ => h.cquery q
  · exact always_cread (fun _ _ => h.mono le_self_add)
      (fun hq r _ => (h.read ⟨q, hq⟩ r).cons q r) fun _ r _ => h.cons q r
  · exact h.cons q r

/-- The weight `wq`; measurements of the view are free. -/
noncomputable def wqX (rel : Q → Prop) : (Op R M ⊕ AP R) ⊕ (Part R → β) → ℕ :=
  Sum.elim (wq rel) fun _ => 0

theorem coX_supp (rel : Q → Prop) (x : (Op R M ⊕ AP R) ⊕ (Part R → β)) {s L} {ψ : Vec (Bas R M)}
    (h : Supp rel s L ψ) : Always (coX x L) (fun o => Supp rel (s + wqX rel x) o.2) ψ := by
  rcases x with x | g
  · exact co_supp rel x h
  · exact fun _ => h.proj _

end Sylvanite.Quantum
