import KeyMoves.Proof.ShiftTools

/-! # Moves of weights, blinds and pads of Verdict alone -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {t δ : Pos T → Val T} {st : State T} {ω : Place → T.Name → T.B}

/-- The labels that only Verdict reads. -/
def Word.late : Word T → Bool
  | .weights _ | .seed _ _ (.blind ..) | .link _ _ _ (.verdict ..) => true
  | _ => false
/-- The acts that may read under these labels, or test an own term. -/
def Act.late : Act T → Bool
  | .sendVerdict .. | .testVerdict .. | .look .. | .weights .. | .stream .. => true
  | _ => false
theorem getD_zero {M : Type} [Zero M] {l : List M} (h : ∀ a ∈ l, a = 0) (i : ℕ) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : l[i]? with _ | a
  exacts [rfl, h a (List.mem_of_getElem? e)]
theorem shift_bound : (st.shift { own := ω }).bound = st.bound := by simp [State.shift]
theorem shift_lookup (p R) : ∀ row ∈ ((st.shift { own := ω }).place p).rows.lookup R, ∃ row' ∈ (st.place p).rows.lookup R, row.point = row'.point := by
  rw [State.shift_place, Local.shift_lookup]
  intro row e
  obtain ⟨row', a, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨row', a, add_zero _⟩
section
variable (h : ∀ key w, w.late = false → δ (some key, D.H w) = 0)
include h
theorem dealtV_quiet (R seed f f' l) : (∀ a ∈ (dealtV D δ R seed f f' l).1, a = 0) ∧ (dealtV D δ R seed f f' l).2 = 0 := by
  have z {M : Type} [AddCommGroup M] [Module T.A M] (n : ℕ) (x : T.A) : poly (List.replicate n (0 : M)) x = 0 := poly_zeros (by simp) x
  unfold dealtV
  cases l.new <;> simp [h _ (.coef _ _) rfl, h _ (.low _) rfl, h _ (.coin _) rfl, z, poly_cons]
theorem padsV_quiet (r : Run T) (l i j c) : (∀ a ∈ (r.padsV D δ l i j c).1, a = 0) ∧ (r.padsV D δ l i j c).2 = 0 := by
  simp [Run.padsV, h _ (.deal _ _ _ _) rfl, h _ (.coinPad _ _ _) rfl]
theorem compat_quiet (h' : ∀ z, (δ z).1.1 = 0) {x : Act T} (hx : x.late = true → Compat D C { own := ω } k t δ st x) : Compat D C { own := ω } k t δ st x := by
  have drawn (s : Setup T) (R su y j use) : s.drawnV D δ R su y j use (·.1.1) = 0 := by simp [Setup.drawnV, h']
  have padding (s : Setup T) (su P j use) : s.paddingV D δ su P j use (·.1.1) = 0 := by simp [Setup.paddingV, h']
  have meets (s : Sheet T) : s.meets (st.shift { own := ω }) = s.meets st := by funext j u salt c; simp only [Sheet.meets, shift_bound]
  have comb (R : Rings T) (γ) : R.Comb γ 0 = 0 := by simp [Rings.Comb]
  have zeros {M : Type} [AddCommGroup M] [Module T.A M] (n : ℕ) (x : T.A) : poly ((List.range n).map (0 : ℕ → M)) x = 0 := poly_zeros (by simp) x
  cases x
  case sendVerdict | testVerdict | look | weights | stream => exact hx rfl
  case invite p v new => intro _; cases v <;> simp
  case deal p n =>
    intro _ r _ old new _ l _
    refine ⟨fun c hc => ?_, fun _ => by rw [(dealtV_quiet h ..).2, (padsV_quiet h ..).2, add_zero]⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [List.getElem_zipWith, (dealtV_quiet h ..).1 _ (List.getElem_mem _), (padsV_quiet h ..).1 _ (List.getElem_mem _), add_zero]
  case bind p n _ _ =>
    intro _ r _ old new _ R S w c clear row
    have a (i) : (∀ a ∈ (clear i).1, a = 0) ∧ (clear i).2 = 0 := by
      simp only [clear]; split
      · exact dealtV_quiet h ..
      · have := padsV_quiet h r ⟨false, i⟩ ⟨false, i⟩ r.me c
        exact ⟨fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; rw [this.1 b hb, neg_zero], by rw [this.2, neg_zero]⟩
    have out {M : Type} [AddCommGroup M] [Module T.A M] : R.outputs S w (fun _ => (0 : M)) = 0 := by funext _; simp [Rings.outputs]
    have b (h) : row h = 0 := by simp only [row, getD_zero (a _).1, out, map_zero]
    split <;> simp [b, zeros, (a _).2, out]
  case link => intro _ s _ K j _; exact h _ _ rfl
  all_goals simp [Compat, drawn, padding, meets, comb, zeros, h', h _ (.cellPad _ _ _ _) rfl, Rings.through]
end

end KeyMoves
