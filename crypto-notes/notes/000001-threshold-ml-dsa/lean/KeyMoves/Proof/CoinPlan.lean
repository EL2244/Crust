import KeyMoves.Proof.KeyMove
import KeyMoves.Proof.LoadsQuiet

/-! # The move of a coin: amounts on the table, and the conditions of each act -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} (D : Design T) (C : Picks T) (μ : T.Name → T.B)

/-- Moves of dealers outside `C⁺` that join to the move `μ rid` of the coin. -/
def CoinSplits (rid : T.Name) (c : ℕ → T.B) : Prop := let old := D.sideOf rid false; let S := (D.taskOf rid).sets.1; let R := D.ring old
  (∀ i, i ∉ S \ C.plus old → c i = 0) ∧ R.joinCoin (#S - old.f) (R.outputs S (#S - old.f) c) = μ rid
def coinDealer (rid : T.Name) : ℕ → T.B := if h : μ rid ≠ 0 ∧ ∃ c, CoinSplits D C μ rid c then h.2.choose else 0
namespace Sign
variable (sg : Sign T)
def coinAmount (key : Key T) : Word T → Val T
  | .coin a => match key with
    | .seed p n => let y := sg.role D p n; ofCheck (hidCoef D C (D.sideOf y.1 false) a • coinDealer D C μ y.1 y.2.index)
    | _ => 0
  | .coinPad rid i l => ofCheck (- (hid D C (D.sideOf rid false) l.index • coinDealer D C μ rid i.index))
  | _ => 0
def coinDelta (z : Pos T) : Val T := match z.1 with
  | none => 0
  | some key => if sg.last.Knows D key then 0 else sg.coinAmount D C μ key (D.word z.2)
def shareMove (p n : ℕ) : T.B := let y := sg.role D p n; if y.2.new then 0 else hid D C (D.sideOf y.1 false) y.2.index • μ y.1
end Sign
/-- Each run whose coin moves is a resharing that nobody has disclosed, and no old role has sent its share of the coin. -/
def Closed (st : State T) (tr : List (State T)) : Prop := ∀ p n r, Was (st :: tr) p n r → 2 ≤ r.step → μ r.rid ≠ 0 →
  r.rid ∉ st.past.opened ∧ (∃ old new, r.Rows old new) ∧ (r.me.new = false → r.step < 5)

def Word.ofCoin : Word T → Bool | .coin _ | .coinPad .. => true | _ => false
def Act.ofCoin : Act T → Bool | .roots .. | .deal .. | .bind .. | .openCoin .. | .combine .. | .look .. => true | _ => false
variable {D C μ} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t δ : Pos T → Val T} {st s : State T} {tr pre : List (State T)} {p n : ℕ} {r : Run T} {old new : Com T}
  {ψ : Place → ℕ → T.B}

theorem share_bound : (st.shift { share := ψ }).bound = st.bound := by simp [State.shift]
section
variable (h : ∀ key w, w.ofCoin = false → δ (some key, D.H w) = 0)
include h
theorem dealtV_cells (R seed f f' l) : ∀ a ∈ (dealtV D δ R seed f f' l).1, a = 0 := by
  have z {M : Type} [AddCommGroup M] [Module T.A M] (n : ℕ) (x : T.A) : poly (List.replicate n (0 : M)) x = 0 := poly_zeros (by simp) x
  unfold dealtV
  cases l.new <;> simp [h _ (.coef _ _) rfl, h _ (.low _) rfl, z, poly_cons]
theorem padsV_cells (r : Run T) (l i j c) : ∀ a ∈ (r.padsV D δ l i j c).1, a = 0 := by simp [Run.padsV, h _ (.deal _ _ _ _) rfl]
theorem compat_coin {x : Act T} (hx : x.ofCoin = true → Compat D C { share := ψ } k t δ st x) : Compat D C { share := ψ } k t δ st x := by
  have drawn {M : Type} [AddCommGroup M] [Module T.A M] (s : Setup T) (R su y j use) {part : Val T → M} (e : part 0 = 0) :
      s.drawnV D δ R su y j use part = 0 := by simp [Setup.drawnV, h _ (.seed _ _ _) rfl, e]
  have padding {M : Type} [AddCommGroup M] (s : Setup T) (su P j use) {part : Val T → M} (e : part 0 = 0) : s.paddingV D δ su P j use part = 0 := by
    simp [Setup.paddingV, h _ (.link _ _ _ _) rfl, e]
  have meets (s : Sheet T) : s.meets (st.shift { share := ψ }) = s.meets st := by funext j u salt c; simp only [Sheet.meets, share_bound]
  have comb (R : Rings T) (γ) : R.Comb γ 0 = 0 := by simp [Rings.Comb]
  have zeros {M : Type} [AddCommGroup M] [Module T.A M] (n : ℕ) (x : T.A) : poly ((List.range n).map (0 : ℕ → M)) x = 0 := poly_zeros (by simp) x
  cases x
  case roots | deal | bind | openCoin | combine | look => exact hx rfl
  case invite p v new => intro _; cases v <;> simp
  all_goals simp [Compat, drawn, padding, meets, comb, zeros, h _ (.cellPad _ _ _ _) rfl, h _ (.seed _ _ _) rfl, h _ (.link _ _ _ _) rfl,
    h _ (.weights _) rfl, Rings.through]
end

theorem coinDelta_other (hH : Injective D.H) (sg : Sign T) (key) (w : Word T) (e : w.ofCoin = false) : sg.coinDelta D C μ (some key, D.H w) = 0 := by
  simp only [Sign.coinDelta, Design.word_H hH]
  split_ifs
  · rfl
  · cases w <;> first | rfl | cases e
theorem coinDelta_eq (hH : Injective D.H) {key w} (h : st.Knows D key → (signOf (st :: tr)).coinAmount D C μ key w = 0) :
    (signOf (st :: tr)).coinDelta D C μ (some key, D.H w) = (signOf (st :: tr)).coinAmount D C μ key w := by
  simp only [Sign.coinDelta, Design.word_H hH]
  split_ifs with e
  exacts [(h e).symm, rfl]
theorem coinDealer_ne {rid i} (h : coinDealer D C μ rid i ≠ 0) : μ rid ≠ 0 ∧ i ∉ C.plus (D.sideOf rid false) := by
  unfold coinDealer at h
  split_ifs at h with e
  · exact ⟨e.1, fun c => h (e.2.choose_spec.1 i fun m => (mem_sdiff.1 m).2 c)⟩
  · exact absurd rfl h
theorem coinDealer_joins (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) (e : r.Rows old new) :
    (D.ring old).joinCoin (#r.sets.1 - old.f) ((D.ring old).outputs r.sets.1 (#r.sets.1 - old.f) (coinDealer D C μ r.rid)) = μ r.rid := by
  by_cases z : μ r.rid = 0
  · rw [coinDealer, dif_neg fun c => c.1 z, z]
    exact (congrArg _ (map_zero ((D.ring old).outputsL _ _))).trans (map_zero _)
  obtain ⟨ta, si⟩ := names_eq hD.names h a h2
  have so : D.sideOf r.rid false = old := by rw [si, e.side.1]
  have se : (D.taskOf r.rid).sets.1 = r.sets.1 := by rw [Run.sets, ta]; rfl
  have split (c) : CoinSplits D C μ r.rid c ↔ (∀ i, i ∉ r.sets.1 \ C.plus old → c i = 0) ∧
      (D.ring old).joinCoin (#r.sets.1 - old.f) ((D.ring old).outputs r.sets.1 (#r.sets.1 - old.f) c) = μ r.rid := by
    unfold CoinSplits; dsimp only; rw [so, se]
  have ex : ∃ c, CoinSplits D C μ r.rid c := by
    have ad : old.Admissible D := e.side.1 ▸ (h.fine a).sides false
    obtain ⟨-, -, -, th⟩ := h.rows_task a h2 e
    have two := ad.1.le_threshold
    have sub : r.sets.1 ⊆ old.all := fun i hi => e.side.1 ▸ (h.cast_line a h2 (l := ⟨false, i⟩) (mem_roles.2 hi)).2
    obtain ⟨Z, hZ, cZ⟩ := exists_subset_card_eq (s := r.sets.1 \ C.plus old) (n := #r.sets.1 - old.f)
      ((hC.plus old ad).2.2 ▸ le_card_sdiff _ _)
    obtain ⟨c, c₀, hc⟩ := (hD.rings old.setting.profile).solve (M := T.B) (ad.1.lines (hZ.trans (sdiff_subset.trans sub))).points cZ
    obtain ⟨y, hy⟩ := (hD.rings old.setting.profile).coins (#r.sets.1 - old.f) (by omega) (μ r.rid)
    exact ⟨c y, (split _).2 ⟨fun i hi => c₀ y i fun m => hi (hZ m), by rw [Design.ring, hc y _ (hZ.trans sdiff_subset), hy]⟩⟩
  rw [coinDealer, dif_pos ⟨z, ex⟩]
  exact ((split _).1 ex.choose_spec).2

end KeyMoves
