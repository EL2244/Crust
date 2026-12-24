import OutsideTables.Proof.Wire.Ends.Relay.Defs
import Common.Tools.Ring

/-! # The true values on the board are those of the vault -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fp Row statistic index)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {ε ε' : ℝ} {key : Key} {s : State R} {B : Board R}

theorem exists_honest (fine : Fine C C' Cs R ε ε') : ∃ a, a ∉ C := by
  have a : #(univ : Finset p.Helper) + p.h < 2 * p.M := fine.ok.base.overlap
  have b := card_le_card fine.sub
  rw [fine.card] at b
  rw [card_fin] at a
  by_contra n
  have : C = univ := eq_univ_of_forall fun a => by_contra fun e => n ⟨a, e⟩
  rw [this, card_fin] at b
  omega
theorem board_key (h : Inv C Cs cap key s B) (k : s.desk.book.key ≠ none) : B.key = some (keyed key s.desk.key) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 k
  rw [h.2.stored, e]; rfl
/-- The job of the batch of a listed item. -/
theorem job_of (fine : Fine C C' Cs R ε ε') (h : Inv C Cs cap key s B) {j l y} (hl : .list l ∈ s.desk.book.called j) (hy : y = .coin l.coin ∨ y ∈ l.items) :
    ∃ x, s.desk.book.orders (batch y) = some x ∧ x.Has (batch y) y ∧ B.jobs (batch y) = some (jobOf key s (batch y) x (s.desk.naming (batch y))) ∧
      (∀ n, x.Has (batch y) (.attempt n) → n ∈ s.desk.book.committed) ∧ B.key = some (keyed key s.desk.key) := by
  have c := h.1.loc.listed j l hl
  obtain ⟨-, -, x, hx, has⟩ : s.desk.book.Held Cs j y := hy.elim (· ▸ c.coin) fun e => (c.items y e).1
  obtain ⟨a, ha⟩ := exists_honest fine
  have hd := (h.1.given a _).1 (by rw [h.1.took j y (.inr ⟨l, hl, hy⟩) x hx a ha]; nofun)
  obtain ⟨-, nm, x', hx', -, cm, -⟩ := h.1.handed _ _ hd
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 fun e => ((h.2.jobs _).1.1 e) a hd
  obtain ⟨x', hx', rfl⟩ := (h.2.jobs _).2 J hJ
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain ⟨ν, hν⟩ := Option.ne_none_iff_exists'.1 nm
  exact ⟨x, hx, has, hJ, cm, board_key h (h.1.named _ ν hν).1⟩
theorem desk_at {b x} (k : B.key = some (keyed key s.desk.key)) (hx : s.desk.book.orders b = some x) (hJ : B.jobs b = some (jobOf key s b x (s.desk.naming b))) :
    B.desk.key = s.desk.key ∧ B.desk.book.orders b = s.desk.book.orders b ∧ B.desk.naming b = s.desk.naming b := by
  have e : B.desk.key = s.desk.key := by simp only [Board.desk, k]; rfl
  refine ⟨e, by simp only [Board.desk, hJ, hx]; rfl, ?_⟩
  rw [Desk.naming, e, show B.desk.named b = some (s.desk.naming b) by simp only [Board.desk, hJ]; rfl]
  rfl
theorem slot_val (i : ℕ) : R.κ * (i / R.κ) + (slotOf i : Slot R).val = i := Nat.div_add_mod i R.κ
theorem passes_cell (κ : MoulinTables.Kit p.seeds) (v : Fp) : κ.Passes .three (Wire.cellOf p v).val ↔ κ.Passes .three (index p.seeds v) := by
  have e : ((Wire.cellOf p v).val : ℤ) = index p.seeds v % 128 := by
    show (((index p.seeds v % 128).toNat % 128 : ℕ) : ℤ) = _
    omega
  rw [e, MoulinTables.Kit.Passes, MoulinTables.Kit.Passes, show ((Row.three.cells : ℕ) : ℤ) = 128 from rfl]
  omega

theorem values : Values := by
  intro p R C C' Cs cap ε ε' key s B fine h
  refine ⟨fun j l hl => ?_, fun a b x ν k n i hi => ⟨?_, (h.2.jobs b).1.1 n a⟩⟩
  swap
  · have has : x.Has b (.attempt (nameOf b i)) := ⟨by simp [batch, named], by simpa [named] using hi⟩
    simp only [Board.withJob, if_pos n, Nat.unpair_pair, if_true, Board.matrix, board_key h k, jobOf, if_pos has]
    rfl
  obtain ⟨xc, c₁, -, c₂, -, k⟩ := job_of fine h hl (.inl rfl)
  have dc := desk_at k c₁ c₂
  refine ⟨⟨dc.1, fun _ _ e => (e _ rfl).elim, dc.2.2⟩, fun i hi => ?_⟩
  obtain ⟨xa, a₁, a₂, a₃, a₄, -⟩ := job_of fine h hl (.inr (Listing.at_attempt hi).mem)
  obtain ⟨xk, k₁, k₂, k₃, -, -⟩ := job_of fine h hl (.inr (Listing.at_kit hi).mem)
  have da := desk_at k a₁ a₃
  have dk := desk_at k k₁ k₃
  change B.jobs (l.at i).attempt.unpair.1 = _ at a₃
  change B.jobs (l.at i).kit.unpair.1 = _ at k₃
  refine ⟨a₄ _ a₂, fun l' e₁ e₂ => ⟨dc.1, ?_, e₁ ▸ dc.2.2⟩, fun π => ?_, fun v => ?_, fun c => ?_⟩
  · rw [e₂]; rintro _ (rfl | rfl) -
    exacts [da.2, dk.2]
  · have u (t : Fin 256) : B.held (.mask l i π) 0 0 .second (slotOf t) ⟨t / R.κ, (Nat.div_le_self _ _).trans_lt t.2⟩ =
        (s.vault.items.nonces (l.at i).attempt).second t := by
      simp only [Board.held, Kind.group, homes, Matrix.cons_val_one, Matrix.cons_val_zero, Home.batch, Mine.vectors, Label.position, slot_val, t.2, dif_pos,
        Board.values, a₃, Option.map_some, Option.getD_some, jobOf, if_pos a₂, truth]
    have g : (B.held (.mask l i π) 0 0 .keyP 0).1 = fun t => (Row.three.gain : Fp) * (MoulinTables.gram key.2 t : ℤ) := by
      simp only [Board.held, Mine.vectors, Board.values, k, Option.map_some, Option.getD_some, keyed]; rfl
    have w : (B.held (.mask l i π) 0 0 .wiresP (slotOf (l.at i).kit.unpair.2)).1 = (s.vault.items.kits (l.at i).kit).mask := by
      have lt : (l.at i).kit.unpair.2 < xk.kits := k₂.2
      simp only [Board.held, Kind.group, homes, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Home.batch, Mine.vectors, Label.position, slot_val,
        Board.values, k₃, Option.map_some, Option.getD_some, jobOf, if_pos lt, Nat.pair_unpair, if_pos k₂, truth]
    simp only [Board.number, term, along, Label.position, u, g, w, statistic, zsmul_eq_mul, Int.cast_sum, Int.cast_mul, mul_sum]
    simp only [mul_left_comm (Row.three.gain : Fp)]
  · simp only [Board.Passes, Board.values, k₃, Option.map_some, Option.getD_some, jobOf, if_pos k₂, truth]
    rw [← passes_cell]
    split_ifs with e <;> simp [e]
  · simp only [Board.response, Board.noise, a₃, Option.map_some, Option.getD_some, jobOf, if_pos a₂, Board.values, k, keyed, truth, modq_scale]

end OutsideTables.Wire.Ends
