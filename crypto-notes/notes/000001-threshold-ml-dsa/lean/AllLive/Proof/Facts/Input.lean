import AllLive.Proof.Facts.InputBase
/-! # Lemma 4 of proofs/all-live.md: at a uniform image a given string is one of steering's eight with chance at most 2^-6096 -/
noncomputable section
namespace AllLive.Proof
open Classical Common
open Finset hiding image
open Rime (phase phases cells nearest turn Phases)
open scoped ENNReal

/-- What the offset `κ` adds to the phase at place `p`. -/
def added (A : Mat) (κ : Fin 4096) (p : Fin (6 * 256)) : ZMod (2 ^ 16) :=
  turn ((phases A 0).a1[·]) (κ / 512) p + (phases A 0).b κ p + 2048
/-- Up to three moves of one step, each at a place and with a sign. -/
abbrev Moves := Fin 3 → Option (Fin (6 * 256) × Bool)
def Moves.at (M : Moves) (p : Fin (6 * 256)) : ℤ :=
  if ∃ e, M e = some (p, true) then 1 else if ∃ e, M e = some (p, false) then -1 else 0
/-- The moves of candidate `j`. -/
def movesOf (near : List (Fin (6 * 256))) (off : Vec 6 ℤ) (j : Fin 8) : Moves :=
  fun e => if j.val.testBit e then (near[e.val]?).map fun p => (p, decide (0 ≤ off p)) else none
theorem flip_eq (near : List (Fin (6 * 256))) (off : Vec 6 ℤ) (j : Fin 8) (p) :
    Rime.flip near off j p = (movesOf near off j).at p := by
  unfold Rime.flip Moves.at movesOf
  by_cases h : ∃ e : Fin 3, j.val.testBit e ∧ near[e.val]? = some p
  · obtain ⟨e, he, hp⟩ := h
    rw [if_pos ⟨e, he, hp⟩]
    by_cases s : 0 ≤ off p
    · rw [if_pos s, if_pos ⟨e, by simp [he, hp, s]⟩]
    · rw [if_neg s, if_neg, if_pos ⟨e, by simp [he, hp, s]⟩]
      rintro ⟨e', he'⟩
      split_ifs at he' with t
      · obtain ⟨p', -, hp'⟩ := Option.map_eq_some_iff.1 he'
        obtain ⟨rfl, h'⟩ := Prod.mk.inj hp'
        simp_all
  · rw [if_neg h, if_neg, if_neg]
    all_goals rintro ⟨e, he⟩; split_ifs at he with t
    all_goals obtain ⟨p', hp', h'⟩ := Option.map_eq_some_iff.1 he
    all_goals exact h ⟨e, t, by rw [hp', (Prod.mk.inj h').1]⟩
theorem w1_moves (A : Mat) (hid : ℕ) (W : Vec 6 Fq) (j : Fin 8) : ∃ M : Moves, ∀ p,
    (cells A hid W).w1 j p = ((((phase W p + added A ((phases A W).best hid) p).val / 4096 : ℕ) : ZMod 16)) + ((M.at p : ℤ) : ZMod 16) := by
  set κ := (phases A W).best hid
  refine ⟨movesOf (nearest fun p => 8 * ((((phases A W).a κ p + (phases A W).b κ p + 2048).val % 4096 : ℕ) - 2048 : ℤ))
    (fun p => 8 * ((((phases A W).a κ p + (phases A W).b κ p + 2048).val % 4096 : ℕ) - 2048 : ℤ)) j, fun p => ?_⟩
  have e : phase W p + added A κ p = (phases A W).a κ p + (phases A W).b κ p + 2048 := by
    simp only [added, Phases.a, Phases.b, phases, Fin.getElem_fin, Vector.getElem_ofFn]; ring
  rw [e, ← flip_eq]
  simp only [cells, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]; rfl

/-- One bucket of HighBits holds at most 64 sums of cells at 10 bits, and 128 at 11 bits. -/
theorem count_bucket10 (o d z : ℕ) : #{h ∈ range 1024 | (64 * ((o + h) % 1024) + d) % 65536 / 4096 = z} ≤ 64 := by
  refine (card_le_card_of_injOn (t := range 64) (fun h => (64 * ((o + h) % 1024) + d) % 65536 % 4096 / 64) (fun h _ => ?_)
    fun h hh h' hh' e => ?_).trans (by rw [card_range])
  · rw [mem_coe, mem_range]; dsimp only; omega
  · rw [mem_coe, mem_filter, mem_range] at hh hh'; dsimp only at e; omega
theorem count_bucket11 (o d z : ℕ) : #{h ∈ range 2048 | (32 * ((o + h) % 2048) + d) % 65536 / 4096 = z} ≤ 128 := by
  refine (card_le_card_of_injOn (t := range 128) (fun h => (32 * ((o + h) % 2048) + d) % 65536 % 4096 / 32) (fun h _ => ?_)
    fun h hh h' hh' e => ?_).trans (by rw [card_range])
  · rw [mem_coe, mem_range]; dsimp only; omega
  · rw [mem_coe, mem_filter, mem_range] at hh hh'; dsimp only at e; omega

variable {r : Row}
/-- The values of one coefficient that keep the candidate at `y` for the offset and moves `a`. -/
def fitting (r : Row) (A : Mat) (off : Pad r.bits) (y : Vec 6 (ZMod 16)) (a : Fin 4096 × Moves) (p : Fin (6 * 256)) : Finset Fq :=
  {x | (((phase (r.opened (off + r.cell fun _ => x)) p + added A a.1 p).val / 4096 : ℕ) : ZMod 16) = y p - ((a.2.at p : ℤ) : ZMod 16)}
theorem phase_local (off : Pad r.bits) (w : Vec 6 Fq) (p : Fin (6 * 256)) :
    phase (r.opened (off + r.cell w)) p = phase (r.opened (off + r.cell fun _ => w p)) p := by
  simp only [phase, Row.opened, Row.cell, Pi.add_apply]
theorem mem_fitting {A : Mat} {off : Pad r.bits} {y w} (h : ∃ j, (Inner.cellsAt (r := r) A off w).w1 j = y) :
    ∃ a, ∀ p, w p ∈ fitting r A off y a p := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨M, hM⟩ := w1_moves A r.hid (r.opened (off + r.cell w)) j
  refine ⟨((phases A (r.opened (off + r.cell w))).best r.hid, M), fun p => ?_⟩
  unfold fitting; rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  have := congrFun hj p
  unfold Inner.cellsAt at this
  rw [hM p] at this
  rw [← this, add_sub_cancel_right]; simp only [phase, Row.opened, Row.cell, Pi.add_apply]
theorem div_cast {n : ℕ} (hn : n < 65536) (z : ZMod 16) : ((n / 4096 : ℕ) : ZMod 16) = z ↔ n / 4096 = z.val := by
  constructor
  · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · intro h; rw [h, ZMod.natCast_zmod_val]
theorem card_fitting (hb : r.bits = 10 ∨ r.bits = 11) (A : Mat) (off : Pad r.bits) (y a p) : #(fitting r A off y a p) ≤ 523904 := by
  set z := y p - ((a.2.at p : ℤ) : ZMod 16)
  set c := (added A a.1 p).val
  set o := (off p).val
  have key : ∀ x : Fq, x ∈ fitting r A off y a p →
      (2 ^ (16 - r.bits) * ((o + hiAt r.bits x.val) % 2 ^ r.bits) + (2 ^ (15 - r.bits) * r.N + c)) % 65536 / 4096 = z.val := by
    intro x hx
    unfold fitting at hx; rw [mem_filter] at hx
    have hp := phase_opened hb (off + r.cell fun _ => x) p
    have hv : ((off + r.cell fun _ => x) p).val = (o + hiAt r.bits x.val) % 2 ^ r.bits := by
      rw [Pi.add_apply, ZMod.val_add, cell_val hb]
    rw [hv] at hp
    have := hx.2
    rw [div_cast (by rw [ZMod.val_add]; exact Nat.mod_lt _ (by norm_num)), ZMod.val_add, hp] at this
    rw [← this]
    rcases hb with e | e <;> rw [e] <;> norm_num <;> omega
  rcases hb with e | e
  · refine (card_le_card (fun x hx => ?_)).trans ((count_cell (.inl e) {h ∈ range 1024 |
      (64 * ((o + h) % 1024) + (32 * r.N + c)) % 65536 / 4096 = z.val}).trans ?_)
    · have := key x hx
      rw [e, show 2 ^ (16 - 10) = 64 by norm_num, show 2 ^ (15 - 10) = 32 by norm_num, show 2 ^ 10 = 1024 by norm_num] at this
      simp only [mem_filter, mem_univ, true_and, mem_range]
      have h1 := hiAt_lt (.inl e) x; rw [e] at h1 ⊢; exact ⟨h1, this⟩
    · rw [e, if_pos rfl]; exact (Nat.mul_le_mul_right _ (count_bucket10 _ _ _)).trans (by norm_num)
  · refine (card_le_card (fun x hx => ?_)).trans ((count_cell (.inr e) {h ∈ range 2048 |
      (32 * ((o + h) % 2048) + (16 * r.N + c)) % 65536 / 4096 = z.val}).trans ?_)
    · have := key x hx
      rw [e, show 2 ^ (16 - 11) = 32 by norm_num, show 2 ^ (15 - 11) = 16 by norm_num, show 2 ^ 11 = 2048 by norm_num] at this
      simp only [mem_filter, mem_univ, true_and, mem_range]
      have h1 := hiAt_lt (.inr e) x; rw [e] at h1 ⊢; exact ⟨h1, this⟩
    · rw [e, if_neg (by norm_num)]; exact (Nat.mul_le_mul_right _ (count_bucket11 _ _ _)).trans (by norm_num)

theorem chance_share {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    (unif α).toOuterMeasure {x | E x} = (#{x | E x} : ℕ) / (Fintype.card α : ℕ) := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  congr!
/-- An event inside a union of boxes. -/
theorem chance_boxes {ι α κ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Fintype κ] (E : (ι → α) → Prop)
    (T : κ → ι → Finset α) (m k : ℕ) (hk : 0 < k) (hT : ∀ a p, #(T a p) ≤ m) (hE : ∀ w, E w → ∃ a, ∀ p, w p ∈ T a p)
    (h : Fintype.card κ * m ^ Fintype.card ι * k ≤ Fintype.card α ^ Fintype.card ι) :
    (unif (ι → α)).toOuterMeasure {w | E w} ≤ (k : ℝ≥0∞)⁻¹ := by
  have sub : ({w | E w} : Finset _) ⊆ univ.biUnion fun a => Fintype.piFinset (T a) := fun w hw => by
    obtain ⟨a, ha⟩ := hE w (mem_filter.1 hw).2
    exact mem_biUnion.2 ⟨a, mem_univ _, Fintype.mem_piFinset.2 ha⟩
  have c : #{w | E w} ≤ Fintype.card κ * m ^ Fintype.card ι :=
    (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (m ^ Fintype.card ι) fun a _ => by
      rw [Fintype.card_piFinset]; exact prod_le_pow_card _ _ _ fun p _ => hT a p).trans (by rw [card_univ]))
  rw [chance_share, Fintype.card_fun]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hk.ne')) (.inl (by simp))]
  exact_mod_cast (Nat.mul_le_mul_right _ c).trans h
/-- **Lemma 4** of proofs/all-live.md, at a uniform image. -/
theorem input_mass : InputMass := by
  intro r A off y hb
  have := chance_boxes (ι := Fin (6 * 256)) (α := Fq) (κ := Fin 4096 × Moves)
    (fun w => ∃ j, (Inner.cellsAt (r := r) A off w).w1 j = y) (fitting r A off y) 523904 (2 ^ 6096)
    (Nat.two_pow_pos _) (card_fitting hb A off y) (fun w hw => mem_fitting hw) (by
      have h1 : Fintype.card (Fin 4096 × Moves) = 4096 * 3073 ^ 3 := by
        simp only [Moves, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
      have h2 : Fintype.card Fq = 8380417 := ZMod.card _
      rw [h1, h2, Fintype.card_fin]
      decide +kernel)
  refine this.trans (le_of_eq ?_)
  rw [one_div, Nat.cast_pow, Nat.cast_ofNat]
end AllLive.Proof
