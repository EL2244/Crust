import SevenRoundProof.SevenRoundInstance
import QuantumJoin.KeyLedgerBound
import QuantumJoin.CellLaws
/-! Set W's wallet proof as compiled: seven rounds, 62 of 63,488 columns, paths of 11 strings, any grinding bits. -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option exponentiation.threshold 300
noncomputable section
namespace SetW
open QuantumRewinding QueryEngine TapeTheorems FlatLedger.PaymentProof FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout LedgerJoin LedgerJoin.KeyRoute
/-- The types of wallet proof: for each, any constraints of W's shape, the 16 polynomials of the key, and parsers; the grinding bits. -/
structure Types (Ty Inst Ms Dg Lk Wit : Type) where
  R : Ty → FlatLedger.PaymentProof.Rows Inst
  mon : ∀ ty, Mons (Option (R ty).par7.I)
  basis : Polynomial.Sequence GB
  key : ∀ ty, Fin 16 ↪ (R ty).par7.I
  msg : ∀ ty, Ms → (R ty).par7.Msg
  col : ∀ ty, Ms → (R ty).par7.Col
  read : ∀ ty, (R ty).par7.Wit → Wit
  d0 : Dg
  lk0 : Lk
  m0 : Ms
  up : Ms → Dg
  top : Ms → Fin 63488 → Dg
  kid : Fin 63488 → ℕ → Ms → Dg
  grind : ℕ → ℕ
  grind_le : ∀ i, grind i ≤ 32
/-- The errors of the seven rounds, the fifth for the largest third domain, and W's grinding bits. -/
def eps : ℕ → ℝ
  | 0 => 73 / 100 / 2 ^ 119
  | 1 => 8 / 2 ^ 128
  | 2 => 315 / (2 ^ 128 - 64)
  | 3 => 155 / (2 ^ 128 - 32)
  | 4 => 7850 / (2 ^ 128 - 1571)
  | 5 => 28527 / (2 ^ 128 - 2 ^ 64) + 1 / 2 ^ 128
  | _ => 52 / 100 / 2 ^ 110
def bits (i : ℕ) : ℕ := if i < 6 then 18 else 20
/-- Seven-round proofs S ty with 16 polynomials for the key. -/
structure Family (Ty Inst : Type) where
  P : Ty → Par F2 GB GK G32 Inst
  S : ∀ ty, Sev (P ty)
  key : ∀ ty, Fin 16 ↪ (P ty).I
namespace Family
variable {Ty Inst : Type} [Fintype Ty] (T : Family Ty Inst)
/-- The challenges of all types. -/
def Draws : Type := ∀ ty, (T.S ty).Chal
instance : Fintype T.Draws := inferInstanceAs (Fintype (∀ ty, (T.S ty).Chal))
instance : Nonempty T.Draws := inferInstanceAs (Nonempty (∀ ty, (T.S ty).Chal))
/-- The challenge of a type: the raw symbols stand at the polynomials of the key. -/
def draw (ty : Ty) (c : (Fin 16 → GB) × T.Draws) : (T.S ty).Chal :=
  ((c.2 ty).1, Function.extend (T.key ty) c.1 (c.2 ty).2.1, (c.2 ty).2.2)
theorem draw_law (ty : Ty) (E) : (Law.uniform _).P (fun c => E (T.draw ty c)) = (Law.uniform _).P E :=
  patch_law (A := fun ty => (T.S ty).Chal) T.key ty (·.2.1) (fun c a => (c.1, a, c.2.2)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) E
/-- The proof of a type on strings. A witness is what read makes of rows that meet the constraints. -/
def iop {Ms Wit : Type} (ty : Ty) (msg : Ms → (T.P ty).Msg) (col : Ms → (T.P ty).Col) (read : (T.P ty).Wit → Wit) :
    IOP Inst Ms Ms ((Fin 16 → GB) × T.Draws) Wit :=
  FlatLedger.pull (T.S ty).iop msg col (T.draw ty) (fun _ => Law.uniform _) (fun _ => T.draw_law ty)
    (fun _ => read) (fun x w => ∃ y, (T.P ty).Rel x y ∧ read y = w) fun _ y h => ⟨y, h, rfl⟩
theorem few {Ms Wit : Type} (ty msg col read c) : #((T.iop (Ms := Ms) (Wit := Wit) ty msg col read).pos c) ≤ (T.P ty).t :=
  card_image_le.trans (by simp)
end Family
namespace Types
variable {Ty Inst Ms Dg Lk Wit : Type} [Fintype Ty] [Fintype Lk] (T : Types Ty Inst Ms Dg Lk Wit) (Ex : Type) [Fintype Ex] [Nonempty Ex]
def fam : Family Ty Inst := ⟨fun ty => (T.R ty).par7, fun ty => (T.R ty).sev (T.mon ty) T.basis (univ.map (T.key ty)), T.key⟩
/-- A cell less its 16 raw symbols: challenges, grinding bits, the link, and further bytes Ex (for block proofs). -/
def Rest : Type := T.fam.Draws × (Fin 32 → Bool) × Lk × Ex
instance : Fintype (T.Rest Ex) := inferInstanceAs (Fintype (T.fam.Draws × (Fin 32 → Bool) × Lk × Ex))
instance : Nonempty (T.Rest Ex) := ⟨(Classical.arbitrary _, fun _ => false, T.lk0, Classical.arbitrary _)⟩
def wallet : Wallet Ty Inst Ms Dg Lk (Vl GB 16 (T.Rest Ex)) Wit 6 63488 62 where
  Col := Ms
  Chal := (Fin 16 → GB) × T.fam.Draws
  d0 := T.d0
  lk0 := T.lk0
  m0 := T.m0
  up := T.up
  top := T.top
  kid := T.kid
  col := id
  iop ty := T.fam.iop ty (T.msg ty) (T.col ty) (T.read ty)
  last _ := rfl
  len _ := (by norm_num : 62 * 1024 ≤ 63488)
  few ty := T.fam.few ty _ _ _
  link v := v.2.2.2.1
  coin v := (v.1, v.2.1)
  ok i := univ.filter fun v => v.2.2 ∈ zero (Lk × Ex) (T.grind i)
  ok_ne i := ⟨(0, Classical.arbitrary _, _, T.lk0, Classical.arbitrary _), mem_filter.2 ⟨mem_univ _, zero_mem _ _⟩⟩
  law _ i E := zero_law (zero (Lk × Ex) (T.grind i)) E
theorem ok_zero (a c x y i) : (a, c, fun _ => false, x, y) ∈ (T.wallet Ex).ok i := mem_filter.2 ⟨mem_univ _, zero_mem _ _⟩
theorem ok_all {i} (h : T.grind i = 0) (v) : v ∈ (T.wallet Ex).ok i := mem_filter.2 ⟨mem_univ _, mem_zero0 h _⟩
theorem errors (ty : Ty) : ∀ i ≤ 6, ((T.wallet Ex).iop ty).ε i ≤ eps i := fun i hi => by
  obtain ⟨a, b, c, d, e, f, g⟩ := (T.R ty).errors7 (T.mon ty) T.basis (univ.map (T.key ty))
  interval_cases i
  exacts [a, b.le, c.le, d.le, e.2, f, g]
theorem density (i : ℕ) : dens (T.wallet Ex).ok i = 1 / 2 ^ T.grind i :=
  have : Nonempty Lk := ⟨T.lk0⟩
  (zero_dens (A := Fin 16 → GB) (D := T.fam.Draws) (zero (Lk × Ex) (T.grind i))).trans (zero_card _ (T.grind_le i))
end Types
/-- If every cell is in use and the counts agree, every component of every polynomial is the place of a cell. -/
theorem onto {Inst : Type} (R : Rows Inst) (c : Fintype.card R.Ic = 16 * (#(R.D 2) - 1)) (u : ∀ a ∈ R.par.cells, R.lc a ≠ none) (z) :
    ∃ a, R.lc a = some z := by
  have e : R.par.cells = Fintype.piFinset ![R.D 0, R.D 1, (R.D 2).erase R.ν] := by
    ext a
    rw [R.par.mem_cells, Fintype.mem_piFinset]
    exact ⟨fun h i => by fin_cases i; exacts [h.1 0, h.1 1, mem_erase.2 ⟨h.2, h.1 2⟩],
      fun h => ⟨fun i => by fin_cases i; exacts [h 0, h 1, (mem_erase.1 (h 2)).2], (mem_erase.1 (h 2)).1⟩⟩
  choose g hg using fun a : R.par.cells => Option.ne_none_iff_exists'.1 (u a a.2)
  obtain ⟨a, rfl⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨fun a b h => Subtype.ext (R.lc_inj _ _ _ (hg a) (h ▸ hg b)), by
    rw [Fintype.card_coe, e, Fintype.card_piFinset, Fin.prod_univ_three]
    simp [R.c0, R.c1, c, card_erase_of_mem R.hν]; omega⟩).2 z
  exact ⟨a, hg a⟩
theorem Types.every_age (Ms Dg Lk Wit : Type) [Nonempty Ms] [Nonempty Dg] [Nonempty Lk] [Nonempty Wit] :
    ∃ T : Types (Fin 3) GK Ms Dg Lk Wit, T.grind = bits ∧ ∀ ty, Fintype.card (T.R ty).Ic = 64 * ![21, 45, 270] ty ∧
      #((T.R ty).D 2) = 4 * ![21, 45, 270] ty + 1 ∧ (∀ a ∈ (T.R ty).par.cells, (T.R ty).lc a ≠ none) ∧ (T.mon ty).nw = ![3, 4, 5] ty ∧
      ∀ j u, ∃ a, (T.R ty).par7.loc (.inl (.inl a)) = some (T.key ty j, u, 0) := by
  choose R d c u _ using fun ty : Fin 3 => rows_exist (4 * ![21, 45, 270] ty + 1) (by fin_cases ty <;> simp) (by fin_cases ty <;> simp)
  have o ty := onto (R ty) (by rw [c, d]) (u ty)
  replace c ty : Fintype.card (R ty).Ic = 64 * ![21, 45, 270] ty := by rw [c]; omega
  have : ∀ ty, ∃ e : Mons (Option (R ty).par7.I), e.nw = ![3, 4, 5] ty := fun ty => by
    have := c ty
    fin_cases ty
    exacts [(R _).mon_exist.1 (this.trans_le (by decide)), (R _).mon_exist.2.1 (this.trans_le (by decide)),
      (R _).mon_exist.2.2 (this.trans_le (by decide))]
  choose e he using this
  have k ty : Nonempty (Fin 16 ↪ (R ty).Ic) := Function.Embedding.nonempty_of_card_le (by rw [c]; fin_cases ty <;> simp)
  exact ⟨⟨R, e, ⟨fun i => Polynomial.X ^ i, fun i => Polynomial.degree_X_pow i⟩, fun ty => (k ty).some.trans .inl, fun _ _ => ⟨0, 0, 0, 0, 0⟩,
    fun _ _ => 0, fun _ _ => Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
    fun _ => Classical.arbitrary _, fun _ _ => Classical.arbitrary _, fun _ _ _ => Classical.arbitrary _, bits,
    fun i => by unfold bits; split_ifs <;> omega⟩, rfl, fun ty => ⟨c ty, d ty, u ty, he ty, fun j v =>
      (o ty ((k ty).some j, v, 0)).imp fun a h => by
        show Option.map _ ((R ty).lc a) = _
        rw [h]; rfl⟩⟩
end SetW
