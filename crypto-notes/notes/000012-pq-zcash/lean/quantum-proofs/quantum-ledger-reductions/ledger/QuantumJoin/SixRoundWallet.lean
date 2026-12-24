import QuantumJoin.CompiledWallet
import QuantumJoin.CellLaws
import QuantumLedger.FreeSymbol
/-! The six-round wallet proof at the base set's sizes, compiled, with its word read in round 1. -/
open Finset hiding dens
open Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option autoImplicit false
set_option exponentiation.threshold 300
noncomputable section
namespace LedgerJoin
open QuantumRewinding QueryEngine TapeTheorems FlatLedger.PaymentProof
abbrev Rows6 := Pt GK → Fin 1664 → F2
/-- Six-round proofs with k polynomials for the word. -/
structure Family6 (Ty Inst : Type) (k : ℕ) where
  P : Ty → Par F2 GB GK GF Inst
  half : ∀ ty, (P ty).Half
  word : ∀ ty, Fin k ↪ Option (P ty).I
namespace Family6
variable {Ty Inst : Type} {k : ℕ} [Fintype Ty] (T : Family6 Ty Inst k)
def Draws : Type := ∀ ty, (T.P ty).Chal
instance : Fintype T.Draws := inferInstanceAs (Fintype (∀ ty, (T.P ty).Chal))
instance : Nonempty T.Draws := inferInstanceAs (Nonempty (∀ ty, (T.P ty).Chal))
/-- The challenge of a type: the raw symbols are the multipliers of the polynomials of the word. -/
def draw (ty : Ty) (c : (Fin k → GF) × T.Draws) : (T.P ty).Chal :=
  ((Function.extend (T.word ty) c.1 (c.2 ty).1.1, (c.2 ty).1.2), (c.2 ty).2)
theorem draw_law (ty : Ty) (E) : (Law.uniform _).P (fun c => E (T.draw ty c)) = (Law.uniform _).P E :=
  patch_law (A := fun ty => (T.P ty).Chal) T.word ty (·.1.1) (fun c a => ((a, c.1.2), c.2)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) E
variable {Ms Wit : Type} (ty : Ty) (msg : Ms → (T.P ty).Msg) (col : Ms → (T.P ty).Col) (read : (T.P ty).Wit → Wit)
def iop : IOP Inst Ms Ms ((Fin k → GF) × T.Draws) Wit :=
  FlatLedger.pull ((T.P ty).iop (T.half ty)) msg col (T.draw ty) (fun _ => Law.uniform _) (fun _ => T.draw_law ty)
    (fun _ => read) (fun x w => ∃ y, (T.P ty).Rel x y ∧ read y = w) fun _ y h => ⟨y, h, rfl⟩
theorem few (c) : #((T.iop ty msg col read).pos c) ≤ (T.P ty).t := card_image_le.trans (by simp)
/-- Lemma 6: on a good transcript the symbol is the inner product of the raw symbols with the word, plus an offset. -/
theorem symbol (Y : GF[X] →ₗ[GF] GF) {x f e5 e4 e3 e2 e1} (g : Good ((T.iop ty msg col read).B x f) [e5, e4, e3, e2, e1])
    (p : (T.P ty).ε 5 < (Law.uniform _).P fun c => (T.iop ty msg col read).pos c ⊆ range (T.P ty).ℓ ∧
      (T.iop ty msg col read).V x [e5, e4, e3, e2, e1] c f) :
    (T.iop ty msg col read).Dec x [e5, e4, e3, e2, e1] (fun p => if p ∈ range (T.P ty).ℓ then some (f p) else none) =
      read ((T.P ty).wit ((T.P ty).star (col ∘ f))) ∧
    Y (msg e1.2).g = e1.1.1 ⬝ᵥ (fun j => (T.P ty).word Y (col ∘ f) (T.word ty j)) +
      (∑ i with i ∉ Set.range (T.word ty), (e1.1.2 ty).α i * (T.P ty).word Y (col ∘ f) i + (T.P ty).offset Y (col ∘ f)) := by
  obtain ⟨a, -, -, d⟩ := (T.P ty).symbol_CK (T.half ty) x (col ∘ f) _ _ _ _ _
    (FlatLedger.good_map (Prod.map (T.draw ty) msg) (T.draw ty) (fun _ => rfl) ((T.P ty).Bset x (col ∘ f)) [e5, e4, e3, e2, e1] g) _ Subset.rfl (p.trans_eq (T.draw_law ty fun ρ => (T.P ty).pos ρ ⊆ range (T.P ty).ℓ ∧
      (T.P ty).V x ([e5, e4, e3, e2, e1].map (Prod.map (T.draw ty) msg)) ρ (col ∘ f)))
  refine ⟨congrArg read (Eq.trans (congrArg _ (funext fun p => ?_)) a), ?_⟩
  · beta_reduce; split_ifs <;> rfl
  · refine (congrArg Y d).trans ?_
    rw [map_add, map_sum, add_comm, ← add_assoc, ← sum_filter_add_sum_filter_not univ (· ∈ Set.range (T.word ty))]
    refine congrArg₂ _ (congrArg₂ _ (Eq.symm (sum_bij (fun j _ => T.word ty j) (by simp) (by simp) (by simp) fun j _ => ?_))
      (sum_congr rfl fun i hi => ?_)) rfl <;> rw [map_smul, smul_eq_mul]
    · exact congrArg (· * _) ((T.word ty).injective.extend_apply _ _ _).symm
    · exact congrArg (· * _) (Function.extend_apply' _ _ _ (mem_filter.1 hi).2)
end Family6
/-- The types of wallet proof: any constraints of the base set's shape, the layout of the word, grinding bits and parsers.
The word has 112 k bits: for j < k, s < 7, u < 16 the row cell j s u is component u of polynomial word j, at the phase of place s. -/
structure Types6 (Ty Inst Ms Dg Lk : Type) (k : ℕ) where
  R : Ty → FlatLedger.PaymentProof.Rows Inst
  word : ∀ ty, Fin k ↪ (R ty).Ic
  place : Fin 7 → Option (Fin 8 × Fin 1664)
  cell : Ty → Fin k → Fin 7 → Fin 16 → Pt GK
  layout : ∀ ty j s u z, place s = some z → (R ty).lc (cell ty j s u) = some (word ty j, u, z.1)
  bits : ℕ → ℕ
  bits_le : ∀ i, bits i ≤ 32
  msg : ∀ ty, Ms → (R ty).par.Msg
  col : ∀ ty, Ms → (R ty).par.Col
  d0 : Dg
  lk0 : Lk
  m0 : Ms
  up : Ms → Dg
  top : Ms → Fin 65536 → Dg
  kid : Fin 65536 → ℕ → Ms → Dg
/-- The errors of the six rounds, the fourth for the largest third domain. -/
def eps6 : ℕ → ℝ
  | 0 => 2 ^ 16 / (2 ^ 112 - 1) + 8 / 2 ^ 128
  | 1 => 315 / (2 ^ 128 - 64)
  | 2 => 155 / (2 ^ 128 - 32)
  | 3 => 7850 / (2 ^ 128 - 1571)
  | 4 => 1663 / (2 ^ 128 - 2 ^ 64) + 1 / 2 ^ 128
  | _ => 111 / 100 / 2 ^ 94
namespace Types6
variable {Ty Inst Ms Dg Lk : Type} {k : ℕ} [Fintype Ty] [Fintype Lk] (T : Types6 Ty Inst Ms Dg Lk k) (Ex : Type) [Fintype Ex] [Nonempty Ex]
def fam : Family6 Ty Inst k := ⟨fun ty => (T.R ty).par, fun ty => (T.R ty).half,
  fun ty => (T.word ty).trans ((⟨.inl, Sum.inl_injective⟩ : _ ↪ (T.R ty).par.I).trans .some)⟩
def Rest : Type := T.fam.Draws × (Fin 32 → Bool) × Lk × Ex
instance : Fintype (T.Rest Ex) := inferInstanceAs (Fintype (T.fam.Draws × (Fin 32 → Bool) × Lk × Ex))
instance : Nonempty (T.Rest Ex) := ⟨(Classical.arbitrary _, fun _ => false, T.lk0, Classical.arbitrary _)⟩
def wallet : Wallet Ty Inst Ms Dg Lk (Vl GF k (T.Rest Ex)) Rows6 5 65536 128 where
  Col := Ms
  Chal := (Fin k → GF) × T.fam.Draws
  d0 := T.d0
  lk0 := T.lk0
  m0 := T.m0
  up := T.up
  top := T.top
  kid := T.kid
  col := id
  iop ty := T.fam.iop ty (T.msg ty) (T.col ty) id
  last _ := rfl
  len _ := (by norm_num : 128 * 512 ≤ 65536)
  few ty := T.fam.few ty _ _ _
  link v := v.2.2.2.1
  coin v := (v.1, v.2.1)
  ok i := univ.filter fun v => v.2.2 ∈ zero (Lk × Ex) (T.bits i)
  ok_ne i := ⟨(0, Classical.arbitrary _, _, T.lk0, Classical.arbitrary _), mem_filter.2 ⟨mem_univ _, zero_mem _ _⟩⟩
  law _ i E := zero_law (zero (Lk × Ex) (T.bits i)) E
theorem ok_zero (a c x y i) : (a, c, fun _ => false, x, y) ∈ (T.wallet Ex).ok i := mem_filter.2 ⟨mem_univ _, zero_mem _ _⟩
theorem ok_all {i} (h : T.bits i = 0) (v) : v ∈ (T.wallet Ex).ok i := mem_filter.2 ⟨mem_univ _, mem_zero0 h _⟩
theorem ok_raw (i a a' x) (h : (a, x) ∈ (T.wallet Ex).ok i) : (a', x) ∈ (T.wallet Ex).ok i := mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩
theorem errors (ty : Ty) : ∀ i ≤ 5, ((T.wallet Ex).iop ty).ε i ≤ eps6 i := fun i hi => by
  obtain ⟨a, b, c, -, e, f, g⟩ := (T.R ty).errors
  interval_cases i
  exacts [a.le, b.le, c.le, (T.R ty).error_third, e, f.trans_le g]
theorem density (i : ℕ) : dens (T.wallet Ex).ok i = 1 / 2 ^ T.bits i :=
  have : Nonempty Lk := ⟨T.lk0⟩
  (zero_dens (A := Fin k → GF) (D := T.fam.Draws) (zero (Lk × Ex) (T.bits i))).trans (zero_card _ (T.bits_le i))
def kb := Module.finBasisOfFinrankEq GB GF rkBF
theorem hel (ty u p) : (T.R ty).par.R.el (Equiv.refl (Fin 16 × Fin 8) (u, p)) = C ((T.R ty).e u) * ((T.R ty).pb p).map (algebraMap F2 GB) :=
  (T.R ty).rd_ex.choose_spec.2.1 (u, p)
/-- The symbol map. -/
def Y (ty : Ty) : GF[X] →ₗ[GF] GF := (T.R ty).par.Ypl (T.R ty).e (Equiv.refl _) _ (T.hel ty) kb T.place
/-- The bits of the word in the rows; as symbols; and back. -/
def wordBits (ty : Ty) (y : Rows6) (j : Fin k) (s : Fin 7) (u : Fin 16) : F2 := (T.place s).elim 0 fun z => y (T.cell ty j s u) z.2
def Om (ty : Ty) (y : Rows6) (j : Fin k) : GF := Par.bits (T.R ty).e kb (T.wordBits ty y j)
def unpack (ty : Ty) (Ω : Fin k → GF) (j : Fin k) : Fin 7 → Fin 16 → F2 := Par.coord (T.R ty).e kb (Ω j)
theorem unpack_Om (ty y) : T.unpack ty (T.Om ty y) = T.wordBits ty y := funext fun _ => Par.coord_bits _ _ _
variable {Pn Lab B : Type} (ty : Lab → Ty) (valid : Pn × Ms × Lab → Finset (Fin k → GF)) (brk : Pn × Ms × Lab → B → Rows6 → Ms × Ms)
def read : Word Pn Lab Ms Ms Rows6 B GF (T.Rest Ex) k 65536 where
  sym Z m := T.Y (ty Z) (T.msg (ty Z) m).g
  Om Z := T.Om (ty Z)
  Oms Z f j := (T.R (ty Z)).par.word (T.Y (ty Z)) (T.col _ ∘ (T.wallet Ex).cols f) (T.fam.word _ j)
  y0 Z f x := ∑ i with i ∉ Set.range (T.fam.word (ty Z)), (x.1 (ty Z)).α i * (T.R (ty Z)).par.word (T.Y (ty Z)) (T.col _ ∘ (T.wallet Ex).cols f) i +
    (T.R (ty Z)).par.offset (T.Y (ty Z)) (T.col _ ∘ (T.wallet Ex).cols f)
  valid := valid
  Brk := brk
variable {W X Y' St Oth Pl : Type} {N Γ lb : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y'] [DecidableEq Y']
  [Nonempty Y'] [Fintype St] [Fintype Lab] [Fintype Ms] [Fintype Dg] [Fintype Oth] [DecidableEq (Pnt St Dg Lk Oth 5)] {pl : X → Pl}
/-- (SY). -/
theorem sy (S : Compiled W pl Y' St Oth (T.wallet Ex) Lab N Γ lb) {valid brk} (e : S.O = T.read Ex S.ty valid brk) : S.data.SY := fun Z f m ρ g => by
  obtain ⟨a, b⟩ := (T.wallet Ex).premises g.1 fun i hi c => g.2 i (Nat.lt_succ_of_le hi) (mem_filter.2 ⟨mem_univ _, c⟩)
  obtain ⟨c, d⟩ := T.fam.symbol (S.ty Z) (T.msg _) (T.col _) id (T.Y (S.ty Z)) (x := S.inst Z (m 0))
    (f := (T.wallet Ex).cols f) (by exact a) (by exact b)
  show S.O.Om Z ((T.wallet Ex).dec (S.ty Z) (S.inst Z (m 0)) f m ρ) = S.O.Oms Z f ∧ S.O.sym Z (m 1) = (ρ 0).1 ⬝ᵥ S.O.Oms Z f + S.O.y0 Z f (ρ 0).2
  rw [e]
  refine ⟨funext fun j => ?_, d⟩
  refine (congrArg (T.Om _ · j) c).trans (Eq.symm ((T.R _).par.word_rows _ _ _ (T.hel _) kb T.place (.inl (T.word _ j)) (T.cell _ j)
    (fun s u z hz => ?_) _))
  exact congrArg (Option.map fun z : (T.R _).Ic × Fin 16 × Fin 8 => ((.inl z.1 : _ ⊕ Option (Fin 20)), z.2)) (T.layout _ j s u z hz)
end Types6
end LedgerJoin
