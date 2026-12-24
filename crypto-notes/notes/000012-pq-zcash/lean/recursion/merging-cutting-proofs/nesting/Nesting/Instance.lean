import Nesting.Meets
import Nesting.Complete
import Join.KeccakGates
import Join.ShapeFits
/-! The type "two nodes" and the small leaf on Keccak-p[1600, 12], at the parameters of Appendix A. -/
open Finset Classical Module
open Polynomial hiding funext
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
namespace TapeTheorems.Nesting
open NodeRounds CompiledLine LoggedLedger FlatLedger.Gate
variable {B K' K : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K'] [Algebra K' K]
  [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K]
/-- Some fixed injection, by counting. -/
@[irreducible] noncomputable def emb {α β : Type} [Finite α] [Finite β] (h : Nat.card α ≤ Nat.card β) : α ↪ β :=
  (Finite.equivFin α).toEmbedding.trans ((Fin.castLEEmb h).trans (Finite.equivFin β).symm.toEmbedding)
/-- Symbols fill n + 1 blocks of 68 from the start, and leave the last four places free. -/
noncomputable def lay {α : Type} [Finite α] (n : ℕ) (h : Nat.card α ≤ (n + 1) * 68 - 4) : α ↪ Fin (n + 1) × Fin 68 :=
  (emb (β := Fin ((n + 1) * 68 - 4)) (by simpa using h)).trans
    ((Fin.castLEEmb (Nat.sub_le _ _)).trans finProdFinEquiv.symm.toEmbedding)
variable (B K' K) in
/-- Bases of the fields with 2^16, 2^64 and 2^128 elements. -/
structure Tow where
  β : Basis (Fin 16) F2 B
  κ' : Basis (Fin 4) B K'
  κ : Basis (Fin 8) B K
namespace Tow
variable (T : Tow B K' K)
noncomputable def βK : Basis (Fin 16 × Fin 8) F2 K := T.β.smulTower T.κ
section
include T
theorem cB : Fintype.card B = 2 ^ 16 := by rw [Fintype.card_congr T.β.equivFun.toEquiv]; simp
theorem cK' : Fintype.card K' = 2 ^ 64 := by rw [Fintype.card_congr T.κ'.equivFun.toEquiv, Fintype.card_fun, T.cB]; simp
theorem cK : Fintype.card K = 2 ^ 128 := by rw [Fintype.card_congr T.κ.equivFun.toEquiv, Fintype.card_fun, T.cB]; simp
theorem rB : finrank F2 B = 16 := by rw [finrank_eq_card_basis T.β]; simp
theorem rK : finrank F2 K = 128 := by rw [finrank_eq_card_basis T.βK]; simp
end
/-- The state as 68 symbols and 4 packs: bit n of the state is bit n mod 16 of symbol n / 16. -/
noncomputable def sg0 : KS →+ NodeRounds.St B K (Fin 68) (Fin 4) := .mk'
  (fun s => (fun x => ∑ j : Fin 16, store s (16 * x + j) • T.β j,
    fun c => ∑ j : Fin 16 × Fin 8, store s (1088 + 128 * c + 16 * j.2 + j.1) • T.βK j))
  fun a b => by ext <;> simp [store, add_smul, sum_add_distrib]
noncomputable def sg : KS ≃+ NodeRounds.St B K (Fin 68) (Fin 4) := .ofBijective T.sg0 (by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨(injective_iff_map_eq_zero _).mpr fun s h => ?_, ?_⟩
  · have z : ∀ n < 1600, store s n = 0 := fun n hn => by
      by_cases c : n < 1088
      · have := Fintype.linearIndependent_iff.mp T.β.linearIndependent (fun j => store s (16 * (n / 16) + j)) (congrFun (congrArg Prod.fst h) ⟨n / 16, by omega⟩)
          ⟨n % 16, by omega⟩
        rwa [Nat.div_add_mod] at this
      · have := Fintype.linearIndependent_iff.mp T.βK.linearIndependent
          (fun j => store s (1088 + 128 * ((n - 1088) / 128) + 16 * j.2 + j.1))
          (congrFun (congrArg Prod.snd h) ⟨(n - 1088) / 128, by omega⟩) (⟨n % 16, by omega⟩, ⟨(n - 1088) % 128 / 16, by omega⟩)
        rwa [show 1088 + 128 * ((n - 1088) / 128) + 16 * ((n - 1088) % 128 / 16) + n % 16 = n by omega] at this
    funext ⟨y, w⟩ x
    have := y.val_lt; have := w.val_lt; have := x.val_lt
    have := z (64 * (5 * y.val + x.val) + w.val) (by omega)
    rwa [store, show (64 * (5 * y.val + x.val) + w.val) / 320 = y.val by omega, show (64 * (5 * y.val + x.val) + w.val) % 64 = w.val
      by omega, show (64 * (5 * y.val + x.val) + w.val) / 64 % 5 = x.val by omega, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at this
  · simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := B), Nat.card_eq_fintype_card (α := K),
      T.cB, T.cK, Nat.card_fin, ← pow_mul, ← pow_add])
/-- Entries 0 to 1,599 of a row are the state, 1,600 to 1,603 the round bits, and 1,620 the selector. -/
def row : (KI × ZMod 5) ⊕ Fin 4 ⊕ Unit ↪ Fin 1621 := ⟨fun
  | .inl z => ⟨64 * (5 * z.1.1.val + z.2.val) + z.1.2.val, by
      have := z.1.1.val_lt; have := z.1.2.val_lt; have := z.2.val_lt; omega⟩
  | .inr (.inl o) => ⟨1600 + o, by omega⟩
  | .inr (.inr _) => 1620, by
  rintro (⟨⟨a, b⟩, c⟩ | a | a) (⟨⟨d, e⟩, f⟩ | d | d) h <;> have h := congrArg Fin.val h <;> simp only [Fin.coe_ofNat_eq_mod] at h
  · have := a.val_lt; have := b.val_lt; have := c.val_lt; have := d.val_lt; have := e.val_lt; have := f.val_lt
    rw [ZMod.val_injective _ (show a.val = d.val by omega), ZMod.val_injective _ (show b.val = e.val by omega),
      ZMod.val_injective _ (show c.val = f.val by omega)]
  iterate 2 have := a.val_lt; have := b.val_lt; have := c.val_lt; omega
  · have := d.val_lt; have := e.val_lt; have := f.val_lt; omega
  · rw [Fin.ext (show a.val = d.val by omega)]
  · omega
  · have := d.val_lt; have := e.val_lt; have := f.val_lt; omega
  · omega
  · rfl⟩
noncomputable def P : Kec B K KI (Fin 68) (Fin 4) 1621 := keccak row T.sg
theorem perm_eq (s) : T.P.p (T.sg s) = T.sg (perm 3 s) := keccak_p _ _ s
/-- The halves of a block are its symbols 0 to 31 and 32 to 63. -/
def two : Bool × Fin 4 × Fin 8 ↪ Fin 68 := ((finTwoEquiv.symm.prodCongr finProdFinEquiv).trans finProdFinEquiv).toEmbedding.trans
  (Fin.castLEEmb (by norm_num))
abbrev Gi := Option (Bool × (Fin 68 ⊕ Fin 4)) ⊕ Fin 46 ⊕ Fin 4 ⊕ Unit
/-- The 196 gates: 1, Bk and Fw; products; the selector times the sum of the halves; 0. -/
noncomputable def gt : Gi → MvPolynomial (Fin 1621) K
  | .inl g => T.P.gate g
  | .inr (.inl i) => .X ⟨i, by omega⟩ * .X ⟨64 + i, by omega⟩
  | .inr (.inr (.inl h)) => .X 1620 * ∑ x, .C (hw T.κ two h x) * T.P.gate (some (false, .inl x))
  | .inr (.inr (.inr _)) => 0
@[irreducible] noncomputable def eg : Gi ≃ Fin 196 := Fintype.equivFinOfCardEq (by simp)
theorem back_deg {ι Rt Cp : Type} [Fintype ι] [Fintype Rt] [Fintype Cp] {k} (P : Kec B K ι Rt Cp k) : Deg 3 (P.side false) :=
  have s : Deg 1 (P.sta (MvPolynomial.X : _ → MvPolynomial _ F2)) := fun _ _ => by simp [Kec.sta]
  Deg.mat _ s.chiInv
theorem gt_deg (g) : (T.gt g).totalDegree ≤ 4 := by
  rcases g with g | i | h | _
  · exact T.P.gate_deg g
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; norm_num)
  · have d := back_deg T.P
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (MvPolynomial.totalDegree_X _).le
      (MvPolynomial.totalDegree_finsetSum_le (d := 3) fun x _ => (MvPolynomial.totalDegree_mul _ _).trans ?_))
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((sup_mono (MvPolynomial.support_map_subset _ _)).trans (d _ _))
  · simp [gt]
noncomputable def pts (n : ℕ) (h : n ≤ 2 ^ 128 := by norm_num) : Fin n ↪ K :=
  emb (by rwa [Nat.card_fin, Nat.card_eq_fintype_card, T.cK])
noncomputable def a2 : (Fin 24 × Fin 4) ⊕ Fin 6 ↪ Fin 102 := emb (by simp)
noncomputable def t2 : Fin 24 × Fin 13 ↪ Fin (311 + 1) := emb (by simp)
def nd : (KI × ZMod 5) ⊕ Unit ↪ Fin 1621 := ((Function.Embedding.refl _).sumMap .inr).trans row
noncomputable def pos : (KI × ZMod 5) ⊕ Unit ↪ Fin 13 × Fin 16 × Fin 8 := emb (by simp)
noncomputable def dom : Fin 32 × Fin 640 ↪ B := emb (by rw [Nat.card_eq_fintype_card (α := B), T.cB]; simp)
noncomputable def eD : Fin 32 × Fin 640 ≃ (univ.map T.dom : Finset B) :=
  .ofBijective (fun z => ⟨T.dom z, mem_map_of_mem _ (mem_univ z)⟩) ⟨fun _ _ e => T.dom.injective (congrArg Subtype.val e),
    fun ⟨_, h⟩ => by obtain ⟨z, -, rfl⟩ := mem_map.mp h; exact ⟨z, rfl⟩⟩
abbrev I := Fin 25 × Fin 32
abbrev E := Fin 3 → Fin 128
abbrev Co (K : Type) := (Fin 2 → Fin (63 + 1) → Fin 102 → I × Fin 16 → K) × (Fin 2 → E → Fin (63 + 1) → Fin 102 → Fin 1621 → K)
/-- Rows of 1,621 entries, a grid of 64 × 102, words of 64 × 312, 20,480 columns of 800 symbols in 32 strata. -/
noncomputable abbrev S (p : Co K) : NodeRounds.Sys F2 B K (Fin 16) I (Fin (63 + 1)) (Fin 102) (Fin (311 + 1)) E (Fin 3 × Fin 128) (Fin 32) where
  k := 1621
  m := 196
  d := 4
  r := 135
  Θ := 2025
  cb := 2
  w := 127
  β := T.β
  βs := T.β.traceDual
  tr := Algebra.trace F2 B
  gate j := T.gt (eg.symm j)
  p1 := T.pts _
  p2 := T.pts _
  co := p.1
  U := p.2
  pk _ := packs T.βK (fun j => a2 (.inl (j, 0))) t2 nd pos
  mon e := ∑ i, Finsupp.single (i, e i) 1
  Dom := univ.map T.dom
  Th := (univ.image (algebraMap K' K))ᶜ
  bin θ γ := Classical.epsilon fun q => q.natDegree ≤ 127 ∧ aeval θ q = γ
  St q := univ.map ((Function.Embedding.sectR q _).trans T.eD.toEmbedding)
theorem th_card (p) : #(T.S p).Th = 2 ^ 128 - 2 ^ 64 := by
  rw [card_compl, card_image_of_injective _ (algebraMap K' K).injective, card_univ, T.cK, T.cK']
theorem ok (p) : (T.S p).OK where
  dual j j' := by convert NodeRounds.dual_exists T.β j j' using 1; congr!
  k1 := by norm_num
  d1 := by norm_num
  deg _ := T.gt_deg _
  i1 := (T.pts _).injective
  i2 := (T.pts _).injective
  two := by simp
  mon_inj a b e := funext fun i => by
    have := DFunLike.congr_fun e (i, a i)
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, ite_and] at this
    exact this.symm
  mon_deg e := by simp [Fin.sum_univ_three, Finsupp.sum_add_index']
  Th_ne := card_pos.mp (by rw [T.th_card]; norm_num)
  bin θ h γ := Classical.epsilon_spec (p := fun q : F2[X] => q.natDegree ≤ 127 ∧ aeval θ q = γ)
    (bin_exists T.rK T.cK' (algebraMap K' K) (by simpa using h) γ)
  disj q q' n := disjoint_left.mpr fun x a b => by
    obtain ⟨u, -, rfl⟩ := mem_map.mp a
    obtain ⟨v, -, e⟩ := mem_map.mp b
    exact n (congrArg Prod.fst (T.eD.injective e)).symm
  Θ := by norm_num
/-- The last eight bytes of a padded string: the tag t, six zeros and 0x80, as TurboSHAKE pads. -/
noncomputable def pad (t : ℕ) (r : Fin 68) : B :=
  if r = 64 then ∑ j : Fin 16, if t.testBit j then T.β j else 0 else if r = 67 then T.β 15 else 0
/-- One less than the 21, 104, 90, 120, 474 and 28 calls for the messages. -/
def nb : ℕ → ℕ | 0 => 20 | 1 => 103 | 2 => 89 | 3 => 119 | 4 => 473 | 5 => 27 | _ => 0
noncomputable def pl (p) : ∀ i, Dm (T.S p) (Fin 4 × Fin 8) (Fin 8) (Fin 4) 39 i ↪ Fin (nb i + 1) × Fin 68
  | 0 => lay (α := Option (Fin 40) × Fin 4 × Fin 8) 20 (by simp)
  | 1 => lay (α := Fin 1756 × Fin 4) 103 (by simp)
  | 2 => lay (α := Fin 2 × (Fin ((4 + 1) * (Fintype.card (Fin (63 + 1)) - 1) + 1) ⊕ Fin (Fintype.card (Fin (63 + 1)) - 1 + 1)) × Fin 8)
      89 (by simp)
  | 3 => lay (α := Fin 2 × Fin ((4 + 1) * (Fintype.card (Fin 102) - 1) + 1) × Fin 8) 119 (by simp)
  | 4 => lay (α := Fin 2 × (Fin 391 ⊕ Fin 1621) × Fin 8) 473 (by simp)
  | 5 => lay (α := Fin 1748) 27 (by simp)
  | _ + 6 => .ofIsEmpty (α := Empty)
/-- 64-byte hashes, 62-byte digests, 40 subroots, paths of 9 steps, columns of 12 calls, 14 steps for anchors and 32 in the leaf. -/
noncomputable abbrev F (p : Co K) : Fmt K' (T.S p) where
  Rt := Fin 68
  Cp := Fin 4
  H := Fin 4
  G := Fin 8
  G' := Fin 4
  p := T.P.p
  κ := T.κ
  κ' := T.κ'
  two := two
  oi j := two (false, j)
  jl := (3, 7)
  one := T.β 0
  nr := 39
  dp := 9
  da := 13
  dl := 31
  nc := 11
  nb := nb
  pl := T.pl p
  cm i z := if z.1 = Fin.last _ then T.pad (i + 1) z.2 else 0
  pc := lay 11 (by simp)
  cc z := if z.1 = Fin.last _ then T.pad 7 z.2 else 0
  tg t := T.pad (8 + t)
  ix := T.eD.symm.toEmbedding.trans (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding)
  ix_lt x := (finProdFinEquiv (T.eD.symm x)).2
  lf := emb (by simp)
  c0 := 0
  st_ne _ := univ_nonempty.map
  th_ne := (T.ok p).Th_ne
/-- Check takes 1,509 calls, and the predicate 16. -/
theorem calls (p) : Nat.card (T.F p).Ca = 1509 + 16 := by
  simp [Fmt.Ca, Fin.sum_univ_six, nb]
/-- The hash is the sponge on Keccak-p[1600, 12] with a rate of 136 bytes, and its value is the first 64 bytes of the state. -/
theorem sponge (p) (l) (j : Fin 4 × Fin 8) : (T.F p).h l j = ∑ i : Fin 16,
    store (l.foldl (fun s b => perm 3 (T.sg.symm (b, 0) + s)) 0) (16 * (8 * j.1 + j.2) + i) • T.β i := by
  have : ∀ s, absorb T.P.p (T.sg s) l = T.sg (l.foldl (fun s b => perm 3 (T.sg.symm (b, 0) + s)) s) := by
    induction l with
    | nil => exact fun _ => rfl
    | cons b l ih => exact fun s => by rw [List.foldl_cons, ← ih, ← T.perm_eq, map_add, T.sg.apply_symm_apply, absorb, absorb, List.foldl_cons]
  have := congrFun (congrArg Prod.fst (this 0)) (two (false, j))
  rw [map_zero] at this
  rw [← show ((two (false, j) : Fin 68) : ℕ) = 8 * j.1 + j.2 from show (j.2 + 8 * j.1 + 32 * 0 : ℕ) = _ by omega]
  generalize l.foldl _ _ = s at this ⊢
  exact this.trans (by simp only [sg, AddEquiv.ofBijective_apply, sg0, AddMonoidHom.mk'_apply])
noncomputable def holds (p : Co K) : Holds (T.S p) T.P.p (hw T.κ two) (Fin 4) ((Fin 4 × Fin 4) ⊕ Fin 3 × (Fin 68 ⊕ Fin 4)) :=
  have hg : ∀ x, (T.S p).gate (eg (.inl x)) = T.P.gate x := fun x => congrArg T.gt (eg.symm_apply_apply _)
  let h := Kec.holds (S := T.S p) T.P (fun x => eg (.inl x)) hg
  { h with
    gd := fun a => eg (.inr (.inr (.inl a)))
    sound := fun w e => ⟨(h.sound w e).1, fun a => by
      have := fun x => hg _ ▸ ((h.sound w e).1 (.inl x)).1
      show MvPolynomial.eval _ (T.gt (eg.symm (eg _))) = _
      rw [eg.symm_apply_apply, gt, map_mul, map_sum, MvPolynomial.eval_X]
      refine congrArg₂ _ rfl (sum_congr rfl fun x _ => ?_)
      rw [map_mul, MvPolynomial.eval_C]; exact congrArg _ (this x)⟩ }
theorem inp_nd (p) (w w' : Fin 1621 → F2) (e : ∀ x, w (nd x) = w' (nd x)) : (T.holds p).inp w = (T.holds p).inp w' := by
  show (T.P.sg (In T.P.L.toEquiv (T.P.sta w)), w (nd (.inr ()))) = (T.P.sg (In T.P.L.toEquiv (T.P.sta w')), w' (nd (.inr ())))
  rw [e, show T.P.sta w = T.P.sta w' from funext fun a => funext fun b => e (.inl (a, b))]
attribute [local irreducible] packs
noncomputable def rows : Fin 2 × Fin 6400 ↪ I × Fin 16 := emb (by simp)
theorem cTc (p) : Nat.card (T.F p).Tc ≤ 120000 := by
  have s : ∀ {α : Type} [Finite α] (q : α → Prop), Nat.card {a // q a} ≤ Nat.card α := fun q => Finite.card_subtype_le q
  have a : Nat.card (Σ i : Fin 6, {z // z ∉ Set.range ((T.F p).pl i)}) ≤ 837 * 68 :=
    (Nat.card_le_card_of_injective (β := Σ i : Fin 6, Fin (nb i + 1) × Fin 68) _
      (Function.Injective.sigma_map Function.injective_id fun _ => Subtype.val_injective)).trans (by simp [Fin.sum_univ_six, nb])
  have b := s fun z => z ∉ Set.range (T.F p).pc
  have c := s fun z => z ∉ Set.range (T.F p).two
  have d := s fun z => z ≠ (T.F p).jl
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin] at a b c d ⊢
  omega
noncomputable def L (p : Co K) (c : Fin 2) : Fits (T.F p).Ca Unit (Fin 2) (T.F p).Cn (T.holds p) c (Fin 16 × Fin 8) (Fin 2) :=
  fits T.βK t2 pos (T.holds p) c a2 nd
    (T.inp_nd p)
    (congrArg (fun r => packs T.βK (fun j => a2 (.inl (j, r))) t2 nd pos) (rfl : (0 : Fin 4) = (T.holds p).r0))
    (emb (by rw [T.calls]; simp)) (emb (by simp))
    ((emb (β := Fin 6400) (by simp only [Nat.card_sum, Nat.card_prod, T.calls]; simp)).trans ((Function.Embedding.sectR c _).trans rows))
    (emb (by simp [T.rB])) (emb (by
      have a := T.cTc p
      have c := Finite.card_subtype_le fun z => z ∉ Set.range (T.F p).two
      simp only [Nat.card_sum, Nat.card_prod, T.calls, Nat.card_fin, T.rB, Nat.card_fun, Nat.card_unique, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool] at a c ⊢
      omega))
/-- The layout: cells and fixed weights. -/
noncomputable def lo : Co K := (fun c => (T.L 0 c).co, fun c => (T.L 0 c).U (T.F 0).sh)
/-- The node fits in itself. -/
noncomputable def kit : Kit (T.S T.lo) (T.F T.lo) where
  Rr := _
  Ep := _
  JK := _
  Sp := _
  h := T.holds _
  L := T.L _
  ok := T.ok _
  r1 := by norm_num
  tr := rfl
  co _ := rfl
  U _ := rfl
  apart c c' x x' e := congrArg Prod.fst (rows.injective e)
end Tow
/-- Such towers exist. -/
theorem tow_exists : ∃ (B K' K : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K)
    (_ : Algebra B K) (_ : Algebra B K') (_ : Algebra K' K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K),
    IsScalarTower B K' K ∧ IsScalarTower F2 B K ∧ Nonempty (Tow B K' K) := by
  let B := GaloisField 2 16
  let K' := FiniteField.Extension B 2 4
  have : CharP K' 2 := charP_of_injective_algebraMap (algebraMap B K').injective 2
  let K := FiniteField.Extension K' 2 2
  let a : Algebra B K := ((algebraMap K' K).comp (algebraMap B K')).toAlgebra
  have t : IsScalarTower B K' K := .of_algebraMap_eq fun _ => rfl
  have u : IsScalarTower F2 B K := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have r : finrank B K' = 4 := FiniteField.finrank_extension B 2 4
  exact ⟨B, K', K, _, _, _, _, _, a, _, _, .ofFinite _, .ofFinite _, .ofFinite _, t, u, ⟨⟨finBasisOfFinrankEq F2 B
    (GaloisField.finrank 2 (by norm_num)), finBasisOfFinrankEq B K' r, finBasisOfFinrankEq B K (by
      rw [← finrank_mul_finrank B K' K, r, FiniteField.finrank_extension K' 2 2])⟩⟩⟩
end TapeTheorems.Nesting
