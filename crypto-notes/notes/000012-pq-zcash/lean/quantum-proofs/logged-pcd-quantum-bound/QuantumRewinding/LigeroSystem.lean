import QuantumRewinding.ThreeRoundFormat
import QuantumRewinding.ForwardingChain
/-! A system in the form of Definition 1 all of whose types are three-round Ligero. -/
open Finset Polynomial
noncomputable section
namespace QuantumRewinding
open Classical Sig

/-- The sets of S₀, with three rounds.  nv₀ lists the challenges and nv_c is the constant term; a witness is the wires. -/
abbrev Sig.lig (S₀ : Sig) (Lin Trp : Type) [Fintype Lin] [Fintype Trp] [Inhabited S₀.Pos] (k0 k1 k2 : ℕ) : Sig := { S₀ with
  Nv := (S₀.K × (Fin S₀.k → S₀.K) × (Lin ⊕ Trp × Fin k0 → S₀.K) × (Fin k2 → S₀.Pos)) × S₀.K
  fNv := inferInstance
  iNv := ⟨((0, 0, 0, default), 0)⟩
  Wit := Fin k1 → Fin k0 → S₀.K
  r := 3 }
theorem unif_parts (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] : Unif (fun v : X × Y × Z => v.1) ∧
    Unif (fun v : X × Y × Z => v.2.1) ∧ Unif fun v : X × Y × Z => v.2.2 := by
  refine ⟨fun T => ?_, fun T => ?_, fun T => ?_⟩
  · rw [show (univ.filter fun v : X × Y × Z => v.1 ∈ T) = T ×ˢ univ by ext; simp]; simp [Fintype.card_prod]; ring
  · rw [show (univ.filter fun v : X × Y × Z => v.2.1 ∈ T) = univ ×ˢ T ×ˢ univ by
      ext; simp only [mem_filter, mem_product, mem_univ, true_and, and_true]]; simp only [card_product, card_univ, Fintype.card_prod]; ring
  · rw [show (univ.filter fun v : X × Y × Z => v.2.2 ∈ T) = univ ×ˢ univ ×ˢ T by
      ext; simp only [mem_filter, mem_product, mem_univ, true_and]]; simp only [card_product, card_univ, Fintype.card_prod]; ring
namespace LigT
variable {S₀ : Sig} {Lin Trp : Type} [Fintype Lin] [Fintype Trp] [Inhabited S₀.Pos] {k0 k1 k2 : ℕ}
  (T : S₀.Ty → LigT (S₀.lig Lin Trp k0 k1 k2) Lin Trp k0 k1 k2) (D : RoundNodeSpec (S₀.lig Lin Trp k0 k1 k2))
  (cR : S₀.Ty → S₀.Slot → (S₀.lig Lin Trp k0 k1 k2).Cont → Lin → S₀.K) (cP : S₀.Ty → S₀.Slot → S₀.Port → Lin → S₀.K)
/-- The word among the wires W of slot c. -/
def word (τ : S₀.Ty) (c : S₀.Slot) (W : Fin k1 → Fin k0 → S₀.K) (n : Fin S₀.k) : S₀.K :=
  W (((T τ).L c).loc n).1 (((T τ).L c).loc n).2
/-- Kinds, slots, grinding, hashes, trees, ports, symbols, slices, the relation and paths are those of D; the rest is Ligero's. -/
abbrev core : RoundNodeSpec (S₀.lig Lin Trp k0 k1 k2) := { D with
  rounds _ := 3
  io _ := 1
  eps _ := eps (S₀.lig Lin Trp k0 k1 k2) k0 k1 k2
  pos nv := univ.image nv.1.2.2.2
  Nat0 z ch := (((T z.1.1).π1 (ch.getD 0 (0, default)).2.2, (ch.getD 1 (0, default)).1,
    (T z.1.1).π2 (ch.getD 1 (0, default)).2.2, (T z.1.1).π3 (ch.getD 2 (0, default)).2.2), 0)
  Natc c z R ch := ((0, 0, 0, default), ∑ j, (T z.1.1).π2 (ch.getD 1 (0, default)).2.2 (.inl j) * cR z.1.1 c R j)
  Dn ρ m f := let t := T ρ.1.1.1; let m2 := t.m2 (m.getD 1 default); let m3 := m.getD 2 default
    ∀ c ∈ D.slots ρ.1.1.1, m2.degree < k0 ∧ (t.g c m3).degree < (3 * k0 : ℕ) ∧ (t.g' c m3).degree < (3 * k0 : ℕ) ∧
      ∑ s, (t.g c m3).eval ((t.L c).σ s)
        = (ρ.2.2 c).2 + ∑ j, ρ.2.1.1.2.2.1 (.inl j) * cP ρ.1.1.1 c (D.ports (m.getD 0 default)) j ∧
      ∑ s, (t.g' c m3).eval ((t.L c).σ s) = D.y ρ.1.1.1 (last (trunc ρ.1 2)).2 c ∧
      ∀ j, ∃ col, f (ρ.2.1.1.2.2.2 j) = some col ∧ (t.L c).fit (fun _ => t.col col) ρ.2.1.1.1 m2 ρ.2.1.1.2.1
        ρ.2.1.1.2.2.1 (t.g c m3) (t.g' c m3) (ρ.2.1.1.2.2.2 j)
  B p := univ.filter fun v => v.2.2 ∈ (T p.2.2.2.1.1.1).bad p p.2.2.2.1.2.1
  Ext p := (T p.2.2.2.1.1.1).W p
  Om p := word T p.2.2.2.1.1.1 p.1 ((T p.2.2.2.1.1.1).W p) }
/-- A word is valid if its slices pass Check; Acc is (A1) to (A5) and the acceptance predicate of D. -/
abbrev spec : RoundNodeSpec (S₀.lig Lin Trp k0 k1 k2) := { core T D cR cP with
  valid := fun z _ R => univ.filter fun Ω => ∀ R' n ρ, R = .inr R' → R' n = some ρ → (core T D cR cP).Check ρ (D.slice z.1.1 n Ω)
  acc := fun b => (core T D cR cP).verify b ∧ D.acc b }
/-- Uniform challenges; constant terms that are a part cR for the content plus a part cP for the ports; and the
property of the circuits: wires that meet the constraints are a witness in a leaf, and hold slices that pass Check in a node. -/
structure Ok : Prop where
  card : 4 ≤ Fintype.card S₀.K
  depth : ∀ τ, D.depth τ ≤ S₀.lb
  dep : ∀ a, D.dep a ≤ S₀.d
  unif : ∀ τ, Unif (T τ).π1 ∧ Unif (T τ).π2 ∧ Unif (T τ).π3
  cst : ∀ τ c R m, ((T τ).L c).cst (R, m) = cR τ c R + cP τ c (D.ports m)
  leaf : ∀ τ c x m W, ¬ D.node τ → c ∈ D.slots τ → ((T τ).L c).res (.inl x, m) W = 0 → D.Rel x (D.ports m) W
  circuit : ∀ τ c R m W n ρ, D.node τ → ((T τ).L c).res (.inr R, m) W = 0 → R n = some ρ →
    (core T D cR cP).Check ρ (D.slice τ n (word T τ c W))
variable {T D cR cP} (o : Ok T D cR cP)
include o
theorem Ok.is (τ : S₀.Ty) : (T τ).Is (spec T D cR cP) τ where
  u1 := (o.unif τ).1
  u2 := (o.unif τ).2.1
  u3 := (o.unif τ).2.2
  r := ⟨rfl, le_rfl⟩
  B p e := by subst e; rfl
  tests c R f z nv m ch e dn fit := by
    subst e
    obtain ⟨n0, nc⟩ := nv
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := dn.2 c fit.1
    obtain rfl : n0 = (((T z.1.1).π1 (ch 0).2.2, (ch 1).1, (T z.1.1).π2 (ch 1).2.2, (T z.1.1).π3 (ch 2).2.2), 0) := fit.2.2.2.1
    refine ⟨a1, a2, a3, a4.trans ((congrArg (·.2 + _) fit.2.2.2.2).trans ?_), a5, fun j => ?_⟩
    · simp only [Lig.nv, o.cst _ c R (m 0), Pi.add_apply, mul_add, sum_add_distrib]; rfl
    · obtain ⟨col, e, k⟩ := a6 j
      obtain rfl := Option.some.inj ((if_pos (mem_image_of_mem _ (mem_univ j))).symm.trans e)
      exact k
theorem Ok.hyp : (spec T D cR cP).Hyp where
  card := o.card
  rounds _ := ⟨by norm_num, le_rfl⟩
  depth := o.depth
  io _ _ := by norm_num
  dens p := (o.is _).dens p rfl
  L c x f z m ch n g := by
    have k := ((o.is _).good rfl g).1
    obtain ⟨nv, dn, fit⟩ := g.2
    have e : z = trunc z 2 := dn.1.1
    refine o.leaf _ c x (m 0) _ n fit.1 ?_
    rw [e]; exact k
  valid z c R Ω n ρ v e := (mem_filter.1 v).2 R n ρ rfl e
  N c R f z m ch n g := by
    have k := (o.is _).good rfl g
    refine ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, k.2⟩
    rintro R' i ρ rfl e
    exact o.circuit _ c R' _ _ i ρ n k.1 e
  dep := o.dep
  APath _ a := a.1.1
  AName _ a := a.1.2.1
  AFit _ a := a.1.2.2.1
  ACheck _ a := a.1.2.2.2.1
  ADistinct _ a := a.1.2.2.2.2
end LigT

section leaf
variable (K X D A Lin Trp : Type) [Field K] [Fintype K] [CharP K 2] [Fintype X] [Fintype D] [Inhabited D] [Fintype A]
  [Fintype Lin] [Fintype Trp] (k0 k1 k2 : ℕ)
/-- One type at depth 0.  A string is a pair of digests, a column, or the coefficients of two polynomials. -/
abbrev ligSig : Sig :=
  { Ty := Unit, Slot := Unit, Dig := D, Cl := Unit, Nv := Unit, Pos := Fin (8 * (k0 + 1)), Stmt := X, Port := Unit, Wit := Unit,
    Str := D × D ⊕ (Fin k1 → K) ⊕ (Fin (3 * (k0 + 1)) → K) × (Fin (3 * (k0 + 1)) → K), A := A, K := K,
    Rs := K × (Lin ⊕ Trp × Fin (k0 + 1) → K) × (Fin k2 → Fin (8 * (k0 + 1))), k := 0, r := 3, d := 0, L := 0, lb := k0 + 4,
    bm := 0, iStr := ⟨.inl default⟩, iRs := ⟨(0, 0, default)⟩ }
variable {K X D A Lin Trp k0 k1} (h : 8 * (k0 + 1) ≤ Fintype.card K) (a : Lin → Fin k1 → Fin (k0 + 1) → K)
  (c : X → Lin → K) (t : Trp → Fin k1 × Fin k1 × Fin k1)
def poly {n : ℕ} (v : Fin n → K) : K[X] := ∑ i, C (v i) * Polynomial.X ^ (i : ℕ)
def ligLeaf : LigT ((ligSig K X D A Lin Trp k0 k1 k2).lig Lin Trp (k0 + 1) k1 k2) Lin Trp (k0 + 1) k1 k2 :=
  let θ : Fin (8 * (k0 + 1)) ↪ K := (Function.Embedding.nonempty_of_card_le (by simpa using h)).some
  { L _ := { σ i := θ (i.castLE (by omega)), θ := θ, σi := θ.injective.comp (Fin.castLE_injective (by omega)), θi := θ.injective,
             card := Fintype.card_fin _, k0pos := k0.succ_pos, A := a, cst R := R.1.elim c 0, trp := t, loc := nofun }
    col m := m.elim 0 (Sum.elim id 0)
    m2 m := m.elim 0 (Sum.elim 0 fun v => poly v.1)
    g _ m := m.elim 0 (Sum.elim 0 fun v => poly v.1)
    g' _ m := m.elim 0 (Sum.elim 0 fun v => poly v.2)
    π1 v := v.1
    π2 v := v.2.1
    π3 v := v.2.2 }
theorem ligLeaf_ok (P : RoundNodeSpec ((ligSig K X D A Lin Trp k0 k1 k2).lig Lin Trp (k0 + 1) k1 k2)) (leaf : ∀ τ, ¬ P.node τ)
    (depth : ∀ τ, P.depth τ ≤ k0 + 4) (dep : ∀ a, P.dep a = 0)
    (rel : ∀ x W, (∀ j, ∑ i, ∑ s, a j i s * W i s = c x j) → (∀ u s, W (t u).1 s * W (t u).2.1 s = W (t u).2.2 s) →
      P.Rel x () W) :
    LigT.Ok (fun _ => ligLeaf k2 h a c t) P (fun _ _ R => R.elim c 0) 0 :=
  ⟨le_trans (by omega) h, depth, fun a => (dep a).le, fun _ => unif_parts _ _ _, fun _ _ _ _ => (add_zero _).symm,
    fun _ _ x _ W _ _ e => rel x W (fun j => sub_eq_zero.1 (congrFun e (.inl j))) fun u s => sub_eq_zero.1 (congrFun e (.inr (u, s))),
    fun τ _ _ _ _ _ _ n => absurd n (leaf τ)⟩
theorem poly_coeff {n : ℕ} {p : K[X]} (h : p.degree < n) : poly (fun i : Fin n => p.coeff i) = p := by
  ext j
  simp only [poly, finset_sum_coeff, coeff_C_mul_X_pow]
  by_cases c : j < n
  · rw [sum_eq_single ⟨j, c⟩ (fun i _ ne => if_neg fun e => ne (Fin.ext e.symm)) (by simp), if_pos rfl]
  · rw [coeff_eq_zero_of_degree_lt (h.trans_le (by exact_mod_cast not_lt.1 c))]
    exact sum_eq_zero fun i _ => if_neg (by omega)
/-- Column p of the encoding of the wires W. -/
def ligCol (W : Fin k1 → Fin (k0 + 1) → K) (p : Fin (8 * (k0 + 1))) (i : Fin k1) : K :=
  let L := (ligLeaf (D := D) (A := A) k2 h a c t).L (); (L.ip (W i)).eval (L.θ p)
theorem ligLeaf_complete (P : RoundNodeSpec ((ligSig K X D A Lin Trp k0 k1 k2).lig Lin Trp (k0 + 1) k1 k2)) (leaf : ¬ P.node ())
    (sl : () ∈ P.slots ()) (y : P.y () () () = 0) {x W} (lin : ∀ j, ∑ i, ∑ s, a j i s * W i s = c x j)
    (mul : ∀ u s, W (t u).1 s * W (t u).2.1 s = W (t u).2.2 s) (β) (dp : β.2.1 = P.depth ())
    (tree : ∀ p, ∀ l < P.depth (), P.htr (link β p (l + 1)) = P.sel () p (l + 1) (link β p l))
    (col : ∀ p, link β p (k0 + 4) = .inr (.inl (ligCol (D := D) (A := A) k2 h a c t W p))) (nm) (G : Sig.Pt _ → Sig.Val _) :
    let Q := LigT.core (fun _ => ligLeaf k2 h a c t) P (fun _ _ R => R.elim c 0) 0
    ∃ ρ β', ρ.1.1.2 = nm ∧ (β'.2 = β.2 ∧ msg β' 0 = msg β 0) ∧ Q.fits ρ () (.inl x) (fun i => G (trunc ρ.1 i)) ∧ Q.Check ρ β' := by
  intro Q
  let pt : (ℕ → _) → ((ligSig K X D A Lin Trp k0 k1 k2).lig Lin Trp (k0 + 1) k1 k2).Pt := fun m =>
    trunc (((), nm), 0, fun j => some (P.hdg (m j), ())) 2
  have loc : ∀ m m' i, (∀ j ≤ i, m j = m' j) → trunc (pt m) i = trunc (pt m') i := fun m m' i e =>
    Prod.ext rfl (Prod.ext rfl (funext fun j => by
      simp only [pt, trunc]; split_ifs with u <;> first | rfl | rw [e _ u]))
  obtain ⟨m, dm, k⟩ := ((ligLeaf (D := D) (A := A) k2 h a c t).L ()).complete (D := (.inl x, msg β 0)) (w := W)
    (funext fun j => j.rec (fun j => sub_eq_zero.2 (lin j)) fun u => sub_eq_zero.2 (mul u.1 u.2))
    (G (trunc (pt fun _ => msg β 0) 0)).2.2.1
  let M : K[X] → K[X] → ℕ → (ligSig K X D A Lin Trp k0 k1 k2).Str := fun g g' i => match i with
    | 0 => msg β 0
    | 1 => .inr (.inr (fun j => m.coeff j, 0))
    | _ => .inr (.inr (fun j => g.coeff j, fun j => g'.coeff j))
  obtain ⟨g, g', dg, dg', s1, s2, ft⟩ := k (G (trunc (pt (M 0 0)) 1)).1 (G (trunc (pt (M 0 0)) 1)).2.2.2.1
  have e0 : trunc (pt (M g g')) 0 = trunc (pt fun _ => msg β 0) 0 := loc (M g g') (fun _ => msg β 0) 0 fun j hj => by interval_cases j; rfl
  have e1 : trunc (pt (M g g')) 1 = trunc (pt (M 0 0)) 1 := loc (M g g') (M 0 0) 1 fun j hj => by interval_cases j <;> rfl
  have lk : ∀ p l, link ((fun i => M g g' i, β.2) : ((ligSig K X D A Lin Trp k0 k1 k2).lig Lin Trp (k0 + 1) k1 k2).Body) p l
      = link β p l := fun _ _ => rfl
  let ch := (List.range 3).map fun i => G (trunc (pt (M g g')) i)
  refine ⟨(pt (M g g'), Q.Nat0 (pt (M g g')) ch, fun c => Q.Natc c (pt (M g g')) (.inl x) ch), (fun i => M g g' i, β.2), rfl, ⟨rfl, rfl⟩, ⟨sl, by simpa using leaf,
    fun i _ => mem_filter.2 ⟨mem_univ _, fun j => j.elim0⟩, rfl, rfl⟩, fun i (hi : i < 3) => ?_, dp, fun p _ l hl => ?_,
    ⟨Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)), fun i (hi : i < 3) => ?_⟩, fun _ _ => ?_⟩
  · interval_cases i <;> rfl
  · rw [lk, lk]; exact tree p l hl
  · exact (ite_eq_left_iff.2 fun u => (if_neg u).symm).symm
  · interval_cases i <;> simp [pt, trunc, cl]
  · have p1 : poly (fun j : Fin (3 * (k0 + 1)) => m.coeff j) = m := poly_coeff (dm.trans_le (by exact_mod_cast by omega))
    have p2 := poly_coeff dg
    have p3 := poly_coeff dg'
    rw [← p1] at dm ft; rw [← p2] at dg s1 ft; rw [← p3] at dg' s2 ft; rw [← e1] at s1 s2 ft; rw [← e0] at ft
    refine ⟨dm, dg, dg', s1.trans ?_, s2.trans (y.symm ▸ rfl), fun j => ⟨_, (if_pos ?_).trans (congrArg some (col _)), ft _⟩⟩
    · simp; rfl
    · exact (@mem_image _ _ (_) _ _ _).2 ⟨j, mem_univ j, rfl⟩
end leaf

end QuantumRewinding
