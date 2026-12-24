import QuantumRewinding.ProofPlaces
import QuantumEngine.QueryLayerForks
/-! The model of the engine, the energy and the cover lemma. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
/-- The space: registers A, points, and cell values (a, rest) with a ∈ K^k. -/
structure Sig where
  (A Pt K Rs : Type)
  k : ℕ
  [fA : Fintype A] [fPt : Fintype Pt] [fK : Fintype K] [fRs : Fintype Rs] [fld : Field K] [ch2 : CharP K 2]
  [dPt : DecidableEq Pt] [dK : DecidableEq K] [dRs : DecidableEq Rs]
attribute [instance] Sig.fA Sig.fPt Sig.fK Sig.fRs Sig.fld Sig.ch2 Sig.dPt Sig.dK Sig.dRs
abbrev Sig.Val (σ : Sig) := Vl σ.K σ.k σ.Rs
abbrev Sig.Bs (σ : Sig) := Bas σ.A σ.Pt σ.Val
abbrev Sig.Hs (σ : Sig) := Sp σ.A σ.Pt σ.Val
variable {σ : Sig}
/-- Compiled proofs, selection, SY, Val and Brk.  Rounds are numbered from 0. -/
structure Data (σ : Sig) where
  (Lab Msg Dg Pl Vv Col Wit : Type)
  [fLab : Fintype Lab] [fMsg : Fintype Msg] [fPl : Fintype Pl] [fVv : Fintype Vv]
  [dPl : DecidableEq Pl] [dVv : DecidableEq Vv]
  /-- rounds of the type in Z -/
  rd : Lab → ℕ
  /-- first point and round of a point; the point of round j below z, given the cell of round j − 1 -/
  fst : σ.Pt → σ.Pt
  lvl : σ.Pt → ℕ
  below : σ.Pt → ℕ → σ.Val → σ.Pt
  /-- values with the zero bits, and the error, of round i of the type in Z -/
  ok : Lab → ℕ → Finset σ.Val
  eps : Lab → ℕ → ℝ
  /-- the output shows z; the point of round i over z₁ that it shows -/
  shows : σ.Pt → σ.A → Prop
  pt : σ.Pt → ℕ → σ.A → σ.Pt
  Sel : σ.Pt → Lab → σ.Bs → Prop
  /-- the reading Rd_z -/
  lab : σ.Pt → σ.Bs → Lab
  /-- the body: messages, opened columns and their chains -/
  msg : σ.Pt → σ.Bs → ℕ → Msg
  opens : σ.Pt → σ.Bs → Finset Pl
  val : σ.Pt → σ.Bs → Pl → Vv
  /-- hashes; the last digest in a point; the uncut digest in a message -/
  (h hd hw : Msg → Dg)
  dig : σ.Pt → Dg
  up : Msg → Dg
  ch : Msg → Lab → Chains Pl Vv Msg Dg
  /-- the column at the end of a chain, and the default -/
  col : Option Vv → Col
  Dn : Lab → (Pl → Col) → (ℕ → Msg) → (ℕ → σ.Val) → Prop
  B : Lab → ℕ → (Pl → Col) → (ℕ → Msg) → (ℕ → σ.Val) → Finset σ.Val
  dec : Lab → (Pl → Col) → (ℕ → Msg) → (ℕ → σ.Val) → Wit
  Rel : Lab → Msg → Wit → Prop
  sym : Lab → Msg → σ.K
  Om : Lab → Wit → Fin σ.k → σ.K
  Oms : Lab → (Pl → Col) → Fin σ.k → σ.K
  y0 : Lab → (Pl → Col) → σ.Rs → σ.K
  valid : σ.Pt × Msg × Lab → Finset (Fin σ.k → σ.K)
  Brk : σ.Pt × Msg × Lab → σ.Bs → Wit → Msg × Msg
attribute [instance] Data.fLab Data.fMsg Data.fPl Data.fVv Data.dPl Data.dVv

namespace Data
variable (M : Data σ)
/-- Labels u = (z₁, m₁, Z). -/
abbrev U := σ.Pt × M.Msg × M.Lab
def coin (z : σ.Pt) (b : σ.Bs) (i : ℕ) : σ.Val := b.2 (M.pt z i b.1)
def good (Z : M.Lab) (f : M.Pl → M.Col) (m : ℕ → M.Msg) (ρ : ℕ → σ.Val) : Prop :=
  M.Dn Z f m ρ ∧ ∀ i < M.rd Z, ρ i ∉ M.B Z i f m ρ
/-- r rounds at most, n selected forms, t opened columns, chains of lb links. -/
structure Hyp (r n t lb : ℕ) : Prop where
  rd_pos : ∀ Z, 0 < M.rd Z
  rd_le : ∀ Z, M.rd Z ≤ r
  lvl_fst : ∀ z, M.lvl (M.fst z) = 0
  lvl_below : ∀ z v, ∀ j < M.lvl z, M.lvl (M.below z j v) = j
  ok_ne : ∀ Z i, (M.ok Z i).Nonempty
  lab_fst : ∀ z b, M.lab z b = M.lab (M.fst z) b
  count : ∀ b, (univ.filter fun z => M.Sel z (M.lab z b) b).card ≤ n
  pt0 : ∀ z Z b, M.Sel z Z b → M.pt z 0 b.1 = z
  shown : ∀ z Z b, M.Sel z Z b → ∀ i < M.rd Z,
    M.shows (M.pt z i b.1) b.1 ∧ M.fst (M.pt z i b.1) = z ∧ M.lvl (M.pt z i b.1) = i
  only : ∀ z Z b, M.Sel (M.fst z) Z b → M.shows z b.1 → M.lvl z < M.rd Z ∧ M.pt (M.fst z) (M.lvl z) b.1 = z
  zero : ∀ z Z b, M.Sel z Z b → ∀ i < M.rd Z, M.coin z b i ∈ M.ok Z i
  links : ∀ z Z b, M.Sel z Z b → ∀ i < M.rd Z, ∀ j, j + 1 < i →
    M.pt z (j + 1) b.1 = M.below (M.pt z i b.1) (j + 1) (M.coin z b j)
  dg : ∀ z Z b, M.Sel z Z b → ∀ i < M.rd Z, M.hd (M.msg z b i) = M.dig (M.pt z i b.1)
  chain : ∀ z Z b, M.Sel z Z b → ∀ i, i + 1 < M.rd Z → M.h (M.msg z b i) = M.up (M.msg z b (i + 1))
  opens_le : ∀ z Z b, M.Sel z Z b → (M.opens z b).card ≤ t
  len : ∀ m Z p, (M.ch m Z).len p ≤ lb
  tree : ∀ z Z b, M.Sel z Z b → ∀ p ∈ M.opens z b, ∀ l < (M.ch (M.msg z b 0) Z).len p,
    M.h ((M.ch (M.msg z b 0) Z).lk (M.val z b p) l)
      = (M.ch (M.msg z b 0) Z).dig p l (pf (M.ch (M.msg z b 0) Z).lk l (M.val z b p))
  inj : ∀ z Z b b', M.Sel z Z b → M.Sel z Z b' → ∀ p ∈ M.opens z b, p ∈ M.opens z b' →
    (∀ l < (M.ch (M.msg z b 0) Z).len p,
      (M.ch (M.msg z b 0) Z).lk (M.val z b p) l = (M.ch (M.msg z b 0) Z).lk (M.val z b' p) l) →
    M.val z b p = M.val z b' p
  check : ∀ z Z b f, M.Sel z Z b → (∀ p ∈ M.opens z b, f p = M.col (some (M.val z b p))) →
    M.Dn Z f (M.msg z b) (M.coin z b)
  B_loc : ∀ Z i f m m' ρ ρ', (∀ j ≤ i, m j = m' j) → (∀ j < i, ρ j = ρ' j) → M.B Z i f m ρ = M.B Z i f m' ρ'
  B_dens : ∀ Z i f m ρ, ((M.ok Z i ∩ M.B Z i f m ρ).card : ℝ) ≤ M.eps Z i * (M.ok Z i).card
  CK : ∀ Z f m ρ, M.good Z f m ρ → M.Rel Z (m 0) (M.dec Z f m ρ)
/-- SY; it is used only for labels with a valid word. -/
def SY : Prop := ∀ Z f m ρ, M.good Z f m ρ →
  M.Om Z (M.dec Z f m ρ) = M.Oms Z f ∧ M.sym Z (m 1) = (ρ 0).1 ⬝ᵥ M.Oms Z f + M.y0 Z f (ρ 0).2
/-- Π_β and Π_u. -/
def site (z : σ.Pt) (Z : M.Lab) (b : σ.Bs) : Prop := M.Sel (M.fst z) Z b ∧ M.shows z b.1
def has (u : M.U) (b : σ.Bs) : Prop := M.Sel u.1 u.2.2 b ∧ M.msg u.1 b 0 = u.2.1
def Coll (g : M.Msg → M.Dg) (x : M.Msg × M.Msg) : Prop := x.1 ≠ x.2 ∧ g x.1 = g x.2
/-- W for the label u. -/
def W (u : M.U) : Prop :=
  ∀ b w, M.has u b → M.Rel u.2.2 u.2.1 w → M.Om u.2.2 w ∉ M.valid u → M.Coll M.hw (M.Brk u b w)
/-- The two ways in which Find gets a collision from the table and the measured state. -/
def CoT (u : M.U) (tb : Bx M.Pl M.Vv) (b : σ.Bs) : Prop := ∃ p ∈ M.opens u.1 b, ∃ v, tb p = some v ∧
  ∃ l < (M.ch u.2.1 u.2.2).len p, M.Coll M.h ((M.ch u.2.1 u.2.2).lk v l, (M.ch u.2.1 u.2.2).lk (M.val u.1 b p) l)
def CoB (u : M.U) (tb : Bx M.Pl M.Vv) (b : σ.Bs) : Prop :=
  M.Coll M.hw (M.Brk u b (M.dec u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b)))
/-- The decoder gives a witness whose word is not valid. -/
def Ex (u : M.U) (tb : Bx M.Pl M.Vv) (b : σ.Bs) : Prop := M.has u b ∧
  M.Rel u.2.2 u.2.1 (M.dec u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b)) ∧
  M.Om u.2.2 (M.dec u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b)) ∉ M.valid u
/-- Π_(β,m) inside Π_u. -/
def blk (u : M.U) (i : ℕ) (x : σ.Pt × (Fin (i + 1) → M.Msg)) (b : σ.Bs) : Prop :=
  M.has u b ∧ M.pt u.1 i b.1 = x.1 ∧ pf (M.msg u.1) (i + 1) b = x.2
/-- The supply: one projector for each basis state of Π_u. -/
def supply (u : M.U) : Supply σ.Hs σ.Hs σ.Bs M.Pl M.Vv where
  J := 1
  V ω := pj fun b => b = ω
  s := univ.filter (M.has u)
  pl := univ
  opens := M.opens u.1
  val := M.val u.1
  con _ := le_rfl
  orth := pj_orth fun _ _ _ h k => h.symm.trans k
  sub _ := subset_univ _
/-- low(z). -/
def low (z : σ.Pt) (g : σ.Pt → σ.Val) : ℕ → σ.Pt
  | 0 => M.fst z
  | j + 1 => M.below z (j + 1) (g (low z g j))
end Data

/-- Filters and reads as data. -/
structure Ops (M : Data σ) where
  FT : σ.Pt → M.Lab → σ.Hs →ₗ[ℂ] σ.Hs
  E : M.U → σ.Hs →ₗ[ℂ] σ.Hs
  (a c : M.Lab → ℕ → ℝ)
  (x η : ℝ)
namespace Ops
variable {M : Data σ} (P : Ops M)
/-- F_(u,i) and H_u. -/
def F (u : M.U) (i : ℕ) : σ.Hs →ₗ[ℂ] σ.Hs := ∑ x, pj (M.blk u i x) * P.FT x.1 u.2.2 * pj (M.blk u i x)
def Fs (u : M.U) : σ.Hs →ₗ[ℂ] σ.Hs := ∑ i ∈ range (M.rd u.2.2), (P.c u.2.2 i : ℂ) • P.F u i
def H (u : M.U) : σ.Hs →ₗ[ℂ] σ.Hs := P.E u + P.Fs u
/-- What is used of filters and reads.  x = 1 with reads, x = 0 without. -/
structure Ok (cm : ℕ → ℝ) : Prop where
  pos : ∀ z Z, Pos (P.FT z Z)
  le : ∀ z Z, P.FT z Z ≼ 1
  F2 : ∀ z Z (D : (σ.Pt → σ.Val) → Finset σ.Val), (∀ g v, D (Function.update g z v) = D g) →
    (∀ g, ((M.ok Z (M.lvl z) ∩ D g).card : ℝ) ≤ M.eps Z (M.lvl z) * (M.ok Z (M.lvl z)).card) → ∀ y,
    ‖pj (fun b : σ.Bs => b.2 z ∈ D b.2 ∧ M.site z Z b) y‖ ^ 2 ≤ P.a Z (M.lvl z) * ev (P.FT z Z) y
  Epos : ∀ u, Pos (P.E u)
  Ele : ∀ u y, ev (P.E u) y ≤ P.x * ‖y‖ ^ 2
  Ecomm : ∀ u, Commute (pj (M.has u)) (P.E u)
  Ezero : ∀ u y, M.valid u = ∅ → ev (P.E u) y = 0
  read : ∀ u, ∀ Ω ∈ M.valid u, ∀ (y0 : σ.Rs → σ.K) y, pj (M.has u) y = y →
    ‖pj (fun b : σ.Bs => M.sym u.2.2 (M.msg u.1 b 1) = (b.2 u.1).1 ⬝ᵥ Ω + y0 (b.2 u.1).2) y‖ ^ 2
      ≤ ev (P.E u) y + P.x * ev (P.FT u.1 u.2.2) y + P.η * ‖y‖ ^ 2
  a0 : ∀ Z i, 0 ≤ P.a Z i
  x0 : 0 ≤ P.x
  η0 : 0 ≤ P.η
  ac : ∀ Z i, P.a Z i + (if i = 0 then P.x else 0) ≤ P.c Z i
  cm0 : ∀ i, 0 < cm i
  cm : ∀ Z i, P.c Z i ≤ cm i
end Ops

theorem pj_le_sumS {B ι : Type} [Fintype B] (s : Finset ι) {p : B → Prop} (q : ι → B → Prop) (x : Reg B ℂ)
    (h : ∀ b, p b → ∃ i ∈ s, q i b) : ‖pj p x‖ ^ 2 ≤ ∑ i ∈ s, ‖pj (q i) x‖ ^ 2 := by
  simp only [pj_norm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  have n : ∀ i ∈ s, 0 ≤ if q i b then ‖x b‖ ^ 2 else 0 := fun i _ => by split_ifs <;> positivity
  split_ifs with c
  · obtain ⟨i, hi, k⟩ := h b c
    exact le_trans (le_of_eq (if_pos k).symm) (Finset.single_le_sum n hi)
  · exact Finset.sum_nonneg n

namespace Data
variable {M : Data σ} {r n t lb : ℕ} (h : M.Hyp r n t lb)
theorem Vc_eq (u : M.U) (ω : σ.Bs) : (M.supply u).Vc ω = pj fun b => b = ω := by
  show (1 : σ.Hs →ₗ[ℂ] σ.Hs)† ∘ₗ _ ∘ₗ 1 = _
  rw [adj_one]; rfl
theorem Vc_sum (u : M.U) (s : Finset σ.Bs) : ∑ ω ∈ s, (M.supply u).Vc ω = pj fun b => b ∈ s := by
  simp only [Vc_eq]
  exact (pj_sum s (p := fun ω b => b = ω) fun _ _ _ _ _ h k => h.symm.trans k).trans (pj_congr fun b => by simp)
theorem blk_orth (u : M.U) (i : ℕ) : Orth fun x => pj (M.blk u i x) :=
  pj_orth fun _ _ _ a b => Prod.ext (a.2.1.symm.trans b.2.1) (a.2.2.symm.trans b.2.2)
include h
theorem Hyp.chains (u : M.U) : (M.supply u).IsChains (M.ch u.2.1 u.2.2) (fun _ => M.h) lb :=
  ⟨fun p _ => h.len _ _ p, fun ω a => by
    have a := (mem_filter.1 a).2
    have := h.tree _ _ _ a.1
    rwa [a.2] at this, fun ω a ω' a' => by
    have a := (mem_filter.1 a).2
    have := h.inj _ _ _ _ a.1 (mem_filter.1 a').2.1
    rwa [a.2] at this⟩
theorem Hyp.low_lvl (z : σ.Pt) (g : σ.Pt → σ.Val) : ∀ j < M.lvl z, M.lvl (M.low z g j) = j
  | 0, _ => h.lvl_fst z
  | _ + 1, hj => h.lvl_below _ _ _ hj
theorem Hyp.low_upd (z : σ.Pt) (g : σ.Pt → σ.Val) (v : σ.Val) : ∀ j < M.lvl z,
    Function.update g z v (M.low z (Function.update g z v) j) = g (M.low z g j) := by
  have ne : ∀ j < M.lvl z, M.low z g j ≠ z := fun j hj e => by
    have := h.low_lvl z g j hj
    rw [e] at this; omega
  intro j
  induction j with
  | zero => exact fun hj => Function.update_of_ne (ne 0 hj) _ _
  | succ j ih => exact fun hj => by rw [low, ih (by omega)]; exact Function.update_of_ne (ne _ hj) _ _
theorem Hyp.low_pt {z : σ.Pt} {Z : M.Lab} {b : σ.Bs} (s : M.Sel z Z b) {i : ℕ} (hi : i < M.rd Z) :
    ∀ j < i, M.low (M.pt z i b.1) b.2 j = M.pt z j b.1
  | 0, _ => by rw [low, (h.shown _ _ _ s i hi).2.1, h.pt0 _ _ _ s]
  | j + 1, hj => by rw [low, Hyp.low_pt s hi j (by omega), h.links _ _ _ s i hi j hj]; rfl
theorem Hyp.site_pt {z : σ.Pt} {Z : M.Lab} {b : σ.Bs} (s : M.Sel z Z b) {i : ℕ} (hi : i < M.rd Z) :
    M.site (M.pt z i b.1) Z b := ⟨by rw [(h.shown _ _ _ s i hi).2.1]; exact s, (h.shown _ _ _ s i hi).1⟩
end Data

namespace Ops
variable {M : Data σ} {P : Ops M} {cm : ℕ → ℝ} (o : P.Ok cm) {r n t lb : ℕ} (h : M.Hyp r n t lb)
theorem ev_F (u : M.U) (i : ℕ) (y : σ.Hs) : ev (P.F u i) y = ∑ x, ev (P.FT x.1 u.2.2) (pj (M.blk u i x) y) := by
  simp only [F, ev_sum, fun x => ev_sandwich (pj_proj (M.blk u i x)).sym]
theorem F_comm (u : M.U) (i : ℕ) : Commute (pj (M.has u)) (P.F u i) := Commute.sum_right _ _ _ fun x _ =>
  block_comm (C := True) (q := fun _ => True) (fun b hb => by simp [hb.1]) fun _ => by
    rw [pj_true fun _ => trivial]; simp
include o
theorem Ok.c0 (Z : M.Lab) (i : ℕ) : 0 ≤ P.c Z i :=
  le_trans (add_nonneg (o.a0 Z i) (by split_ifs; exacts [o.x0, le_rfl])) (o.ac Z i)
theorem Ok.F_pos (u : M.U) (i : ℕ) : Pos (P.F u i) := Pos.sum _ fun _ _ => (o.pos _ _).sandwich (pj_proj _).sym
theorem Ok.Fs_pos (u : M.U) : Pos (P.Fs u) := Pos.sum _ fun i _ => (o.F_pos u i).smul (o.c0 _ _)
theorem Ok.H_pos (u : M.U) : Pos (P.H u) := (o.Epos u).add (o.Fs_pos u)
theorem Ok.H_comm (u : M.U) : Commute (pj (M.has u)) (P.H u) :=
  (o.Ecomm u).add_right (Commute.sum_right _ _ _ fun i _ => (F_comm u i).smul_right _)
theorem Ok.F_le (u : M.U) (i : ℕ) (y : σ.Hs) : ev (P.F u i) y ≤ ‖y‖ ^ 2 := by
  rw [ev_F]
  exact (Finset.sum_le_sum fun x _ => (o.le _ _ _).trans_eq (ev_one _)).trans ((M.blk_orth u i).sum_le _ _)
include h
theorem Ok.H_le (u : M.U) (y : σ.Hs) : ev (P.H u) y ≤ (P.x + ∑ i ∈ range r, cm i) * ‖y‖ ^ 2 := by
  rw [H, ev_add, add_mul, Fs, ev_sum, Finset.sum_mul]
  refine add_le_add (o.Ele u y) (le_trans (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (h.rd_le u.2.2)) fun i _ _ => mul_nonneg (o.cm0 i).le (sq_nonneg _)))
  rw [ev_smul]
  exact mul_le_mul (o.cm _ _) (o.F_le u i y) ((o.F_pos u i).nonneg y) (o.cm0 i).le
/-- D_i ≼ a_(Z,i) F_(u,i). -/
theorem Ok.bad (u : M.U) {i : ℕ} (hi : i < M.rd u.2.2) (f : M.Pl → M.Col) (y : σ.Hs) :
    ‖pj (fun b => M.has u b ∧ M.coin u.1 b i ∈ M.B u.2.2 i f (M.msg u.1 b) (M.coin u.1 b)) y‖ ^ 2
      ≤ P.a u.2.2 i * ev (P.F u i) y := by
  set D : σ.Pt × (Fin (i + 1) → M.Msg) → (σ.Pt → σ.Val) → Finset σ.Val := fun x g =>
    M.B u.2.2 i f (fun j => if c : j < i + 1 then x.2 ⟨j, c⟩ else x.2 0) fun j => g (M.low x.1 g j) with hD
  refine (pj_le_sumS univ (fun x b => (b.2 x.1 ∈ D x b.2 ∧ M.site x.1 u.2.2 b) ∧ M.blk u i x b) y fun b k =>
    ⟨(M.pt u.1 i b.1, pf (M.msg u.1) (i + 1) b), mem_univ _, ⟨?_, h.site_pt k.1.1 hi⟩, k.1, rfl, rfl⟩).trans ?_
  · rw [hD]
    simp only
    rw [h.B_loc _ _ _ _ (M.msg u.1 b) _ (M.coin u.1 b) (fun j hj => by rw [dif_pos (by omega)]; rfl)
      fun j hj => by rw [h.low_pt k.1.1 hi j hj]; rfl]
    exact k.2
  rw [ev_F, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← pj_mul, Module.End.mul_apply]
  by_cases c : M.lvl x.1 = i
  · have := o.F2 x.1 u.2.2 (D x) (fun g v => h.B_loc _ _ _ _ _ _ _ (fun _ _ => rfl) fun j hj =>
      h.low_upd _ _ _ j (by omega)) (fun g => by rw [c]; exact h.B_dens _ _ _ _ _) (pj (M.blk u i x) y)
    rwa [c] at this
  · rw [pj_false (p := M.blk u i x) fun b k => c (k.2.1 ▸ (h.shown _ _ _ k.1.1 i hi).2.2)]; simp
theorem Ok.F_zero (u : M.U) {y : σ.Hs} (hy : pj (M.has u) y = y) : ev (P.FT u.1 u.2.2) y ≤ ev (P.F u 0) y := by
  rw [ev_F]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun x _ => (o.pos x.1 u.2.2).nonneg _)
    (mem_univ (u.1, fun _ => u.2.1)))
  rw [pj_congr (q := M.has u) fun b => ⟨fun k => k.1, fun k => ⟨k, h.pt0 _ _ _ k.1, funext fun j => by
    rw [Fin.fin_one_eq_zero j]; exact k.2⟩⟩, hy]
/-- The cover lemma before W is used. -/
theorem Ok.cover0 {u : M.U} (sy : M.valid u ≠ ∅ → M.SY) {tb : Bx M.Pl M.Vv} (ent : (M.supply u).ent tb)
    {y : σ.Hs} (hy : pj (M.has u) y = y) :
    ‖y‖ ^ 2 ≤ ev (P.H u + ∑ ω ∈ (M.supply u).s, (M.supply u).Vc ω
        - ∑ ω ∈ (M.supply u).s.filter ((M.supply u).full tb), (M.supply u).Vc ω) y
      + ‖pj (fun b => M.CoT u tb b ∨ M.Ex u tb b) y‖ ^ 2 + P.η * ‖y‖ ^ 2 := by
  set f : M.Pl → M.Col := fun p => M.col (tb p) with hf
  have e1 : ev (∑ ω ∈ (M.supply u).s, (M.supply u).Vc ω) y = ‖y‖ ^ 2 := by
    rw [Data.Vc_sum, (pj_proj _).ev_eq, pj_congr (q := M.has u) fun b => by simp [Data.supply], hy]
  rw [ev_sub, ev_add, e1, Data.Vc_sum, (pj_proj _).ev_eq]
  have k1 := pj_le_or (p := fun b => b ∈ (M.supply u).s.filter ((M.supply u).full tb))
    (q := fun b => M.CoT u tb b ∨ M.Ex u tb b)
    (r := fun b => (∃ i ∈ range (M.rd u.2.2), M.has u b ∧ M.coin u.1 b i ∈ M.B u.2.2 i f (M.msg u.1 b) (M.coin u.1 b))
      ∨ (M.Oms u.2.2 f ∈ M.valid u ∧ M.sym u.2.2 (M.msg u.1 b 1) = (b.2 u.1).1 ⬝ᵥ M.Oms u.2.2 f + M.y0 u.2.2 f (b.2 u.1).2))
    (fun b k => by
      obtain ⟨mem, full⟩ := mem_filter.1 k
      have hb : M.has u b := (mem_filter.1 mem).2
      by_contra c
      simp only [not_or, not_exists, not_and] at c
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := c
      have g : M.good u.2.2 f (M.msg u.1 b) (M.coin u.1 b) := by
        refine ⟨h.check _ _ _ _ hb.1 fun p op => ?_, fun i hi => c3 i (mem_range.2 hi) hb⟩
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (full p op)
        obtain ⟨ω, a, op', rfl⟩ := ent p v hv
        by_contra ne
        obtain ⟨l, hl, d⟩ := (h.chains u).collide a mem op' op fun e => ne (congrArg M.col (hv.trans (congrArg some e)))
        exact c1 ⟨p, op, _, hv, l, hl, d⟩
      have v : M.Om u.2.2 (M.dec u.2.2 f (M.msg u.1 b) (M.coin u.1 b)) ∈ M.valid u := by
        by_contra nv; exact c2 ⟨hb, hb.2 ▸ h.CK _ _ _ _ g, nv⟩
      have s := sy (Finset.ne_empty_of_mem v) _ _ _ _ g
      rw [show M.coin u.1 b 0 = b.2 u.1 from congrArg b.2 (h.pt0 _ _ _ hb.1)] at s
      exact c4 (s.1 ▸ v) s.2) y
  have k2 := pj_le_or (fun b (k : (∃ i ∈ range (M.rd u.2.2), M.has u b ∧
      M.coin u.1 b i ∈ M.B u.2.2 i f (M.msg u.1 b) (M.coin u.1 b)) ∨ (M.Oms u.2.2 f ∈ M.valid u ∧
      M.sym u.2.2 (M.msg u.1 b 1) = (b.2 u.1).1 ⬝ᵥ M.Oms u.2.2 f + M.y0 u.2.2 f (b.2 u.1).2)) => k) y
  have k3 := (pj_le_sumS (range (M.rd u.2.2)) (fun i b => M.has u b ∧
      M.coin u.1 b i ∈ M.B u.2.2 i f (M.msg u.1 b) (M.coin u.1 b)) y fun b k => k).trans
    (Finset.sum_le_sum fun i hi => o.bad h u (mem_range.1 hi) f y)
  have k4 : ‖pj (fun b : σ.Bs => M.Oms u.2.2 f ∈ M.valid u ∧
      M.sym u.2.2 (M.msg u.1 b 1) = (b.2 u.1).1 ⬝ᵥ M.Oms u.2.2 f + M.y0 u.2.2 f (b.2 u.1).2) y‖ ^ 2
      ≤ ev (P.E u) y + P.x * ev (P.F u 0) y + P.η * ‖y‖ ^ 2 := by
    by_cases v : M.Oms u.2.2 f ∈ M.valid u
    · simp only [v, true_and]
      linarith [o.read u _ v (M.y0 u.2.2 f) y hy, mul_le_mul_of_nonneg_left (o.F_zero h u hy) o.x0]
    · rw [pj_false fun b k => v k.1, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (add_nonneg ((o.Epos u).nonneg y) (mul_nonneg o.x0 ((o.F_pos u 0).nonneg y)))
        (mul_nonneg o.η0 (sq_nonneg _))
  have k5 : ∑ i ∈ range (M.rd u.2.2), P.a u.2.2 i * ev (P.F u i) y + P.x * ev (P.F u 0) y ≤ ev (P.Fs u) y := by
    rw [Fs, ev_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right (o.ac u.2.2 i) ((o.F_pos u i).nonneg y)).trans_eq (ev_smul _ _ _).symm)
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', mem_range, h.rd_pos, if_true]
  rw [H, ev_add]
  linarith
theorem Ok.cover {u : M.U} (sy : M.valid u ≠ ∅ → M.SY) (w : M.W u) {tb : Bx M.Pl M.Vv} (ent : (M.supply u).ent tb)
    {y : σ.Hs} (hy : pj (M.has u) y = y) :
    ‖y‖ ^ 2 ≤ ev (P.H u + ∑ ω ∈ (M.supply u).s, (M.supply u).Vc ω
        - ∑ ω ∈ (M.supply u).s.filter ((M.supply u).full tb), (M.supply u).Vc ω) y
      + ‖pj (fun b => M.CoT u tb b ∨ M.CoB u tb b) y‖ ^ 2 + P.η * ‖y‖ ^ 2 :=
  (o.cover0 h sy ent hy).trans (add_le_add (add_le_add le_rfl ((pj_proj _).le_of (pj_proj _)
    (pj_mul_of' fun b k => k.imp_right fun k => w b _ k.1 k.2.1 k.2.2) y)) le_rfl)
end Ops

end QueryEngine
