import QuantumRewinding.ProofPlaces
/-! The definition RoundNodeSpec with concrete points, records, bodies and Check, and the map to Data.  Rounds count from 0. -/
open Finset
noncomputable section
namespace QuantumRewinding

/-- The finite sets and bounds.  Str holds messages, tree nodes and columns. -/
structure Sig where
  (Ty Slot Dig Cl Str Nv Pos Stmt Port Wit A K Rs : Type)
  /-- word length, rounds, depth, list length, links below m₁, grinding bits (all maximal) -/
  (k r d L lb bm : ℕ)
  [fTy : Fintype Ty] [fSlot : Fintype Slot] [fDig : Fintype Dig] [fCl : Fintype Cl] [fStr : Fintype Str]
  [fNv : Fintype Nv] [fPos : Fintype Pos] [fStmt : Fintype Stmt] [fA : Fintype A] [fK : Fintype K] [fRs : Fintype Rs]
  [fld : Field K] [ch : CharP K 2] [iTy : Inhabited Ty] [iDig : Inhabited Dig] [iCl : Inhabited Cl]
  [iStr : Inhabited Str] [iNv : Inhabited Nv] [iRs : Inhabited Rs]
attribute [instance] Sig.fTy Sig.fSlot Sig.fDig Sig.fCl Sig.fStr Sig.fNv Sig.fPos Sig.fStmt Sig.fA Sig.fK Sig.fRs
  Sig.fld Sig.ch Sig.iTy Sig.iDig Sig.iCl Sig.iStr Sig.iNv Sig.iRs

namespace Sig
variable (S : Sig)
/-- A point: header (type, names), round i, and the pairs (dg, cl) of the rounds up to i. -/
abbrev Pt := (S.Ty × (S.Slot → S.Dig)) × Fin (S.r + 1) × (Fin (S.r + 1) → Option (S.Dig × S.Cl))
/-- A record (z_r, nv₀, nv_c); a content; a value of G (a, grinding bits, rest). -/
abbrev Rec := S.Pt × S.Nv × (S.Slot → S.Nv)
abbrev Cont := S.Stmt ⊕ (Fin S.L → Option S.Rec)
abbrev Val := Vl S.K S.k ((Fin S.bm → Bool) × S.Rs)
/-- A body: messages, the depth n of the tree, and for each position the nodes 1, …, n of its opening. -/
abbrev Body := (Fin (S.r + 1) → S.Str) × Fin (S.lb + 1) × (S.Pos → Fin (S.lb + 1) → S.Str)
/-- A prefix (c, R, f, z_i, m up to i, ρ below i). -/
abbrev Pre := S.Slot × S.Cont × (S.Pos → S.Str) × S.Pt × List S.Str × List S.Val
variable {S}
def cl (n i : ℕ) : Fin (n + 1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
/-- z_i from a later point; the last pair (dg_i, cl_i) of a point. -/
def trunc (z : S.Pt) (i : ℕ) : S.Pt := (z.1, cl S.r i, fun j => if j ≤ i then z.2.2 j else none)
def last (z : S.Pt) : S.Dig × S.Cl := (z.2.2 z.2.1).getD default
def pre (c : S.Slot) (R : S.Cont) (f : S.Pos → S.Str) (z : S.Pt) (m : ℕ → S.Str) (ch : ℕ → S.Val) : S.Pre :=
  (c, R, f, z, (List.range (z.2.1 + 1)).map m, (List.range z.2.1).map ch)
def msg (β : S.Body) (i : ℕ) : S.Str := β.1 (cl S.r i)
/-- Link l of the chain for p: m₁, then the nodes; it rests at node n, the column. -/
def link (β : S.Body) (p : S.Pos) (l : ℕ) : S.Str := if min l β.2.1 = 0 then msg β 0 else β.2.2 p (cl S.lb (min l β.2.1))
end Sig

open Sig in
structure RoundNodeSpec (S : Sig) where
  rounds : S.Ty → ℕ
  node : S.Ty → Prop
  io : S.Ty → ℕ
  b : S.Ty → ℕ → ℕ
  eps : S.Ty → ℕ → ℝ
  slots : S.Ty → Finset S.Slot
  depth : S.Ty → ℕ
  (hdg htr : S.Str → S.Dig)
  hnm : S.Cont → S.Dig
  /-- the root in m₁; the digest of the child of a node on the way to p; ports; symbols -/
  root : S.Ty → S.Str → S.Dig
  child : S.Ty → S.Pos → ℕ → S.Str → S.Dig
  ports : S.Str → S.Port
  y : S.Ty → S.Cl → S.Slot → S.K
  pos : S.Nv → Finset S.Pos
  Nat0 : S.Pt → List S.Val → S.Nv
  Natc : S.Slot → S.Pt → S.Cont → List S.Val → S.Nv
  Dn : S.Rec → List S.Str → (S.Pos → Option S.Str) → Prop
  B : S.Pre → Finset S.Val
  Rel : S.Stmt → S.Port → S.Wit → Prop
  Ext : S.Pre → S.Wit
  valid : S.Pt → S.Slot → S.Cont → Finset (Fin S.k → S.K)
  slice : S.Ty → Fin S.L → (Fin S.k → S.K) → S.Body
  Om : S.Pre → Fin S.k → S.K
  /-- the path in the register A, and Acc -/
  dep : S.A → ℕ
  rc : S.A → ℕ → S.Rec
  sl : S.A → ℕ → S.Slot
  ct : S.A → ℕ → S.Cont
  ix : S.A → ℕ → Option (Fin S.L)
  bd : S.A → S.Body
  acc : S.A × (S.Pt → S.Val) → Prop

namespace RoundNodeSpec
open Classical Sig
variable {S : Sig} (D : RoundNodeSpec S)
def rd (z : S.Pt) : ℕ := D.rounds z.1.1
/-- The values that start with b_i zeros; they are the challenges. -/
def ok (z : S.Pt) : Finset S.Val := univ.filter fun v => ∀ j : Fin S.bm, j < D.b z.1.1 z.2.1 → v.2.1 j = false
/-- The record is well formed, and Dn holds on it, the r messages and f at pos. -/
def dn (ρ : S.Rec) (m : ℕ → S.Str) (f : S.Pos → S.Str) : Prop :=
  (ρ.1 = trunc ρ.1 (D.rd ρ.1 - 1) ∧ ∀ i < D.rd ρ.1, ρ.1.2.2 (cl S.r i) ≠ none) ∧
  D.Dn ρ ((List.range (D.rd ρ.1)).map m) fun p => if p ∈ D.pos ρ.2.1 then some (f p) else none
def sel (τ : S.Ty) (p : S.Pos) (l : ℕ) : S.Str → S.Dig := if l = 1 then D.root τ else D.child τ p l
def Check (ρ : S.Rec) (β : S.Body) : Prop := (∀ i < D.rd ρ.1, D.hdg (msg β i) = (last (trunc ρ.1 i)).1) ∧
  β.2.1 = D.depth ρ.1.1.1 ∧
  (∀ p ∈ D.pos ρ.2.1, ∀ l < D.depth ρ.1.1.1, D.htr (link β p (l + 1)) = D.sel ρ.1.1.1 p (l + 1) (link β p l)) ∧
  D.dn ρ (msg β) fun p => link β p S.lb
/-- c is a slot, R has the kind of the type, the values are challenges, and the record fits (c, R, ρ). -/
def fits (ρ : S.Rec) (c : S.Slot) (R : S.Cont) (ch : ℕ → S.Val) : Prop :=
  c ∈ D.slots ρ.1.1.1 ∧ (D.node ρ.1.1.1 ↔ R.isRight) ∧ (∀ i < D.rd ρ.1, ch i ∈ D.ok (trunc ρ.1 i)) ∧
  ρ.2.1 = D.Nat0 ρ.1 ((List.range (D.rd ρ.1)).map ch) ∧ ρ.2.2 c = D.Natc c ρ.1 R ((List.range (D.rd ρ.1)).map ch)
/-- The pair (pre_r, ρ_r) given by c, R, f, z = z_r, m and ch is good. -/
def good (c : S.Slot) (R : S.Cont) (f : S.Pos → S.Str) (z : S.Pt) (m : ℕ → S.Str) (ch : ℕ → S.Val) : Prop :=
  (∀ i < D.rd z, ch i ∉ D.B (pre c R f (trunc z i) m ch)) ∧ ∃ nv, D.dn (z, nv) m f ∧ D.fits (z, nv) c R ch
structure Hyp : Prop where
  card : 4 ≤ Fintype.card S.K
  rounds : ∀ τ, 0 < D.rounds τ ∧ D.rounds τ ≤ S.r
  depth : ∀ τ, D.depth τ ≤ S.lb
  io : ∀ τ, D.node τ → D.io τ + 1 < D.rounds τ
  dens : ∀ p : S.Pre, ((D.ok p.2.2.2.1 ∩ D.B p).card : ℝ) ≤ D.eps p.2.2.2.1.1.1 p.2.2.2.1.2.1 * (D.ok p.2.2.2.1).card
  L : ∀ c x f z m ch, ¬ D.node z.1.1 → D.good c (.inl x) f z m ch →
    D.Rel x (D.ports (m 0)) (D.Ext (pre c (.inl x) f z m ch))
  valid : ∀ z c R Ω n ρ, Ω ∈ D.valid z c (.inr R) → R n = some ρ → D.Check ρ (D.slice z.1.1 n Ω)
  N : ∀ c R f z m ch, D.node z.1.1 → D.good c R f z m ch →
    D.Om (pre c R f (trunc z (D.io z.1.1)) m ch) ∈ D.valid (trunc z (D.io z.1.1)) c R ∧
    D.y z.1.1 (last (trunc z (D.io z.1.1 + 1))).2 c = (ch (D.io z.1.1)).1 ⬝ᵥ D.Om (pre c R f (trunc z (D.io z.1.1)) m ch)
  dep : ∀ a, D.dep a ≤ S.d
  APath : ∀ b, D.acc b → ¬ D.node (D.rc b.1 0).1.1.1 ∧ ∀ j < D.dep b.1, D.node (D.rc b.1 (j + 1)).1.1.1 ∧
    ∃ R n, D.ct b.1 (j + 1) = .inr R ∧ D.ix b.1 (j + 1) = some n ∧ R n = some (D.rc b.1 j)
  AName : ∀ b, D.acc b → ∀ j ≤ D.dep b.1, (D.rc b.1 j).1.1.2 (D.sl b.1 j) = D.hnm (D.ct b.1 j)
  AFit : ∀ b, D.acc b → ∀ j ≤ D.dep b.1, D.fits (D.rc b.1 j) (D.sl b.1 j) (D.ct b.1 j) fun i => b.2 (trunc (D.rc b.1 j).1 i)
  ACheck : ∀ b, D.acc b → D.Check (D.rc b.1 (D.dep b.1)) (D.bd b.1)
  ADistinct : ∀ b, D.acc b → ∀ j ≤ D.dep b.1, ∀ j' ≤ D.dep b.1, trunc (D.rc b.1 j).1 0 = trunc (D.rc b.1 j').1 0 → j = j'

/-- Entry n of a content. -/
def entry (R : S.Cont) (n : Option (Fin S.L)) : Option S.Rec := R.elim (fun _ => none) n.bind
abbrev data : Data where
  A := S.A
  Pt := S.Pt
  Rec := S.Rec
  Slot := S.Slot
  Cont := S.Cont
  Idx := Option (Fin S.L)
  Body := S.Body
  Msg := S.Str
  Col := S.Str
  Pos := S.Pos
  Vv := Fin (S.lb + 1) → S.Str
  Wit := S.Wit
  Dig := S.Dig
  K := S.K
  Rs := (Fin S.bm → Bool) × S.Rs
  k := S.k
  r := S.r
  d := S.d
  rd := D.rd
  node z := D.node z.1.1
  io z := D.io z.1.1
  pt ρ := trunc ρ.1
  low := trunc
  lvl z := z.2.1
  ok := D.ok
  pos ρ := D.pos ρ.2.1
  val i β p l := p.elim (msg β i) fun p => link β p l
  vmsg v := v (cl S.lb 0)
  vcol v := v (Fin.last _)
  dflt := default
  Dn := D.dn
  Check := D.Check
  hdg := D.hdg
  dig z := (last z).1
  hnm := D.hnm
  name z := z.1.2
  fits := D.fits
  B z c R f m ch := D.B (pre c R f z m ch)
  eps z := D.eps z.1.1 z.2.1
  Rel R m w := ∃ x, R = .inl x ∧ D.Rel x (D.ports m) w
  Ext z c R f m ch := D.Ext (pre c R f z m ch)
  sym z := D.y z.1.1 (last z).2
  valid := D.valid
  has R n := entry R n ≠ none
  ent R n := (entry R n).getD default
  slice z n Ω := n.elim default fun n => D.slice z.1.1 n Ω
  Om z c R f m ch := D.Om (pre c R f z m ch)
  dep := D.dep
  rc := D.rc
  sl := D.sl
  ct := D.ct
  ix := D.ix
  bd := D.bd
  acc := D.acc
def tree : Tree D.data :=
  { htr := D.htr, lb := S.lb, lk := fun v l => v (cl S.lb l), len := fun z _ => D.depth z.1.1, sel := fun z => D.sel z.1.1 }

theorem map_eq {α : Type} {n : ℕ} {m m' : ℕ → α} (e : ∀ i < n, m i = m' i) : (List.range n).map m = (List.range n).map m' :=
  List.map_congr_left fun i hi => e i (List.mem_range.1 hi)
theorem pre_eq {c : S.Slot} {R : S.Cont} {f : S.Pos → S.Str} {z : S.Pt} {m m' : ℕ → S.Str} {ch ch' : ℕ → S.Val}
    (a : ∀ i ≤ (z.2.1 : ℕ), m i = m' i) (b : ∀ i < (z.2.1 : ℕ), ch i = ch' i) : pre c R f z m ch = pre c R f z m' ch' := by
  rw [pre, pre, map_eq b, map_eq fun i hi => a i (Nat.lt_succ_iff.1 hi)]
variable {D} (h : D.Hyp)
include h
theorem Hyp.data : D.data.Hyp where
  card := h.card
  rd_pos z := (h.rounds _).1
  rd_le z := (h.rounds _).2
  io_lt z := h.io _
  low_pt ρ i j a _ := Prod.ext rfl (Prod.ext rfl (funext fun l => by
    simp only [trunc]; split_ifs <;> first | rfl | omega))
  lvl_pt ρ i a := min_eq_left (a.le.trans (h.rounds _).2)
  ok_ne z := ⟨(0, fun _ => false, default), mem_filter.2 ⟨mem_univ _, fun _ _ => rfl⟩⟩
  ok_a z a a' x k := mem_filter.2 ⟨mem_univ _, (mem_filter.1 k).2⟩
  Dn_loc ρ m m' f f' a b k := ⟨k.1, by
    rw [← map_eq (n := D.rd ρ.1) a, show (fun p => if p ∈ D.pos ρ.2.1 then some (f' p) else none)
      = fun p => if p ∈ D.pos ρ.2.1 then some (f p) else none from funext fun p => by
        split_ifs with c; exacts [congrArg some (b p c).symm, rfl]]
    exact k.2⟩
  fits_loc ρ c R ch ch' a k := ⟨k.1, k.2.1, fun i hi => a i hi ▸ k.2.2.1 i hi, by
    rw [← map_eq (n := D.rd ρ.1) a]; exact k.2.2.2⟩
  B_loc z c R f m m' ch ch' a b := congrArg D.B (pre_eq a b)
  Om_loc z c R f m m' ch ch' a b := congrArg D.Om (pre_eq a b)
  check_dn ρ β k := k.2.2.2
  check_dg ρ β k := k.1 0 (h.rounds _).1
  B_dens z c R f m ch := by convert h.dens (pre c R f z m ch) <;> rfl
  L ρ c R f m ch n g := by
    cases R with
    | inr R => exact absurd (g.2.2.2.1.2 rfl) n
    | inl x =>
      have := h.L c x f ρ.1 m ch n ⟨g.1, ρ.2, g.2⟩
      rw [g.2.1.1.1] at this
      exact ⟨x, rfl, this⟩
  valid_check := by
    rintro z c (x | R) Ω (_ | n) v k
    iterate 3 exact absurd rfl k
    obtain ⟨ρ, e⟩ := Option.ne_none_iff_exists'.1 k
    simp only [e, Option.getD_some]
    exact h.valid z c R Ω n ρ v e
  N ρ c R f m ch n g := h.N c R f ρ.1 m ch n ⟨g.1, ρ.2, g.2⟩
  dep_le := h.dep
  ALeaf b a := (h.APath b a).1
  ANode b a j hj := ((h.APath b a).2 j hj).1
  AEnt b a j hj := by
    obtain ⟨R, n, e1, e2, e3⟩ := ((h.APath b a).2 j hj).2
    simp [entry, e1, e2, e3]
  AName := h.AName
  AOk b a j hj := (h.AFit b a j hj).2.2.1
  AFits := h.AFit
  ACheck := h.ACheck
  ADistinct := h.ADistinct
theorem Hyp.tree : D.tree.Hyp where
  len_le z _ := h.depth _
  lk0 _ := rfl
  dg ρ β k := k.1
  head ρ β _ p _ := show link β p (min 0 S.lb) = msg β 0 by simp [link]
  tr ρ β k p hp l hl := by
    have a : l + 1 ≤ S.lb := Nat.succ_le_of_lt (lt_of_lt_of_le hl (h.depth _))
    simpa only [RoundNodeSpec.tree, Option.elim, cl, min_eq_left a, min_eq_left (Nat.le_of_succ_le a), trunc] using k.2.2.1 p hp l hl
  inj_msg i β β' e := funext fun _ => e
  inj_col ρ β ρ' β' k k' e p _ _ a := funext fun l => by
    have n : (β'.2.1 : ℕ) = D.depth ρ.1.1.1 := k'.2.1.trans (congrArg (fun z : S.Pt => D.depth z.1.1) e).symm
    have := a (min l (D.depth ρ.1.1.1)) (min_le_right _ _)
    simpa only [RoundNodeSpec.tree, Option.elim, cl, link, k.2.1, n, min_assoc, min_self,
      min_eq_left (h.depth ρ.1.1.1), min_eq_right (h.depth ρ.1.1.1)] using this
/-- At most s test sites lie at a point. -/
theorem Hyp.sites (z : S.Pt) : (univ.filter fun β : D.data.TS => β.1 = z ∧ ∃ b, D.acc b ∧ D.data.showT β b.1).card
    ≤ (D.slots z.1.1).card := by
  refine card_le_card_of_injOn Prod.snd (fun β a => ?_) fun β a β' a' e => ?_
  · obtain ⟨rfl, b, ac, j, hj, i, hi, rfl⟩ := (mem_filter.1 (mem_coe.1 a)).2
    exact (h.AFit b ac j hj).1
  · exact Prod.ext ((mem_filter.1 (mem_coe.1 a)).2.1.trans (mem_filter.1 (mem_coe.1 a')).2.1.symm) e
omit h in
/-- The density of the challenges is 2^(−b). -/
theorem dens_ok (z : S.Pt) (hb : D.b z.1.1 z.2.1 ≤ S.bm) : dens D.ok z = 1 / 2 ^ D.b z.1.1 z.2.1 := by
  have e : D.ok z = univ ×ˢ (Fintype.piFinset fun j : Fin S.bm =>
      if (j : ℕ) < D.b z.1.1 z.2.1 then {false} else univ) ×ˢ univ := by
    ext v
    simp only [ok, mem_filter, mem_univ, true_and, mem_product, and_true, Fintype.mem_piFinset]
    exact forall_congr' fun j => by split_ifs with c <;> simp [c]
  generalize D.b z.1.1 z.2.1 = b at *
  have c : (∏ j : Fin S.bm, (if (j : ℕ) < b then ({false} : Finset Bool) else univ).card) * 2 ^ b = 2 ^ S.bm := by
    have : 2 ^ b = ∏ j : Fin S.bm, if (j : ℕ) < b then 2 else 1 := by
      rw [prod_ite, prod_const, prod_const_one, mul_one, Fin.card_filter_val_lt, min_eq_right hb]
    rw [this, ← prod_mul_distrib, prod_congr rfl (g := fun _ => 2) fun j _ => by split_ifs <;> simp]; simp
  rw [dens, e, card_product, card_product, Fintype.card_piFinset, Fintype.card_prod, Fintype.card_prod, card_univ,
    card_univ, Fintype.card_fun (β := Bool), Fintype.card_bool, Fintype.card_fin, ← c]
  have p : (∏ j : Fin S.bm, (if (j : ℕ) < b then ({false} : Finset Bool) else univ).card) ≠ 0 := fun z => by
    rw [z, zero_mul] at c; exact absurd c.symm (by positivity)
  have p1 : (Fintype.card (Fin S.k → S.K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have p2 : (Fintype.card S.Rs : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  generalize (∏ j : Fin S.bm, (if (j : ℕ) < b then ({false} : Finset Bool) else univ).card) = n at *
  have p3 : (n : ℝ) ≠ 0 := by exact_mod_cast p
  push_cast; field_simp
end RoundNodeSpec

end QuantumRewinding
