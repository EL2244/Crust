import QuantumRewinding.ProofPlaces
/-! The wider model: later strings, and paths whose bottom may be a node. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- The data of the proof format and of paths.  A type of proof is read from the first point. -/
structure Data where
  (A Pt Rec Slot Cont Idx Body Msg Col Pos Vv Wit Dig K Rs : Type)
  k : ℕ
  [fA : Fintype A] [fPt : Fintype Pt] [fRec : Fintype Rec] [fSlot : Fintype Slot] [fCont : Fintype Cont]
  [fIdx : Fintype Idx] [fBody : Fintype Body] [fPos : Fintype Pos] [fVv : Fintype Vv] [fK : Fintype K]
  [fRs : Fintype Rs] [fld : Field K] [ch : CharP K 2]
  [dPt : DecidableEq Pt] [dPos : DecidableEq Pos] [dVv : DecidableEq Vv] [dK : DecidableEq K] [dRs : DecidableEq Rs]
  /-- maximal number of rounds, maximal depth -/
  (r d : ℕ)
  /-- rounds, kind and read round i° of the type named in a first point -/
  rd : Pt → ℕ
  node : Pt → Prop
  io : Pt → ℕ
  /-- points of a record; a point determines its round and the points below it -/
  pt : Rec → ℕ → Pt
  low : Pt → ℕ → Pt
  lvl : Pt → ℕ
  /-- values of G(z) with the zero bits -/
  ok : Pt → Finset (Vl K k Rs)
  /-- positions of the string of round i, and those that a body opens -/
  pl : ℕ → Finset Pos
  pos : Rec → Body → ℕ → Finset Pos
  /-- v₀ is a node -/
  bot : Prop
  /-- value of a body in round i at the message place (none) or at a column place -/
  val : ℕ → Body → Option Pos → Vv
  vmsg : Vv → Msg
  vcol : Vv → Col
  dflt : Vv
  Dn : Rec → (ℕ → Msg) → (ℕ → Pos → Col) → Prop
  Check : Rec → Body → Prop
  hdg : Msg → Dig
  dig : Pt → Dig
  hnm : Cont → Dig
  name : Pt → Slot → Dig
  fits : Rec → Slot → Cont → (ℕ → Vl K k Rs) → Prop
  B : Pt → Slot → Cont → (ℕ → Pos → Col) → (ℕ → Msg) → (ℕ → Vl K k Rs) → Finset (Vl K k Rs)
  eps : Pt → ℝ
  Rel : Cont → Msg → Wit → Prop
  Ext : Pt → Slot → Cont → (ℕ → Pos → Col) → (ℕ → Msg) → (ℕ → Vl K k Rs) → Wit
  sym : Pt → Slot → K
  valid : Pt → Slot → Cont → Finset (Fin k → K)
  has : Cont → Idx → Prop
  ent : Cont → Idx → Rec
  slice : Pt → Idx → (Fin k → K) → Body
  Om : Pt → Slot → Cont → (ℕ → Pos → Col) → (ℕ → Msg) → (ℕ → Vl K k Rs) → (Fin k → K)
  /-- the path o, read from the register A: d', records, slots, contents, indices, body -/
  dep : A → ℕ
  rc : A → ℕ → Rec
  sl : A → ℕ → Slot
  ct : A → ℕ → Cont
  ix : A → ℕ → Idx
  bd : A → Body
  acc : Bas A Pt (Vl K k Rs) → Prop
attribute [instance] Data.fA Data.fPt Data.fRec Data.fSlot Data.fCont Data.fIdx Data.fBody Data.fPos Data.fVv
  Data.fK Data.fRs Data.fld Data.ch Data.dPt Data.dPos Data.dVv Data.dK Data.dRs

namespace Data
open Classical
variable (M : Data)
abbrev Val := Vl M.K M.k M.Rs
abbrev Bs := Bas M.A M.Pt M.Val
abbrev Hs := Sp M.A M.Pt M.Val
def msg (β : M.Body) (i : ℕ) : M.Msg := M.vmsg (M.val i β none)
def colm (β : M.Body) (i : ℕ) (p : M.Pos) : M.Col := M.vcol (M.val i β (some p))
/-- A good pair, with the record ρ that fits. -/
def good (ρ : M.Rec) (c : M.Slot) (R : M.Cont) (f : ℕ → M.Pos → M.Col) (m : ℕ → M.Msg) (ch : ℕ → M.Val) : Prop :=
  (∀ i < M.rd (M.pt ρ 0), ch i ∉ M.B (M.pt ρ i) c R f m ch) ∧ M.Dn ρ m f ∧ M.fits ρ c R ch

structure Hyp : Prop where
  card : 4 ≤ Fintype.card M.K
  rd_pos : ∀ z, 0 < M.rd z
  rd_le : ∀ z, M.rd z ≤ M.r
  io_lt : ∀ z, M.node z → M.io z + 1 < M.rd z
  low_pt : ∀ ρ i j, j ≤ i → i < M.rd (M.pt ρ 0) → M.low (M.pt ρ i) j = M.pt ρ j
  lvl_pt : ∀ ρ i, i < M.rd (M.pt ρ 0) → M.lvl (M.pt ρ i) = i
  ok_ne : ∀ z, (M.ok z).Nonempty
  ok_a : ∀ z a a' x, (a, x) ∈ M.ok z → (a', x) ∈ M.ok z
  pos_sub : ∀ ρ β i, M.pos ρ β i ⊆ M.pl i
  fits_loc : ∀ ρ c R ch ch', (∀ i < M.rd (M.pt ρ 0), ch i = ch' i) → M.fits ρ c R ch → M.fits ρ c R ch'
  B_loc : ∀ z c R f f' m m' ch ch', (∀ i ≤ M.lvl z, f i = f' i) → (∀ i ≤ M.lvl z, m i = m' i) →
    (∀ i < M.lvl z, ch i = ch' i) →
    M.B z c R f m ch = M.B z c R f' m' ch'
  Om_loc : ∀ z c R f f' m m' ch ch', (∀ i ≤ M.lvl z, f i = f' i) → (∀ i ≤ M.lvl z, m i = m' i) →
    (∀ i < M.lvl z, ch i = ch' i) →
    M.Om z c R f m ch = M.Om z c R f' m' ch'
  check_dn : ∀ ρ β m f, M.Check ρ β → (∀ i < M.rd (M.pt ρ 0), M.msg β i = m i) →
    (∀ i < M.rd (M.pt ρ 0), ∀ p ∈ M.pos ρ β i, M.colm β i p = f i p) → M.Dn ρ m f
  check_dg : ∀ ρ β, M.Check ρ β → M.hdg (M.msg β 0) = M.dig (M.pt ρ 0)
  B_dens : ∀ z c R f m ch, ((M.ok z ∩ M.B z c R f m ch).card : ℝ) ≤ M.eps z * (M.ok z).card
  L : ∀ ρ c R f m ch, ¬ M.node (M.pt ρ 0) → M.good ρ c R f m ch →
    M.Rel R (m 0) (M.Ext (M.pt ρ (M.rd (M.pt ρ 0) - 1)) c R f m ch)
  valid_check : ∀ z c R Ω n, Ω ∈ M.valid z c R → M.has R n → M.Check (M.ent R n) (M.slice z n Ω)
  N : ∀ ρ c R f m ch, M.node (M.pt ρ 0) → M.good ρ c R f m ch →
    M.Om (M.pt ρ (M.io (M.pt ρ 0))) c R f m ch ∈ M.valid (M.pt ρ (M.io (M.pt ρ 0))) c R ∧
    M.sym (M.pt ρ (M.io (M.pt ρ 0) + 1)) c
      = (ch (M.io (M.pt ρ 0))).1 ⬝ᵥ M.Om (M.pt ρ (M.io (M.pt ρ 0))) c R f m ch
  dep_le : ∀ a, M.dep a ≤ M.d
  ALeaf : ∀ b, M.acc b → (M.node (M.pt (M.rc b.1 0) 0) ↔ M.bot)
  ABot : ∀ b, M.acc b → M.bot → ¬ M.has (M.ct b.1 0) (M.ix b.1 0)
  ANode : ∀ b, M.acc b → ∀ j < M.dep b.1, M.node (M.pt (M.rc b.1 (j + 1)) 0)
  AEnt : ∀ b, M.acc b → ∀ j < M.dep b.1,
    M.has (M.ct b.1 (j + 1)) (M.ix b.1 (j + 1)) ∧ M.ent (M.ct b.1 (j + 1)) (M.ix b.1 (j + 1)) = M.rc b.1 j
  AName : ∀ b, M.acc b → ∀ j ≤ M.dep b.1, M.name (M.pt (M.rc b.1 j) 0) (M.sl b.1 j) = M.hnm (M.ct b.1 j)
  AOk : ∀ b, M.acc b → ∀ j ≤ M.dep b.1, ∀ i < M.rd (M.pt (M.rc b.1 j) 0),
    b.2 (M.pt (M.rc b.1 j) i) ∈ M.ok (M.pt (M.rc b.1 j) i)
  AFits : ∀ b, M.acc b → ∀ j ≤ M.dep b.1,
    M.fits (M.rc b.1 j) (M.sl b.1 j) (M.ct b.1 j) fun i => b.2 (M.pt (M.rc b.1 j) i)
  ACheck : ∀ b, M.acc b → M.Check (M.rc b.1 (M.dep b.1)) (M.bd b.1)
  ADistinct : ∀ b, M.acc b → ∀ j ≤ M.dep b.1, ∀ j' ≤ M.dep b.1, M.pt (M.rc b.1 j) 0 = M.pt (M.rc b.1 j') 0 → j = j'

/-- Items (z₁, c, R), test sites, read sites, read labels, labels (read or top). -/
abbrev Item := M.Pt × M.Slot × M.Cont
abbrev TS := M.Pt × M.Slot
abbrev RS := M.Pt × M.Slot × M.Idx × M.Slot
abbrev RL := M.RS × M.Cont × M.Cont
abbrev Lab := M.RL ⊕ (M.Rec × M.Slot × M.Cont)
def item (a : M.A) (j : ℕ) : M.Item := (M.pt (M.rc a j) 0, M.sl a j, M.ct a j)
/-- The read site and the read label of v_j.  For j = 0 the index is no entry of the content, and c', R' repeat c, R. -/
def rs (a : M.A) (j : ℕ) : M.RS := (M.pt (M.rc a j) (M.io (M.pt (M.rc a j) 0)), M.sl a j, M.ix a j, M.sl a (j - 1))
def rl (a : M.A) (j : ℕ) : M.RL := (M.rs a j, M.ct a j, M.ct a (j - 1))
/-- The label whose child is v_j. -/
def lab (a : M.A) (j : ℕ) : M.Lab := if j < M.dep a then .inl (M.rl a (j + 1)) else .inr (M.rc a j, M.sl a j, M.ct a j)
def showT (β : M.TS) (a : M.A) : Prop :=
  ∃ j ≤ M.dep a, ∃ i < M.rd (M.pt (M.rc a j) 0), (M.pt (M.rc a j) i, M.sl a j) = β
def showR (β : M.RS) (a : M.A) : Prop := ∃ j ≤ M.dep a, M.node (M.pt (M.rc a j) 0) ∧ M.rs a j = β
/-- Predicates of Π_u and Π_λ. -/
def hasI (u : M.Item) (b : M.Bs) : Prop := M.acc b ∧ ∃ j ≤ M.dep b.1, M.item b.1 j = u
def hasL (l : M.Lab) (b : M.Bs) : Prop := M.acc b ∧ ∃ j ≤ M.dep b.1, M.lab b.1 j = l
/-- The path shows the read label l, with or without child. -/
def hasO (l : M.RL) (b : M.Bs) : Prop := M.acc b ∧ ∃ j ≤ M.dep b.1, M.node (M.pt (M.rc b.1 j) 0) ∧ M.rl b.1 j = l
/-- The label has a child. -/
def kid (l : M.RL) : Prop := M.has l.2.1 l.1.2.2.1
/-- The number of nodes on a path is at most dn. -/
def dn : ℕ := if M.bot then M.d + 1 else M.d
/-- r̄ = r(d+1). -/
def rb : ℝ := M.r * (M.d + 1)
def recL : M.Lab → M.Rec
  | .inl l => M.ent l.2.1 l.1.2.2.1
  | .inr t => t.1
def child : M.Lab → M.Item
  | .inl l => (M.pt (M.ent l.2.1 l.1.2.2.1) 0, l.1.2.2.2, l.2.2)
  | .inr t => (M.pt t.1 0, t.2.1, t.2.2)
def owner (l : M.RL) : M.Item := (M.low l.1.1 0, l.1.2.1, l.2.1)
/-- The record of the proof v with item u on the path. -/
def ru (u : M.Item) (a : M.A) : M.Rec := M.rc a (if h : ∃ j ≤ M.dep a, M.item a j = u then h.choose else 0)

variable {M} (h : M.Hyp)
include h
theorem Hyp.item_inj {b : M.Bs} (ac : M.acc b) {j j' : ℕ} (hj : j ≤ M.dep b.1) (hj' : j' ≤ M.dep b.1)
    (e : M.item b.1 j = M.item b.1 j') : j = j' := h.ADistinct b ac j hj j' hj' (congrArg Prod.fst e)
theorem Hyp.ru_item {b : M.Bs} (ac : M.acc b) {j : ℕ} (hj : j ≤ M.dep b.1) :
    M.ru (M.item b.1 j) b.1 = M.rc b.1 j := by
  have ex : ∃ j' ≤ M.dep b.1, M.item b.1 j' = M.item b.1 j := ⟨j, hj, rfl⟩
  rw [ru, dif_pos ex, h.item_inj ac ex.choose_spec.1 hj ex.choose_spec.2]
theorem Hyp.lab_spec {b : M.Bs} (ac : M.acc b) (j : ℕ) :
    M.recL (M.lab b.1 j) = M.rc b.1 j ∧ M.child (M.lab b.1 j) = M.item b.1 j := by
  unfold lab; split_ifs with l
  · have e := (h.AEnt b ac j l).2
    exact ⟨e, by simp only [child, rl, rs, e, item, Nat.add_sub_cancel]⟩
  · exact ⟨rfl, rfl⟩
theorem Hyp.owner_rl {a : M.A} {j : ℕ} (nd : M.node (M.pt (M.rc a j) 0)) : M.owner (M.rl a j) = M.item a j := by
  simp only [owner, rl, rs, item, h.low_pt _ _ 0 (Nat.zero_le _) ((Nat.lt_succ_self _).trans (h.io_lt _ nd))]
omit h in
theorem hasL_inl {l : M.RL} {b : M.Bs} : M.hasL (.inl l) b ↔ M.acc b ∧ ∃ j < M.dep b.1, M.rl b.1 (j + 1) = l := by
  refine and_congr_right' ⟨fun ⟨j, _, e⟩ => ?_, fun ⟨j, hj, e⟩ => ⟨j, hj.le, by rw [lab, if_pos hj, e]⟩⟩
  unfold lab at e; split_ifs at e with c
  exact ⟨j, c, Sum.inl.inj e⟩
theorem Hyp.hasL_child {l : M.Lab} {b : M.Bs} (hl : M.hasL l b) :
    M.hasI (M.child l) b ∧ M.ru (M.child l) b.1 = M.recL l := by
  obtain ⟨ac, j, hj, rfl⟩ := hl
  rw [(h.lab_spec ac j).1, (h.lab_spec ac j).2]
  exact ⟨⟨ac, j, hj, rfl⟩, h.ru_item ac hj⟩
theorem Hyp.hasL_uniq {l l' : M.Lab} {b : M.Bs} (hl : M.hasL l b) (hl' : M.hasL l' b)
    (e : M.child l = M.child l') : l = l' := by
  obtain ⟨ac, j, hj, rfl⟩ := hl
  obtain ⟨_, j', hj', rfl⟩ := hl'
  rw [(h.lab_spec ac j).2, (h.lab_spec ac j').2] at e
  rw [h.item_inj ac hj hj' e]
theorem Hyp.hasO_owner {l : M.RL} {b : M.Bs} (hl : M.hasO l b) :
    M.hasI (M.owner l) b ∧ M.pt (M.ru (M.owner l) b.1) (M.io (M.owner l).1) = l.1.1 ∧ M.showR l.1 b.1 := by
  obtain ⟨ac, j, hj, nd, rfl⟩ := hl
  rw [h.owner_rl nd, h.ru_item ac hj]
  exact ⟨⟨ac, j, hj, rfl⟩, rfl, j, hj, nd, rfl⟩
theorem Hyp.hasL_ne {l : M.RL} {b : M.Bs} (hl : M.hasL (.inl l) b) : (M.owner l).1 ≠ (M.child (.inl l)).1 := by
  obtain ⟨ac, j, hj, rfl⟩ := hasL_inl.1 hl
  have c := (h.lab_spec ac j).2
  rw [lab, if_pos hj] at c
  rw [h.owner_rl (h.ANode b ac j hj), c]
  exact fun e => by have := h.ADistinct b ac _ hj _ hj.le e; omega
theorem Hyp.hasL_iff {l : M.RL} {b : M.Bs} : M.hasL (.inl l) b ↔ M.kid l ∧ M.hasO l b := by
  rw [hasL_inl]
  constructor
  · rintro ⟨ac, j, hj, rfl⟩
    exact ⟨(h.AEnt b ac j hj).1, ac, j + 1, hj, h.ANode b ac j hj, rfl⟩
  · rintro ⟨k, ac, _ | j, hj, nd, rfl⟩
    · exact absurd k (h.ABot b ac ((h.ALeaf b ac).1 nd))
    · exact ⟨ac, j, hj, rfl⟩
theorem Hyp.owner_uniq {l l' : M.RL} {b : M.Bs} (hl : M.hasO l b) (hl' : M.hasO l' b)
    (e : (M.owner l).1 = (M.owner l').1) : l = l' := by
  obtain ⟨ac, j, hj, nd, rfl⟩ := hl
  obtain ⟨_, j', hj', nd', rfl⟩ := hl'
  rw [h.owner_rl nd, h.owner_rl nd'] at e
  rw [h.ADistinct b ac j hj j' hj' e]
/-- Indices of nodes on an accepted path. -/
theorem Hyp.node_idx {b : M.Bs} (ac : M.acc b) {j : ℕ} (hj : j ≤ M.dep b.1) (nd : M.node (M.pt (M.rc b.1 j) 0)) :
    ∃ k < M.dn, M.d - k = j := by
  have := h.dep_le b.1
  refine ⟨M.d - j, ?_, by omega⟩
  unfold dn; split_ifs with c
  · omega
  · have : j ≠ 0 := by rintro rfl; exact c ((h.ALeaf b ac).1 nd)
    omega
theorem Hyp.hasI_ru {u : M.Item} {b : M.Bs} (hu : M.hasI u b) : ∃ j ≤ M.dep b.1, M.item b.1 j = u ∧
    M.ru u b.1 = M.rc b.1 j ∧ M.pt (M.ru u b.1) 0 = u.1 := by
  obtain ⟨ac, j, hj, rfl⟩ := hu
  exact ⟨j, hj, rfl, h.ru_item ac hj, by rw [h.ru_item ac hj]; rfl⟩
end Data

end QuantumRewinding.WideBottomModel
