import LowDegreePcd.ClosedStatements
/-! Rounds without a challenge and an index fixed in advance: a sufficient condition, and a toy with children
at every depth up to d. -/
namespace LowDegreeOracle
open Finset Classical
noncomputable section
theorem Pre.rnd_tr {α β C D : Type*} (g : α → β) (cv : α → D) (p : Pre α C) : ((p.recoin cv).map g).rnd = p.rnd := by
  induction p with
  | start => rfl
  | next _ _ _ ih => exact congrArg (· + 1) ih
/-- in the typed format the type of a head gives its round, so a round with no bad challenge may be silent -/
theorem Shape.parse_rnd {T0 Dig Sym Sym' Y D : Type*} [PartialOrder T0] {b s : ℕ} (S : Shape T0 s) (dat : Call T0 Dig Sym b s → Sym') (τ : Y → Dig) {q} {cv : _ → D}
    {a : Call T0 Dig Sym b s} {p φ r} (hr : r ≤ S.l φ) (ha : a.1 = S.rt φ r)
    (h : (S.fmtD dat τ).parseHeads q cv a = some p) : p.rnd = r := by
  have key : ∀ sk, (S.fmtD dat τ).ChHeads q sk → ∀ r ≤ S.l φ, sk.top.1 = S.rt φ r → sk.rnd = r := by
    intro sk k
    induction k with
    | @start a k =>
      intro r hr e
      have z := (S.round_iff (τ := τ) (.inl k)).1
      have k' : S.kind a.1 = .first := by simpa only [Shape.fmtD, Shape.fmt, z, if_true] using k
      rw [show a.1 = S.rt φ r from e, S.kind_rt hr] at k'
      split_ifs at k' with c
      exact c.symm
    | @next p y a _ l k ih =>
      intro r hr e
      have z := (S.round_iff (τ := τ) (.inr k)).1
      have k' : S.kind a.1 = .abs := by simpa only [Shape.fmtD, Shape.fmt, z, if_true] using k
      rw [show a.1 = S.rt φ r from e, S.kind_rt hr] at k'
      split_ifs at k' with c
      have t : S.prev a.1 = p.top.1 := congrArg Prod.fst l.2.1
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero c
      rw [show a.1 = S.rt φ (r+1) from e, S.prev_rt φ r hr] at t
      exact congrArg (· + 1) (ih r (by omega) t.symm)
  unfold Fmt1.parseHeads at h
  split_ifs at h with c
  cases h
  exact (Pre.rnd_tr ..).trans (key _ c.choose_spec.1 r hr (by rw [c.choose_spec.2, ha]))

namespace Silent
variable {F Φ Y Dig C Pt : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y]
/-- a proof is one point that lists the digests of the points below it -/
abbrev W (Dig : Type*) (d : ℕ) := {l : List Dig // l.length ≤ d}
instance (d) [Fintype Dig] : Fintype (W Dig d) :=
  have : Finite {l : List Dig // l.length ≤ d} := (List.finite_length_le Dig d).to_subtype
  Fintype.ofFinite _
variable {d : ℕ} (Lc : Locator F Φ (W Dig d) Pt) (τ : Y → Dig) (kap : Y → C) (η : ℝ) (hη : ∀ σ, P (fun y => τ y = σ) ≤ η)
def child : W Dig d → List (W Dig d × Dig)
  | ⟨y :: l, h⟩ => [(⟨l, by simp at h; omega⟩, y)]
  | _ => []
def Tr (f : Φ →ₗ[F] Y) : (l : List Dig) → l.length ≤ d → Prop
  | [], _ => True
  | y :: l, h => τ (f (Lc.e ⟨l, by simp at h; omega⟩)) = y ∧ Tr f l (by simp at h; omega)
/-- rows fix the digest only -/
def iop : IOPBlocks F Φ Y Unit (W Dig d) Unit Unit (W Dig d) (W Dig d) (W Dig d) C Pt Lc.ev where
  pI := []
  aI := ()
  enc _ _ := none
  kap := kap
  V x z p _ := p.first [] = some z ∧ z = x
  tru f z := Tr Lc τ f z.1 z.2
  Valid f _ x c := c = x ∧ Tr Lc τ f c.1 c.2
  gates c := (child c).map fun r => (Lc.cube r.1, fun y => τ y = r.2)
  δ := η
  gate_den c g hg := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg
    exact hη _
  Ext p := (p.first []).getD ⟨[], Nat.zero_le _⟩
  u := 0
  J _ := ∅
  J_card _ := le_rfl
  Bad _ _ _ := False
  Bad_meas _ _ _ _ _ h := h
  ε := 0
  Bad_den _ _ := P_false.le
  sound f _ x z p' p _ v r _ _ _ t := by
    rw [r.first _ _ v.1, Option.getD_some]
    refine ⟨⟨v.2, t⟩, fun g hg => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    match z, hr, t with
    | ⟨y :: l, h⟩, hr, t =>
      obtain rfl := List.mem_singleton.1 hr
      exact t.1
  u' := 0
  tree _ := False
  Jc _ _ := ∅
  Jt _ _ := ∅
  Jc_card _ _ := le_rfl
  Jt_card _ _ := le_rfl
  lag _ := .inl rfl
def pcd : PCDBlocks F Φ Y Unit (W Dig d) Unit Unit (W Dig d) (W Dig d) (W Dig d) C Pt (W Dig d) Dig Unit where
  Lc := Lc
  O := iop Lc τ kap η hη
  M := { τ := τ, ty := fun _ => (), slot := fun _ _ => none, slot_lt := fun _ _ _ h => nomatch h
         data := id, kind := fun _ => .first, lk := fun _ => () }
  o := 0
  hd := id
  blk _ a := a
  hd_hd _ := rfl
  slot_hd _ := rfl
  head_ty _ _ _ _ := rfl
  round_hd _ _ := rfl
  hd_blk _ _ _ := rfl
  blk_inj _ _ _ _ _ := rfl
  tree_kind _ h := h.elim
  key _ _ := τ 0
  which _ := ()
  kids _ c := (child c).map fun r => (r.1, r.1, r.1, fun _ _ => kap 0)
  mute _ := True
  mute_ok _ _ _ _ _ _ _ _ := id
  plain := True
  plain_ok _ _ _ := rfl
lemma accept {q : Db (W Dig d) Y} {a y} (h : q a = some y) : (pcd Lc τ kap η hη).Accept q a a a fun _ _ => kap 0 :=
  ⟨.start a, .start fun p => if p = [] then some a else none, .start rfl, rfl, ⟨y, h⟩, trivial,
    fun _ => ⟨y, h, if_pos trivial⟩, .start fun p s e => by
      split_ifs at e with c
      cases e; subst c; exact ⟨_, .nil _, rfl⟩, ⟨rfl, rfl⟩, .inl trivial⟩
theorem closed : (pcd Lc τ kap η hη).Closed id := by
  intro f x c v k hk
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hk
  match c, hr, v with
  | ⟨y :: l, h⟩, hr, v =>
    obtain rfl := List.mem_singleton.1 hr
    exact ⟨rfl, v.2.2, accept Lc τ kap η hη (PCDBlocks.tab_some.2 ⟨⟨_, List.mem_singleton.2 rfl, rfl⟩, rfl⟩)⟩
def reads : (pcd Lc τ kap η hη).Reads where
  encx x p := if p = [] then some x else none
  stmt p := ((p.first []).getD ⟨[], Nat.zero_le _⟩, (p.first []).getD ⟨[], Nat.zero_le _⟩)
  reads x z p' ρ v pos s e := by
    dsimp only at e
    split_ifs at e with c
    cases e; subst c; exact v.2 ▸ v.1
  bind x z p' p ρ v r := by rw [r.first _ _ v.1, Option.getD_some, v.2]
  injx x x' m a b := Option.some.inj ((a [] x (by simp)).symm.trans (b [] x' (by simp)))
  inji _ _ _ _ _ := rfl
/-- for every f and k ≤ d there is an accepted true claim of length k -/
theorem deep (f : Φ →ₗ[F] Y) (k : ℕ) (hk : k ≤ d) : ∃ x : W Dig d, x.1.length = k ∧
    (pcd Lc τ kap η hη).Accept ((pcd Lc τ kap η hη).tab f fun _ => True) x x x (fun _ _ => kap 0) ∧
    (pcd Lc τ kap η hη).O.tru f x := by
  have : ∃ l h, l.length = k ∧ Tr Lc τ f l h := by
    induction k with
    | zero => exact ⟨[], hk, rfl, trivial⟩
    | succ k ih =>
      obtain ⟨l, h, e, t⟩ := ih (by omega)
      exact ⟨τ (f (Lc.e ⟨l, h⟩)) :: l, by simp; omega, by simp [e], rfl, t⟩
  obtain ⟨l, h, e, t⟩ := this
  exact ⟨⟨l, h⟩, e, accept Lc τ kap η hη (PCDBlocks.tab_some.2 ⟨trivial, rfl⟩), t⟩
/-- a good trace for a statement of length k + 1 has a child of length k -/
theorem kid {f y l h c} (v : (pcd Lc τ kap η hη).O.Valid f () ⟨y :: l, h⟩ c) :
    ∃ n ∈ (pcd Lc τ kap η hη).kids ⟨y :: l, h⟩ c, n.1.1 = l := by
  obtain rfl : c = _ := v.1
  exact ⟨_, List.mem_singleton.2 rfl, rfl⟩
end Silent
end
end LowDegreeOracle
#print axioms LowDegreeOracle.Shape.parse_rnd
#print axioms LowDegreeOracle.Silent.closed
#print axioms LowDegreeOracle.Silent.deep
#print axioms LowDegreeOracle.Silent.kid
