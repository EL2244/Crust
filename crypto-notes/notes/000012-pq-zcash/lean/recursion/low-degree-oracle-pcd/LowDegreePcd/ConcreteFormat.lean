import LowDegreePcd.Wiring
/-! Non-vacuity of PCDBlocks: a concrete typed format, closure (Closed) for circuits that run V0 on their rows,
and completeness of the compiler. -/
namespace LowDegreeOracle
open Finset Classical Module
noncomputable section

/-- T0 = types; pos t t' = the slot of a type-t point that holds a type-t' digest; rt φ r = type of round
r+1 in format φ; slot c0 holds the nonce (first round) or the chain value -/
structure Shape (T0 : Type*) [PartialOrder T0] (s : ℕ) where
  pos : T0 → T0 → Option (Fin s)
  pos_lt : ∀ t t' a, pos t t' = some a → t' < t
  pos_inj : ∀ t t' t'' a, pos t t' = some a → pos t t'' = some a → t' = t''
  kind : T0 → Kind
  l : ℕ → ℕ
  rt : ℕ → ℕ → T0
  rnd : T0 → ℕ
  rnd_rt : ∀ φ, ∀ r ≤ l φ, rnd (rt φ r) = r
  prev : T0 → T0
  prev_rt : ∀ φ, ∀ r < l φ, prev (rt φ (r+1)) = rt φ r
  c0 : Fin s
  k0 : ∀ φ, kind (rt φ 0) = .first
  kS : ∀ φ, ∀ r < l φ, kind (rt φ (r+1)) = .abs
  chain : ∀ φ, ∀ r < l φ, pos (rt φ (r+1)) (rt φ r) = some c0

/-- two formats over one index leaf 0: rounds 1, 2 and rounds 3, 4, 5 -/
def twoFormats : Shape (Fin 6) 2 where
  pos t t' := if (t = 1 ∨ t = 3) ∧ t' = 0 then some 1
    else if t ≠ 1 ∧ t ≠ 3 ∧ t.1 = t'.1 + 1 then some 0 else none
  pos_lt := by decide
  pos_inj := by decide
  kind t := if t = 0 then .other else if t = 1 ∨ t = 3 then .first else .abs
  l φ := if φ = 0 then 1 else 2
  rt φ r := if φ = 0 then (if r = 0 then 1 else 2) else if r = 0 then 3 else if r = 1 then 4 else 5
  rnd t := if t ≤ 2 then t.1 - 1 else t.1 - 3
  rnd_rt φ r h := by split_ifs at h with c <;> simp only [c, if_true, if_false] <;> interval_cases r <;> rfl
  prev t := t - 1
  prev_rt φ r h := by split_ifs at h with c <;> simp only [c, if_true, if_false] <;> interval_cases r <;> rfl
  c0 := 0
  k0 φ := by by_cases c : φ = 0 <;> simp only [c, if_true, if_false] <;> rfl
  kS φ r h := by split_ifs at h with c <;> simp only [c, if_true, if_false] <;> interval_cases r <;> rfl
  chain φ r h := by split_ifs at h with c <;> simp only [c, if_true, if_false] <;> interval_cases r <;> rfl

/-- a call: type, block, slots, data -/
abbrev Call (T0 Dig Sym : Type*) (b s : ℕ) := T0 × Fin (b+1) × (Fin s → Dig) × Sym

namespace Shape
variable {T0 Dig Sym Y : Type*} [PartialOrder T0] {b s : ℕ} (S : Shape T0 s)
def fmt (b : ℕ) (Sym : Type*) (τ : Y → Dig) : Fmt1 (Call T0 Dig Sym b s) (T0 × Fin (b+1)) Sym Y Dig where
  τ := τ
  ty w := (w.1, w.2.1)
  slot w t := if t.2 = 0 then (S.pos w.1 t.1).map w.2.2.1 else none
  slot_lt w t d h := by
    split_ifs at h with c
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 h
    exact Prod.lt_iff.2 (.inl ⟨S.pos_lt _ _ a ha, c ▸ Fin.zero_le _⟩)
  data w := w.2.2.2
  kind w := if w.2.1 = 0 then S.kind w.1 else .other
  lk w := (S.prev w.1, 0)
/-- the symbol that the IOP reads at a point is any function of the point, so slot words may hold data -/
def fmtD {Sym' : Type*} (dat : Call T0 Dig Sym b s → Sym') (τ : Y → Dig) :
    Fmt1 (Call T0 Dig Sym b s) (T0 × Fin (b+1)) Sym' Y Dig :=
  { S.fmt b Sym τ with data := dat }
def hd (w : Call T0 Dig Sym b s) : Call T0 Dig Sym b s := if S.kind w.1 = .other then w else (w.1, 0, w.2.2)
theorem hd_of_zero {w : Call T0 Dig Sym b s} (h : w.2.1 = 0) : S.hd w = w := by
  unfold hd; split_ifs
  · rfl
  · rw [← h]
theorem round_iff {τ : Y → Dig} {w : Call T0 Dig Sym b s} (h : (S.fmt b Sym τ).Round w) :
    w.2.1 = 0 ∧ S.kind w.1 ≠ .other := by
  unfold Fmt1.Round fmt at h
  by_cases c : w.2.1 = 0
  · simp only [c, if_true] at h
    exact ⟨c, fun e => by simp [e] at h⟩
  · simp [c] at h
theorem kind_rt {φ r} (h : r ≤ S.l φ) : S.kind (S.rt φ r) = if r = 0 then .first else .abs := by
  cases r with
  | zero => exact S.k0 φ
  | succ r => exact S.kS φ r h

variable {F Φ Ix St Wit Cl C Pt N : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
  [Fintype Y]
/-- The compiled scheme, for any locator and any IOPBlocks whose lag trees are tree types. Rounds marked mute
draw no challenge, and plain says that the index is fixed in advance. -/
def scheme {Sym' : Type*} (Lc : Locator F Φ (Call T0 Dig Sym b s) Pt)
    (O : IOPBlocks F Φ Y (T0 × Fin (b+1)) Sym' (Fin (b+1)) Ix St Wit Cl C Pt Lc.ev)
    (ht : ∀ t, O.tree t → S.kind t.1 = .other) (τ : Y → Dig) (o : Call T0 Dig Sym b s → Y)
    (key : St → N → Dig) (which : St → N)
    (kids : St → Wit → List (St × Cl × Call T0 Dig Sym b s × (Call T0 Dig Sym b s → Fin (b+1) → C)))
    (dat : Call T0 Dig Sym b s → Sym') (mute : Call T0 Dig Sym b s → Prop)
    (hm : ∀ a q cv p f ρ, mute a → (S.fmtD dat τ).parseHeads q cv a = some p → ¬ O.Bad f p ρ)
    (plain : Prop) (hp : plain → ∀ ix pos, O.enc ix pos = none) :
    PCDBlocks F Φ Y (T0 × Fin (b+1)) Sym' (Fin (b+1)) Ix St Wit Cl C Pt (Call T0 Dig Sym b s) Dig N where
  Lc := Lc
  O := O
  M := S.fmtD dat τ
  o := o
  hd := S.hd
  blk i a := (a.1, i, a.2.2)
  hd_hd x := by
    by_cases c : S.kind x.1 = .other <;> simp [hd, c]
  slot_hd x := by unfold hd; split_ifs <;> rfl
  head_ty w d x h := S.hd_of_zero (by
    by_contra c
    simp [fmtD, fmt, c] at h)
  round_hd a h := S.hd_of_zero (S.round_iff (τ := τ) h).1
  hd_blk a i h := by
    obtain ⟨h1, h2⟩ := S.round_iff (τ := τ) h
    simp only [hd, h2, if_false]; rw [← h1]
  blk_inj a _ i j e := congrArg (fun w : Call T0 Dig Sym b s => w.2.1) e
  tree_kind w h := by
    simp only [fmtD, fmt]; split_ifs
    · exact ht _ h
    · rfl
  key := key
  which := which
  kids := kids
  mute := mute
  mute_ok := hm
  plain := plain
  plain_ok := hp
/-- symbols are the data words, every round draws a challenge, and the index is hashed -/
def pcd (Lc : Locator F Φ (Call T0 Dig Sym b s) Pt)
    (O : IOPBlocks F Φ Y (T0 × Fin (b+1)) Sym (Fin (b+1)) Ix St Wit Cl C Pt Lc.ev)
    (ht : ∀ t, O.tree t → S.kind t.1 = .other) (τ : Y → Dig) (o : Call T0 Dig Sym b s → Y)
    (key : St → N → Dig) (which : St → N)
    (kids : St → Wit → List (St × Cl × Call T0 Dig Sym b s × (Call T0 Dig Sym b s → Fin (b+1) → C))) :=
  S.scheme Lc O ht τ o key which kids (·.2.2.2) (fun _ => False) (fun _ _ _ _ _ _ h => h.elim) False False.elim

/-! ### completeness -/
/-- one point of each type, every slot filled with the digest below -/
def Honest (h : Call T0 Dig Sym b s → Dig) (nd : T0 → Call T0 Dig Sym b s) : Prop :=
  ∀ t, (nd t).1 = t ∧ (nd t).2.1 = 0 ∧ ∀ t' a, S.pos t t' = some a → (nd t).2.2.1 a = h (nd t')
/-- any prover strategy (data may depend on all lower points, so on earlier coins) can be hashed -/
theorem honest_exists [Finite T0] (h : Call T0 Dig Sym b s → Dig) (pad : T0 → Fin s → Dig)
    (dat : ∀ t, (∀ t', t' < t → Call T0 Dig Sym b s) → Sym) :
    ∃ nd, S.Honest h nd ∧ ∀ t, (nd t).2.2.2 = dat t (fun t' _ => nd t') ∧
      ∀ a, (∀ t', S.pos t t' ≠ some a) → (nd t).2.2.1 a = pad t a := by
  let G : ∀ t, (∀ t', t' < t → Call T0 Dig Sym b s) → Call T0 Dig Sym b s := fun t r =>
    (t, 0, fun a => if c : ∃ t', S.pos t t' = some a then h (r _ (S.pos_lt _ _ _ c.choose_spec)) else pad t a,
      dat t r)
  have e := fun t => WellFounded.fix_eq (wellFounded_lt (α := T0)) G t
  refine ⟨(wellFounded_lt (α := T0)).fix G, fun t => ?_, fun t => ?_⟩
  · refine ⟨by rw [e], by rw [e], fun t' a p => ?_⟩
    have c : ∃ t', S.pos t t' = some a := ⟨t', p⟩
    rw [e t]
    simp only [G, dif_pos c]
    congr 2
    exact S.pos_inj _ _ _ _ c.choose_spec p
  · refine ⟨by rw [e t], fun a n => ?_⟩
    rw [e t]
    exact dif_neg fun ⟨t', p⟩ => n t' p
/-- the type reached along a path -/
def walk : T0 → List (T0 × Fin (b+1)) → Option T0
  | t, [] => some t
  | t, u :: p => if u.2 = 0 ∧ (S.pos t u.1).isSome then walk u.1 p else none
def word (nd : T0 → Call T0 Dig Sym b s) (t : T0) : Word (T0 × Fin (b+1)) Sym :=
  fun p => (S.walk t p).map fun u => (nd u).2.2.2
variable (φ : ℕ)
def skel (nd : T0 → Call T0 Dig Sym b s) : ℕ → Pre (Call T0 Dig Sym b s) Unit
  | 0 => .start (nd (S.rt φ 0))
  | r+1 => .next (skel nd r) () (nd (S.rt φ (r+1)))
/-- the IOP transcript of the honest points -/
def script {D : Type*} (nd : T0 → Call T0 Dig Sym b s) (cv : Call T0 Dig Sym b s → D) :
    ℕ → Pre (Word (T0 × Fin (b+1)) Sym) D
  | 0 => .start (S.word nd (S.rt φ 0))
  | r+1 => .next (script nd cv r) (cv (nd (S.rt φ r))) (S.word nd (S.rt φ (r+1)))
theorem skel_top (nd : T0 → Call T0 Dig Sym b s) (r) : (S.skel φ nd r).top = nd (S.rt φ r) := by cases r <;> rfl
theorem skel_first (nd : T0 → Call T0 Dig Sym b s) (r) : (S.skel φ nd r).first = nd (S.rt φ 0) := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

section
variable {S φ} {τ : Y → Dig} {H : Call T0 Dig Sym b s → Y} {nd : T0 → Call T0 Dig Sym b s}
  (hn : S.Honest (fun w => τ (H w)) nd) {q : Db (Call T0 Dig Sym b s) Y} (hq : ∀ t, q (nd t) = some (H (nd t)))
omit [AddCommGroup Y] [Fintype Y]
include hn in
theorem slot_nd {t t' a} (p : S.pos t t' = some a) :
    (S.fmt b Sym τ).slot (nd t) (t', 0) = some (τ (H (nd t'))) := by
  simp [fmt, (hn t).1, p, (hn t).2.2 t' a p]
include hn in
theorem ty_nd (t) : (S.fmt b Sym τ).ty (nd t) = (t, 0) := Prod.ext (hn t).1 (hn t).2.1
include hn hq
theorem reach (p) : ∀ t u, S.walk t p = some u → (S.fmt b Sym τ).Reach q (nd t) p (nd u) := by
  induction p with
  | nil => intro t u h; cases h; exact .nil _
  | cons v p ih =>
    intro t u h
    obtain ⟨t', i⟩ := v
    simp only [walk] at h
    split_ifs at h with c
    obtain ⟨rfl, c⟩ := c
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 c
    exact .cons ⟨_, slot_nd hn ha, ty_nd hn t', _, hq t', rfl⟩ (ih t' u h)
theorem under {m t} (h : m.Sub (S.word nd t)) : (S.fmt b Sym τ).Under q m (nd t) := fun p d x => by
  obtain ⟨u, a, c⟩ := Option.map_eq_some_iff.1 (h p d x)
  exact ⟨nd u, reach hn hq p t u a, c⟩
theorem chHeads : ∀ r ≤ S.l φ, (S.fmt b Sym τ).ChHeads q (S.skel φ nd r)
  | 0, _ => .start (by simp [fmt, (hn _).1, (hn _).2.1, S.k0])
  | r+1, h => .next (y := H (nd (S.rt φ r))) (chHeads r (by omega)) (by
      rw [skel_top]
      refine ⟨hq _, ?_, ?_⟩
      · rw [ty_nd hn]; simp [fmt, (hn _).1, S.prev_rt φ r h]
      · rw [ty_nd hn]; exact slot_nd hn (S.chain φ r h)) (by simp [fmt, (hn _).1, (hn _).2.1, S.kS φ r h])
theorem rel {D : Type*} (cv : Call T0 Dig Sym b s → D) : ∀ r p', Pre.Rel Word.Sub p' (S.script φ nd cv r) →
    Pre.Rel ((S.fmt b Sym τ).Under q) p' ((S.skel φ nd r).recoin cv)
  | 0, _, .start a => .start (under hn hq a)
  | r+1, _, .next a c => by
      simp only [skel, Pre.recoin, skel_top]
      exact .next (rel cv r _ a) (under hn hq c)
end

/-- for EVERY f: if the IOP verifier accepts opened parts p' of the honest transcript, the
compiled verifier accepts on any true table that holds the honest cells, and the key is indexed -/
theorem complete (Lc : Locator F Φ (Call T0 Dig Sym b s) Pt)
    (O : IOPBlocks F Φ Y (T0 × Fin (b+1)) Sym (Fin (b+1)) Ix St Wit Cl C Pt Lc.ev) (ht τ o) (key : St → N → Dig)
    (which kids) (f : Φ →ₗ[F] Y) (nd) (X : Call T0 Dig Sym b s → Prop) (x z p' tI tK a) :
    let Z := S.pcd Lc O ht τ o key which kids
    S.Honest (Z.dig f) nd → (∀ t i, X (Z.blk i (nd t))) →
    Pre.Rel Word.Sub p' (S.script φ nd (Z.cv f) (S.l φ)) → O.V x z p' (Z.cv f (nd (S.rt φ (S.l φ)))) →
    S.walk (S.rt φ 0) O.pI = some tI → O.aI = (tK, 0) → S.pos tI tK = some a →
    key x (which x) = Z.dig f (nd tK) →
    Z.Accept (Z.tab f X) x z (nd (S.rt φ (S.l φ))) (Z.cv f) ∧
      ∀ ix, (O.enc ix).Sub (S.word nd tK) → ∃ r, Z.M.Inv (Z.tab f X) O.aI (key x (which x)) r ∧
        Z.M.Under (Z.tab f X) (O.enc ix) r := by
  intro Z hn hX r v w1 w2 w3 w4
  replace hn : S.Honest (fun w => τ (Z.val f w)) nd := hn
  have hq : ∀ t, Z.tab f X (nd t) = some (Z.val f (nd t)) := fun t =>
    PCDBlocks.tab_some.2 ⟨hX t (nd t).2.1, rfl⟩
  have co : ∀ t, Z.Coins (Z.tab f X) (Z.cv f) (nd t) := fun t i => ⟨_, PCDBlocks.tab_some.2 ⟨hX t i, rfl⟩, rfl⟩
  have bl : ∀ r, (S.skel φ nd r).Below (Z.Coins (Z.tab f X) (Z.cv f)) := fun r => by
    induction r with
    | zero => trivial
    | succ r ih => exact ⟨ih, by rw [skel_top]; exact co _⟩
  refine ⟨⟨S.skel φ nd (S.l φ), p', chHeads hn hq _ le_rfl, S.skel_top _ _ _, ⟨_, hq _⟩, bl _, co _, rel hn hq _ _ _ r, v,
    .inr ⟨nd tI, ?_, ?_⟩⟩, fun ix h => ⟨nd tK, ⟨(ty_nd hn tK).trans w2.symm, _, hq _, w4.symm⟩, under hn hq h⟩⟩
  · rw [skel_first]; exact reach hn hq _ _ _ w1
  · show (S.fmt b Sym τ).slot _ O.aI = some (key x (which x))
    rw [w2, w4]; exact slot_nd hn w3
end Shape

section ld
variable {K σ J N Cn T0 Dig Sym Ix St Wit Co Nm : Type*} [Field K] [Fintype K] [Fintype J] [Fintype N]
  [Fintype Cn] [Fintype σ] [PartialOrder T0] [Fintype T0] [Fintype Dig] [Fintype Sym] [Inhabited Wit] {b s d : ℕ}
  (S : Shape T0 s) (bits : Call T0 Dig Sym b s → σ → Bool) (hb : Function.Injective bits) (hd : 3 ≤ d) (B B' : ℕ)
  (t1 : T0) (h1 : S.kind t1 = .other) (L L' : ℕ) (lamW : Word (T0 × Fin (b+1)) Sym → List Wit)
  (hL : ∀ m, (lamW m).length ≤ L) (lamP : Word (T0 × Fin (b+1)) Sym → Finset (Polynomial K))
  (hL' : ∀ m, (lamP m).card ≤ L') (k0 : (Fin (b+1) → Co) → Cn) (k1 : (Fin (b+1) → Co) → K) (c0 : Cn)
  {g : Gate1 K J N Cn} (rows : Wit → Rows1 σ g) (Ts : Finset K) (hT : Ts.card = Fintype.card σ * d * g.e + 1)
  (X : ProxBlocks ((layCurve (t1, 0) L L' lamW hL lamP hL' k0 k1 c0).step1 (MvPolynomial.restrictDegree σ K d) 0 _
    (Fintype.card σ * d) td_of_indiv rows) Ix St) (μ ε0 : ℝ)
  (m0 : ∀ c, P (fun y : Fin (b+1) → J → K => k0 (X.kap ∘ y) = c) ≤ μ)
  (m1 : ∀ c, P (fun y : Fin (b+1) → J → K => k1 (X.kap ∘ y) = c) ≤ μ)
  (hε : ∀ p, X.ε0 p ≤ if p.rnd ≤ 1 then 0 else ε0) (τ : (J → K) → Dig) (key : St → Nm → Dig) (which : St → Nm)
  (kids : St → Wit → List (St × ((σ → K) × (J → K)) × Call T0 Dig Sym b s ×
    (Call T0 Dig Sym b s → Fin (b+1) → Co)))

/-- the individual model, d ≥ 3, oneCurveIop, the typed format -/
def ldPCD := S.pcd (locIndiv bits hb hd B B')
  (oneCurveIop (t1, 0) L L' lamW hL lamP hL' k0 k1 c0 _ 0 _ _ td_of_indiv rows Ts hT X le_rfl (fun _ => by simp)
    μ ε0 m0 m1 hε) (fun t (e : t = (t1, 0)) => e ▸ h1) τ 0 key which kids

/-- the table of calls that a trace's rows claim -/
def rowTab (c : Wit) : Db (Call T0 Dig Sym b s) (J → K) := fun w =>
  if h : ∃ n, (rows c).x n = pt K (bits w) then some ((rows c).y h.choose) else none

/-- **Closure**: a circuit that copies the keys, has each child's (Z, v) as a row and runs V0 on its rows -/
theorem ld_closed (ixs : Nm → Ix) :
    let Z := ldPCD S bits hb hd B B' t1 h1 L L' lamW hL lamP hL' k0 k1 c0 rows Ts hT X μ ε0 m0 m1 hε τ key which kids
    (∀ x c, X.Circ (ixs (which x)) x c → ∀ k ∈ kids x c, key k.1 = key x ∧
      (∃ n, (rows c).x n = k.2.1.1 ∧ (rows c).y n = k.2.1.2) ∧
      Z.Accept (rowTab bits rows c) k.1 k.2.1 k.2.2.1 k.2.2.2) → Z.Closed ixs := by
  intro Z h
  refine Z.closed_of_wired X.Circ _ (gate_iop_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ts hT X le_rfl (fun _ => by simp)
    μ ε0 m0 m1 hε) ixs fun x c hc k hk => ?_
  obtain ⟨a1, a2, a3⟩ := h x c hc k hk
  refine ⟨a1, a2, fun q hq => a3.mono fun w y e => ?_⟩
  unfold rowTab at e
  split_ifs at e with c'
  obtain ⟨y', e1, e2⟩ := hq w _ (List.mem_map.2 ⟨c'.choose, by simp, rfl⟩) c'.choose_spec
  rw [e1, ← e]; congr 1
  funext j
  have := e2 j trivial
  simp only [val, Pi.zero_apply, map_zero] at this
  exact this
end ld
end
end LowDegreeOracle
#print axioms LowDegreeOracle.Shape.pcd
#print axioms LowDegreeOracle.Shape.honest_exists
#print axioms LowDegreeOracle.Shape.complete
#print axioms LowDegreeOracle.ld_closed
