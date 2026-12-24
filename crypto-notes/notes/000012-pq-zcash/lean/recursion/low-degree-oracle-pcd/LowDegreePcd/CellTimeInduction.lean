import LowDegreePcd.CellCharging
/-! The compiler with cells: events and the time induction. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
namespace Pre
variable {α C D : Type*}
def recoin (cv : α → D) : Pre α C → Pre α D
  | start a => start a
  | next p _ a => next (p.recoin cv) (cv p.top) a
/-- all elements before the last satisfy Pr -/
def Below (Pr : α → Prop) : Pre α C → Prop
  | start _ => True
  | next p _ _ => p.Below Pr ∧ Pr p.top
lemma Below.imp {Pr Pr' : α → Prop} (h : ∀ a, Pr a → Pr' a) {p : Pre α C} (b : p.Below Pr) : p.Below Pr' := by
  induction p with
  | start => trivial
  | next p _ _ ih => exact ⟨ih b.1, h _ b.2⟩
lemma recoin_congr {cv cv' : α → D} {p : Pre α C} (b : p.Below fun a => cv a = cv' a) :
    p.recoin cv = p.recoin cv' := by
  induction p with
  | start => rfl
  | next p _ _ ih => simp only [recoin, ih b.1, b.2]
lemma first_recoin (cv : α → D) (p : Pre α C) : (p.recoin cv).first = p.first := by
  induction p with
  | start => rfl
  | next _ _ _ ih => exact ih
end Pre

namespace Fmt1
variable {W Ty Sym Y Dig D : Type*} [PartialOrder Ty] (M : Fmt1 W Ty Sym Y Dig)
def Round (a : W) : Prop := M.kind a = .first ∨ M.kind a = .abs
/-- a complete chain of heads -/
inductive ChHeads (q : Db W Y) : Pre W Unit → Prop
  | start {a} : M.kind a = .first → ChHeads q (.start a)
  | next {p y a} : ChHeads q p → M.Link q p.top y a → M.kind a = .abs → ChHeads q (.next p () a)
def tr (q : Db W Y) (cv : W → D) (sk : Pre W Unit) : Pre (Word Ty Sym) D := (sk.recoin cv).map (M.read q)
def parseHeads (q : Db W Y) (cv : W → D) (a : W) : Option (Pre (Word Ty Sym) D) :=
  if h : ∃ sk, M.ChHeads q sk ∧ sk.top = a then some (M.tr q cv h.choose) else none
variable {M} {q q0 : Db W Y} {X : W → Prop}
lemma tr_top (cv : W → D) (sk) : (M.tr q cv sk).top = M.read q sk.top := by cases sk <;> rfl
lemma ChHeads.round {sk} (k : M.ChHeads q sk) : M.Round sk.top := by
  cases k with
  | start a => exact .inl a
  | next _ _ a => exact .inr a
lemma ChHeads.mono (h : q0.Sub q) {sk} (s : M.ChHeads q0 sk) : M.ChHeads q sk := by
  induction s with
  | start a => exact .start a
  | next _ b c ih => exact .next ih (b.mono h) c
lemma ChHeads.blw {sk} (s : M.ChHeads q sk) : sk.Below fun a => M.Round a ∧ ∃ y, q a = some y := by
  induction s with
  | start => trivial
  | next k l _ ih => exact ⟨ih, k.round, _, l.1⟩
lemma ChHeads.uniq (nc : M.NoColl q) {sk sk'} (s : M.ChHeads q sk) (s' : M.ChHeads q sk') (h : sk.top = sk'.top) :
    sk = sk' := by
  induction s generalizing sk' with
  | start a =>
    cases s' with
    | start => simp only [Pre.top] at h; rw [h]
    | next _ _ b => simp only [Pre.top] at h; rw [h, b] at a; cases a
  | next _ l a ih =>
    cases s' with
    | start b => simp only [Pre.top] at h; rw [h, b] at a; cases a
    | next k l' =>
      simp only [Pre.top] at h; subst h
      rw [ih k (l.uniq nc l').1]
lemma Settled.chHeads (z : Settled M q0 q X) {sk} (s : M.ChHeads q sk) (h : X sk.top) (cv : W → D) :
    M.ChHeads q0 sk ∧ M.tr q0 cv sk = M.tr q cv sk := by
  induction s with
  | start a => exact ⟨.start a, by simp only [tr, Pre.recoin, Pre.map, Pre.top] at h ⊢; rw [z.read h]⟩
  | next _ l d ih =>
    have l0 := z.link l h
    obtain ⟨i1, i2⟩ := ih (z.dom _ _ l0.1)
    exact ⟨.next i1 l0 d, by simp only [tr, Pre.recoin, Pre.map, Pre.top] at h i2 ⊢; rw [i2, z.read h]⟩
lemma Settled.parseHeads (z : Settled M q0 q X) (nc : M.NoColl q) {sk} (s : M.ChHeads q sk) (h : X sk.top) (cv : W → D) :
    M.parseHeads q0 cv sk.top = some (M.tr q cv sk) := by
  obtain ⟨a, b⟩ := z.chHeads s h cv
  have ex : ∃ sk', M.ChHeads q0 sk' ∧ sk'.top = sk.top := ⟨sk, a, rfl⟩
  unfold Fmt1.parseHeads
  rw [dif_pos ex, (ex.choose_spec.1.mono z.sub).uniq nc s ex.choose_spec.2, b]
lemma read_child (nc : M.NoColl q) {a t w} (c : M.Child q a t w) :
    (fun pos => M.read q a (t :: pos)) = M.read q w := by
  funext pos
  have : M.Reach q a (t :: pos) = M.Reach q w pos := by
    funext x
    refine propext ⟨fun r => ?_, fun r => .cons c r⟩
    cases r with
    | cons c' r => exact c'.uniq nc c ▸ r
  unfold read; simp only [this]
lemma child_of_read {a t} (h : (M.read q a [t]).isSome) : ∃ w, M.Child q a t w := by
  unfold read at h
  split_ifs at h with c
  · obtain ⟨w, r⟩ := c
    cases r with
    | cons c _ => exact ⟨_, c⟩
  · simp at h
end Fmt1

variable {F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N : Type*} [Field F] [AddCommGroup Φ] [Module F Φ]
  [AddCommGroup Y] [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk]

structure PCDBlocks (F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N : Type*) [Field F] [AddCommGroup Φ] [Module F Φ]
    [AddCommGroup Y] [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] where
  Lc : Locator F Φ W Pt
  O : IOPBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt Lc.ev
  M : Fmt1 W Ty Sym Y Dig
  o : W → Y
  /-- head of the cell of a point; blocks of a round cell -/
  hd : W → W
  blk : Blk → W → W
  hd_hd : ∀ x, hd (hd x) = hd x
  slot_hd : ∀ x, M.slot (hd x) = M.slot x
  head_ty : ∀ w σ x, M.slot w (M.ty x) = some σ → hd x = x
  round_hd : ∀ a, M.Round a → hd a = a
  hd_blk : ∀ a i, M.Round a → hd (blk i a) = a
  blk_inj : ∀ a, M.Round a → Function.Injective fun i => blk i a
  tree_kind : ∀ w, O.tree (M.ty w) → M.kind w = .other
  key : St → N → Dig
  which : St → N
  /-- flagged children: instance, accumulator claim, head of the last cell, and the coins that the
  parent's rows claim for the child's cells -/
  kids : St → Wit → List (St × Cl × W × (W → Blk → C))
  /-- heads of rounds without a challenge: no coin is read there, and none is bad -/
  mute : W → Prop := fun _ => False
  mute_ok : ∀ a q cv p f ρ, mute a → M.parseHeads q cv a = some p → ¬ O.Bad f p ρ := by
    exact fun _ _ _ _ _ _ h => h.elim
  /-- an index fixed in advance: the key is plain data, and no path is opened under it -/
  plain : Prop := False
  plain_ok : plain → ∀ ix pos, O.enc ix pos = none := by exact fun h => h.elim

namespace PCDBlocks
variable (Z : PCDBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N)
def val (f : Φ →ₗ[F] Y) (w : W) : Y := Z.o w + f (Z.Lc.e w)
def tab (f : Φ →ₗ[F] Y) (X : W → Prop) : Db W Y := fun w => if X w then some (Z.val f w) else none
def db (U : Submodule F Φ) (f : Φ →ₗ[F] Y) : Db W Y := Z.tab f fun w => Z.Lc.e w ∈ U
/-- the coin that the round with head a takes from an answer -/
def kp (a : W) (y : Y) : C := if Z.mute a then Z.O.kap 0 else Z.O.kap y
def Coins (q : Db W Y) (cl : W → Blk → C) (a : W) : Prop :=
  ∀ i, ∃ y, q (Z.blk i a) = some y ∧ Z.kp a y = cl a i
/-- V0 accepts with its calls answered from q and coins cl -/
def Accept (q : Db W Y) (x : St) (z : Cl) (ω : W) (cl : W → Blk → C) : Prop :=
  ∃ sk p', Z.M.ChHeads q sk ∧ sk.top = ω ∧ (∃ y, q ω = some y) ∧ sk.Below (Z.Coins q cl) ∧ Z.Coins q cl ω ∧
    Pre.Rel (Z.M.Under q) p' (sk.recoin cl) ∧ Z.O.V x z p' (cl ω) ∧
    (Z.plain ∨ ∃ w, Z.M.Reach q sk.first Z.O.pI w ∧ Z.M.slot w Z.O.aI = some (Z.key x (Z.which x)))
def Indexed (q : Db W Y) (ixs : N → Ix) (k : N → Dig) : Prop :=
  Z.plain ∨ ∀ ν, ∃ r, Z.M.Inv q Z.O.aI (k ν) r ∧ Z.M.Under q (Z.O.enc (ixs ν)) r
def Closed (ixs : N → Ix) : Prop :=
  ∀ f x c, Z.O.Valid f (ixs (Z.which x)) x c → ∀ k ∈ Z.kids x c,
    Z.key k.1 = Z.key x ∧ Z.O.tru f k.2.1 ∧
      Z.Accept (Z.tab f fun w => ∃ g ∈ Z.O.gates c, g.1 = Z.Lc.cube w) k.1 k.2.1 k.2.2.1 k.2.2.2
/-- the extractor reads the table q0 of determined points and the claimed coins -/
def ext (q0 : Db W Y) (ω : W) (cl : W → Blk → C) : Option Wit := (Z.M.parseHeads q0 cl ω).map Z.O.Ext
inductive Unf (q0 q : Db W Y) (f : Φ →ₗ[F] Y) (ixs : N → Ix) (Sim : W → Prop) :
    St × Cl × W × (W → Blk → C) → Prop
  | sim {x z ω cl} (sk) : Z.M.ChHeads q0 sk → sk.top = ω → Sim sk.first → Z.Accept q x z ω cl →
      Unf q0 q f ixs Sim (x, z, ω, cl)
  | mk {x z ω cl} (c) : Z.ext q0 ω cl = some c → Z.O.Valid f (ixs (Z.which x)) x c →
      (∀ g ∈ Z.O.gates c, g.2 (f (Z.Lc.ev g.1))) → Z.Accept q x z ω cl →
      (∀ sk, Z.M.ChHeads q0 sk → sk.top = ω → ¬ Sim sk.first) →
      (∀ k ∈ Z.kids x c, Unf q0 q f ixs Sim k) →
      (∀ w, (∃ g ∈ Z.O.gates c, g.1 = Z.Lc.cube w) → (q w).isSome) → Unf q0 q f ixs Sim (x, z, ω, cl)

/-- the table that the extractor reads is a function of U and f|U -/
theorem db_agree {U} {f g : Φ →ₗ[F] Y} (h : Agree U f g) : Z.db U g = Z.db U f := by
  funext w; unfold db tab val
  split_ifs with c
  · rw [h _ c]
  · rfl
variable {Z}
lemma tab_some {f X w y} : Z.tab f X w = some y ↔ X w ∧ Z.val f w = y := by
  unfold tab; split_ifs with c <;> simp [c]
lemma tab_sub {f} {X X' : W → Prop} (h : ∀ w, X w → X' w) : (Z.tab f X).Sub (Z.tab f X') :=
  fun w _ a => tab_some.2 ⟨h w (tab_some.1 a).1, (tab_some.1 a).2⟩
lemma inv_tab {f X w t σ} : Z.M.Inv (Z.tab f X) t σ w ↔ Z.M.ty w = t ∧ X w ∧ Z.M.τ (Z.val f w) = σ :=
  ⟨fun ⟨c, _, a, b⟩ => ⟨c, (tab_some.1 a).1, by rw [(tab_some.1 a).2, b]⟩,
   fun ⟨c, a, b⟩ => ⟨c, _, tab_some.2 ⟨a, rfl⟩, b⟩⟩
lemma Coins.mono {q0 q : Db W Y} (h : q0.Sub q) {cl} (a) (c : Z.Coins q0 cl a) : Z.Coins q cl a :=
  fun i => let ⟨y, a, b⟩ := c i; ⟨y, h _ _ a, b⟩
lemma Accept.mono {q0 q : Db W Y} (h : q0.Sub q) {x z a cl} : Z.Accept q0 x z a cl → Z.Accept q x z a cl :=
  fun ⟨sk, p', a1, a2, ⟨y, a3⟩, b1, b2, a4, a6, a7⟩ =>
    ⟨sk, p', a1.mono h, a2, ⟨y, h _ _ a3⟩, b1.imp (Coins.mono h), b2.mono h, Fmt1.rel_mono h a4, a6,
      a7.imp id fun ⟨w, a7, a8⟩ => ⟨w, a7.mono h, a8⟩⟩

variable (Z)
def dig (f : Φ →ₗ[F] Y) (w : W) : Dig := Z.M.τ (Z.val f w)
def cv (f : Φ →ₗ[F] Y) (a : W) : Blk → C := fun i => Z.kp a (Z.val f (Z.blk i a))
/-- reading at a state: heads from S, coins from S* -/
def prsS (S S' : Submodule F Φ) (f : Φ →ₗ[F] Y) (a : W) :=
  Z.M.parseHeads (Z.db S f) (fun a i => Z.kp a ((Z.db S' f (Z.blk i a)).getD 0)) a
def JpK (S' : Submodule F Φ) (k : Option (Pre (Word Ty Sym) (Blk → C))) : Finset Pt :=
  if h : ∃ g ∈ k.elim [] fun p => Z.O.gates (Z.O.Ext p), Z.Lc.ev g.1 ∉ S' then insert h.choose.1 (k.elim ∅ Z.O.J)
  else k.elim ∅ Z.O.J
variable (R : LRun Y Z.Lc)
def prs (j : ℕ) (f : Φ →ₗ[F] Y) (a : W) := Z.prsS (R.S j f) (R.Ss Z.hd j f) f a
/-- J+ -/
def Jp (j : ℕ) (f : Φ →ₗ[F] Y) (a : W) : Finset Pt := Z.JpK (R.Ss Z.hd j f) (Z.prs R j f a)
/-- J' of the second compiler condition for the cell w with coins ρ -/
def Jl (j : ℕ) (f : Φ →ₗ[F] Y) (w : W) (ρ : Blk → C) : Finset Pt :=
  if Z.M.kind w = .other then Z.O.Jt (Z.M.ty w) (Z.M.read (Z.db (R.S j f) f) w)
  else (Z.prs R j f w).elim ∅ fun p => Z.O.Jc p ρ
/-- all points of the cells opened at the end -/
def fin (f : Φ →ₗ[F] Y) : Db W Y := Z.tab f fun w => R.Open Z.hd R.n f (Z.hd w)

def E1 (f : Φ →ₗ[F] Y) : Prop := ∃ w w', w ≠ w' ∧ Z.M.ty w = Z.M.ty w' ∧ R.Open Z.hd R.n f w ∧
  R.Open Z.hd R.n f w' ∧ Z.dig f w = Z.dig f w'
def E2 (f : Φ →ₗ[F] Y) : Prop := ∃ j < R.n, ∃ w a, Z.Lc.e w ∉ R.S j f ∧
  ((R.Open Z.hd (j+1) f w ∧ R.Open Z.hd (j+1) f a) ∧ ¬ (R.Open Z.hd j f w ∧ R.Open Z.hd j f a)) ∧
  Z.M.slot a (Z.M.ty w) = some (Z.dig f w)
def E3 (f : Φ →ₗ[F] Y) : Prop := ∃ j < R.n, ∃ a, R.NewO Z.hd j f a ∧ ¬ (R.prog j f).isSome ∧ Z.M.Round a ∧
  ∃ p, Z.prs R j f a = some p ∧ (∀ i, Z.blk i a ∉ Z.Lc.R' (Z.O.J p)) ∧ Z.O.Bad f p (Z.cv f a)
def E4 (f : Φ →ₗ[F] Y) : Prop := ∃ j < R.n, ∃ a, R.NewO Z.hd j f a ∧ ¬ (R.prog j f).isSome ∧
  ∃ p, Z.prs R j f a = some p ∧ (∀ g ∈ Z.O.gates (Z.O.Ext p), g.2 (f (Z.Lc.ev g.1))) ∧
    ∃ g ∈ Z.O.gates (Z.O.Ext p), Z.Lc.ev g.1 ∉ R.Ss Z.hd j f
def E5 (f : Φ →ₗ[F] Y) : Prop := ∃ j < R.n, ∃ w, R.NewO Z.hd j f w ∧ ¬ (R.prog j f).isSome ∧
  ∃ x ∈ Z.Lc.R' (Z.Jl R j f w (Z.cv f w)), Z.M.slot x (Z.M.ty w) = some (Z.dig f w)
/-- the simulator programs round cells, head first, and whole chains -/
structure SimOK : Prop where
  hf : R.HeadFirst Z.hd
  rd : ∀ f x, R.Progd f x → Z.M.Round (Z.hd x)
  lk : ∀ f x, R.Progd f x → Z.M.kind x = .abs →
    ∃ x0, R.Progd f x0 ∧ Z.M.lk x = Z.M.ty x0 ∧ Z.M.slot x (Z.M.ty x0) = some (Z.dig f x0)

variable [Fintype (Φ →ₗ[F] Y)]
structure Off (f : Φ →ₗ[F] Y) : Prop where
  so : Z.SimOK R
  fr : R.Fr Z.hd (Z.Jp R) f
  h1 : ¬ Z.E1 R f
  h2 : ¬ Z.E2 R f
  h3 : ¬ Z.E3 R f
  h4 : ¬ Z.E4 R f
  h5 : ¬ Z.E5 R f

variable {Z R} {f : Φ →ₗ[F] Y}
lemma opens {j a} (o : R.Open Z.hd j f a) : ∃ i < j, R.NewO Z.hd i f a :=
  first_time (A := fun j => R.Open Z.hd j f a) (LRun.not_open0 f _) o
lemma open_S {j w} (m : Z.Lc.e w ∈ R.S j f) : R.Open Z.hd j f (Z.hd w) := ⟨w, LRun.loc_of_mem m, rfl⟩
lemma Off.nc (h : Z.Off R f) : Z.M.NoColl (Z.fin R f) := by
  intro t σ w w' w0 s a b
  by_contra c
  obtain ⟨a1, a2, a3⟩ := inv_tab.1 a
  obtain ⟨b1, b2, b3⟩ := inv_tab.1 b
  rw [Z.head_ty w0 σ w (a1 ▸ s)] at a2
  rw [Z.head_ty w0 σ w' (b1 ▸ s)] at b2
  exact h.h1 ⟨w, w', c, a1.trans b1.symm, a2, b2, a3.trans b3.symm⟩
lemma Off.settled (h : Z.Off R f) {j} (hj : j ≤ R.n) :
    Fmt1.Settled Z.M (Z.db (R.S j f) f) (Z.fin R f) (fun w => R.Open Z.hd (min (j+1) R.n) f (Z.hd w)) := by
  refine ⟨tab_sub fun w a => (open_S a).mono hj, fun w y a => (open_S (tab_some.1 a).1).mono (by omega), ?_⟩
  rintro a t w hw ⟨σ, s, i⟩
  obtain ⟨rfl, i1, i2⟩ := inv_tab.1 i
  have hh := Z.head_ty a σ w s
  rw [hh] at i1
  obtain ⟨k, hk, nw⟩ := first_time (A := fun j => R.Open Z.hd j f w ∧ R.Open Z.hd j f (Z.hd a))
    (fun c => LRun.not_open0 f _ c.1) ⟨i1, hw.mono (by omega)⟩
  have m : Z.Lc.e w ∈ R.S k f := by
    by_contra c
    exact h.h2 ⟨k, hk, w, Z.hd a, c, nw, by rw [Z.slot_hd, s, ← i2]; rfl⟩
  refine ⟨σ, s, inv_tab.2 ⟨rfl, R.mono' f ?_ m, i2⟩⟩
  by_contra c
  exact nw.2 ⟨hh ▸ open_S m, hw.mono (by omega)⟩
lemma Off.query (h : Z.Off R f) {j a} (hj : j < R.n) (nw : R.NewO Z.hd j f a) (n : ¬ R.Progd f a) :
    ¬ (R.prog j f).isSome := fun s => n ⟨j, hj, s, LRun.new_prog h.so.hf Z.hd_hd s nw⟩
lemma Off.unprog (h : Z.Off R f) {sk} (k : Z.M.ChHeads (Z.fin R f) sk) (np : ¬ R.Progd f sk.first) :
    ¬ R.Progd f sk.top := by
  induction k with
  | start => exact np
  | next k l d ih =>
    intro p
    obtain ⟨x0, p0, a, b⟩ := h.so.lk f _ p d
    have m : R.Open Z.hd R.n f (Z.hd x0) := by
      obtain ⟨i, hi, s, e⟩ := p0
      exact ⟨x0, LRun.loc_mono f hi (by rw [LRun.loc_prog s, e]; exact mem_insert_self _ _), rfl⟩
    obtain ⟨e, _⟩ := l.uniq h.nc ⟨tab_some.2 ⟨m, rfl⟩, a, b⟩
    exact ih np (e ▸ p0)
lemma Off.prs_eq (h : Z.Off R f) {sk} (k : Z.M.ChHeads (Z.fin R f) sk) {j} (hj : j < R.n)
    (o : R.Open Z.hd (j+1) f sk.top) : Z.prs R j f sk.top = some (Z.M.tr (Z.fin R f) (Z.cv f) sk) := by
  have x : R.Open Z.hd (min (j+1) R.n) f (Z.hd sk.top) := by
    rw [Z.round_hd _ k.round]; exact o.mono (by omega)
  unfold prs prsS
  rw [(h.settled hj.le).parseHeads h.nc k x]
  unfold Fmt1.tr
  rw [Pre.recoin_congr (((h.settled hj.le).chHeads k x (Z.cv f)).1.blw.imp ?_)]
  rintro a ⟨r, y, hy⟩
  funext i
  have : Z.db (R.Ss Z.hd j f) f (Z.blk i a) = some (Z.val f (Z.blk i a)) := tab_some.2 ⟨LRun.mem_Ss (by
    rw [Z.hd_blk a i r, ← Z.round_hd a r]; exact open_S (tab_some.1 hy).1), rfl⟩
  rw [this]; rfl
/-- the second compiler condition and E5: the cell misses R'(J) -/
lemma Off.miss (h : Z.Off R f) {sk} (k : Z.M.ChHeads (Z.fin R f) sk) (np : ¬ R.Progd f sk.first) (i) :
    Z.blk i sk.top ∉ Z.Lc.R' (Z.O.J (Z.M.tr (Z.fin R f) (Z.cv f) sk)) := by
  intro m
  have sl : Z.M.slot (Z.blk i sk.top) = Z.M.slot sk.top := by rw [← Z.slot_hd, Z.hd_blk _ _ k.round]
  rcases Z.O.lag (Z.M.tr (Z.fin R f) (Z.cv f) sk) with e | ⟨p0, ρ, mm, e, s⟩ | ⟨t, tt, o, s⟩
  · rw [e] at m; exact LRun.R'_empty _ m
  · cases k with
    | start => cases e
    | @next p y a k l d =>
      obtain ⟨rfl, rfl, _⟩ := Pre.next.inj e
      obtain ⟨o, rfl⟩ := tab_some.1 l.1
      rw [Z.round_hd _ k.round] at o
      obtain ⟨j, hj, nw⟩ := opens o
      refine h.h5 ⟨j, hj, _, nw, h.query hj nw (h.unprog k np), _, ?_, sl ▸ l.2.2⟩
      unfold Jl
      rw [if_neg (by rcases k.round with r | r <;> rw [r] <;> simp), h.prs_eq k hj nw.1]
      exact Z.Lc.R'_mono _ _ s m
  · rw [Fmt1.tr_top] at o s
    obtain ⟨w, c⟩ := Fmt1.child_of_read o
    rw [Fmt1.read_child h.nc c] at s
    obtain ⟨σ, s1, s2⟩ := c
    obtain ⟨rfl, o, rfl⟩ := inv_tab.1 s2
    have hh := Z.head_ty _ _ w s1
    have ko := Z.tree_kind w tt
    rw [hh] at o
    obtain ⟨j, hj, nw⟩ := opens o
    refine h.h5 ⟨j, hj, w, nw, h.query hj nw fun p => ?_, _, ?_, sl ▸ s1⟩
    · have := h.so.rd f w p
      rw [hh] at this
      rcases this with r | r <;> rw [ko] at r <;> cases r
    · unfold Jl
      rw [if_pos ko, (h.settled hj.le).read (by rw [hh]; exact nw.1.mono (by omega))]
      exact Z.Lc.R'_mono _ _ s m
lemma Off.not_bad (h : Z.Off R f) {sk y} (k : Z.M.ChHeads (Z.fin R f) sk) (np : ¬ R.Progd f sk.first)
    (hy : Z.fin R f sk.top = some y) : ¬ Z.O.Bad f (Z.M.tr (Z.fin R f) (Z.cv f) sk) (Z.cv f sk.top) := by
  have o := (tab_some.1 hy).1
  rw [Z.round_hd _ k.round] at o
  obtain ⟨j, hj, nw⟩ := opens o
  exact fun b => h.h3 ⟨j, hj, _, nw, h.query hj nw (h.unprog k np), k.round, _, h.prs_eq k hj nw.1,
    h.miss k np, b⟩
lemma Off.clean (h : Z.Off R f) {sk} (k : Z.M.ChHeads (Z.fin R f) sk) (np : ¬ R.Progd f sk.first) :
    Clean1 (Z.O.Bad f) (Z.M.tr (Z.fin R f) (Z.cv f) sk) := by
  induction k with
  | start => exact .start _
  | next k l _ ih => exact .next _ _ (ih np) (h.not_bad k np l.1)

lemma first_open {t sk} (k : Z.M.ChHeads (Z.db (R.S t f) f) sk) (o : R.Open Z.hd t f (Z.hd sk.top)) :
    R.Open Z.hd t f sk.first := by
  induction k with
  | start a => exact Z.round_hd _ (.inl a) ▸ o
  | next _ l _ ih => exact ih (open_S (tab_some.1 l.1).1)

/-- **Time induction.** A simulated leaf was programmed before t. -/
theorem Off.unfold (h : Z.Off R f) {ixs} (cl : Z.Closed ixs) {t} (ht : t ≤ R.n) (j : ℕ) : j ≤ t →
    ∀ x z a cs, R.Open Z.hd j f (Z.hd a) → Z.Accept (Z.fin R f) x z a cs →
      Z.Indexed (Z.fin R f) ixs (Z.key x) → Z.O.tru f z →
      Z.Unf (Z.db (R.S t f) f) (Z.fin R f) f ixs (R.ProgdBy t f) (x, z, a, cs) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj x z a cs ha ac ix tr
  obtain ⟨sk, p', k, rfl, ⟨y, a3⟩, b1, b2, a4, a6, a7⟩ := id ac
  have xt : R.Open Z.hd (min (t+1) R.n) f (Z.hd sk.top) := ha.mono (by omega)
  by_cases np : R.Progd f sk.first
  · have k0 := ((h.settled ht).chHeads k xt cs).1
    obtain ⟨i, hi, s, e⟩ := np
    refine .sim sk k0 rfl ⟨i, ?_, s, e⟩ ac
    by_contra c
    exact h.fr.safe h.so.hf Z.hd_hd (first_open k0 (ha.mono hj)) (not_lt.1 c) hi s e
  have co : ∀ a, Z.Coins (Z.fin R f) cs a → cs a = Z.cv f a := fun a c => funext fun i => by
    obtain ⟨y, c1, c2⟩ := c i
    rw [← c2, ← (tab_some.1 c1).2]; rfl
  have rc := Pre.recoin_congr (b1.imp co)
  rw [rc] at a4
  rw [co _ b2] at a6
  obtain ⟨v, gt⟩ := Z.O.sound f (ixs (Z.which x)) x z p' _ _ a6 (Fmt1.rel_sub h.nc a4) (by
    intro pos sy hs
    have pl : ¬ Z.plain := fun c => by rw [Z.plain_ok c] at hs; cases hs
    obtain ⟨w', a7, a8⟩ := a7.resolve_left pl
    obtain ⟨r, r1, r2⟩ := ix.resolve_left pl (Z.which x)
    obtain ⟨w', b1, rfl⟩ := r2 pos sy hs
    rw [Pre.first_map, Pre.first_recoin]
    exact Fmt1.read_eq h.nc (a7.append (.cons ⟨_, a8, r1⟩ b1))) (h.clean k np) (h.not_bad k np a3) tr
  rw [Z.round_hd _ k.round] at ha
  obtain ⟨j0, hj0, n0⟩ := opens ha
  have early : ∀ g ∈ Z.O.gates (Z.O.Ext (Z.M.tr (Z.fin R f) (Z.cv f) sk)), Z.Lc.ev g.1 ∈ R.Ss Z.hd j0 f := by
    intro g hg
    by_contra ng
    exact h.h4 ⟨j0, by omega, _, n0, h.query (by omega) n0 (h.unprog k np), _, h.prs_eq k (by omega) n0.1,
      gt, g, hg, ng⟩
  have sub : ∀ w, (∃ g ∈ Z.O.gates (Z.O.Ext (Z.M.tr (Z.fin R f) (Z.cv f) sk)), g.1 = Z.Lc.cube w) →
      R.Open Z.hd j0 f (Z.hd w) := by
    rintro w ⟨g, hg, eg⟩
    exact LRun.open_of_mem (by unfold Locator.e; rw [← eg]; exact early g hg)
  refine .mk _ (by unfold ext; rw [(h.settled ht).parseHeads h.nc k xt]; unfold Fmt1.tr; rw [rc]; rfl) v gt ac
    (fun sk' k' e => ?_) ?_ fun w m => Option.isSome_iff_exists.2 ⟨_, tab_some.2 ⟨(sub w m).mono (by omega), rfl⟩⟩
  · rw [(k'.mono (h.settled ht).sub).uniq h.nc k e]
    exact fun ⟨i, hi, x⟩ => np ⟨i, by omega, x⟩
  rintro ⟨x', z', a', cs'⟩ hk
  obtain ⟨ky, tr', ac'⟩ := cl f x _ v _ hk
  refine ih j0 (by omega) (by omega) x' z' a' cs' ?_
    (ac'.mono (tab_sub fun w h => (sub w h).mono (by omega))) (ky ▸ ix) tr'
  obtain ⟨_, _, _, _, ⟨_, a3⟩, _⟩ := ac'
  exact sub _ (tab_some.1 a3).1
end PCDBlocks
end LowDegreeOracle
#print axioms LowDegreeOracle.PCDBlocks.Off.unfold
