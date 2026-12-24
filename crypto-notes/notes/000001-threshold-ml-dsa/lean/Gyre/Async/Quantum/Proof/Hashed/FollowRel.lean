import Gyre.Async.Proof.Model.LuckVec
import Gyre.Async.Quantum.Proof.Hashed.FollowTab
open Gyre.Async.Base Gyre.Async.Dealing Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
open Gyre.Async.Base.Luck (rp)
open Gyre.Async.Luck.Vec (setMul)
variable {L : Type} [Field L] [Algebra Fq L] {I : Coupling.Idx L} {Z : Pairing I}

structure Akin (c d : Ctx Fq (V L) ℕ) : Prop where
  (I : d.I = c.I) (cor : d.cor = c.cor) (nmask : d.nmask = c.nmask)
  (rows : d.circ.rows = c.circ.rows) (strm : d.strm = c.strm)
theorem Akin.eq {c d : Ctx Fq (V L) ℕ} (h : Akin c d) : d.mkRoot = c.mkRoot ∧ d.mkItem = c.mkItem ∧ d.layout = c.layout ∧
    positionRoots d = positionRoots c ∧ (∀ s i, c.honest s i → Base.atZero d s i = Base.atZero c s i) ∧ totals d = totals c := by
  obtain ⟨h1, h2, h5, h6, h7⟩ := h
  cases d with | mk I cor line dealTag nmask pad strm colW coefW b1 b2 masked forms digestW chkMasked chkForms weight mulMasked mulForms circ =>
  cases circ
  simp only at h1 h2 h5 h6 h7
  subst h1 h2 h5 h6 h7
  refine ⟨rfl, rfl, rfl, rfl, fun s i hh => ?_, rfl⟩
  funext H v
  rw [Base.atZero, Base.atZero, if_pos hh, if_pos (by exact hh)]
  rfl
theorem Akin.excused {c d : Ctx Fq (V L) ℕ} (h : Akin c d) {p q : Base.Setup L} (e : q.lag = p.lag) :
    Akin (p.excused c) (q.excused d) := by
  refine ⟨h.I, h.cor, h.nmask, h.rows, ?_⟩
  simp only [Setup.excused, Ctx.honest, h.cor, h.strm, e]
  rfl

variable (Z)
def low (circ : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ := params Z.S.p Z.S.u Z.g Z.τ Z.ω'.π circ fun s b i l key v =>
  if Z.S.p.pair s i l then Z.ω'.τ' (.stream s b i l 0 v) else Z.τ (.stream s b i l key v)
def high (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (circ : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  Z.S.q.params Z.S.u τ υ Z.ω'.π circ fun s b i l key v =>
    if Z.S.q.pair s i l then Z.ω'.τ' (.stream s b i l 0 v) else τ (.stream s b i l key v)
def mid (σ : State ℕ (V L)) (circ : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  setMul (rp (Z.tag circ) (fun s i prev N ro => (Z.own σ circ).forms s i prev N (ro.map (back Z).G)) (Z.tag circ).masked
      (Z.tag circ).digestW (Z.tag circ).chkForms (Z.tag circ).chkMasked (Z.tag circ).colW (Z.tag circ).coefW)
    (fun s ds st j hs => (Z.own σ circ).weight s (ds.map (back Z).sts) st j ((back Z).hashes s st j hs))
    (fun s ys y st j hs => (Z.own σ circ).mulMasked s ys ((back Z).pub y) st j ((back Z).hashes s st j hs),
      fun s ys y st j z => (Z.own σ circ).mulForms s ys ((back Z).pub y) st j ((back Z).pf s st 2 j z))
abbrev bare : Game.Setup L := { Z.S.p with cor := fun _ => true }
variable {Z} {σ : State ℕ (V L)} {circ : Circ Fq (V L) ℕ}
theorem tag_eq : Z.tag circ = Z.S.q.excused (high Z Z.τt Z.S.υN circ) := rfl
theorem bare_veiled (s j hs) : (bare Z).veiled s j hs = hs := by
  have t (k) : ¬ (bare Z).toSetup.pair s j k := fun h => by simpa using h j (by simp)
  simp only [Setup.veiled, t, if_false]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp
section Fields
variable (p p' : Game.Setup L) (u : Public) {τ τ' : Place (V L) → V L} {υ υ' : MulCall (V L) → V L} (π : PadName L → V L)
  (z : Circ Fq (V L) ℕ) (S S' : Sd L → ℕ → ℕ → ℕ → V L → Use → V L)
theorem mul_fields {s ys y st j hs} : (p.params u τ υ π z S).mulMasked s ys y st j hs = (p.params u 0
      (mulTab fun n ts v => υ ⟨s, y.deals, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩) π z 0).mulMasked s ys
        ⟨[], [], none, y.vals⟩ st j [] ∧ ∀ dg ts ms, (p.params u τ υ π z S).mulForms s ys y st j ⟨dg, hs, ts, ms⟩ = (p.params u 0
      (mulTab fun n ts v => υ ⟨s, y.deals, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩) π z 0).mulForms s ys
        ⟨[], [], none, y.vals⟩ st j ⟨none, [], ts, ms⟩ := ⟨rfl, fun _ _ _ => rfl⟩
theorem bare_fields (f g) : let c := ({ p with tag := g } : Game.Setup L).params u τ υ π z S
    let d := ({ p with cor := f } : Game.Setup L).params u τ υ π z S'
    c.masked = d.masked ∧ c.forms = d.forms ∧ c.chkMasked = d.chkMasked ∧ c.chkForms = d.chkForms := ⟨rfl, rfl, rfl, rfl⟩
theorem cor_fields (c : Ctx Fq (V L) ℕ) (f) : let d := { c with cor := f }
    d.masked = c.masked ∧ d.forms = c.forms ∧ d.chkMasked = c.chkMasked ∧ d.chkForms = c.chkForms := ⟨rfl, rfl, rfl, rfl⟩
end Fields
theorem high_fields (τ υ) : let c := high Z τ υ circ; let d := (bare Z).params Z.S.u τ υ Z.ω'.π circ 0
    c.masked = d.masked ∧ c.forms = d.forms ∧ c.chkMasked = d.chkMasked ∧ c.chkForms = d.chkForms :=
  bare_fields Z.S.p Z.S.u Z.ω'.π circ _ 0 _ Z.S.q.tag
theorem low_fields : ∃ S, let c := low Z circ
    let d := (bare Z).params Z.S.u (inField sidOf (calls Z.g Z.τ)) (inField (·.s) (muls Z.g)) Z.ω'.π circ S
    c.masked = d.masked ∧ c.forms = d.forms ∧ c.chkMasked = d.chkMasked ∧ c.chkForms = d.chkForms := ⟨_, cor_fields _ Z.S.p.cor⟩
theorem low_high (τ υ) : high Z τ υ circ =
    { withCalls (low Z circ) (high Z τ υ circ) with dealTag := (high Z τ υ circ).dealTag } := rfl
theorem same_of {c d : Ctx Fq (V L) ℕ} (h : d = { withCalls c d with dealTag := d.dealTag }) (p q : Base.Setup L) (F F' M W CF CM Cw Pw W' l) :
    let e := setMul (rp (q.excused d) F M W CF CM Cw Pw) W' l
    e = { withCalls { p.excused c with forms := F' } e with dealTag := e.dealTag } := by
  rw [h]
  rfl
def Like (c d : Ctx Fq (V L) ℕ) : Prop := d.masked = c.masked ∧ d.digestW = c.digestW ∧ d.chkMasked = c.chkMasked ∧
  d.chkForms = c.chkForms ∧ d.dealTag = c.dealTag ∧ d.colW = c.colW ∧ d.coefW = c.coefW
theorem like_set (q : Base.Setup L) (c : Ctx Fq (V L) ℕ) (F W l) : let d := q.excused c
    let e := setMul (rp d F d.masked d.digestW d.chkForms d.chkMasked d.colW d.coefW) W l; (Like c e ∧ e.strm = d.strm) ∧
      e.forms = F ∧ e.weight = W ∧ e.mulMasked = l.1 ∧ e.mulForms = l.2 :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl⟩
theorem like_own (p : Base.Setup L) (c : Ctx Fq (V L) ℕ) (F) : let e := { p.excused c with forms := F }
    Like c e ∧ e.strm = (p.excused c).strm ∧ e.weight = c.weight ∧ e.mulMasked = c.mulMasked ∧ e.mulForms = c.mulForms :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
theorem like_mid : Like (high Z Z.τt Z.S.υN circ) (mid Z σ circ) ∧ (mid Z σ circ).strm = (Z.tag circ).strm := (like_set ..).1
theorem mid_back : (mid Z σ circ).forms = (fun s i prev N ro => (Z.own σ circ).forms s i prev N (ro.map (back Z).G)) ∧
    (mid Z σ circ).weight = (fun s ds st j hs => (Z.own σ circ).weight s (ds.map (back Z).sts) st j ((back Z).hashes s st j hs)) ∧
    (mid Z σ circ).mulMasked = (fun s ys y st j hs =>
      (Z.own σ circ).mulMasked s ys ((back Z).pub y) st j ((back Z).hashes s st j hs)) ∧
    (mid Z σ circ).mulForms = fun s ys y st j z => (Z.own σ circ).mulForms s ys ((back Z).pub y) st j ((back Z).pf s st 2 j z) :=
  (like_set ..).2
theorem like_low : Like (low Z circ) (Z.own σ circ) ∧ (Z.own σ circ).strm = (Z.S.p.excused (low Z circ)).strm :=
  ⟨(like_own ..).1, (like_own ..).2.1⟩
variable (B : Z.Base)
include B
theorem akin {τ υ} (h : ∀ s b i l key v, τ (.stream s b i l key v) = Z.ω'.τ (.stream s b i l key v)) :
    Akin (low Z circ) (high Z τ υ circ) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  funext s b i l key v
  show Z.S.p.draw (if Z.S.p.pair s i l then _ else _) v = Z.S.p.draw (if Z.S.p.pair s i l then _ else _) v
  by_cases hp : Z.S.p.pair s i l
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp, h, B.ok.streams _ _ _ _ _ _ hp]
theorem akin_t : Akin (low Z circ) (high Z Z.τt Z.S.υN circ) := akin B fun _ _ _ _ _ _ => if_neg id
theorem deal_low (s i prev N ro) : (high Z Z.τt Z.S.υN circ).masked s i prev N (ro.map Z.O.G) = (low Z circ).masked s i prev N ro ∧
    (high Z Z.τt Z.S.υN circ).forms s i prev N (ro.map Z.O.G) = (low Z circ).forms s i prev N ro := by
  obtain ⟨S, l1, l2, -⟩ := low_fields (Z := Z) (circ := circ)
  rw [(high_fields ..).1, (high_fields ..).2.1, l1, l2]
  exact deal_congr Z.S.u Z.ω'.π circ S 0 (by rw [← List.map_take]; exact tt_deal B ..) fun n v => tt_deal B s i n prev N ro v
theorem weights_low (s i prev N ro) : (high Z Z.τt Z.S.υN circ).colW s i prev N (ro.map Z.O.G) = (low Z circ).colW s i prev N ro ∧
    (high Z Z.τt Z.S.υN circ).coefW s i prev N (ro.map Z.O.G) = (low Z circ).coefW s i prev N ro :=
  ⟨(params_colW ..).trans (by rw [tt_deal B]; rfl), (params_coefW ..).trans (by rw [tt_deal B]; rfl)⟩
theorem mul_low {s st j hs} (h : fill Z.S.p Z.S.e s st j hs = hs) (ys) (y : Pub ℕ (V L)) :
    (Z.tag circ).weight s (Z.O.pub y).deals st j (Z.O.hashes s st j hs) = (Z.own σ circ).weight s y.deals st j hs ∧
    (Z.tag circ).mulMasked s ys (Z.O.pub y) st j (Z.O.hashes s st j hs) = (Z.own σ circ).mulMasked s ys y st j hs ∧
    ∀ dg dg' ts ms, (Z.tag circ).mulForms s ys (Z.O.pub y) st j ⟨dg', Z.O.hashes s st j hs, ts, ms⟩ =
      (Z.own σ circ).mulForms s ys y st j ⟨dg, hs, ts, ms⟩ := by
  have e : (fun n ts v => Z.S.υN ⟨s, (Z.O.pub y).deals, st, j, n, ⟨none, Z.S.q.veiled s j (Z.O.hashes s st j hs), ts, v⟩⟩) =
      fun n ts v => inField (·.s) (muls Z.g) ⟨s, y.deals, st, j, n, ⟨none, (bare Z).veiled s j hs, ts, v⟩⟩ := by
    funext n ts v
    rw [bare_veiled]
    exact un_prove B h ..
  have a := mul_fields Z.S.q Z.S.u (τ := Z.τt) (υ := Z.S.υN) Z.ω'.π circ 0 (s := s) (ys := ys) (y := Z.O.pub y) (st := st)
    (j := j) (hs := Z.O.hashes s st j hs)
  have b := mul_fields (bare Z) Z.S.u (τ := inField sidOf (calls Z.g Z.τ)) (υ := inField (·.s) (muls Z.g)) Z.ω'.π circ 0
    (s := s) (ys := ys) (y := y) (st := st) (j := j) (hs := hs)
  rw [e] at a
  refine ⟨?_, a.1.trans b.1.symm, fun dg dg' ts ms => (a.2 dg' ts ms).trans (b.2 dg ts ms).symm⟩
  have a' := congrFun (congrFun (congrFun (params_weight (p := Z.S.q) Z.S.u (τ := Z.τt) (υ := Z.S.υN) Z.ω'.π circ 0 s
    (Z.O.pub y).deals) st) j) (Z.O.hashes s st j hs)
  have b' := congrFun (congrFun (congrFun (params_weight (p := bare Z) Z.S.u (τ := inField sidOf (calls Z.g Z.τ))
    (υ := inField (·.s) (muls Z.g)) Z.ω'.π circ 0 s y.deals) st) j) hs
  rw [congrFun (congrFun (congrFun e 0) []) []] at a'
  exact a'.trans b'.symm
theorem rel_mid : Z.O.Rel (Z.own σ circ) (mid Z σ circ) := by
  have := inj B
  have J : Keep.Inj Z.O := inferInstance
  obtain ⟨⟨a1, a2, a3, a4, a5, a11, a12⟩, a6⟩ := like_mid (Z := Z) (σ := σ) (circ := circ)
  obtain ⟨a7, a8, a9, a10⟩ := mid_back (Z := Z) (σ := σ) (circ := circ)
  obtain ⟨⟨b1, b2, b3, b4, b5, b11, b12⟩, b6⟩ := like_low (Z := Z) (σ := σ) (circ := circ)
  obtain ⟨S, -, -, l3, l4⟩ := low_fields (Z := Z) (circ := circ)
  refine ⟨J.1, rfl, J.2, J.3, same_of (low_high _ _) .., a6.trans (.trans ?_ b6.symm), fun D => ?_,
    fun s i prev N ro => by rw [a11, b11]; exact (weights_low B ..).1, fun s i prev N ro => by rw [a12, b12]; exact (weights_low B ..).2,
    fun s i prev N ro => ?_, fun s i prev N ro => ?_, fun d => ?_, fun s η y st j d => ?_,
    fun s η y st j z => ?_, fun s ds st j hs => ?_, fun s ys y st j hs => ?_, fun s ys y st j z => ?_⟩
  · rw [tag_eq]
    exact ((akin_t B).excused (p := Z.S.p.toSetup) (q := Z.S.q.toSetup) rfl).strm
  · rw [a5, b5]
    exact congrArg Z.S.p.tag (back_sts B D)
  · rw [a1, b1]
    exact (deal_low B s i prev N ro).1
  · simp only [a7, back_roots B]
  · rw [a2, b2]
    exact (params_digestW (p := bare Z) Z.S.u (υ := Z.S.υN) Z.ω'.π circ 0 _).trans (by rw [tt_kings B]; rfl)
  · rw [a3, b3, (high_fields ..).2.2.1, l3]
    exact chkMasked_congr Z.S.u Z.ω'.π circ S 0 rfl (tt_kings B d) fun b ts v => tt_check B s st j b (some d) ts v
  · rw [a4, b4, (high_fields ..).2.2.2, l4]
    obtain ⟨_ | d, hs, ts, ms⟩ := z
    · exact chkForms_none (y := y) (y' := Z.O.pub y) Z.S.u Z.ω'.π circ S 0 rfl fun b ts v => tt_check B s st j b none ts v
    · exact chkForms_some (y := y) (y' := Z.O.pub y) Z.S.u Z.ω'.π circ S 0 rfl (tt_kings B d)
        fun b ts v => tt_check B s st j b (some d) ts v
  · simp only [a8, back_deals B, back_hashes B]
  · simp only [a9, back_pub B, back_hashes B]
  · simp only [a10, back_pub B, back_pf B]
end Gyre.Async.Hashed.Follow
