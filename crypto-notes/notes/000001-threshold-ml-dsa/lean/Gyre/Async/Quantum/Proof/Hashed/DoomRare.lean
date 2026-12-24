import Gyre.Async.Quantum.Proof.Hashed.DoomChain
import Gyre.Async.Quantum.Proof.Hashed.DoomSteps
open Common
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Luck Gyre.Async.Hiding Classical
open Gyre.Async.Coupling.Luck (badOn badM badOn_share badM_share mK mM)
open Gyre.Async.Base.Luck (uY callM thetaOf)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {B : Base L} {D : Db L}

namespace Share
theorem of_point {X : Set (V L)} {b : ℝ≥0∞} (h : ∀ a ∈ X, ∃ Y, X ⊆ Y ∧ (uY (V L)).toOuterMeasure Y ≤ b) :
    (uY (V L)).toOuterMeasure X ≤ b := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · obtain ⟨Y, h1, h2⟩ := h a ha
    exact (MeasureTheory.measure_mono h1).trans h2
theorem circ (s Ds w) : (B.at' D s Ds w).circ = B.E.p.circuit B.E.u B.H ∧ (B.at' D s Ds w).I = nodes := ⟨rfl, rfl⟩
attribute [local irreducible] Base.at'
theorem pre (s Ds w) : PreReadsPre (B.at' D s Ds w) := fun s' η k r hr => by
  rw [(circ s Ds w).1] at hr
  exact Coupling.Luck.reads_pre _ _ hr
theorem half (s Ds w) : 2 * Whole.half (B.at' D s Ds w) = 1 := Whole.two_half _ (by rw [(circ s Ds w).2]; decide)
def opened (D : Db L) (s : Sd L) (st : Step) (j : ℕ) (hs : List (List (V L) × ℕ)) : List (List (V L) × ℕ) :=
  hs.mapIdx fun n e => if k : e.1 = [] ∧ ∃ e', ∃ y : Ans L, e.2 = (y.1 : ℕ) ∧ (In.vec (s, st, j, n + 1) e', y) ∈ D then k.2.choose else e
theorem opened_get (hD : Apart D) {s st j n e} {hs : List (List (V L) × ℕ)} (he : e.1 ≠ []) (h : hs[n]? = some e ∨
    n < 128 ∧ ∃ y : Ans L, hs[n]? = some ([], (y.1 : ℕ)) ∧ (.vec (s, st, j, n + 1) e, y) ∈ D) : (opened D s st j hs)[n]? = some e := by
  rw [opened, List.getElem?_mapIdx]
  rcases h with h | ⟨-, y, h, hy⟩ <;> rw [h, Option.map_some]
  · rw [dif_neg fun k => he k.1]
  · have k : (([], (y.1 : ℕ)) : List (V L) × ℕ).1 = [] ∧ ∃ e', ∃ y' : Ans L, (y.1 : ℕ) = y'.1 ∧
        (In.vec (s, st, j, n + 1) e', y') ∈ D := ⟨rfl, e, y, rfl, hy⟩
    rw [dif_pos k]
    obtain ⟨y', e1, hy'⟩ := k.2.choose_spec
    exact congrArg some (In.vec.inj (Prod.mk.inj (hD.eq hy' hy e1.symm)).1).2
abbrev wts (s : Sd L) (y : Ans L) (v : ℕ) : V L :=
  algebraMap L _ (digestWeight 28 (thetaOf 28 (drop (degree s.committee) y.2)) v)
end Share
open Gyre.Async.Hashed.Doom.Share
theorem rare : Rare L := fun B D x _ hD => by
  refine ⟨of_point fun a ⟨dg, e, _, hl, _⟩ => ⟨{a | (withDigest (B.at' D dg.sid [dg.deal] 0) 28
      (thetaIn (degree dg.sid.committee) 28 a)).LuckySums { dg with deal := synSts B.c B.E.p.tag dg.sid 1 dg.deal }}, ?_, ?_⟩,
    of_point fun a ⟨s, st, j, dg, y, ts, ws, es, hc, hy, _⟩ => ⟨_, ?_, badOn_share (E := B.U) (τ := tab s es)
      (pre (B := B) (D := D) s [dg.deal] (wts s y)) (half ..) (.check s st j (decide (mK B.U s (Chk.η (B.at' D s [dg.deal] (wts s y)) s
        { dg with deal := synSts B.c B.E.p.tag s 1 dg.deal }) st < ws.length))
        ⟨some { dg with deal := synSts B.c B.E.p.tag s 1 dg.deal }, [], ts, ws.flatten⟩)⟩,
    of_point fun a ⟨s, ds, st, j, hs, hs', ws, es, hc, _⟩ => ⟨_, ?_, badM_share (υ := tabM s es) B.E.dims
      (pre (B := B) (D := D) s ds 0) (half ..) (callM s (synAll B.c B.E.p.tag s ds) st j (if ws = [] then Doom.Share.opened D s st j hs else [])
        (ws.headD []) ws.tail.flatten (if ws.length ≤ 1 then ws.length else
          if ws.length ≤ mM B.E.p s ((B.at' D s ds 0).shapes .none s (synAll B.c B.E.p.tag s ds)) st + 1 then 2 else 3))⟩⟩
  · rintro a' ⟨dg', e', -, -, h⟩
    obtain rfl := In.kings.inj (e.symm.trans e')
    exact h
  · exact (share_theta_in (by norm_num) (fun θ => (withDigest (B.at' D dg.sid [dg.deal] 0) 28 θ).LuckySums _)
      (luckySums_share (L := field L (degree dg.sid.committee)) _ (pre (B := B) (D := D) dg.sid [dg.deal] 0) 28
        { dg with deal := synSts B.c B.E.p.tag dg.sid 1 dg.deal } hl.1)).trans (hl.2.div B.E.p B.E.dims le_rfl)
  · rintro a' ⟨s', st', j', dg', y', ts', ws', es', hc', hy', -, -, -, -, h⟩
    obtain ⟨e, rfl, rfl⟩ := Chain.unique hD (by exact trivial) (by exact trivial) hc hc'
    obtain ⟨rfl, rfl, rfl, -, e1, rfl⟩ := In.check.inj e
    obtain ⟨e2, rfl⟩ := Prod.mk.inj (hD.eq hy hy' e1)
    obtain rfl := In.kings.inj e2
    exact h
  · rintro a' ⟨s', ds', st', j', hs₁, hs₂, ws', es', hc', -, -, -, h1, -, h2, h⟩
    obtain ⟨e, rfl, rfl⟩ := Chain.unique hD (by exact trivial) (by exact trivial) hc hc'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := In.prove.inj e
    by_cases hw : ws = []
    · subst hw
      simp only [badM, List.length_nil, Nat.zero_le, if_true, Set.mem_ofPred_eq] at h ⊢
      obtain ⟨h0, vals, t1, t2, k, hk, xs, salt, e1, e2, t3⟩ := h
      refine ⟨h0, vals, t1, t2, k, hk, xs, salt, opened_get hD (fun e => ?_) (h1 _ _ e1 fun e => ?_), e2, t3⟩
      all_goals
        obtain rfl : xs = [] := e
        simp [Ctx.vecFor] at e2
    · rw [if_neg hw, ← h2 hw]
      exact h
end Gyre.Async.Hashed.Doom
