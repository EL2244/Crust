import Gyre.Async.Proof.Keys.MapMFacts
import Gyre.Async.Proof.Keys.MapMIn
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Hiding Classical Gyre.Async.Game
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω ω' : Ω I} {σ : State ℕ (V L)} {a : Foe L} {n : ℕ}
variable {s : Sd L} {k j : ℕ} {pub : Pub ℕ (V L)}

theorem onLater_scalar (ys q) : E.onLater ω Θ σ s ys q ∈ Set.range (algebraMap Fq (V L)) := by
  unfold Env.onLater
  split_ifs
  exacts [⟨_, rfl⟩, ⟨0, map_zero _⟩]
theorem onLater_at {ys u} (hu : E.p.counts.Live2 s (E.p.counts.tau s (.first ys)) u) {i : ℕ} (hi : i < E.p.counts.count2 s u)
    (hd : i < (E.p.X (degree s.committee)).dim) : E.onLater ω Θ σ s ys (E.p.counts.later s ys (E.p.counts.start2 s (E.p.counts.tau s (.first ys)) u + i)) =
      algebraMap Fq _ ((E.p.X (degree s.committee)).basis.repr (onto L _ (E.later ω Θ σ s u 0)) ⟨i, hd⟩) := by
  have hq : (E.p.counts.places2 s ys u)[i]? = some (E.p.counts.later s ys (E.p.counts.start2 s (E.p.counts.tau s (.first ys)) u + i)) := by
    simp only [Plan.Sizes.places2, Plan.inTurn, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  have hx : ∃ z : Plan.Use2 × ℕ, E.p.counts.Live2 s (E.p.counts.tau s (.first ys)) z.1 ∧ (E.p.counts.places2 s ys z.1)[z.2]? =
      some (E.p.counts.later s ys (E.p.counts.start2 s (E.p.counts.tau s (.first ys)) u + i)) := ⟨(u, i), hu, hq⟩
  rw [Env.onLater, dif_pos hx]
  suffices key : ∀ z : Plan.Use2 × ℕ, E.p.counts.Live2 s (E.p.counts.tau s (.first ys)) z.1 → (E.p.counts.places2 s ys z.1)[z.2]? =
      some (E.p.counts.later s ys (E.p.counts.start2 s (E.p.counts.tau s (.first ys)) u + i)) →
      algebraMap Fq (V L) ((E.p.X (degree s.committee)).basis.repr (onto L _ (E.later ω Θ σ s z.1 0)) ⟨z.2 % (E.p.X (degree s.committee)).dim, Nat.mod_lt _ (E.p.X (degree s.committee)).dim_pos⟩) = _ from
    key _ hx.choose_spec.1 hx.choose_spec.2
  rintro ⟨u', i'⟩ h1 h2
  obtain rfl : u' = u := Sum.inr.inj (Plan.one_use (z := E.p.counts) (s := s) (ys := ys) (u := .inr u') (u' := .inr u) h1 hu
    (List.mem_of_getElem? h2) (List.mem_of_getElem? hq))
  simp only [Plan.Sizes.places2, Plan.inTurn, List.getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨n', h3, h4⟩ := h2
  obtain rfl : i' = n' := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 h3
    simpa using e
  obtain rfl : i' = i := Nat.add_left_cancel (Plan.placeLater_inj h4)
  simp only [Nat.mod_eq_of_lt hd]

namespace MulAt
variable (h : MulAt E ω σ s k pub)
include h
theorem inRows {u} (hu : E.p.counts.Live2 s (E.p.counts.tau s ((E.c ω).shapeOn .none s pub)) u) {q}
    (hq : q ∈ E.p.counts.places2 s ((E.c ω).shapes .none s pub.deals) u) :
    ∃ b, 2 ≤ b ∧ (E.c ω).InRows s ((E.c ω).shapes .none s pub.deals) b (Plan.wireAt q) :=
  Plan.inRows2 (c_fits E ω) (show Plan.Allowed s ((E.c ω).shapeOn .none s pub) from h.shape ▸ h.held.allowed) h.yields h.reads hu hq
theorem moves_a {b : ℕ} (hb : 2 ≤ b) (r g : ℕ) :
    E.moves ω Θ σ s pub (.a b r g) = E.onLater ω Θ σ s ((E.c ω).shapes .none s pub.deals) (b, r, g) := by
  have hx := Fallback.rows_flat E.p.toSetup (E.c ω) s pub.deals (positions_le_nodes h.held.committee) (zeros_positions h.held.committee).2.le
    (E.onLater ω Θ σ s ((E.c ω).shapes .none s pub.deals)) (onLater_scalar _) fun b r e hne => by
      unfold Env.onLater at hne
      split_ifs at hne with hz
      · obtain ⟨z, h1, h2⟩ := hz
        obtain ⟨b', -, hr⟩ := h.inRows h1 (List.mem_of_getElem? h2)
        exact yields_of_inRows _ _ _ _ hr
      · exact absurd rfl hne
  obtain ⟨R, h0, hR, e⟩ : ∃ R : ℕ → ℕ → ℕ → V L, (∀ b r, ∀ i ∈ E.zeros s, R b r i = 0) ∧
      (∀ g : ℕ → Header ℕ (V L) → Val → V L, (∀ i H r, g i H (.a r) = R H.b r i) → ∀ b r e, (E.c ω).wire .none s
        ((E.c ω).shapes .none s pub.deals) (Ctx.countedAll .none s pub.deals) g (.a b r e) =
          E.onLater ω Θ σ s ((E.c ω).shapes .none s pub.deals) (b, r, e)) ∧
      E.rowsM ω Θ σ s pub.deals = fun b i r => R b r i := ⟨_, hx.choose_spec.1, hx.choose_spec.2.2, dif_pos hx⟩
  rw [← hR (fun i H v => match v with | .a r => R H.b r i | _ => 0) (fun _ _ _ => rfl) b r g]
  show (E.c ω).wire .none s ((E.c ω).shapes .none s pub.deals) (Ctx.countedAll .none s pub.deals) _ _ = _
  simp only [Values.wire_a, Ctx.rowVal]
  split_ifs
  · refine congrArg List.sum (List.map_congr_left fun d hd => congrArg _ ?_)
    rw [countedAll_getD] at hd
    rcases hD : pub.deals[b - 1]? with _ | D
    · simp [hD] at hd
    · simp only [hD, Option.map_some, Option.getD_some] at hd
      have hne : d.2.b ≠ 1 := by rw [Opening.counted_b hd]; omega
      simp only [Plan.val, Env.plan, Env.rowsAt, if_neg hne, h.deals, e]
      split_ifs with hp
      · rfl
      · have hs := List.mem_of_mem_filter (Dealing.counted_mem hd).1
        refine (h0 _ r _ (List.mem_append_left _ (List.mem_filter.2 ⟨hs, cor_of_not_pair hs fun k => hp ?_⟩))).symm
        intro z hz
        obtain rfl : z = d.1 := by simpa using hz
        exact k
  · rfl
theorem moves_pk {u} (hu : E.p.counts.Live2 s (E.p.counts.tau s ((E.c ω).shapeOn .none s pub)) u) (w : ℕ)
    (hd : E.p.counts.count2 s u ≤ (E.p.X (degree s.committee)).dim) :
    E.moves ω Θ σ s pub (.pk w (E.p.counts.places2 s ((E.c ω).shapes .none s pub.deals) u)) =
      ∑ i : Fin (E.p.counts.count2 s u), (E.p.X (degree s.committee)).basis.repr (onto L _ (E.later ω Θ σ s u 0)) ⟨i, i.2.trans_le hd⟩ • E.p.ways.coeff w i := by
  show (E.c ω).wire .none s _ (Ctx.countedAll .none s pub.deals) _ _ = _
  rw [Values.wire_pk, if_pos fun q hq => by
      obtain ⟨b, -, r, g, y, e, h1, h2, -⟩ := h.inRows hu hq
      obtain rfl : q.1 = b := (Wire.a.inj e).1
      have := (List.getElem?_eq_some_iff.1 h2).1
      simp only [Ctx.shapes, Ctx.countedAll, List.length_map, List.length_zipIdx] at this ⊢
      omega,
    Plan.Sizes.places2, Plan.fill_inTurn (W := E.p.roots) rfl, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  have e := (h.moves_a (Plan.placeLater_ge ..) _ _).trans (onLater_at (Θ := Θ) (σ := σ) (ω := ω) hu i.2 (i.2.trans_le hd))
  exact (congrArg E.p.ways.sc e).trans (sc_alg E.p.toSetup _)
theorem moves_K {u} (hu : E.p.counts.Live2 s (E.p.counts.tau s ((E.c ω).shapeOn .none s pub)) u)
    (hd : E.p.counts.count2 s u = (E.p.X (degree s.committee)).dim) :
    E.moves ω Θ σ s pub (.pk (2 + E.p.counts.e s) (E.p.counts.places2 s ((E.c ω).shapes .none s pub.deals) u)) = E.later ω Θ σ s u := by
  rw [h.moves_pk hu _ hd.le]
  generalize E.p.counts.count2 s u = c at hd
  subst hd
  exact sum_repr E.p (later_in (Θ := Θ) E ω σ s u)
theorem live : k < E.p.counts.nsteps s ∧ E.p.counts.isMul s k = true :=
  ⟨h.lt, h.isMul⟩
theorem moves_zero {q g i : ℕ} (hq : q < ncols s.f (E.len ω s pub k)) (h1 : 1 ≤ g) (h2 : g ≤ s.f) (h3 : 1 ≤ i) (h4 : i ≤ s.f) :
    E.moves ω Θ σ s pub ((E.c ω).circ.zero s ((E.c ω).shapes .none s pub.deals) (.pre k) q g i) = E.zerosOf ω Θ s pub k q g i := by
  have hu : E.p.counts.Live2 s (E.p.counts.tau s ((E.c ω).shapeOn .none s pub)) (.zero k q g i) :=
    ⟨h.live.1, h.live.2, hq.trans_le (Nat.div_le_div_right (Nat.add_le_add_right ((c_fits E ω).len s _ pub.vals k (h.mul _)) _)), h1, h2, h3, h4⟩
  refine (h.moves_pk hu 0 (E.p.X (degree s.committee)).dim_pos).trans ?_
  obtain ⟨a, ha⟩ := zerosOf_scalar (Θ := Θ) E ω s pub k q g i
  have e : E.later ω Θ σ s (.zero k q g i) = algebraMap Fq (V L) a := by simp only [Env.later, h.pub, ha]
  rw [e, ← ha]
  refine (Fin.sum_univ_one _).trans ?_
  exact (congrArg (· • (1 : V L)) (repr_alg E.p a _)).trans (Algebra.algebraMap_eq_smul_one a).symm
theorem moves_mu (hj : j ∈ s.members) {g : ℕ} (hg : g ≤ s.f) :
    E.moves ω Θ σ s pub ((E.c ω).circ.mu s ((E.c ω).shapes .none s pub.deals) (.pre k) j g) = E.later ω Θ σ s (.mu k j g) :=
  h.moves_K (u := .mu k j g) ⟨h.live.1, h.live.2, hj, hg⟩ (E.dims _).symm
theorem moves_mask (hj : j ∈ s.members) {n : ℕ}
    (hn : n < 2 * (E.box ω).rounds s ((E.c ω).shapes .none s pub.deals) (.pre k) 2 + 4) :
    E.moves ω Θ σ s pub ((E.box ω).mask s ((E.c ω).shapes .none s pub.deals) (.pre k) 2 j n) = E.later ω Θ σ s (.mask k j n) :=
  h.moves_K (u := .mask k j n) ⟨h.live.1, h.live.2, hj, hn⟩ (E.dims _).symm
end MulAt
end Gyre.Async.Coupling
