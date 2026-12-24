import Gyre.Async.Proof.Fallback.Patch
import Gyre.Async.Proof.Keys.MapMWires
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Hiding Classical Gyre.Async.Base.Gap Gyre.Async.Both Gyre.Async.Game
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω ω' : Ω I} {σ : State ℕ (V L)}
variable {s : Sd L} {k j : ℕ} {pub : Pub ℕ (V L)} {pf : Proof ℕ (V L)}

theorem pair_honest : E.p.pair s j j ↔ (E.c ω).honest s j = true :=
  ⟨fun h => h j (by simp), fun h z hz => by obtain rfl : z = j := by simpa using hz
                                            exact h⟩
theorem mem_zeros (hj : j ∈ s.positions) : j ∈ E.zeros s ↔ ¬ E.p.pair s j j := by
  refine ⟨fun hz hp => ?_, fun hp => List.mem_append_left _ (List.mem_filter.2 ⟨hj, cor_of_not_pair hj fun k => hp ?_⟩)⟩
  · rcases List.mem_append.1 hz with hz | hz
    · have h1 : (s.party j).any E.p.cor = true := (List.mem_filter.1 hz).2
      have h2 : (s.party j).any (!E.p.cor ·) = true := hp j (by simp)
      rcases hq : s.party j with _ | q <;> simp_all
    · have := (List.mem_range'_1.1 hz).1
      have := (positions_positions s).le j hj
      omega
  · intro z hz
    obtain rfl : z = j := by simpa using hz
    exact k
theorem Env.move_names (E : Env L) (ω : Ω I) (Δ : Shift L) : E.p.Names (E.move ω Δ).toMove₂ := fun _ _ => rfl
abbrev Env.pt (E : Env L) (ω : Ω I) (s : Sd L) (pub : Pub ℕ (V L)) (j : ℕ) : Wire → V L :=
  (E.c ω).wires .none s pub ((E.c ω).truePt s j)
abbrev Env.pt' (E : Env L) (ω : Ω I) (Θ : One L) (σ : State ℕ (V L)) (s : Sd L) (pub : Pub ℕ (V L)) (j : ℕ) : Wire → V L :=
  E.pt ω s pub j + E.p.lag s j • E.moves ω Θ σ s pub
abbrev scalars (L : Type) [Field L] [Algebra Fq L] : Submodule Fq (V L) := LinearMap.range (Algebra.linearMap Fq (V L))

namespace MulAt
variable (h : MulAt E ω σ s k pub)
include h
theorem zeros_moved (j : ℕ) : ZerosMoved (E.c ω) s ((E.c ω).shapes .none s pub.deals) (.pre k) (E.zeros s) (E.len ω s pub k) j
    (E.zerosOf ω Θ s pub k) (E.pt ω s pub j) (E.pt' ω Θ σ s pub j) := fun q g i hq h1 h2 h3 h4 => by
  rw [Env.pt', Pi.add_apply, Pi.smul_apply, h.moves_zero hq h1 h2 h3 h4]
  rfl
theorem in_scalars (j t : ℕ) : (E.list ω s pub k j).getD t 0 ∈ scalars L ∧ (E.list' ω Θ s pub k j).getD t 0 ∈ scalars L :=
  ⟨preVals_scalar E ω (h.mul _) _ t, h.list'_scalar j t⟩
theorem cols_keep (j : ℕ) {l : ℕ} (hl : l ∈ E.zeros s) :
    (E.cols' ω Θ σ s pub k j).1.map (fun col => evalCol col l) = (E.cols ω s pub k j).1.map fun col => evalCol col l := by
  have hz := zeros_positions h.held.committee
  have he := zeros_move (E.c ω) s ((E.c ω).shapes .none s pub.deals) (.pre k) hz.1 hz.2
    (by have := h.positions_le; show _ ≤ 256; omega) (h.lists (Θ := Θ)) (scalars L) h.in_scalars
  have hm := h.zeros_moved (Θ := Θ) j
  simp only [Env.zerosOf] at hm
  split at hm
  · next hy => exact hy.choose_spec.2 j _ _ hm l hl
  · next hy => exact absurd he hy
theorem ts_keep (hf : proofM E σ s k j = some pf) (hj : j ∈ s.members) (hh : (E.c ω).honest s j = true) :
    tsOf s.f ((E.c ω).weight s pub.deals (.pre k) j pf.hashes) (E.cols' ω Θ σ s pub k j).1 (E.cols' ω Θ σ s pub k j).2 =
      tsOf s.f ((E.c ω).weight s pub.deals (.pre k) j pf.hashes) (E.cols ω s pub k j).1 (E.cols ω s pub k j).2 := by
  have hz := zeros_positions h.held.committee
  have hs := List.mem_of_mem_filter hj
  have he := masks_move (E.c ω) s ((E.c ω).shapes .none s pub.deals) (.pre k) hz.1 (h.lists (Θ := Θ)) (E.zerosOf ω Θ s pub k)
    ((E.c ω).weight s pub.deals (.pre k) j pf.hashes) (fun hc => (mem_zeros hs).1 hc ((pair_honest (ω := ω)).2 hh))
    (((positions_positions s).le j hs).trans (positions_le_nodes h.held.committee)) (scalars L) (inE L (degree s.committee)).toSubmodule (h.in_scalars j)
    (fun q g i => zerosOf_scalar ..) fun q v hv => (inE L (degree s.committee)).mul_mem (weight_in ..) (scalar_inE hv)
  have hm : ∀ g ≤ s.f, E.pt' ω Θ σ s pub j ((E.c ω).circ.mu s ((E.c ω).shapes .none s pub.deals) (.pre k) j g) =
      E.pt ω s pub j ((E.c ω).circ.mu s ((E.c ω).shapes .none s pub.deals) (.pre k) j g) +
        E.p.lag s j • E.musOf ω Θ s pub k j pf g := fun g hg => by
    rw [Env.pt', Pi.add_apply, Pi.smul_apply, h.moves_mu hj hg]
    simp only [Env.later, h.pub, hf, if_pos hh]
  simp only [Env.musOf] at hm
  split at hm
  · next hy => exact hy.choose_spec.2 _ _ (h.zeros_moved j) hm
  · next hy => exact absurd he hy
theorem shift_vec (j l u : ℕ) : (E.shift ω Θ σ).vec s (.pre k) j l u =
    (Ctx.vecFor (E.cols' ω Θ σ s pub k j).1 (E.cols' ω Θ σ s pub k j).2 l).getD u 0 -
      (Ctx.vecFor (E.cols ω s pub k j).1 (E.cols ω s pub k j).2 l).getD u 0 := by
  simp only [Env.shift, Plan.preNo, h.pub]
theorem differs (j : ℕ) : Differs (E.move ω (E.shift ω Θ σ)).toMove₂ s (.pre k) j (E.cols ω s pub k j).1 (E.cols' ω Θ σ s pub k j).1
    (E.cols ω s pub k j).2 (E.cols' ω Θ σ s pub k j).2 := by
  refine ⟨?_, fun l _ u => h.shift_vec j l u⟩
  simp only [Env.cols, Env.cols', mulCols_entry, List.length_map, List.length_range, (h.lists (Θ := Θ)).len, h.lists.len']
theorem hashes_keep (hf : proofM E σ s k j = some pf) (hj : j ∈ s.members) (hh : (E.c ω).honest s j = true) :
    (s.positions.map fun l => (Ctx.vecFor (E.cols' ω Θ σ s pub k j).1 (E.cols' ω Θ σ s pub k j).2 l,
        (s.positions.map fun l => E.p.open ω.ς (s, .pre k, j, l)).getD (l - 1) 0)) =
      (E.move ω (E.shift ω Θ σ)).hashes s (.pre k) j (s.positions.map fun l =>
        (Ctx.vecFor (E.cols ω s pub k j).1 (E.cols ω s pub k j).2 l, (s.positions.map fun l => ω.ς (s, .pre k, j, l)).getD (l - 1) 0)) := by
  have hb := both_iff (E.move_names ω (E.shift ω Θ σ)) s j
  have e : (s.positions.map fun l => E.p.open ω.ς (s, .pre k, j, l)) = (s.positions.map fun l => ω.ς (s, .pre k, j, l)).mapIdx
      fun u v => if (E.move ω (E.shift ω Θ σ)).hon s j && (E.move ω (E.shift ω Θ σ)).hon s (u + 1) then 0 else v := by
    refine List.ext_getElem (by simp) fun u h1 h2 => ?_
    have e : s.positions[u]'(by simpa using h1) = u + 1 := by simp [Sid.positions, Nat.add_comm]
    simp only [List.getElem_mapIdx, List.getElem_map, e, hb, Setup.open]
  rw [e]
  refine (h.differs j).hashes _ (by simp [Sid.positions]) (fun l hl hn => ?_) fun l hl _ => ?_
  · refine vec_eq (E.c ω) s _ _ _ (h.cols_keep j ((mem_zeros hl).2 fun hp => ?_)) (h.ts_keep hf hj hh)
    have := (hb l).2 ((pair_both ..).2 ⟨(pair_honest (ω := ω)).2 hh, hp⟩)
    rw [hn] at this
    cases this
  · have h1 := List.mem_range'_1.1 hl
    have h2 : l - 1 < s.n := by omega
    simp only [Sid.positions, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' h2, Option.map_some,
      Option.getD_some, show 1 + 1 * (l - 1) = l by omega]
    rfl
theorem king (l : ℕ) {js : List ℕ} (hjs : positionSet s.n js = true) (hlen : js.length = 2 * s.f + 1) {g : ℕ}
    (hg : g < ncols s.f (E.len ω s pub k)) :
    nodes.interp js (fun j => if E.p.pair s j l then (E.shift ω Θ σ).vec s (.pre k) j l g else 0) 0 = 0 := by
  by_cases hl : E.p.pair s l l
  swap
  · rw [interp_congr nodes (v' := fun _ => 0) fun j _ => if_neg fun hp => hl ((pair_both ..).1 hp).2]
    exact interp_zero ..
  have hz := zeros_positions h.held.committee
  simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hjs
  have hX : IsPoly Fq s.f (E.pt ω s pub) :=
    Opening.isPoly_pi fun w => Values.wire_isPoly _ _ _ _ (fun i H v => Opening.truePt_isPoly (E.c ω) s i H v) w
  have key := king_eq (E.c ω) s ((E.c ω).shapes .none s pub.deals) (.pre k) (X' := E.pt' ω Θ σ s pub) hX
    (hX.add (lag_isPoly nodes hz.1 hz.2.le _)) (fun c hc => by
      have h0 : E.p.lag s c = 0 := lag_mem nodes hz.1 hc
      simp only [Env.pt', h0, zero_smul, add_zero]) (h.lists (Θ := Θ))
    ⟨hjs.1, fun j hj => (hjs.2 j hj).1, fun j hj => (hjs.2 j hj).2.trans (positions_le_nodes h.held.committee)⟩ hlen
    (fun j => (E.cols ω s pub k j).2) (fun j => (E.cols' ω Θ σ s pub k j).2) (fun _ => 0) l hg
  rw [← sub_eq_zero, c_nodes, ← interp_sub] at key
  refine Eq.trans (congrFun (interp_congr nodes fun j hj => ?_) 0) key
  have hs : j ∈ s.positions := List.mem_range'_1.2 ⟨(hjs.2 j hj).1, by have := (hjs.2 j hj).2; omega⟩
  by_cases hp : E.p.pair s j j
  · rw [if_pos ((pair_both ..).2 ⟨hp, hl⟩), if_neg fun hc => (mem_zeros hs).1 hc hp, if_neg fun hc => (mem_zeros hs).1 hc hp,
      h.shift_vec]
    rfl
  · rw [if_neg fun hc => hp ((pair_both ..).1 hc).1, if_pos ((mem_zeros hs).2 hp), if_pos ((mem_zeros hs).2 hp), sub_self]
end MulAt
end Gyre.Async.Coupling
