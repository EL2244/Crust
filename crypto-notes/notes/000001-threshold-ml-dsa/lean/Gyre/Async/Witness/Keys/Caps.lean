import Gyre.Async.Proof.Keygen.RelNews
import Gyre.Async.Proof.Model.Top
import Gyre.Async.Witness.Keys.Trace
import Gyre.Async.Witness.Keys.Val
/-! # A counted run stays within small caps, and its luck survives the corruption of a party -/
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.JoinRun.Kg
open Gyre.Async.Arith Gyre.Async.Game.Wit Gyre.Async.Basic Gyre.Async.Corrupt Gyre.Async.Base Gyre.Async.Wit48 Classical
variable [Pick] {c : Ctx Fq U ℕ} {σ τ : State ℕ U} {n : ℕ}
omit [Pick] in
theorem starts (h : Upto c .none n .init τ) : ∃ l : List (Sid ℕ U × Step), l.length ≤ n ∧
    ∀ s st run pub, τ.Had (.used s st run pub) → (st ≠ .give ∧ ∀ k, st ≠ .pre k) → (s, st) ∈ l := by
  generalize e : (State.init : State ℕ U) = υ at h
  induction h with
  | refl => subst e; exact ⟨[], Nat.zero_le _, fun _ _ _ _ ⟨_, k, _⟩ => nomatch k⟩
  | @tail n υ σ σ' a _ _ _ h ih =>
    obtain ⟨l, k, old⟩ := ih e
    have new : ∃ y, ∀ s st run pub, σ'.Had (.used s st run pub) → (st ≠ .give ∧ ∀ k, st ≠ .pre k) →
        σ.Had (.used s st run pub) ∨ (s, st) = y := by
      refine ⟨match a with
        | .loc _ (.arith (.showPts s st)) | .loc _ (.arith (.toKings s st)) => (s, st)
        | _ => (⟨⟨0, .sign, .empty, 0, 0, []⟩, []⟩, .give), fun s st run pub ⟨x', hx', hy⟩ hs => ?_⟩
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hx'
      rcases mem_origin h hm hy with ⟨x, hx, k⟩ | ⟨x, fs, hx, hA, k⟩
      · exact .inl ⟨x, List.mem_of_getElem? hx, k⟩
      cases a with
      | approve => obtain ⟨-, -, rfl⟩ := hA; simp at k
      | arrive => obtain ⟨-, _, -, -, rfl⟩ := hA; simpa [factKind] using take_kinds _ k
      | inject => obtain ⟨-, -, rfl⟩ := hA; simpa [factKind] using take_kinds _ k
      | loc pid b =>
        obtain ⟨rfl, r, hr, rfl⟩ := hA
        rcases Both.act_used_plain hr hs k with rfl | rfl <;> exact .inr rfl
      | _ => exact hA.elim
    obtain ⟨y, new⟩ := new
    exact ⟨y :: l, Nat.succ_le_succ k, fun s st run pub u hs => List.mem_cons.2 ((new s st run pub u hs).symm.imp id (old s st run pub · hs))⟩
theorem capped_upto (h : Upto Wit.ctx .none 100000 .init τ) : (capped 100000 100000 (2 ^ 26)).Capped (asCorrupt 3 4 τ) := by
  obtain ⟨l, len, mem⟩ := starts h
  have had {s st pub} (k : (s, st, pub) ∈ used (asCorrupt 3 4 τ)) : ∃ run, τ.Had (.used s st run pub) := by
    obtain ⟨x, hx, k⟩ := List.mem_flatMap.1 k
    obtain ⟨y, hy, k⟩ := List.mem_filterMap.1 k
    cases y <;> cases k
    exact ⟨_, had_of_asCorrupt ⟨x, hx, hy⟩⟩
  have le {α : Type} [DecidableEq α] {a b : List α} (k : a ⊆ b) : a.dedup.length ≤ b.length :=
    (dedup_le k).trans (List.dedup_sublist b).length_le
  refine ⟨(le (b := l.filterMap fun | (s, .w r) => some (s, r) | _ => none) fun y hy => ?_).trans
      ((List.length_filterMap_le ..).trans len), (le (b := l.filterMap (·.1.out)) fun y hy => ?_).trans
      ((List.length_filterMap_le ..).trans len),
    (le (b := l.flatMap fun y => (List.range' 1 128 ×ˢ List.range 3).map (y.1, ·)) fun y hy => ?_).trans ?_⟩
  · obtain ⟨⟨s, st, pub⟩, k, e⟩ := List.mem_filterMap.1 hy
    obtain ⟨run, u⟩ := had k
    cases st <;> cases e
    exact List.mem_filterMap.2 ⟨_, mem _ _ _ _ u (by simp), rfl⟩
  · obtain ⟨⟨s, st, pub⟩, k, e⟩ := List.mem_filterMap.1 hy
    obtain ⟨run, u⟩ := had k
    cases st <;> try cases e
    exact List.mem_filterMap.2 ⟨_, mem _ _ _ _ u (by simp), e⟩
  · obtain ⟨⟨s, st, pub⟩, k, e⟩ := List.mem_flatMap.1 hy
    obtain ⟨run, x, hx, u⟩ := had k
    cases st <;> try cases e
    obtain ⟨⟨j, i⟩, e', rfl⟩ := List.mem_map.1 e
    obtain ⟨e1, e2⟩ := List.pair_mem_product.1 e'
    obtain ⟨_, _, hj⟩ := (Top.afterHold _ ctx_good τ h.steps.reach x hx _ _ _ _ u).1
    obtain ⟨-, k1, k2, -⟩ := Top.joinedOk _ ctx_good τ h.steps.reach s ⟨_, _, x, hx, hj⟩
    have n' : s.n' ≤ 128 := by
      by_cases e : s.hd.kind = .sign
      · simp only [Ctx.openOk, Bool.and_eq_true, decide_eq_true_eq] at k2
        rw [Sid.n', k2.1.1.1.2 e]
        decide
      · exact (committeeOk_spec (k1 e)).2.1.2
    refine List.mem_flatMap.2 ⟨_, mem _ _ _ _ ⟨x, hx, u⟩ (by simp), List.mem_map_of_mem (List.pair_mem_product.2 ⟨?_, ?_⟩)⟩
    · have := List.mem_range'_1.1 (List.mem_filter.1 e1).1
      exact List.mem_range'_1.2 (by omega)
    · have := List.mem_range.1 e2
      unfold Sid.chunks' at this
      exact List.mem_range.2 (by split_ifs at this <;> omega)
  · simp only [List.length_flatMap, List.length_map, List.length_product, List.length_range', List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul]
    show _ ≤ 2 ^ 26
    omega
omit [Pick] in
theorem noLuck_cor {c : Ctx Fq U ℕ} (κ) (h : c.NoLuck τ) : (c.withCor κ).NoLuck (asCorrupt 3 4 τ) := by
  have one {s D ms acks st xs} (k : (c.withCor κ).TrueOpen .none s D ms acks st xs) : c.TrueOpen .none s D ms acks st xs := by
    induction k with
    | mk h1 h2 _ h4 ih =>
      simp only [Ctx.needsOn, needs_cor, shape_cor, stepVals_cor, truePt_cor] at h1 h4
      exact .mk h1 h2 ih h4
  have mul {s D st vals} (k : (c.withCor κ).MulTrue s D st vals) : c.MulTrue s D st vals := by
    simp only [Ctx.MulTrue, Ctx.needsOn, needs_cor, shape_cor, mode_cor] at k
    exact ⟨k.1, fun y hy => one (k.2.1 y hy), k.2.2⟩
  refine ⟨fun s b D k d hd => Lucky_cor (c := c) (k := κ) ▸ h.1 s b D (had_of_asCorrupt k) d hd,
    fun dg k ⟨v, m, e⟩ => h.2.1 dg (had_of_asCorrupt k) ⟨v, mul m, ?_⟩,
    fun s st j pf k ⟨dg, v, a, b, d, m, e⟩ => h.2.2.1 s st j pf (had_of_asCorrupt k) ⟨dg, v, a, b, d, mul m, ?_⟩,
    fun s st j i Ds pf xs k ⟨v, m, e⟩ => h.2.2.2 s st j i Ds pf xs (had_of_asCorrupt k) ⟨v, mul m, ?_⟩⟩
  all_goals
    simp only [stepVals_cor, truePt_cor, shape_cor, endsOn_cor, chkOn_cor, shapes_cor, Ctx.mulVals, colsOn_cor, masksOn_cor] at e
    exact e
end Gyre.Async.JoinRun.Kg
