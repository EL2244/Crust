import Gyre.Async.Proof.Keys.CircBase
import Gyre.Async.Proof.Keys.Field
import Gyre.Async.Proof.Signing.Good
open Gyre.Async.Base Common
noncomputable section
set_option linter.unusedSectionVars false

namespace Gyre.Async.Game.Sg
open Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical

variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (H : Bytes → Common.Out) (k : Key)

instance : CoeOut (Setup L) (Base.Setup L) := ⟨Setup.toSetup⟩
def _root_.Gyre.Async.Game.Setup.circ : Circ Fq (V L) ℕ := Plan.circ p.sizes p.ways (p.base H k)
variable {p H k} {s : Sid ℕ (V L)} {η : Shape} {r : ℕ} {vals : List (Step × List (V L))}

theorem mask_ready {rd : Ready Sv} (h : p.ready H k s η vals r = some rd) : rd.map (mask (mayRead η r)) = rd := by
  have hI := (mask_prepare (H := H) (k := k) (η := η) (r := r)
    ((List.range 28).map fun i => p.said H k s η vals 11 (r, i))).2
  obtain ⟨o, he, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl : o = some rd := ho
  rw [he] at hI
  exact Option.some.inj (Option.some.inj hI)

theorem mask_last {m : Option ℕ} {i : ℕ} {op : Op Sv} (h : op ∈ p.last H k s η vals m r i) :
    mapOp (mask (mayRead η r)) op = op := by
  obtain ⟨rd, hrd, hop⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 h)
  have hI := (opens_image ((natural Sv Sv (mask (mayRead η r)) (mask_one _) k.A).2.2 k.t keyS1 rd
    (p.mu H k (m.getD 0))) H (own η r) 0 ((p.late vals r).take i)).1
  have hk : mask (mayRead η r) ∘ keyS1 = keyS1 := funext fun k => mask_coord (.inl ⟨0, rfl⟩) _
  rw [hk, mask_ready hrd, (supply_congr H (follows_finish _ _ _ _ _) (sup' := own η r) 0 _ fun i hi => by
    rw [freshTotal_finish] at hi
    omega).1] at hI
  have e := congrArg (·[i]?) hI
  simp only [List.getElem?_map, hop, Option.map_some, Option.some.injEq] at e
  exact e.symm

theorem mask_told {m : Option ℕ} {op : Op Sv} (h : op ∈ p.told H k s η vals m r) : mapOp (mask (mayRead η r)) op = op := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
  simp only [mapOp, Op.reveal.injEq, heq_eq_eq, true_and]
  exact funext fun i => by simp only [Function.comp, map_smul, mask_one]

theorem mem_step {j : ℕ} {op : Op Sv} (h : op ∈ p.step H k s η vals j) :
    ∃ r < p.sizes.tau s η, mapOp (mask (mayRead η r)) op = op := by
  simp only [Setup.step, calls, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨r, hr, i, -, op', hop, rfl⟩, rfl⟩ := h
  have e := congrArg (·[i]?) (mask_prepare (H := H) (k := k) (η := η) (r := r)
    ((List.range i).map fun i' => p.said H k s η vals j (r, i'))).1
  simp only [List.getElem?_map, hop, Option.map_some, Option.some.injEq] at e
  exact ⟨r, hr, e⟩

theorem reads_of_mask {φ : Sv} (h : mask (mayRead η r) φ = φ) : Plan.Reads p.sizes s η (p.lift φ) (.attemptNo r) := by
  intro x y hk hq
  refine congrArg (algebraMap Fq (V L)) (lin_eq_of_mask h ?_)
  rintro w (⟨k, rfl⟩ | ⟨u, hu, rfl⟩) <;> funext i
  · exact congrArg (fun v : V L => p.sc (v i)) (hk k)
  · exact congrArg (fun v : V L => p.sc (v i)) (hq _ (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩))

theorem shows_reads {cs : List (Op Sv)} {φ : Form Fq (V L) Wire} (hφ : φ ∈ p.shows cs) :
    ∃ op ∈ cs, ∀ r, mapOp (mask (mayRead η r)) op = op → Plan.Reads p.sizes s η φ (.attemptNo r) := by
  obtain ⟨op, hop, h⟩ := List.mem_flatMap.1 hφ
  refine ⟨op, hop, fun r hm => ?_⟩
  cases op with
  | reveal n v =>
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
    simp only [mapOp, Op.reveal.injEq, heq_eq_eq, true_and] at hm
    exact reads_of_mask (congrFun hm i)
  | _ => simp at h

theorem sign_of_lt (h : r < p.sizes.tau s η) : s.hd.kind = .sign := (Plan.of_lt_tau h).1

theorem prods_len (j : ℕ) : ((p.base H k).prods s η vals j).length ≤ p.sizes.len s (p.sizes.tau s η) j := by
  simp only [Setup.base, List.length_flatMap, Setup.step, calls, List.map_map]
  refine (sum_flatMap_le _ _ _ (fun _ => [86088, 11295, 2830, 1536, 15360, 9216, 3072, 3072, 3072].getD j 1536) fun r _ => ?_).trans
    (by simp [Setup.sizes, Base.Setup.sizes])
  refine le_trans ?_ (mulCount_group j)
  rw [List.filterMap_eq_flatMap_toList]
  refine sum_flatMap_le _ _ _ _ fun i _ => ?_
  rcases hop : (opens H (own η r) (Circuit.prepare k.A) 0
    ((List.range i).map fun i' => p.said H k s η vals j (r, i')))[i]? with _ | op
  · simp
  · have hs := sig_of_opens H (follows_prepare k.A) _ _ _ _ _ hop
    cases op <;> simp [mulCount, hs, sig]

theorem fits (hd : p.Dims) {τ : Place (V L) → V L} (hτ : Lies sidOf τ) (B : Com) (pad : ℕ → V L × V L)
    (strm : Sid ℕ (V L) → ℕ → ℕ → ℕ → V L → Use → V L) :
    Plan.Fits (p.bare τ B (p.circ H k) pad strm) p.sizes p.ways (p.base H k) where
  circ := rfl
  sc_one := sc_one p.toSetup
  basis _ := ⟨Nat.zero_lt_of_lt (degree_le _).1, coords_basis p (hd _)⟩
  units _ _ := ⟨le_rfl, coords_unit p.toSetup⟩
  steps s η j hj hm := by
    simp only [Setup.base] at hj hm
    split_ifs at hj hm with h1 h2
    · simp [Setup.sizes, Base.Setup.sizes, sign_of_lt h1, hj, h2]
    · omega
  len s η vals j _ := prods_len j
  scalars s η vals j hm t ht x := by
    obtain ⟨op, -, h⟩ := List.mem_flatMap.1 ht
    cases op with
    | multiply n a b l =>
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
      exact ⟨lift_scalar p.toSetup _ x, lift_scalar p.toSetup _ x, lift_scalar p.toSetup _ x⟩
    | _ => simp at h
  digestW dg q := by
    have : (p.bare τ B (p.circ H k) pad strm).digestW dg q = algebraMap L (V L)
        (∏ b ∈ Finset.range 28, if q.testBit b then nth (τ (.kings dg)) b else 1) := by
      simp only [Setup.bare, Whole.bitProd, diag, map_prod, apply_ite (algebraMap L (V L)), map_one]
    rw [this]
    exact inE_span p (hd _) (diag_inE (prod_mem fun b _ => by
      split_ifs
      exacts [hτ.nth_mem (.kings dg) b, one_mem _]))
  weight _ _ _ _ _ _ := Submodule.zero_mem _
  chunk s η vals j x _ := by simp [Setup.base, Form.ev]
  prods s η vals j ha hj hm t ht := by
    obtain ⟨op, hop, h⟩ := List.mem_flatMap.1 ht
    obtain ⟨r, hr, hm⟩ := mem_step hop
    cases op with
    | multiply n a b l =>
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
      simp only [mapOp, Op.multiply.injEq, heq_eq_eq, true_and] at hm
      exact ⟨.attemptNo r, trivial, ⟨sign_of_lt hr, hr⟩, reads_of_mask (congrFun hm.1 i), reads_of_mask (congrFun hm.2.1 i),
        reads_of_mask (congrFun hm.2.2 i)⟩
    | _ => simp at h
  forms s η vals j ha hj hm φ hφ := by
    obtain ⟨op, hop, h⟩ := shows_reads (s := s) (η := η) hφ
    obtain ⟨r, hr, hm⟩ := mem_step hop
    exact ⟨.attemptNo r, trivial, ⟨sign_of_lt hr, hr⟩, h r hm⟩
  secret s η vals j _ := fun x y _ _ => rfl
  attempts s η m vals st r hr φ hφ := by
    obtain ⟨op, hop, h⟩ := shows_reads (s := s) (η := η) hφ
    refine h r ?_
    cases st <;> cases hr
    · exact (List.mem_append.1 hop).elim mask_last mask_told
    · exact (List.mem_append.1 hop).elim mask_last mask_last
    · exact mask_last hop
  half := by
    show (2 : Fq) * 2⁻¹ = 1
    exact mul_inv_cancel₀ (by decide)
  apart y hy := absurd hy (by simp [Setup.sizes, Base.Setup.sizes])
  squares s η vals _ _ := ⟨rfl, fun q hq => absurd hq (by simp [Setup.sizes, Base.Setup.sizes, Plan.Sizes.nbits])⟩

theorem reads_lower (c : Ctx Fq (V L) ℕ) (hc : c.circ = p.circ H k) (s : Sid ℕ (V L)) (η : Shape) (st : Step) :
    ∀ u ∈ c.circ.reads s η st, u ∈ c.steps s η ∧ u.rank (c.circ.npre s η) < st.rank (c.circ.npre s η) ∧
      (u.needs = none ∨ u.needs = st.needs) := by
  have hn : c.circ.npre s η = if 0 < p.sizes.tau s η then 11 else 0 := by rw [hc]; rfl
  have ht : c.circ.nattempts s η = p.sizes.tau s η := by rw [hc]; rfl
  have hr : c.circ.reads s η st = (p.base H k).reads s η st := by rw [hc]; rfl
  have try_ : ∀ {r}, r < p.sizes.tau s η → c.steps s η = (List.range 11).map .pre ++
      (List.range (p.sizes.tau s η)).flatMap fun r => [.w r, .psi r, .lam r] := fun h => by
    simp only [Ctx.steps, hn, ht, sign_of_lt h, if_pos (Nat.zero_lt_of_lt h)]
  intro u hu
  rw [hr] at hu
  cases st with
  | pre j =>
    simp only [Setup.base] at hu
    by_cases h : j < 11 ∧ 0 < p.sizes.tau s η
    · rw [if_pos h] at hu
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
      have : i < j := by have := List.mem_range.1 hi; split_ifs at this <;> omega
      exact ⟨by rw [try_ h.2]; simp; omega, this, .inl rfl⟩
    · simp [h] at hu
  | pub =>
    simp only [Setup.base] at hu
    split_ifs at hu with h
    · obtain rfl := List.mem_singleton.1 hu
      have hk : s.hd.kind = .reshare := by
        have := h
        simp only [Sid.fromBlank, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      exact ⟨by simp [Ctx.steps, hk, h], by simp [Step.rank], .inr rfl⟩
    · simp at hu
  | w r | psi r | lam r =>
    simp only [Setup.base, Step.attemptNo, Option.any_some, decide_eq_true_eq] at hu
    split_ifs at hu with h
    · rw [try_ h, hn, if_pos (Nat.zero_lt_of_lt h)]
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
        have := List.mem_range.1 hi
        exact ⟨by simp [this], by simp only [Step.rank]; omega, .inl rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        all_goals rcases hu with rfl | rfl <;> exact ⟨by simp [h], by simp only [Step.rank]; omega, .inr rfl⟩
    · simp at hu
  | _ => simp [Setup.base, Step.attemptNo] at hu

end Gyre.Async.Game.Sg
