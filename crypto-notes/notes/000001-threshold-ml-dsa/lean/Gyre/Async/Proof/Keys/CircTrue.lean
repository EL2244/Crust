import Gyre.Async.Proof.Keys.CircGood
import Gyre.Async.Proof.Runs.Index
import Gyre.Async.Proof.Signing.TrueChain
import Gyre.Async.Proof.Signing.TrueSteps
open Gyre.Async.Circuit Common
noncomputable section
namespace Gyre.Async.Game.Sg
open Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] (H : Bytes → Common.Out) (k : Key) (φ : Sv →ₗ[Fq] Fq) (η : Shape)
variable {H k φ η} {p : Setup L}

variable {s : Sid ℕ (V L)} {vals : List (Step × List (V L))} {f : ℕ}
theorem said_true : ∀ {j}, EarlierTrue H k φ η (p.sizes.tau s η) j f vals → ∀ r i, p.said H k s η vals j (r, i) =
    if r < p.sizes.tau s η ∧ i < 28 ∧ stepAt i < j then (tAns H k φ η r).getD i [] else []
  | 0, _, r, i => by simp [Setup.said]
  | j + 1, h, r, i => by
    have ih := said_true (j := j) fun j' hj => h j' (by omega)
    obtain ⟨rest, hrest⟩ := scalars_padded (p := p.toSetup) f ((tCalls H k φ η (p.sizes.tau s η) j).flatMap fun c => value φ c.2)
    rw [Setup.said, calls_true (φ := φ) fun r hr i hi hs => by
      rw [ih, if_pos ⟨hr, hi, hs.trans_le (by unfold need; split_ifs <;> omega)⟩], h j (by omega), tList_eq, ← hrest,
      split_true φ _ rest _ _ ((tAns H k φ η r).getD i []) fun c hc e => ?_, ih]
    · by_cases hm : (r, i) ∈ (tCalls H k φ η (p.sizes.tau s η) j).map (·.1)
      · obtain ⟨c, hc, e⟩ := List.mem_map.1 hm
        obtain ⟨h1, h2, h3, -⟩ := mem_tCalls.1 hc
        rw [e] at h1 h2 h3
        rw [if_pos hm, if_pos ⟨h1, h2, by simp only at h3; omega⟩]
      · rw [if_neg hm]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
        · rw [tAns_getD h2.2.1]
          rcases ho : (tOps H k φ η r)[i]? with _ | op
          · rfl
          · refine absurd (List.mem_map.2 ⟨((r, i), op), mem_tCalls.2 ⟨h2.1, h2.2.1, ?_, ho⟩, rfl⟩) hm
            by_contra hne
            exact h1 ⟨h2.1, h2.2.1, by simp only at hne; omega⟩
        · rfl
    · obtain ⟨-, h2, -, h4⟩ := mem_tCalls.1 hc
      rw [e] at h2 h4
      rw [tAns_getD h2, h4]
      rfl
theorem step_true {j : ℕ} (h : EarlierTrue H k φ η (p.sizes.tau s η) (need j) f vals) :
    p.step H k s η vals j = (tCalls H k φ η (p.sizes.tau s η) j).map (·.2) := by
  rw [Setup.step, calls_true (φ := φ) fun r hr i hi hs => ?_]
  have e := said_true h r i
  rw [if_pos ⟨hr, hi, hs⟩] at e
  by_cases h4 : j = 4
  · subst h4
    rw [← e, Setup.said, split_other _ _ _ _ fun c hc he => ?_]
    · rfl
    · simp only [calls, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, mem_group] at hc
      obtain ⟨r', -, i', ⟨-, h3⟩, op, -, rfl⟩ := hc
      obtain ⟨-, rfl⟩ := Prod.mk.inj he
      simp only [need, if_true] at hs
      omega
  · rwa [need, if_neg h4] at e
theorem ready_true_of {r : ℕ} (h : EarlierTrue H k φ η (p.sizes.tau s η) 11 f vals) (hr : r < p.sizes.tau s η) :
    p.ready H k s η vals r = (ends H (own η r) (prepare k.A) 0 (tAns H k φ η r)).bind id := by
  have e : ((List.range 28).map fun i => p.said H k s η vals 11 (r, i)) = (List.range 28).map ((tAns H k φ η r).getD · []) :=
    List.map_congr_left fun i hi => by
      rw [said_true h, if_pos ⟨hr, List.mem_range.1 hi, stage_lt (List.mem_range.1 hi)⟩]
  have hl : (tAns H k φ η r).length ≤ 28 := trueAns_length_le φ H (own η r) (prepare k.A) 0 28
  rw [Setup.ready, e, fill_true, List.take_of_length_le hl]
  rcases hl.eq_or_lt with h16 | h16
  · rw [h16]; simp
  · have hn : ends H (own η r) (prepare k.A) 0 (tAns H k φ η r ++ List.replicate (28 - (tAns H k φ η r).length) []) = none :=
      (opens_done H _ _ 0 _ _ (opens_short H _ φ _ 0 h16)).2 (by simp; omega)
    rw [hn]
    rcases he : ends H (own η r) (prepare k.A) 0 (tAns H k φ η r) with _ | _ | rd
    · rfl
    · rfl
    · have := length_of_ends H (follows_prepare k.A) (own η r) 0 _ _ he (by simp)
      rw [openSigs_prepare] at this
      simp at this
      omega
end Gyre.Async.Game.Sg

namespace Gyre.Async.Game.Sg
open Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] (H : Bytes → Common.Out) (k : Key) (φ : Sv →ₗ[Fq] Fq) (η : Shape)
variable {H k φ η}

variable {p : Setup L} {s : Sid ℕ (V L)} {vals : List (Step × List (V L))} {f r : ℕ}
theorem ready_eq (h : EarlierTrue H k φ η (p.sizes.tau s η) 11 f vals) (hr : r < p.sizes.tau s η) :
    p.ready H k s η vals r = tReady H k φ η r := by
  unfold tReady
  exact ready_true_of h hr
theorem last_ev {x : Wire → V L} (hx : φ = Sc.ev (scal p.toSetup x)) (h : EarlierTrue H k φ η (p.sizes.tau s η) 11 f vals)
    (hr : r < p.sizes.tau s η) (m : Option ℕ) {i : ℕ} (hi : i < 4)
    (hl : ∀ rd, tFin H k φ η r (p.mu H k (m.getD 0)) = trueAns φ H (own η r) (finish k.A k.t keyS1 rd (p.mu H k (m.getD 0))) 0 4 →
      (opens H (own η r) (finish k.A k.t keyS1 rd (p.mu H k (m.getD 0))) 0 ((p.late vals r).take i))[i]? =
      (opens H (own η r) (finish k.A k.t keyS1 rd (p.mu H k (m.getD 0))) 0
        (trueAns φ H (own η r) (finish k.A k.t keyS1 rd (p.mu H k (m.getD 0))) 0 4))[i]?) :
    (p.shows (p.last H k s η vals m r i)).map (·.ev x) = lifted ((tFin H k φ η r (p.mu H k (m.getD 0))).getD i []) := by
  rw [Setup.last, ready_eq h hr]
  unfold tFin at hl ⊢
  generalize tReady H k φ η r = z at hl ⊢
  rcases z with _ | rd
  · rfl
  · simp only [Option.elim_some, Option.bind_some] at hl ⊢
    rw [hl rd rfl, getD_true H _ φ _ 0 hi]
    rcases ho : (opens H (own η r) (finish k.A k.t keyS1 rd (p.mu H k (m.getD 0))) 0
      (trueAns φ H (own η r) (finish k.A k.t keyS1 rd (p.mu H k (m.getD 0))) 0 4))[i]? with _ | op
    · rfl
    · rw [Option.toList_some, shows_ev x (fin_reveal _ rd ho).1, hx]
      rfl
theorem told_ev (h : EarlierTrue H k φ η (p.sizes.tau s η) 11 f vals) (hr : r < p.sizes.tau s η) (m : Option ℕ)
    (x : Wire → V L) : (p.shows (p.told H k s η vals m r)).map (·.ev x) =
      lifted ((tReady H k φ η r).elim [] fun _ => List.ofFn (muVals (p.mu H k (m.getD 0)))) := by
  rw [Setup.told, ready_eq h hr]
  rcases tReady H k φ η r with _ | rd
  · rfl
  · rw [Option.map_some, Option.toList_some, shows_ev x ⟨_, _, rfl⟩, value, Option.elim_some]
    refine congrArg (fun v => lifted (List.ofFn v)) (funext fun i => ?_)
    simp only [Function.comp, map_smul, Sc.ev_one, smul_eq_mul, mul_one]

end Gyre.Async.Game.Sg

namespace Gyre.Async.Game.Sg.Sign
open Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
structure SignAt (c : Ctx Fq (V L) ℕ) (p : Setup L) (H : Bytes → Common.Out) (k : Key) (s : Sid ℕ (V L)) : Prop where
  mode : c.circ.mode s = (p.circ H k).mode s
  forms : c.circ.forms s = (p.circ H k).forms s
  prods : c.circ.prods s = (p.circ H k).prods s
  reads : c.circ.reads s = (p.circ H k).reads s
  npre : c.circ.npre s = (p.circ H k).npre s
  nattempts : c.circ.nattempts s = (p.circ H k).nattempts s
  runs : c.circ.runs s = (p.circ H k).runs s
variable {H : Bytes → Common.Out} {k : Key} {φ : Sv →ₗ[Fq] Fq} {η : Shape} {p : Setup L} {s : Sid ℕ (V L)}
variable {vals : List (Step × List (V L))} {f r : ℕ}
theorem preVals_true (c : Ctx Fq (V L) ℕ) (hc : SignAt c p H k s) {j : ℕ} (x : Wire → V L)
    (hx : φ = Sc.ev (scal p.toSetup (onFirst x))) (h : EarlierTrue H k φ η (p.sizes.tau s η) (need j) f vals) :
    c.preVals s η vals j x = tList H k φ η (p.sizes.tau s η) j := by
  have hm : c.circ.mode s η j = if j = 3 then .opn else .mul := by rw [hc.mode]; rfl
  have hf : c.circ.forms s η none vals (.pre j) = p.shows (p.step H k s η vals j) := by rw [hc.forms]; rfl
  have hp : c.circ.prods s η vals j = (p.step H k s η vals j).flatMap fun
      | .multiply _ x y l => List.ofFn fun i => (p.lift (x i), p.lift (y i), p.lift (l i))
      | _ => [] := by rw [hc.prods]; rfl
  rw [Ctx.preVals, hm, hf, hp, step_true h, tList]
  by_cases h3 : j = 3
  · rw [if_pos h3, if_neg (by simp), Setup.shows, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun d hd => ?_
    have := shows_ev (p := p) (onFirst x) ((if_pos h3).mp (sig_tCalls hd))
    rw [Setup.shows, List.flatMap_singleton] at this
    rw [hx]; exact this
  · rw [if_neg h3, if_pos rfl, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun d hd => ?_
    obtain ⟨n, a, b, l, e⟩ := (if_neg h3).mp (sig_tCalls hd)
    simp only [e, value, lifted, List.map_ofFn, hx]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp, lift_ev, Pi.sub_apply, Pi.mul_apply, map_sub, map_mul]
section Steps
variable {c : Ctx Fq (V L) ℕ} (hc : SignAt c p H k s) {D : Stmts ℕ (V L)} {ms : List ℕ} {acks : Option (Acks (V L))}
include hc
theorem stepVals_true {pub : Pub ℕ (V L)} {st : Step} (hd : pub.deals = [D]) (hη : η = c.shape .none s 1 D)
    (hφ : φ = Sc.ev (scal p.toSetup (trueW c s D))) (hst : InPlan (p.sizes.tau s η) st)
    (hv : ∀ u ∈ sooner st, valsAt pub.vals u =
      padded s.f (lifted (tStep H k φ η (p.sizes.tau s η) (p.mu H k (pub.msg.getD 0)) u))) :
    c.stepVals .none s pub st (c.truePt s 0) = lifted (tStep H k φ η (p.sizes.tau s η) (p.mu H k (pub.msg.getD 0)) st) := by
  have pre {l : List Step} (e : sooner st = (List.range 11).map .pre ++ l) :=
    earlierTrue_of (vals := pub.vals) (j := 11) fun u hu => hv u (e ▸ List.mem_append_left _ hu)
  cases st with
  | pre j =>
    simp only [Ctx.stepVals, shape_of hd, wires_of hd, ← hη]
    rw [preVals_true c hc _ (by rw [first_true, hφ]) (earlierTrue_of hv), tList_eq]
    rfl
  | w r =>
    have e : c.circ.forms s η pub.msg pub.vals (.w r) =
        p.shows (p.last H k s η pub.vals pub.msg r 0 ++ p.told H k s η pub.vals pub.msg r) := by
      rw [hc.forms]; simp only [Setup.circ, Plan.circ, Setup.base]
    simp only [Ctx.stepVals, shape_of hd, wires_of hd, ← hη, e]
    rw [Setup.shows, List.flatMap_append, List.map_append, tStep, lifted, List.map_append]
    refine congrArg₂ _ (last_ev hφ (pre (List.append_nil _).symm) hst _ (show 0 < 4 by omega) fun rd _ => ?_)
      (told_ev (pre (List.append_nil _).symm) hst _ _)
    exact opens_prefix φ _ _ (by omega) (by simp) fun _ h => absurd h (by omega)
  | psi r =>
    have e : c.circ.forms s η pub.msg pub.vals (.psi r) =
      p.shows (p.last H k s η pub.vals pub.msg r 1 ++ p.last H k s η pub.vals pub.msg r 2) := by
      rw [hc.forms]; simp only [Setup.circ, Plan.circ, Setup.base]
    have h0 := scalars_padded (p := p.toSetup) s.f (tStep H k φ η (p.sizes.tau s η) (p.mu H k (pub.msg.getD 0)) (.w r))
    rw [← hv (.w r) (by simp [sooner])] at h0
    replace h0 := (List.prefix_append _ _).trans h0
    simp only [Ctx.stepVals, shape_of hd, wires_of hd, ← hη, e]
    rw [Setup.shows, List.flatMap_append, List.map_append, tStep, lifted, List.map_append]
    refine congrArg₂ _ (last_ev hφ (pre rfl) hst _ (show 1 < 4 by omega) fun rd hrd => ?_)
      (last_ev hφ (pre rfl) hst _ (show 2 < 4 by omega) fun rd hrd => ?_)
    · refine opens_prefix φ _ _ (by omega) (by simp [Setup.late]) fun i hi => ?_
      obtain rfl : i = 0 := by omega
      exact hrd ▸ h0
    · refine (fin_two _ rd _ _ _ ((trueAns φ H (own η r) (finish k.A k.t keyS1 rd (p.mu H k (pub.msg.getD 0))) 0 4).getD 1 [])).trans
         (opens_prefix φ _ _ (by omega) rfl fun i hi => ?_)
      interval_cases i
      · exact hrd ▸ h0
      · rw [List.getD_cons_succ, List.getD_cons_zero]
  | lam r =>
    have e : c.circ.forms s η pub.msg pub.vals (.lam r) = p.shows (p.last H k s η pub.vals pub.msg r 3) := by
      rw [hc.forms]; simp only [Setup.circ, Plan.circ, Setup.base]
    have h0 := scalars_padded (p := p.toSetup) s.f (tStep H k φ η (p.sizes.tau s η) (p.mu H k (pub.msg.getD 0)) (.w r))
    have h1 := scalars_padded (p := p.toSetup) s.f (tStep H k φ η (p.sizes.tau s η) (p.mu H k (pub.msg.getD 0)) (.psi r))
    rw [← hv (.w r) (by simp [sooner])] at h0
    replace h0 := (List.prefix_append _ _).trans h0
    rw [← hv (.psi r) (by simp [sooner])] at h1
    simp only [Ctx.stepVals, shape_of hd, wires_of hd, ← hη, e]
    refine last_ev hφ (pre rfl) hst _ (show 3 < 4 by omega) fun rd hrd => ?_
    refine opens_prefix φ _ _ (by omega) rfl fun i hi => ?_
    simp only [tStep, hrd] at h0 h1
    interval_cases i
    · exact h0
    · exact (List.prefix_append _ _).trans h1
    · exact fin_drop _ rd _ h1
  | _ => cases hst
theorem true_reads {st u : Step} {j : ℕ} (hst : InPlan (p.sizes.tau s (c.shape .none s 1 D)) st)
    (hv : c.needsOn .none s D ms vals st = some (j, vals.map (·.1)))
    (hT : ∀ y ∈ vals, c.TrueOpen .none s D ms acks y.1 y.2) (hu : u ∈ sooner st) :
    c.TrueOpen .none s D ms acks u (valsAt vals u) := by
  refine hT _ (Opening.valsAt_mem ?_)
  rw [(Join.needsOn_spec hv).1]
  refine Opening.reads_needs ?_
  rw [hc.reads]
  cases st with
  | pre j => have hst : j < 11 ∧ _ := hst; simpa [Setup.circ, Plan.circ, Setup.base, hst, sooner, need] using hu
  | w r => have hst : r < _ := hst; simpa [Setup.circ, Plan.circ, Setup.base, Step.attemptNo, hst, sooner] using hu
  | psi r => have hst : r < _ := hst; simpa [Setup.circ, Plan.circ, Setup.base, Step.attemptNo, hst, sooner] using hu
  | lam r => have hst : r < _ := hst; simpa [Setup.circ, Plan.circ, Setup.base, Step.attemptNo, hst, sooner] using hu
  | _ => cases hst
variable (hη : η = c.shape .none s 1 D) (hφ : φ = Sc.ev (scal p.toSetup (trueW c s D)))
include hη hφ
theorem trueOpen_pre (hn : 0 < p.sizes.tau s η) (mu : Bytes) : ∀ j < 11, ∀ {xs}, c.TrueOpen .none s D ms acks (.pre j) xs →
    xs = padded s.f (lifted (tStep H k φ η (p.sizes.tau s η) mu (.pre j))) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj xs h
    cases h with
    | @mk _ vals i _ hv hi hT hx =>
      rw [hx, stepVals_true hc (pub := Ctx.pubAt D ms acks vals (.pre j) i) (st := .pre j) rfl hη hφ ⟨hj, hn⟩ fun u hu => ?_]
      · rfl
      · have hT' := true_reads hc (st := .pre j) (hη ▸ ⟨hj, hn⟩) hv hT hu
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
        have hi : i < j := (List.mem_range.1 hi).trans_le (by unfold need; split_ifs <;> omega)
        exact ih i hi (by omega) hT'
theorem trueOpen_low (hr : r < p.sizes.tau s η) (mu : Bytes) {u : Step} (hu : u ∈ sooner (.w r)) {xs}
    (h : c.TrueOpen .none s D ms acks u xs) : xs = padded s.f (lifted (tStep H k φ η (p.sizes.tau s η) mu u)) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
  exact trueOpen_pre hc hη hφ (by omega) mu j (List.mem_range.1 hj) h
theorem view_low (hr : r < p.sizes.tau s η) {st : Step} (ht : st.attemptNo = some r) {j : ℕ}
    (hv : c.needsOn .none s D ms vals st = some (j, vals.map (·.1))) (hT : ∀ y ∈ vals, c.TrueOpen .none s D ms acks y.1 y.2)
    {u : Step} (hu : u ∈ sooner (.psi r)) {xs} (h : c.TrueOpen .none s D ms acks u xs) :
    xs = padded s.f (lifted (tStep H k φ η (p.sizes.tau s η) (p.mu H k ((ms.take j).getLast?.getD 0)) u)) := by
  rcases List.mem_append.1 hu with hu | hu
  · exact trueOpen_low hc hη hφ hr _ hu h
  · obtain rfl := List.mem_singleton.1 hu
    cases h with
    | @mk _ vals' j' _ hv' hj' hT' hx =>
      obtain rfl : j = j' := index_unique (fun _ _ _ h h' => Option.some.inj (h.symm.trans h')) ht rfl hv hv' hT hT'
      rw [hx, stepVals_true hc (pub := Ctx.pubAt D ms acks vals' (.w r) j) (st := .w r) rfl hη hφ hr fun v hv2 =>
        trueOpen_low hc hη hφ hr _ hv2 (true_reads hc (st := .w r) (hη ▸ hr) hv' hT' hv2)]
      rfl
theorem view_reads {st : Step} (hst : InPlan (p.sizes.tau s η) st) {j : ℕ}
    (hv : c.needsOn .none s D ms vals st = some (j, vals.map (·.1))) (hT : ∀ y ∈ vals, c.TrueOpen .none s D ms acks y.1 y.2) :
    ∀ u ∈ sooner st, valsAt vals u =
      padded s.f (lifted (tStep H k φ η (p.sizes.tau s η) (p.mu H k ((ms.take j).getLast?.getD 0)) u)) := by
  intro u hu
  have t := true_reads hc (hη ▸ hst) hv hT hu
  cases st with
  | pre i =>
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hu
    exact trueOpen_pre hc hη hφ hst.2 _ i' (by
      have := hst.1; have := List.mem_range.1 hi'; unfold need at this; split_ifs at this <;> omega) t
  | w r => exact trueOpen_low hc hη hφ hst _ hu t
  | psi r => exact view_low hc hη hφ hst rfl hv hT hu t
  | lam r =>
    by_cases e : u = .psi r
    · subst e
      generalize valsAt vals (.psi r) = xs at t
      cases t with
      | @mk _ vals' j' _ hv' hj' hT' hx =>
        obtain rfl : j = j' := index_unique (fun _ _ _ h h' => Option.some.inj (h.symm.trans h')) rfl rfl hv hv' hT hT'
        rw [hx, stepVals_true hc (pub := Ctx.pubAt D ms acks vals' (.psi r) j) (st := .psi r) rfl hη hφ hst fun v hv2 =>
          view_low hc hη hφ hst rfl hv' hT' hv2 (true_reads hc (st := .psi r) (hη ▸ hst) hv' hT' hv2)]
        rfl
    · refine view_low hc hη hφ hst rfl hv hT ?_ t
      simp only [sooner, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, e] at hu ⊢
      exact hu
  | _ => cases hst
end Steps
theorem prescribed {σ} {p : Setup L} {H k} {c : Ctx Fq (V L) ℕ} {s st pub} (hc : SignAt c p H k s)
    (hp : c.Prescribed .none σ s st pub) (hs : s.hd.kind = .sign) {η φ} (hη : η = c.shape .none s 1 pub.deal)
    (hφ : φ = Sc.ev (scal p.toSetup (trueW c s pub.deal))) : pub.deals = [pub.deal] ∧ InPlan (p.sizes.tau s η) st ∧
      (st.attemptNo ≠ none → EarlierTrue H k φ η (p.sizes.tau s η) 11 s.f pub.vals) ∧
      c.stepVals .none s pub st (c.truePt s 0) =
        lifted (tStep H k φ η (p.sizes.tau s η) (p.mu H k (pub.msg.getD 0)) st) := by
  have hd : pub.deals = [pub.deal] := by
    obtain ⟨D, e⟩ := List.length_eq_one_iff.1 hp.1
    rw [Pub.deal, e]; rfl
  have hst : InPlan (p.sizes.tau s η) st := by
    have h := hp.2.2.2.2.1
    have e1 : c.circ.npre s η = if 0 < p.sizes.tau s η then 11 else 0 := by rw [hc.npre]; rfl
    have e2 : c.circ.nattempts s η = p.sizes.tau s η := by rw [hc.nattempts]; rfl
    simp only [Ctx.hasStep_none, decide_eq_true_eq, shape_of hd, ← hη, Ctx.steps, hs, e1, e2, ne_eq, not_true, and_false,
      or_false, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons, List.not_mem_nil] at h
    rcases h with ⟨j, hj, rfl⟩ | ⟨r, hr, rfl | rfl | rfl⟩
    · split_ifs at hj with hn
      · exact ⟨hj, hn⟩
      · omega
    all_goals exact hr
  have hv := view_reads hc hη hφ hst hp.2.2.1 hp.2.2.2.1
  rw [List.take_length] at hv
  refine ⟨hd, hst, fun ht => earlierTrue_of fun u hu => hv u ?_, stepVals_true hc hd hη hφ hst hv⟩
  cases st <;> first | exact hu | exact List.mem_append_left _ hu | exact absurd rfl ht
end Gyre.Async.Game.Sg.Sign
