import Gyre.Async.Quantum.Proof.Attackers.LazyDealt
open Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} {c : C L} {s : Sd L} {u w μ₀ μ n m : ℕ}
variable {ok : Sd L → Prop} {o : ((i : ι) → X i) → C L} {x : Proc ℕ (V L)}

theorem Held.alive (hx : Held ok x) {y} (e : c.live x s = some y) : ok s := by
  unfold Ctx.live at e
  split at e
  exacts [hx.joined s y e, nomatch e]
namespace Rds
variable (h : Rds ok c μ₀ μ o) (hz : ∀ s, ok s → Sized c u w s) (le : μ₀ ≤ μ) (hx : Held ok x)
include h hz le hx
local notation "B" => 256 * u + 4 * μ + 512 * μ₀
theorem actDeal (b keys N) : Rd B fun t => (tab c (o t)).actDeal .none x s b keys N :=
  Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.prevFor .none x s b) fun prev _ => by
    refine Rd.guard (p := nOk s y.1 N) (b := none) (fun hn => ?_) fun hn t => by simp [hn, Faults.none]
    refine ((h.dealt (hx.alive hy) (hz s (hx.alive hy)) le hn prev keys y.2).factor fun t t' e => ?_).mono (by omega)
    have e1 := congrArg Prod.fst e
    have e2 : ((tab c (o t)).asDealer .none).mkHeader s y.1 prev N keys y.2 =
      ((tab c (o t')).asDealer .none).mkHeader s y.1 prev N keys y.2 := congrArg Prod.snd e
    have e3 : ((tab c (o t)).layout s prev).map (fun v => (tab c (o t)).dealPt s y.1 prev N keys y.2 v y.1) =
        ((tab c (o t')).layout s prev).map fun v => (tab c (o t')).dealPt s y.1 prev N keys y.2 v y.1 :=
      List.map_congr_left fun v hv => drawn_pt y.2 (nOk_spec hn).1 e1 (.tail _ hv) _
    dsimp only
    rw [e2, e3]
    refine if_congr Iff.rfl (congrArg (fun z => some (Res.mk (facts := _ ++ z) ..)) (List.map_congr_left fun l hl => ?_)) rfl
    simp only [Faults.none, Bool.false_eq_true, if_false]
    rw [drawn_item y.2 (nOk_spec hn).1 e1 (List.mem_filter.1 hl).1]
theorem actGood (i H) : Rd B fun t => (tab c (o t)).actGood .none x s i H :=
  Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ fun pay _ => by
    have top : (if c.honest s i then μ else μ₀) ≤ μ := by split <;> omega
    cases pay with
    | deal H' key item =>
      refine (((h.pass (hx.alive hy) (hz s (hx.alive hy)) i H y.1 key item).pair
        (h.points (hz s (hx.alive hy)) i H y.1 key item)).factor fun t t' e => ?_).mono (by omega)
      have e1 : (tab c (o t)).passLoose .none s i (testHd .none x .ptsOwnHeader s i H) y.1 key item =
          (tab c (o t')).passLoose .none s i (testHd .none x .ptsOwnHeader s i H) y.1 key item :=
        (passLoose_none ..).trans ((congrArg Prod.fst e).trans (passLoose_none ..).symm)
      have e2 : (tab c (o t)).goodFacts s i H y.1 key item = (tab c (o t')).goodFacts s i H y.1 key item :=
        congrArg (fun z => [Fact.good s i H key item, Fact.pts s i H z]) (congrArg Prod.snd e)
      dsimp only
      rw [e1, e2]; rfl
    | _ => exact .const _
omit hz le hx in
theorem actForward (b i l) : Rd μ₀ fun t => (tab c (o t)).actForward .none x s b i l :=
  Rd.bind₀ (o := c.live x s) fun y _ => Rd.bind₀ fun H _ => Rd.bind₀ fun pay _ => by
    cases pay with
    | answer _ _ lvs => exact (h.leafOk (s := s) i H).factor fun t t' e => by dsimp only; rw [e]
    | _ => exact .const _
omit le hx hz in
theorem testHere (hz : Sized c u w s) (i H j lvs) : Rd (u + 2 * μ₀) fun t => (tab c (o t)).testHere .none x s i H j lvs :=
  (h.agree hz i H j ((c.keyFrom s lvs).headD 0)).comp fun a => c.onHeld .none x s H && a
omit le in
theorem actRebuild (b i hs) : Rd B fun t => (tab c (o t)).actRebuild .none x s b i hs :=
  Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ fun H _ => Rd.bind₀ fun q _ => by
    dsimp only
    generalize (hs.filterMap _ : List (Leaf ℕ (V L))) = lvs
    have z := hz s (hx.alive hy)
    refine ((((h.leavesOk (s := s) i H y.1 lvs).pair (h.testHere (x := x) z i H y.1 lvs)).pair
      (h.points z i H y.1 (c.keyFrom s lvs) (c.itemFrom s i H y.1 lvs))).factor fun t t' e => ?_).mono (by omega)
    have e1 := congrArg (·.1.1) e
    have e2 : (tab c (o t)).testHere .none x s i (testHd .none x .rebuildOwnHeader s i H) y.1 lvs =
      (tab c (o t')).testHere .none x s i (testHd .none x .rebuildOwnHeader s i H) y.1 lvs := congrArg (·.1.2) e
    have e3 : ((tab c (o t)).layout s H.prev).map ((tab c (o t)).ptFrom s i H y.1 ((tab c (o t)).keyFrom s lvs)
        ((tab c (o t)).itemFrom s i H y.1 lvs)) = ((tab c (o t')).layout s H.prev).map ((tab c (o t')).ptFrom s i H y.1
        ((tab c (o t')).keyFrom s lvs) ((tab c (o t')).itemFrom s i H y.1 lvs)) := congrArg Prod.snd e
    dsimp only at e1
    rw [e1, e2, e3]; rfl
omit le in
theorem actConfirm (b i l) : Rd B fun t => (tab c (o t)).actConfirm .none x s b i l :=
  Rd.bind₀ (o := c.live x s) fun _ hy => Rd.bind₀ fun H _ => Rd.bind₀ fun _ _ => Rd.bind₀ fun lvs _ =>
    ((h.testHere (x := x) (hz s (hx.alive hy)) i H l lvs).factor fun t t' e => by rw [e]; rfl).mono (by omega)
omit le hx hz in
theorem helpFrom (hz : Sized c u w s) (b i H r j) : Rd (2 * u + 3 * μ₀) fun t => (tab c (o t)).helpFrom .none x s b i H r j :=
  Rd.bind₀ fun pay _ => by
    cases pay with
    | help _ _ k lf =>
      have := (((h.leafOk (s := s) i H).pair (h.agree hz i H j k)).pair (h.slice hz H.prev H.b i j [k] r)).comp
        fun z => if (false || z.1.1 j r lf && z.1.2) = true then some (List.zipWith (· + ·) lf.frag z.2) else none
      exact Rd.mono (m := 2 * u + 3 * μ₀) this (by omega)
    | _ => exact .const _
omit le in
theorem actRelay (b i l hs) : Rd B fun t => (tab c (o t)).actRelay .none x s b i l hs :=
  Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ fun H _ => Rd.bind₀ fun q _ => by
    have z := hz s (hx.alive hy)
    refine Rd.guard (p := decide (hs.length = s.f + 1)) (b := none) (fun hn => ?_) fun hn t => by simp [hn, Faults.none]
    have hl : hs.length ≤ 64 := by have := z.f; have := of_decide_eq_true hn; omega
    refine (Rd.list (fun j _ => h.helpFrom (x := x) z b i H y.1 j) hl fun t t' e => ?_).mono (by omega)
    have e1 : hs.all (fun j => ((tab c (o t)).helpFrom .none x s b i H y.1 j).isSome) =
        hs.all fun j => ((tab c (o t')).helpFrom .none x s b i H y.1 j).isSome := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall₂_congr fun j hj => by rw [e j hj]
    have e2 (a) : (tab c (o t)).atPosition s.f ((tab c (o t)).cols s H.prev).length hs
        (fun j => ((tab c (o t)).helpFrom .none x s b i H y.1 j).getD []) a = (tab c (o t')).atPosition s.f
        ((tab c (o t')).cols s H.prev).length hs (fun j => ((tab c (o t')).helpFrom .none x s b i H y.1 j).getD []) a :=
      List.map_congr_left fun k _ => congrFun (interp_congr c.I fun j hj => by dsimp only; rw [e j (List.mem_of_mem_take hj)]) a
    rw [e1, e2]; rfl
end Rds
theorem dealing : Dealing L := fun _ _ _ c o u w μ₀ μ h hz _ le au x a hx => by
  cases a with
  | deal s b keys N => exact h.actDeal hz le hx b keys N
  | good s i H => exact h.actGood hz le hx i H
  | forward s b i j => exact (h.actForward b i j).mono (by omega)
  | rebuild s b i hs => exact h.actRebuild hz hx b i hs
  | confirm s b i j => exact h.actConfirm hz hx b i j
  | relay s b i j hs => exact h.actRelay hz hx b i j hs
  | _ => exact .of_all fun _ _ => rfl
end Gyre.Async.Quantum.Lazy
