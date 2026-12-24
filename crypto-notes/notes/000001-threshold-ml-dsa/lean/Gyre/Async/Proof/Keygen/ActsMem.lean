import Gyre.Async.Proof.Fallback.ActsMem
import Gyre.Async.Proof.Keygen.Twin
import Gyre.Async.Proof.Signing.ActsMem
open Gyre.Async.Both.Move
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def alt₃ (c d : Ctx K A P) : Ctx K A P :=
  { alt c d with circ := { (alt c d).circ with bits := d.circ.bits, omega := d.circ.omega, tee := d.circ.tee } }
theorem Same₃.eq {c c' : Ctx K A P} (h : Same₃ c c') : ∃ d, c' = alt₃ c d := ⟨c', h⟩
theorem layout_alt₃ {c d : Ctx K A P} : (alt₃ c d).layout = c.layout := rfl
theorem leavesOk_alt₃ {c d : Ctx K A P} : (alt₃ c d).leavesOk = c.leavesOk := rfl
theorem keyFrom_alt₃ {c d : Ctx K A P} : (alt₃ c d).keyFrom = c.keyFrom := rfl
theorem itemFrom_alt₃ {c d : Ctx K A P} : (alt₃ c d).itemFrom = c.itemFrom := rfl
def calm (y : Fact P A) : Bool := still y && !(y matches .given .. | .decoded ..)

namespace Move₃
variable (μ : Move₃ K A P) (x : Proc P A)

theorem add_inj (s : Sid P A) (j : ℕ) (a : K) : Function.Injective (μ.add s j a) := fun _ _ h =>
  mapIdx_inj h fun _ _ _ e => add_right_cancel e
def gfact : Fact P A → Fact P A
  | .given q s v => .given q s (μ.add s ((positionIn s.hd.target x.party).getD 0) (μ.lag s ((positionIn s.committee q).getD 0)) v)
  | .decoded s v => .decoded s (μ.add s ((positionIn s.hd.target x.party).getD 0) 1 v)
  | y => y
theorem fact_eq (y : Fact P A) : μ.fact x y = μ.gfact x (μ.toMove₂.fact (position x) y) := by cases y <;> rfl
theorem gfact_inj : Function.Injective (μ.gfact x) := by
  intro y z h
  cases y <;> cases z <;> first | rfl | exact h | (simp only [gfact, reduceCtorEq] at h) | skip
  · simp only [gfact, Fact.given.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [μ.add_inj _ _ _ h]
  · simp only [gfact, Fact.decoded.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [μ.add_inj _ _ _ h]
theorem fact_inj : Function.Injective (μ.fact x) := fun y z h => by
  rw [fact_eq, fact_eq] at h
  exact μ.toMove₂.fact_inj _ (μ.gfact_inj x h)

theorem fact_plain {y : Fact P A} (h : calm y = true) : μ.fact x y = y := by
  simp only [calm, Bool.and_eq_true] at h
  rw [fact_eq, μ.toMove₂.fact_plain _ h.1]
  cases y <;> first | rfl | simp at h
theorem map_plain {l : List (Fact P A)} (h : ∀ y ∈ l, calm y = true) : l.map (μ.fact x) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun y hy => μ.fact_plain x (h y hy)
theorem res_plain {r : Res P A} (h : ∀ y ∈ r.facts, calm y = true) (hp : r.posts = []) : μ.res x r = r := by
  cases r
  subst hp
  simp only [res, μ.map_plain x h, List.map_nil]
theorem plain_toAll (s : Sid P A) (j : ℕ) {pay : ℕ → Pay P A} (h : ∀ k, quiet (pay k) = true) :
    ∀ y ∈ toAll s j pay, calm y = true := by
  intro y hy
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
  split_ifs <;> simp [calm, still, h]
theorem map_toAll (s : Sid P A) (j : ℕ) {pay : ℕ → Pay P A} (h : ∀ k, quiet (pay k) = true) :
    (toAll s j pay).map (μ.fact x) = toAll s j pay :=
  μ.map_plain x (plain_toAll s j h)
theorem map_toAll_moved {s : Sid P A} {j : ℕ} (hj : position x s = j) (pay : ℕ → Pay P A) :
    (toAll s j pay).map (μ.fact x) = toAll s j fun k => μ.pay s j k (pay k) := by
  simp only [toAll, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp only [fact, Move₂.fact, hj]

theorem find_proc {β : Type} (φ : Fact P A → Option β) (h : ∀ y, φ (μ.fact x y) = φ y) :
    (μ.proc x).mem.findSome? φ = x.mem.findSome? φ := by
  simp only [proc, List.findSome?_map]
  exact congrArg (List.findSome? · x.mem) (funext h)
theorem any_proc (φ : Fact P A → Bool) (h : ∀ y, φ (μ.fact x y) = φ y) :
    (μ.proc x).mem.any φ = x.mem.any φ := by
  simp only [proc, List.any_map]
  exact congrArg (List.any x.mem) (funext h)
theorem all_proc (φ : Fact P A → Bool) (h : ∀ y, φ (μ.fact x y) = φ y) :
    (μ.proc x).mem.all φ = x.mem.all φ := by
  simp only [proc, List.all_map]
  exact congrArg (List.all x.mem) (funext h)
theorem flatMap_proc {β : Type} (φ : Fact P A → List β) (h : ∀ y, φ (μ.fact x y) = φ y) :
    (μ.proc x).mem.flatMap φ = x.mem.flatMap φ := by
  simp only [proc, List.flatMap_map]
  exact congrArg (List.flatMap · x.mem) (funext h)

theorem party_proc : (μ.proc x).party = x.party := rfl
theorem life_proc : (μ.proc x).life = x.life := rfl
theorem up_proc : (μ.proc x).up = x.up := rfl
theorem logs_proc : (μ.proc x).logs = x.logs := rfl
theorem lg_proc : (μ.proc x).lg = x.lg := rfl
theorem has_fact (y : Fact P A) : (μ.proc x).has (μ.fact x y) = x.has y := by
  simp only [Proc.has, proc, List.mem_map_of_injective (μ.fact_inj _)]
theorem has_proc {y : Fact P A} (h : calm y = true) : (μ.proc x).has y = x.has y := by
  conv_lhs => rw [← μ.fact_plain x h]
  exact μ.has_fact x y
theorem frames_proc (s : Sid P A) (h : ℕ) :
    (μ.proc x).frames s h = (x.frames s h).map (μ.pay s h (position x s)) := by
  simp only [Proc.frames, proc, List.filterMap_map, List.map_filterMap]
  congr 1
  funext y
  cases y with
  | got s' h' y =>
    by_cases e : s' = s ∧ h' = h
    · obtain ⟨rfl, rfl⟩ := e
      simp [fact, Move₂.fact]
    · simp only [Function.comp_apply, fact, Move₂.fact, if_neg e, Option.map_none]
  | _ => rfl
theorem frame_moved (s : Sid P A) (h : ℕ) (nm : Name) :
    (μ.proc x).frame s h nm = (x.frame s h nm).map (μ.pay s h (position x s)) := by
  simp only [Proc.frame, frames_proc, List.find?_map]
  congr 2
  funext y
  simp only [Function.comp_apply, Move₂.name_pay]
theorem frame_name {s : Sid P A} {h : ℕ} {nm : Name} {y : Pay P A} (e : x.frame s h nm = some y) : y.name = nm := by
  simpa using List.find?_some e
theorem frame_quiet (s : Sid P A) (h : ℕ) (nm : Name) (hn : nm.1 < 12 ∨ 14 < nm.1) :
    (μ.proc x).frame s h nm = x.frame s h nm := by
  rw [frame_moved]
  rcases e : x.frame s h nm with _ | y
  · rfl
  · have := frame_name x e
    subst this
    cases y <;> first | rfl | simp [Pay.name] at hn
theorem frame_proc : (∀ s h o a b, (μ.proc x).frame s h (1, o, a, b) = x.frame s h (1, o, a, b)) ∧
    (∀ s h o a b, (μ.proc x).frame s h (3, o, a, b) = x.frame s h (3, o, a, b)) ∧
    (∀ s h o a b, (μ.proc x).frame s h (5, o, a, b) = x.frame s h (5, o, a, b)) ∧
    (∀ s h o a b, (μ.proc x).frame s h (6, o, a, b) = x.frame s h (6, o, a, b)) ∧
    (∀ s h o a b, (μ.proc x).frame s h (17, o, a, b) = x.frame s h (17, o, a, b)) ∧
    (∀ s h o a b, (μ.proc x).frame s h (18, o, a, b) = x.frame s h (18, o, a, b)) ∧
    ∀ s h o a b, (μ.proc x).frame s h (21, o, a, b) = x.frame s h (21, o, a, b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun s h o a b => μ.frame_quiet x s h _ (by simp)
theorem frame_isSome (s : Sid P A) (h : ℕ) (nm : Name) :
    ((μ.proc x).frame s h nm).isSome = (x.frame s h nm).isSome := by rw [frame_moved, Option.isSome_map]
theorem frame_isNone (s : Sid P A) (h : ℕ) (nm : Name) :
    ((μ.proc x).frame s h nm).isNone = (x.frame s h nm).isNone := by rw [frame_moved, Option.isNone_map]
theorem stmts_proc : (μ.proc x).stmts = x.stmts := by
  funext s b h
  simp only [Proc.stmts, frames_proc, List.filterMap_map]
  congr 1
  funext y
  cases y <;> rfl
theorem firstHd_proc : (μ.proc x).firstHd = x.firstHd := by
  funext s b i; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem goodOn_proc : (μ.proc x).goodOn = x.goodOn := by
  funext s i H; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem keyedOn_proc : (μ.proc x).keyedOn = x.keyedOn := by
  funext s i H; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem dealtAt_proc : (μ.proc x).dealtAt = x.dealtAt := by
  funext s b; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem dealtHd_proc : (μ.proc x).dealtHd = x.dealtHd := by funext s b; simp only [Proc.dealtHd, dealtAt_proc]
theorem lastSaid_proc : (μ.proc x).lastSaid = x.lastSaid := by
  funext s b; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem heldDec_proc : (μ.proc x).heldDec = x.heldDec := by
  funext s k; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem openedAt_proc : (μ.proc x).openedAt = x.openedAt := by
  funext s st; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem usedStep_proc : (μ.proc x).usedStep = x.usedStep := by
  funext s st run; exact μ.any_proc x _ fun y => by cases y <;> rfl
theorem heldDigest_proc : (μ.proc x).heldDigest = x.heldDigest := by
  funext s st; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem heldProof_proc (s : Sid P A) (st : Step) (run j : ℕ) :
    (μ.proc x).heldProof s st run j = (x.heldProof s st run j).map (μ.proof s st j) := by
  simp only [Proc.heldProof, proc, List.findSome?_map, List.map_findSome?]
  congr 1
  funext y
  cases y with
  | proofHeld s' st' run' j' pf =>
    by_cases e : s' = s ∧ st' = st ∧ run' = run ∧ j' = j
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      simp [fact, Move₂.fact]
    · simp only [Function.comp_apply, fact, Move₂.fact, if_neg e, Option.map_none]
  | _ => rfl
theorem endsAt_proc : (μ.proc x).endsAt = x.endsAt := by
  funext s st run j; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem givenBy_proc (q : P) (s : Sid P A) : (μ.proc x).givenBy q s =
    (x.givenBy q s).map (μ.add s ((positionIn s.hd.target x.party).getD 0) (μ.lag s ((positionIn s.committee q).getD 0))) := by
  simp only [Proc.givenBy, proc, List.findSome?_map, List.map_findSome?]
  congr 1
  funext y
  cases y with
  | given q' s' v =>
    by_cases h : q' = q ∧ s' = s
    · obtain ⟨rfl, rfl⟩ := h; simp [fact]
    · simp only [Function.comp_apply, fact, if_neg h, Option.map_none]
  | _ => rfl
theorem decodedAt_proc (s : Sid P A) : (μ.proc x).decodedAt s =
    (x.decodedAt s).map (μ.add s ((positionIn s.hd.target x.party).getD 0) 1) := by
  simp only [Proc.decodedAt, proc, List.findSome?_map, List.map_findSome?]
  congr 1
  funext y
  cases y with
  | decoded s' v =>
    by_cases h : s' = s
    · subst h; simp [fact]
    · simp only [Function.comp_apply, fact, if_neg h, Option.map_none]
  | _ => rfl
theorem approvesTask_proc : (μ.proc x).approvesTask = x.approvesTask := by
  funext s; simp only [Proc.approvesTask, μ.has_proc x (y := .ok _) (by simp [calm, still])]
theorem startedOn_proc : (μ.proc x).startedOn = x.startedOn := by
  funext s st run; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem echoedDigest_proc : (μ.proc x).echoedDigest = x.echoedDigest := by
  funext s st; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem provedIn_proc : (μ.proc x).provedIn = x.provedIn := by
  funext s st run; exact μ.any_proc x _ fun y => by cases y <;> rfl
theorem vecOf_proc : (μ.proc x).vecOf = x.vecOf := by
  funext s h nm
  simp only [Proc.vecOf, frame_moved, Option.bind_map]
  congr 1
  funext y
  cases y <;> rfl
theorem firstProof_one (s : Sid P A) (st : Step) (j : ℕ) : (μ.proc x).firstProof s st 1 j = x.firstProof s st 1 j := by
  simp only [Proc.firstProof, if_true, μ.frame_quiet x s j (22, some st, 1, 0) (by simp)]
theorem firstProof_two (s : Sid P A) (st : Step) {run : ℕ} (hr : run ≠ 1) (j : ℕ) :
    (μ.proc x).firstProof s st run j = (x.firstProof s st run j).map (μ.proof s st j) := by
  simp only [Proc.firstProof, if_neg hr, frame_moved]
  rcases e : x.frame s j (13, some st, run, 0) with _ | y
  · rfl
  · have := frame_name x e
    cases y with
    | proof st' pf =>
      simp only [Pay.name, Prod.mk.injEq, Option.some.injEq] at this
      obtain ⟨-, rfl, -⟩ := this
      rfl
    | check st' pf => simp [Pay.name] at this
    | _ => rfl
theorem madeTo_proc : (μ.proc x).madeTo = x.madeTo := by
  funext s j l nm
  simp only [Proc.madeTo, frame_isSome]
  split_ifs
  · rfl
  · exact μ.any_proc x _ fun y => by cases y <;> first | rfl | simp only [fact, Move₂.fact, Move₂.name_pay]
theorem saysGood_proc : (μ.proc x).saysGood = x.saysGood := by
  funext s i H
  simp only [Proc.saysGood, goodOn_proc]
  congr 3
  funext q
  simp only [Proc.bans, proc, List.dropWhile_map, List.any_map]
  congr 1
  · congr 1
    funext y
    cases y <;> rfl
  · funext y
    cases y <;> rfl
theorem joinedAt_proc (s : Sid P A) :
    (μ.proc x).joinedAt s = (x.joinedAt s).map fun y => (y.1, μ.share s y.1 y.2) := by
  simp only [Proc.joinedAt, proc, List.findSome?_map, List.map_findSome?]
  congr 1
  funext y
  cases y with
  | joined s' j sh => by_cases h : s' = s <;> simp [fact, Move₂.fact, h]
  | _ => rfl
theorem ptsOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) :
    (μ.proc x).ptsOn s i H = (x.ptsOn s i H).map (μ.pts s i (position x s) H) := by
  simp only [Proc.ptsOn, proc, List.findSome?_map, List.map_findSome?]
  congr 1
  funext y
  cases y with
  | pts s' i' H' xs =>
    by_cases h : s' = s ∧ i' = i ∧ H' = H
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp [fact, Move₂.fact]
    · simp only [Function.comp_apply, fact, Move₂.fact, if_neg h, Option.map_none]
  | _ => rfl
theorem ptsOn_isSome (s : Sid P A) (i : ℕ) (H : Header P A) :
    ((μ.proc x).ptsOn s i H).isSome = (x.ptsOn s i H).isSome := by rw [ptsOn_proc, Option.isSome_map]
theorem ptsOn_isNone (s : Sid P A) (i : ℕ) (H : Header P A) :
    ((μ.proc x).ptsOn s i H).isNone = (x.ptsOn s i H).isNone := by rw [ptsOn_proc, Option.isNone_map]

variable (c d : Ctx K A P) (F : Faults) (au : P → Signed P A → Bool)
theorem live_proc (s : Sid P A) :
    (alt₃ c d).live (μ.proc x) s = (c.live x s).map fun y => (y.1, μ.share s y.1 y.2) := by
  unfold Ctx.live Ctx.current
  rw [lg_proc, joinedAt_proc]
  by_cases h : (x.lg s).isOpen s = true <;> simp [h]
theorem gateDec_proc : Ctx.gateDec F (μ.proc x) = Ctx.gateDec F x := by
  funext g s k; simp only [Ctx.gateDec, lg_proc, heldDec_proc]
theorem gateDeal_proc : Ctx.gateDeal F (μ.proc x) = Ctx.gateDeal F x := by
  funext s b; simp only [Ctx.gateDeal, gateDec_proc, stmts_proc]
theorem heldDeals_proc : Ctx.heldDeals F (μ.proc x) = Ctx.heldDeals F x := by
  funext s k; simp only [Ctx.heldDeals, gateDeal_proc]
theorem prevFor_proc : (alt₃ c d).prevFor F (μ.proc x) = c.prevFor F x := by
  funext s b; simp only [Ctx.prevFor, heldDeals_proc]; rfl
theorem onHeld_proc : (alt₃ c d).onHeld F (μ.proc x) = c.onHeld F x := by
  funext s H; simp only [Ctx.onHeld, prevFor_proc]
theorem countedHere_proc : Ctx.countedHere F (μ.proc x) = Ctx.countedHere F x := by
  funext s b i; simp only [Ctx.countedHere, gateDeal_proc]
theorem complaintOf_proc : Ctx.complaintOf F (μ.proc x) = Ctx.complaintOf F x := by
  funext s b i H l; simp only [Ctx.complaintOf, gateDeal_proc, frame_proc]
theorem relayFrom_proc : Ctx.relayFrom (μ.proc x) = Ctx.relayFrom x := by
  funext s b i r; simp only [Ctx.relayFrom, μ.frame_quiet x s r (23, none, b, i) (by simp)]
theorem stmtsOf_proc : Ctx.stmtsOf F au (μ.proc x) = Ctx.stmtsOf F au x := by
  funext s b l
  refine μ.flatMap_proc x _ fun y => ?_
  cases y with
  | got s' h y => cases y <;> rfl
  | _ => rfl
theorem firstGood_proc : Ctx.firstGood F au (μ.proc x) = Ctx.firstGood F au x := by
  funext s l i H; simp only [Ctx.firstGood, stmtsOf_proc]
theorem countsGood_proc : Ctx.countsGood F au (μ.proc x) = Ctx.countsGood F au x := by
  funext s j l i H; simp only [Ctx.countsGood, firstGood_proc, saysGood_proc]
theorem goodCount_proc : Ctx.goodCount F au (μ.proc x) = Ctx.goodCount F au x := by
  funext s j i H; simp only [Ctx.goodCount, countsGood_proc]
theorem aboutNow_proc : Ctx.aboutNow F au (μ.proc x) = Ctx.aboutNow F au x := by
  funext s b j; simp only [Ctx.aboutNow, Ctx.saysDone, firstHd_proc, saysGood_proc, countsGood_proc, madeTo_proc]
theorem keyHere_proc : Ctx.keyHere F (μ.proc x) = Ctx.keyHere F x := by
  funext s pub j y; simp only [Ctx.keyHere, dealtAt_proc, frame_proc, goodOn_proc, keyedOn_proc]
theorem hasKeys_proc : Ctx.hasKeys F (μ.proc x) = Ctx.hasKeys F x := by
  funext s pub j k; simp only [Ctx.hasKeys, keyHere_proc]
theorem hasVecs_proc : Ctx.hasVecs (μ.proc x) = Ctx.hasVecs x := by
  funext s nm hs len; simp only [Ctx.hasVecs, vecOf_proc]
theorem stands_proc (s : Sid P A) (st : Step) (run j : ℕ) :
    Ctx.stands .none (μ.proc x) s st run j = (Ctx.stands .none x s st run j).map (μ.proof s st j) := by
  simp only [Ctx.stands, heldProof_proc, endsAt_proc, Faults.none, Bool.false_eq_true, if_false, Option.filter_map]
  rfl
end Move₃

theorem bind_live₃ {c d : Ctx K A P} {μ : Move₃ K A P} {x : Proc P A} {s : Sid P A} {β γ : Type} {m : β → γ}
    {f : ℕ × Share A → Option β} {f' : ℕ × Share A → Option γ}
    (h : ∀ j sh, c.live x s = some (j, sh) → f' (j, μ.share s j sh) = (f (j, sh)).map m) :
    ((alt₃ c d).live (μ.proc x) s).bind f' = ((c.live x s).bind f).map m := by
  rw [Move₃.live_proc]
  rcases e : c.live x s with _ | ⟨j, sh⟩
  · rfl
  · exact h j sh e
end Gyre.Async.Both
