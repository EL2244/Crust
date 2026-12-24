import Gyre.Async.Statement.Model.Step
import Gyre.Async.Statement.Model.Taken
set_option linter.unusedSectionVars false
namespace Gyre.Async.Seed
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
def reseed (c : Ctx K A P) (T : List A → List (Form K A ℕ)) (Y : List A → List A → A × A) : Ctx K A P :=
  { c with circ := { c.circ with tee := T, key := Y } }
variable (c : Ctx K A P) (T : List A → List (Form K A ℕ)) (Y : List A → List A → A × A) (x : Proc P A) (s : Sid P A)
local notation "𝐫" => reseed c T Y
theorem myPt_r : (𝐫).myPt x s = c.myPt x s := rfl
theorem live_r : (𝐫).live x s = c.live x s := rfl
theorem modeOn_r (pub st) : (𝐫).modeOn .none s pub st = c.modeOn .none s pub st := rfl
theorem wires_r (pub pt) : (𝐫).wires .none s pub pt = c.wires .none s pub pt := by
  funext w
  cases w <;> simp only [Ctx.wires, Ctx.wire] <;> rfl
theorem serves_r (η msgOf l W) : ∀ k, (𝐫).serves .none s η msgOf l W k = c.serves .none s η msgOf l W k
  | 0 => rfl
  | k + 1 => by simp only [Ctx.serves, serves_r η msgOf l W k]; rfl
theorem servedBy_r (η msgOf W st) : (𝐫).servedBy .none s η msgOf W st = c.servedBy .none s η msgOf W st := by
  simp only [Ctx.servedBy, serves_r]; rfl
theorem needs_r (η msgOf look st) : (𝐫).needs .none s η msgOf look st = c.needs .none s η msgOf look st := by
  simp only [Ctx.needs, servedBy_r]; rfl
theorem gate_r (st run) : (𝐫).gate .none x s st run = c.gate .none x s st run := by
  simp only [Ctx.gate, Ctx.pubFor, needs_r]; rfl
theorem stepVals_r (pub) {st} (pt) (h : st = .pub → T (valsAt pub.vals .rho) = c.circ.tee (valsAt pub.vals .rho)) :
    (𝐫).stepVals .none s pub st pt = c.stepVals .none s pub st pt := by
  cases st
  case pub =>
    simp only [Ctx.stepVals, wires_r, Ctx.reshareVals, Ctx.teeOn, Faults.none, Bool.false_eq_true, if_false]
    exact congrArg _ (h rfl)
  all_goals simp only [Ctx.stepVals, wires_r]; try rfl
theorem not_mul (pub) : c.modeOn .none s pub .pub ≠ .mul := nofun
theorem mulOn_r (st run) : (𝐫).mulOn .none x s st run = c.mulOn .none x s st run := by
  by_cases h : st = .pub
  · subst h
    simp only [Ctx.mulOn, modeOn_r, not_mul, false_and, decide_false, Faults.none, Bool.false_eq_true, if_false]
  · have e (pub pt) := stepVals_r c T Y s pub (st := st) pt (absurd · h)
    simp only [Ctx.mulOn, Ctx.listLen, gate_r, e]; rfl
theorem mulOn_ne {st run pub} (h : c.mulOn .none x s st run = some pub) : st ≠ .pub := by
  rintro rfl
  exact not_mul c s pub (of_decide_eq_true (Option.filter_eq_some_iff.1 h).2).1
theorem gate_two {st pub} (h : c.gate .none x s st 2 = some pub) : st ≠ .pub := by
  rintro rfl
  have := (Option.filter_eq_some_iff.1 h).2
  simp [Faults.none, not_mul] at this
theorem lookup_opened {l : List Step} {vals} (h : x.openedAll s l = some vals) (st : Step) :
    valsAt vals st = (x.openedAt s st).getD [] ∨ valsAt vals st = [] := by
  unfold Proc.openedAll at h
  induction l generalizing vals with
  | nil => cases h; exact .inr rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, ⟨v, hv, rfl⟩, r, hr, rfl⟩ := h
    by_cases e : st = a
    · subst e; exact .inl (by simp [valsAt, hv])
    · rcases ih hr with k | k
      · exact .inl (by rw [← k]; simp [valsAt, List.lookup_cons, beq_eq_false_iff_ne.2 e])
      · exact .inr (by rw [← k]; simp [valsAt, List.lookup_cons, beq_eq_false_iff_ne.2 e])
theorem gate_rho {st run pub} (h : c.gate .none x s st run = some pub) :
    valsAt pub.vals .rho = (x.openedAt s .rho).getD [] ∨ valsAt pub.vals .rho = [] := by
  obtain ⟨ds, -, h⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1
  obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨vals, hv, h⟩ := Option.bind_eq_some_iff.1 h
  have e : pub.vals = vals := by
    split at h
    · cases h; rfl
    all_goals obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  rw [e]
  exact lookup_opened x s hv _
def sidOf : Local P A → Option (Sid P A)
  | .arith a => some a.sid
  | .out (.endorse s) => some s
  | _ => none
def Agree (s : Sid P A) : Prop := ∀ xs, xs = (x.openedAt s .rho).getD [] ∨ xs = [] → T xs = c.circ.tee xs ∧ Y xs = c.circ.key xs
theorem bind_eq {α β : Type} {o : Option α} {f g : α → Option β} (h : ∀ a, o = some a → f a = g a) : o.bind f = o.bind g := by
  cases o
  exacts [rfl, h _ rfl]
theorem calc_r (au) (a : Calc P A) (h : Agree c T Y x a.sid) : (𝐫).actCalc .none au x a = c.actCalc .none au x a := by
  cases a with
  | toKings s st =>
    simp only [Ctx.actCalc, Ctx.actToKings, gate_r, live_r]
    exact bind_eq fun y _ => bind_eq fun pub hp => by
      have e (pt) := stepVals_r c T Y s pub (st := st) pt fun _ => (h _ (gate_rho c x s hp)).1
      simp only [Ctx.stepPt_none, myPt_r, e]; rfl
  | showPts s st =>
    simp only [Ctx.actCalc, Ctx.actShowPts, gate_r, live_r]
    exact bind_eq fun y _ => bind_eq fun pub hp => by
      have e (pt) := stepVals_r c T Y s pub (st := st) pt fun _ => (h _ (gate_rho c x s hp)).1
      simp only [Ctx.stepPt_none, myPt_r, e]; rfl
  | part s st =>
    simp only [Ctx.actCalc, Ctx.actPart, gate_r, live_r]
    exact bind_eq fun y _ => bind_eq fun pub hp => by
      have e (pt) := stepVals_r c T Y s pub (st := st) pt fun _ => (h _ (gate_rho c x s hp)).1
      simp only [myPt_r, e]; rfl
  | mulSend s st salts =>
    simp only [Ctx.actCalc, Ctx.actMulSend, gate_r, live_r]
    exact bind_eq fun y _ => bind_eq fun pub hp => by
      have e (pt) := stepVals_r c T Y s pub (st := st) pt (absurd · (gate_two c x s hp))
      simp only [myPt_r, Ctx.colsOn, Ctx.masksOn, wires_r, e]; rfl
  | kingSum s st =>
    simp only [Ctx.actCalc, Ctx.actKingSum, mulOn_r, live_r]
    exact bind_eq fun y _ => bind_eq fun pub hp => by
      have e (pt) := stepVals_r c T Y s pub (st := st) pt (absurd · (mulOn_ne c x s hp))
      simp only [myPt_r, Ctx.listLen, e]; rfl
  | digestEcho s st =>
    simp only [Ctx.actCalc, Ctx.actDigestEcho, mulOn_r, live_r]
    exact bind_eq fun y _ => bind_eq fun pub hp => by
      have e (pt) := stepVals_r c T Y s pub (st := st) pt (absurd · (mulOn_ne c x s hp))
      simp only [myPt_r, Ctx.listLen, e]; rfl
  | check s st =>
    simp only [Ctx.actCalc, Ctx.actCheck, mulOn_r, live_r]
    exact bind_eq fun y _ => bind_eq fun pub hp => by
      have e (pt) := stepVals_r c T Y s pub (st := st) pt (absurd · (mulOn_ne c x s hp))
      simp only [myPt_r, Ctx.checkOn, Ctx.chkOn, wires_r, e]; rfl
  | take s st js => simp only [Ctx.actCalc, Ctx.actTake, mulOn_r, live_r]; rfl
  | proofEcho s st run j => simp only [Ctx.actCalc, Ctx.actProofEcho, mulOn_r, live_r]; rfl
  | endsShow s st run j => simp only [Ctx.actCalc, Ctx.actEndsShow, mulOn_r, live_r, Ctx.endsOn, wires_r]; rfl
  | mulKing s st js m => simp only [Ctx.actCalc, Ctx.actMulKing, mulOn_r, live_r]; rfl
  | _ => rfl
theorem act_r (au) (b : Local P A) (h : ∀ s, sidOf b = some s → Agree c T Y x s) :
    (𝐫).act .none au x b = c.act .none au x b := by
  cases b with
  | arith a => exact calc_r c T Y x au a (h _ rfl)
  | attempts a => cases a; rfl
  | deal a => cases a <;> rfl
  | out a =>
    cases a with
    | give s j => simp only [Ctx.act, Ctx.actOut, Ctx.actGive, gate_r, Ctx.giveVals, wires_r]; rfl
    | endorse s =>
      simp only [Ctx.act, Ctx.actOut, Ctx.actEndorse, live_r, Faults.none, Bool.false_eq_true, if_false]
      refine bind_eq fun _ _ => bind_eq fun acks _ => bind_eq fun y hy => ?_
      have e : y.2.1 = (x.openedAt s .rho).getD [] ∨ y.2.1 = [] := by
        obtain ⟨cs, -, hy⟩ := Option.bind_eq_some_iff.1 hy
        split at hy
        · obtain ⟨rho, hr, hy⟩ := Option.bind_eq_some_iff.1 hy
          obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
          exact .inl (by rw [hr]; rfl)
        · cases hy; exact .inr rfl
      have k : (𝐫).newKey .none s y.2.1 y.2.2 = c.newKey .none s y.2.1 y.2.2 := by
        unfold Ctx.newKey
        exact if_congr .rfl (congrArg some (congrFun (h s rfl _ e).2 _)) rfl
      exact congrArg (fun z => Ctx.signObj x s (.out ⟨s, ⟨_, z, _, _⟩⟩)) k
    | _ => rfl
  | _ => rfl
theorem join_r (F au) : (𝐫).act F au x (.join s) = c.act F au x (.join s) := rfl
theorem step_r {a : Act P A} (h : ∀ pid b, a ≠ .loc pid b) (σ) : (𝐫).step .none a σ = c.step .none a σ := by
  cases a with
  | loc pid b => exact (h pid b rfl).elim
  | _ => rfl
end Gyre.Async.Seed
