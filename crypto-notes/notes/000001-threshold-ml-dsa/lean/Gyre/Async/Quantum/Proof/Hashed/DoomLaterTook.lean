import Gyre.Async.Proof.Signing.From
import Gyre.Async.Proof.Signing.StageInside
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Doom.Took
open Gyre.Async
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A}

def On (σ : State P A) (dg : Digest P A) : Prop := ∃ run pub, σ.Had (.used dg.sid dg.st run pub) ∧ pub.deal = dg.deal
def Need (σ : State P A) : Fact P A → Prop
  | .digestEchoed dg | .digestHeld dg | .tookSums dg => On σ dg
  | .tookCheck _ _ _ pf => ∃ dg, pf.dg = some dg ∧ On σ dg
  | .took s st _ _ ds .. => ∃ pub, σ.Had (.used s st 2 pub) ∧ pub.deals = ds
  | _ => True
theorem Need.mono {σ' : State P A} (h : ∀ y, σ.Had y → σ'.Had y) {y} (hy : Need σ y) : Need σ' y := by
  have on {dg} (k : On σ dg) : On σ' dg := k.imp fun _ k => k.imp fun _ k => ⟨h _ k.1, k.2⟩
  cases y <;> first | trivial | exact on hy | exact hy.imp fun _ k => ⟨k.1, on k.2⟩ | exact hy.imp fun _ k => ⟨h _ k.1, k.2⟩
theorem started {x : Proc P A} {s st run pub} (h : c.mulOn .none x s st run = some pub) : .used s st run pub ∈ x.mem :=
  Opening.startedOn_mem (Option.eq_some_of_filter_eq_some h)
def quiet : Fact P A → Bool
  | .digestEchoed _ | .digestHeld _ | .tookSums _ | .tookCheck .. | .took .. => false
  | _ => true
theorem of_quiet {fs : List (Fact P A)} (h : fs.all quiet = true) : ∀ y ∈ fs, Need σ y := fun y hy => by
  have := List.all_eq_true.1 h y hy
  cases y <;> trivial
theorem toAll_quiet (s : Sid P A) (j pay) : (toAll s j pay).all quiet = true :=
  List.all_eq_true.2 fun y hy => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
    split <;> rfl
theorem calc_need {au x a r} (hx : x ∈ σ.procs) (ih : ∀ y, σ.Had y → Need σ y) (h : c.actCalc .none au x a = some r) :
    ∀ y ∈ r.facts, Need σ y := by
  have had {y} (hy : y ∈ x.mem) : σ.Had y := ⟨x, hx, hy⟩
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  case digestEcho s st =>
    obtain ⟨z, -, pub, hp, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨⟨1, pub, had (started hp), rfl⟩, of_quiet (toAll_quiet ..)⟩
  case digestHold s st =>
    obtain ⟨z, -, dg, hd, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 (ih (.digestEchoed dg) (had (Calc.echoedDigest_mem hd).1))
  case take s st js =>
    obtain ⟨z, -, pub, -, dg, hd, zs, hz, -, rfl⟩ := h
    have on : On σ dg := ih (.digestHeld dg) (had (Calc.heldDigest_mem hd).1)
    refine List.forall_mem_cons.2 ⟨on, List.forall_mem_cons.2 ⟨trivial, fun y hy => ?_⟩⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    have := (Option.filter_eq_some_iff.1 ((Opening.takes_spec hz).1 w hw)).2
    simp only [Opening.flag_off, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨dg, this.1, on⟩
  case mulKing s st js m =>
    obtain ⟨z, -, pub, hp, zs, -, -, rfl⟩ := h
    refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, fun y hy => ?_⟩, of_quiet (toAll_quiet ..)⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨pub, had (started hp), rfl⟩
  case part s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine of_quiet ?_
    simp only [List.all_cons, List.all_append, List.all_map, Function.comp_def, apply_ite (List.all · quiet),
      quiet, List.all_nil, ite_self, Bool.and_self, Bool.true_and, Bool.and_true, List.all_eq_true]
    intro k _
    by_cases e : k = y.1 <;> simp only [e, if_true, if_false]
  all_goals
    repeat' first | subst h | obtain ⟨_, _, h⟩ := h | obtain ⟨_, h⟩ := h
    refine of_quiet ?_
    simp only [List.all_cons, List.all_append, apply_ite (List.all · quiet), toAll_quiet, quiet, List.all_nil, ite_self,
      Bool.and_self]
theorem need : ∀ σ, c.From .none σ → ∀ y, σ.Had y → Need σ y := by
  refine Basic.reach_inductF c .none (fun _ hs y ⟨x, hx, _⟩ => by simp [hs.1] at hx) ?_
  rintro σ σ' act - ih h y ⟨x', hx', hy⟩
  refine Need.mono (fun _ => Basic.had_step h) ?_
  by_cases hk : Basic.factKind y = 17 ∨ Basic.factKind y = 26 ∨ Basic.factKind y = 27
  swap
  · cases y <;> first | trivial | exact absurd (by simp [Basic.factKind]) hk
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hx'
  rcases Base.origin h ha hy (by omega) with ⟨x, hx, hm⟩ | ⟨t, -, rfl⟩ | ⟨x, b, r, hx, -, hr, hm⟩
  · exact ih y ⟨x, List.mem_of_getElem? hx, hm⟩
  · trivial
  · have hb := Basic.act_kinds hr _ hm
    cases b with
    | arith b => exact calc_need (au := c.auth σ) (List.mem_of_getElem? (Basic.running_some.1 hx).1) ih hr y hm
    | deal b => cases b <;> simp [Basic.actKinds, Basic.dealKinds] at hb <;> omega
    | out b => cases b <;> simp [Basic.actKinds, Basic.outKinds] at hb <;> omega
    | _ => simp [Basic.actKinds] at hb <;> omega
variable (hG : c.Good) (hσ : c.Reachable .none σ)
include hG hσ
theorem used_held {s st run pub} (h : σ.Had (.used s st run pub)) : pub.deals ≠ [] ∧
    ∀ b X, pub.deals[b]? = some X → σ.Had (.held (.deal s (b + 1) X)) := by
  obtain ⟨x, hx, hm⟩ := h
  obtain ⟨-, h1, h2, -⟩ := c.always_afterHold hG σ hσ x hx s st run pub hm
  exact ⟨h1, fun b X e => ⟨x, hx, h2 b X e⟩⟩
theorem on_held {dg} (h : On σ dg) : σ.Had (.held (.deal dg.sid 1 dg.deal)) := by
  obtain ⟨run, pub, hu, e⟩ := h
  obtain ⟨h1, h2⟩ := used_held hG hσ hu
  refine h2 0 _ ?_
  rw [← e, Pub.deal]
  cases hd : pub.deals with
  | nil => exact absurd hd h1
  | cons D Ds => rfl
end Gyre.Async.Hashed.Doom.Took
