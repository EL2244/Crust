import Gyre.Async.Proof.Runs.RunTrue

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {j : ℕ} {x : Proc ℕ A}

def dealFacts (c : Ctx K A ℕ) (s : Sid ℕ A) (j : ℕ) (N : List ℕ) (keys : List (List A)) (sh : Share A) :
    List (Fact ℕ A) :=
  let H := c.mkHeader s j [] N keys sh
  [.dealt s keys H, .first s j H, .good s j H [] [],
    .pts s j H ((c.layout s []).map fun v => c.dealPt s j [] N keys sh v j)] ++
  (s.members.filter fun l => decide (l ≠ j)).map fun l => .made s l (.deal H (Ctx.keyOf keys l) (c.mkItem s j [] N keys sh l))

theorem act_deal {au : ℕ → Signed ℕ A → Bool} {N : List ℕ} {keys : List (List A)} {sh : Share A}
    (hlive : c.live x s = some (j, sh)) (hdealt : x.dealtHd s 1 = none) (hkl : keys.length = s.n)
    (hkf : ∀ g' ∈ keys, g'.length = s.f + 1) (hN : nOk s j N = true) :
    c.act Faults.none au x (.deal (.deal s 1 keys N)) = some { facts := dealFacts c s j N keys sh } := by
  have hall : keys.all (fun g' => decide (g'.length = s.f + 1)) = true := by
    rw [List.all_eq_true]
    intro g' hg'
    simp [hkf g' hg']
  simp [Ctx.act, Ctx.actDealing, Ctx.actDeal, hlive, hdealt, hkl, hall, hN, Faults.none, Ctx.prevFor,
    Ctx.heldDeals, Ctx.asDealer, dealFacts, Ctx.shapes]

theorem act_good {au : ℕ → Signed ℕ A → Bool} {i : ℕ} {H : Header ℕ A} {key item : List A} {sh : Share A}
    (hlive : c.live x s = some (j, sh)) (hfr : x.frame s i (1, none, H.b, 0) = some (.deal H key item))
    (hgood : x.goodOn s i H = none) (hprev : H.prev = []) (hpass : c.pass s i H j key item = true) :
    c.act Faults.none au x (.deal (.good s i H)) = some { facts := c.goodFacts s i H j key item } := by
  have hb : H.b = 1 := by simp [Header.b, hprev]
  rw [hb] at hfr
  simp [Ctx.act, Ctx.actDealing, Ctx.actGood, hlive, hfr, hgood, Ctx.onHeld, Ctx.prevFor, Ctx.heldDeals, hb, hprev,
    Ctx.passLoose_none, hpass, Ctx.testHd, Faults.none, Ctx.shapes]

theorem act_state {au : ℕ → Signed ℕ A → Bool} {sh : Share A} (hlive : c.live x s = some (j, sh))
    (hdealt : (x.dealtHd s 1).isSome = true) (hlog : (x.lg s).decision s (.deal 1) = none)
    (hsaid : x.lastSaid s 1 = none) (hn : 1 ≤ 4 * s.n) :
    c.act Faults.none au x (.deal (.state s 1)) =
      some { facts := .said ⟨s, 1, j, (s.life j).getD 0, 1, Ctx.aboutNow Faults.none au x s 1 j⟩ ::
               toAll s j fun _ => .stmt ⟨s, 1, j, (s.life j).getD 0, 1, Ctx.aboutNow Faults.none au x s 1 j⟩
             sigs := [.stmt ⟨s, 1, j, (s.life j).getD 0, 1, Ctx.aboutNow Faults.none au x s 1 j⟩] } := by
  simp [Ctx.act, Ctx.actDealing, Ctx.actState, hlive, hdealt, hlog, hsaid, hn]

theorem act_echo {au : ℕ → Signed ℕ A → Bool} {kd : Dec} {e : Entry ℕ A} {sh : Share A}
    (hlive : c.live x s = some (j, sh)) (hlog : (x.lg s).decision s kd = some e)
    (hmsg : ∀ s' j' m, e ≠ .msg s' j' m)
    (hnone : ∀ e', Fact.echoed e' ∈ x.mem → e'.dec ≠ some (s, kd)) :
    c.act Faults.none au x (.echo s kd) = some { facts := .echoed e :: toAll s j fun _ => .echo e } := by
  simp only [Ctx.act, Ctx.actEcho, hlive, Option.bind_some, Faults.none, if_false, hlog, Bool.false_or,
    Bool.false_eq_true]
  cases e with
  | msg s' j' m => exact absurd rfl (hmsg s' j' m)
  | _ =>
    rw [if_pos]
    simp only [Bool.and_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
    intro z hz
    cases z <;> simp_all

theorem act_hold {au : ℕ → Signed ℕ A → Bool} {kd : Dec} {e : Entry ℕ A} {sh : Share A}
    (hlive : c.live x s = some (j, sh)) (hlog : (x.lg s).decision s kd = some e) (hech : x.has (.echoed e) = true)
    (hheld : x.heldDec s kd = none)
    (hcount : s.t ≤ (s.members.filter fun h => x.has (.got s h (.echo e))).length) :
    c.act Faults.none au x (.hold s kd) = some { facts := [.held e] } := by
  simp [Ctx.act, Ctx.actHold, hlive, hlog, hech, hheld, hcount, Faults.none]

end JoinRun
end Gyre.Async
