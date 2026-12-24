import Gyre.Async.Proof.Keygen.ActsMem
import Gyre.Async.Proof.Signing.ActsCalc
open Gyre.Async.Both.Move
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both.Three
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c d : Ctx K A P} {μ : Move₃ K A P} {x : Proc P A} {au : P → Signed P A → Bool}
open Gyre.Async.Both.Move₃

theorem alt_shapeOn₃ : (alt₃ c d).shapeOn = c.shapeOn := rfl
theorem alt_onDeg₃ : (alt₃ c d).onDeg = c.onDeg := rfl
theorem alt_atZero₃ : (alt₃ c d).atZero = c.atZero := rfl
theorem alt_digestW₃ : (alt₃ c d).digestW = c.digestW := rfl

theorem proofForm_eq (s : Sid P A) (pub : Pub P A) (st : Step) (run j : ℕ) (pf : Proof P A) :
    (alt₃ c d).proofForm .none (μ.proc x) s pub st run (μ.proof s st j pf) = c.proofForm .none x s pub st run pf := by
  have e : (μ.proof s st j pf).hashes = [] ↔ pf.hashes = [] := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]; exact (μ.hashes_length s st j _).symm ▸ Iff.rfl
  have e2 : (μ.proof s st j pf).hashes.length = pf.hashes.length := μ.hashes_length ..
  simp only [Ctx.proofForm, heldDigest_proc, e, e2]; rfl

theorem map_res_self {o : Option (Res P A)} (h : ∀ r ∈ o, r.posts = [] ∧ ∀ y ∈ r.facts, calm y = true) :
    o.map (μ.res x) = o := by
  cases o with
  | none => rfl
  | some r => simp only [Option.map_some, μ.res_plain x (h r rfl).2 (h r rfl).1]

theorem check_fixed (h : Agrees₃ c (alt₃ c d) μ x) {s : Sid P A} {st : Step} {j : ℕ} {pf : Proof P A}
    (e : x.firstProof s st 1 j = some pf ∨ x.heldProof s st 1 j = some pf) : μ.proof s st j pf = pf := by
  rcases hj : μ.hon s j with _ | _
  · exact μ.proof_corrupt hj st pf
  · exact μ.proof_nil (h.checks s st j pf e hj)
theorem firstProof_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (run j : ℕ) :
    (μ.proc x).firstProof s st run j = (x.firstProof s st run j).map (μ.proof s st j) := by
  by_cases hr : run = 1
  · subst hr
    rw [firstProof_one]
    rcases e : x.firstProof s st 1 j with _ | pf
    · rfl
    · rw [Option.map_some, check_fixed h (Or.inl e)]
  · exact μ.firstProof_two x s st hr j
theorem checkOf_eq (h : Agrees₃ c (alt₃ c d) μ x) : Ctx.checkOf .none (μ.proc x) = Ctx.checkOf .none x := by
  funext s st pr dg j
  have e : Ctx.stands .none (μ.proc x) s st 1 j = Ctx.stands .none x s st 1 j := by
    rw [stands_proc]
    rcases e : Ctx.stands .none x s st 1 j with _ | pf
    · rfl
    · rw [Option.map_some, check_fixed h (Or.inr (Option.filter_eq_some_iff.1 e).1)]
  simp only [Ctx.checkOf, e, firstProof_one]

theorem gate_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (run : ℕ) :
    (alt₃ c d).gate .none (μ.proc x) s st run = c.gate .none x s st run := by
  unfold Ctx.gate
  rw [h.pub]
  congr 1
  funext pub
  simp only [μ.ptsOn_isSome x]
  rfl

theorem listLen_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (pub : Pub P A) (st : Step) :
    (alt₃ c d).listLen .none (μ.proc x) s pub st = c.listLen .none x s pub st :=
  h.len s pub st _ _

theorem mulOn_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (run : ℕ) :
    (alt₃ c d).mulOn .none (μ.proc x) s st run = c.mulOn .none x s st run := by
  unfold Ctx.mulOn
  simp only [Faults.none, if_false, Bool.false_eq_true, startedOn_proc, listLen_eq h]
  rfl

theorem decodes_eq (s : Sid P A) (nm : Name) (js : List ℕ) (m : ℕ) :
    (alt₃ c d).decodes .none (μ.proc x) s nm js m = c.decodes .none x s nm js m := by
  unfold Ctx.decodes Ctx.looseLengths
  simp only [vecOf_proc, Faults.none, Bool.false_and, if_false, Bool.false_eq_true, Bool.false_or]
  rfl

theorem res_cons (y : Fact P A) (L : List (Fact P A)) (hy : calm y = true) (hL : ∀ z ∈ L, calm z = true) :
    μ.res x { facts := y :: L } = { facts := y :: L } :=
  μ.res_plain x (fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hy) (hL z)) rfl
theorem plain_ite_toAll {p : Prop} [Decidable p] (a : List (Fact P A)) (ha : ∀ z ∈ a, calm z = true) (s : Sid P A) (j : ℕ)
    {pay : ℕ → Pay P A} (hq : ∀ k, quiet (pay k) = true) : ∀ z ∈ (if p then a else toAll s j pay), calm z = true := by
  split_ifs
  · exact ha
  · exact plain_toAll s j hq

theorem king_twin (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ) :
    (alt₃ c d).actKing .none (μ.proc x) s st js m = (c.actKing .none x s st js m).map (μ.res x) := by
  unfold Ctx.actKing
  refine bind_live₃ fun j sh hl => ?_
  simp only [usedStep_proc, μ.has_proc x (y := .king s st 1) rfl, decodes_eq, vecOf_proc]
  split_ifs
  · rw [Option.map_some, res_cons _ _ rfl (plain_toAll _ _ fun _ => rfl)]
    rfl
  · rfl

theorem opened_twin (s : Sid P A) (st : Step) (run : ℕ) (js : List ℕ)
    (cols : List (List A)) :
    (alt₃ c d).actOpened .none (μ.proc x) s st run js cols = (c.actOpened .none x s st run js cols).map (μ.res x) := by
  unfold Ctx.actOpened
  refine bind_live₃ fun j sh hl => ?_
  simp only [usedStep_proc, openedAt_proc, vecOf_proc]
  split_ifs <;> rfl

theorem showDec_twin (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ) :
    (alt₃ c d).actShowDec .none (μ.proc x) s st js m = (c.actShowDec .none x s st js m).map (μ.res x) := by
  unfold Ctx.actShowDec
  refine bind_live₃ fun j sh hl => ?_
  simp only [usedStep_proc, openedAt_proc, decodes_eq, vecOf_proc]
  split_ifs <;> rfl

theorem toKings_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step)
    (hv : (c.actToKings .none x s st).isSome → Values₃ c (alt₃ c d) μ x (.arith (.toKings s st))) :
    (alt₃ c d).actToKings .none (μ.proc x) s st = (c.actToKings .none x s st).map (μ.res x) := by
  unfold Ctx.actToKings
  refine bind_live₃ fun j sh hl => ?_
  rw [gate_eq h]
  rcases hg : c.gate .none x s st 1 with _ | pub
  · rfl
  · simp only [Option.bind_some, usedStep_proc, show (alt₃ c d).modeOn = c.modeOn from rfl]
    by_cases g : (decide (st ≠ .give) && (Faults.none .openProducts || decide (c.modeOn .none s pub st = .opn)) &&
        (Faults.none .pointsTwice || !x.usedStep s st 1)) = true
    · have hs : (c.actToKings .none x s st).isSome := by
        unfold Ctx.actToKings; rw [hl, Option.bind_some, hg, Option.bind_some, if_pos g]; rfl
      have hm : c.modeOn .none s pub st ≠ .mul := by
        simp only [Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at g
        rw [g.1.2]; exact fun e => nomatch e
      have hst : st ≠ .give := by
        simp only [Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at g; exact g.1.1
      have e := (hv hs).vals s j sh st pub (Or.inl rfl) hl hg hm hst
      rw [if_pos g, if_pos g, Option.map_some]
      show some { facts := _ } = some (μ.res x { facts := _ })
      rw [res_cons _ _ rfl (plain_ite_toAll _ (by simp [calm, still]) _ _ fun _ => rfl)]
      rw [show (alt₃ c d).stepPt .none (μ.proc x) s pub = (alt₃ c d).myPt (μ.proc x) s from rfl, e]
      rfl
    · rw [if_neg g, if_neg g]; rfl

theorem showPts_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step)
    (hv : (c.actShowPts .none x s st).isSome → Values₃ c (alt₃ c d) μ x (.arith (.showPts s st))) :
    (alt₃ c d).actShowPts .none (μ.proc x) s st = (c.actShowPts .none x s st).map (μ.res x) := by
  unfold Ctx.actShowPts
  refine bind_live₃ fun j sh hl => ?_
  rw [gate_eq h]
  rcases hg : c.gate .none x s st 1 with _ | pub
  · rfl
  · simp only [Option.bind_some, usedStep_proc, show (alt₃ c d).modeOn = c.modeOn from rfl]
    by_cases g : ((Faults.none .showProducts || decide (c.modeOn .none s pub st = .shw)) &&
        (Faults.none .pointsTwice || !x.usedStep s st 1)) = true
    · have hs : (c.actShowPts .none x s st).isSome := by
        unfold Ctx.actShowPts; rw [hl, Option.bind_some, hg, Option.bind_some, if_pos g]; rfl
      have g' := g
      simp only [Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at g'
      have hm : c.modeOn .none s pub st ≠ .mul := by rw [g'.1]; exact fun e => nomatch e
      have hst : st ≠ .give := by
        rintro rfl
        have := g'.1
        unfold Ctx.modeOn Ctx.mode at this
        exact nomatch this
      have e := (hv hs).vals s j sh st pub (Or.inr rfl) hl hg hm hst
      rw [if_pos g, if_pos g, Option.map_some]
      show some { facts := _ } = some (μ.res x { facts := _ })
      rw [res_cons _ _ rfl (plain_ite_toAll _ (by simp [calm, still]) _ _ fun _ => rfl)]
      rw [show (alt₃ c d).stepPt .none (μ.proc x) s pub = (alt₃ c d).myPt (μ.proc x) s from rfl, e]
      rfl
    · rw [if_neg g, if_neg g]; rfl

theorem show_alt (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) :
    ((alt₃ c d).actShowPts .none (μ.proc x) s st).map
        (fun r => (r.facts.head?, r.facts.tail.all (fun y => !(y matches .used ..)), r.posts, r.sigs)) =
      (c.actShowPts .none x s st).map fun r => (r.facts.head?, true, r.posts, r.sigs) := by
  unfold Ctx.actShowPts
  rw [live_proc]
  rcases hl : c.live x s with _ | ⟨j, sh⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some]
    rw [gate_eq h]
    rcases hg : c.gate .none x s st 1 with _ | pub
    · rfl
    · simp only [Option.bind_some, usedStep_proc, show (alt₃ c d).modeOn = c.modeOn from rfl]
      by_cases g : ((Faults.none .showProducts || decide (c.modeOn .none s pub st = .shw)) &&
          (Faults.none .pointsTwice || !x.usedStep s st 1)) = true
      · rw [if_pos g, if_pos g]
        simp only [Option.map_some, List.head?_cons, List.tail_cons, Option.some.injEq, Prod.mk.injEq, and_true,
          true_and]
        split_ifs <;> first | rfl | exact toAll_unused _ _ _
      · rw [if_neg g, if_neg g]; rfl

theorem kings_alt (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) :
    ((alt₃ c d).actToKings .none (μ.proc x) s st).map
        (fun r => (r.facts.head?, r.facts.tail.all (fun y => !(y matches .used ..)), r.posts, r.sigs)) =
      (c.actToKings .none x s st).map fun r => (r.facts.head?, true, r.posts, r.sigs) := by
  unfold Ctx.actToKings
  rw [live_proc]
  rcases hl : c.live x s with _ | ⟨j, sh⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some]
    rw [gate_eq h]
    rcases hg : c.gate .none x s st 1 with _ | pub
    · rfl
    · simp only [Option.bind_some, usedStep_proc, show (alt₃ c d).modeOn = c.modeOn from rfl]
      by_cases g : (decide (st ≠ .give) && (Faults.none .openProducts || decide (c.modeOn .none s pub st = .opn)) &&
          (Faults.none .pointsTwice || !x.usedStep s st 1)) = true
      · rw [if_pos g, if_pos g]
        simp only [Option.map_some, List.head?_cons, List.tail_cons, Option.some.injEq, Prod.mk.injEq, and_true,
          true_and]
        split_ifs <;> first | rfl | exact toAll_unused _ _ _
      · rw [if_neg g, if_neg g]; rfl

theorem kingSum_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) :
    (alt₃ c d).actKingSum .none (μ.proc x) s st = (c.actKingSum .none x s st).map (μ.res x) := by
  unfold Ctx.actKingSum
  refine bind_live₃ fun j sh hl => ?_
  rw [mulOn_eq h]
  rcases c.mulOn .none x s st 1 with _ | pub
  · rfl
  · simp only [Option.bind_some, listLen_eq h, μ.has_proc x (y := .king s st 1) rfl, hasVecs_proc, vecOf_proc]
    split_ifs
    · rw [Option.map_some, res_cons _ _ rfl (plain_toAll _ _ fun _ => rfl)]
    · rfl

theorem digestEcho_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) :
    (alt₃ c d).actDigestEcho .none (μ.proc x) s st = (c.actDigestEcho .none x s st).map (μ.res x) := by
  unfold Ctx.actDigestEcho
  refine bind_live₃ fun j sh hl => ?_
  rw [mulOn_eq h]
  rcases c.mulOn .none x s st 1 with _ | pub
  · rfl
  · simp only [Option.bind_some, listLen_eq h, echoedDigest_proc, hasVecs_proc, vecOf_proc]
    split_ifs
    · rw [Option.map_some, res_cons _ _ rfl (plain_toAll _ _ fun _ => rfl)]
    · rfl

theorem digestHold_twin (s : Sid P A) (st : Step) :
    (alt₃ c d).actDigestHold .none (μ.proc x) s st = (c.actDigestHold .none x s st).map (μ.res x) := by
  unfold Ctx.actDigestHold
  refine bind_live₃ fun j sh hl => ?_
  simp only [echoedDigest_proc, heldDigest_proc, frame_proc]
  rcases x.echoedDigest s st with _ | dg
  · rfl
  · simp only [Option.bind_some]
    have e : ∀ h, (μ.proc x).has (.got s h (.digest dg)) = x.has (.got s h (.digest dg)) :=
      fun h => μ.has_proc x rfl
    simp only [e]
    split_ifs <;> rfl

theorem fallback_twin (s : Sid P A) :
    (alt₃ c d).actFallback (μ.proc x) s = (c.actFallback x s).map (μ.res x) := by
  unfold Ctx.actFallback
  refine bind_live₃ fun j sh hl => ?_
  simp only [μ.has_proc x (y := .fellBack s) rfl]
  split_ifs <;> rfl

theorem take_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (js : List ℕ) :
    (alt₃ c d).actTake .none (μ.proc x) s st js = (c.actTake .none x s st js).map (μ.res x) := by
  unfold Ctx.actTake
  refine bind_live₃ fun j sh hl => ?_
  rw [mulOn_eq h]
  rcases c.mulOn .none x s st 1 with _ | pub
  · rfl
  · simp only [Option.bind_some, echoedDigest_proc, heldDigest_proc, checkOf_eq h, openedAt_proc, Faults.none, if_false,
      Bool.false_eq_true, alt_shapeOn₃, alt_onDeg₃, alt_atZero₃, alt_digestW₃]
    rcases x.heldDigest s st with _ | dg
    · rfl
    · simp only [Option.bind_some]
      rcases js.mapM (fun j => Option.map (fun pf => (j, pf))
        (Ctx.checkOf Faults.none x s st (c.shapeOn Faults.none s pub).proved dg j)) with _ | zs
      · rfl
      · simp only [Option.bind_some]
        refine (map_res_self fun r hr => ?_).symm
        simp only [Option.mem_def, Option.ite_none_right_eq_some] at hr
        obtain ⟨-, he⟩ := hr
        rw [← Option.some.inj he]
        refine ⟨rfl, fun y hy => ?_⟩
        simp only [List.mem_cons, List.mem_map] at hy
        rcases hy with rfl | rfl | ⟨z, -, rfl⟩ <;> rfl

theorem proofEcho_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (run j : ℕ) :
    (alt₃ c d).actProofEcho .none (μ.proc x) s st run j = (c.actProofEcho .none x s st run j).map (μ.res x) := by
  unfold Ctx.actProofEcho
  refine bind_live₃ fun j' sh hl => ?_
  rw [mulOn_eq h]
  rcases c.mulOn .none x s st run with _ | pub
  · rfl
  · simp only [Option.bind_some, firstProof_eq h]
    rcases x.firstProof s st run j with _ | pf
    · rfl
    · simp only [Option.map_some, Option.bind_some, proofForm_eq]
      rw [μ.any_proc x]
      · split_ifs
        · simp only [Option.map_some, res, List.map_cons, List.map_nil, μ.map_toAll_moved _ (position_live x c hl)]
          rfl
        · rfl
      · intro y; cases y <;> rfl

theorem proofHold_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (run j : ℕ) :
    (alt₃ c d).actProofHold .none (μ.proc x) s st run j = (c.actProofHold .none x s st run j).map (μ.res x) := by
  unfold Ctx.actProofHold
  refine bind_live₃ fun j' sh hl => ?_
  simp only [firstProof_eq h, heldProof_proc, Option.isNone_map]
  rcases x.firstProof s st run j with _ | pf
  · rfl
  · have e1 : (μ.proc x).has (.proofEchoed s st run j (μ.proof s st j pf)) = x.has (.proofEchoed s st run j pf) :=
      μ.has_fact x (.proofEchoed s st run j pf)
    have e2 : ∀ h, (μ.proc x).has (.got s h (.proofEcho st run j (μ.proof s st j pf))) =
        x.has (.got s h (.proofEcho st run j pf)) := fun h => μ.has_fact x (.got s h (.proofEcho st run j pf))
    simp only [Option.map_some, Option.bind_some, Faults.none, Bool.false_and, Bool.false_or, e1, e2]
    split_ifs <;> rfl

theorem endsDec_twin (s : Sid P A) (st : Step) (run j : ℕ) (js : List ℕ) :
    (alt₃ c d).actEndsDec .none (μ.proc x) s st run j js = (c.actEndsDec .none x s st run j js).map (μ.res x) := by
  unfold Ctx.actEndsDec
  refine bind_live₃ fun j' sh hl => ?_
  simp only [usedStep_proc, endsAt_proc, decodes_eq, vecOf_proc]
  split_ifs <;> rfl

theorem takeVec_eq (h : Agrees₃ c (alt₃ c d) μ x) {s : Sid P A} {k : ℕ} {sh : Share A} (hl : c.live x s = some (k, sh))
    {st : Step} {pub : Pub P A} (hm : c.mulOn .none x s st 2 = some pub) (m j : ℕ) :
    (alt₃ c d).takeVec .none (μ.proc x) s st k pub.deals m j =
      (c.takeVec .none x s st k pub.deals m j).map fun z => (μ.proof s st j z.1, μ.vec s st j k z.2) := by
  unfold Ctx.takeVec
  rw [frame_moved, position_live x c hl]
  rcases e : x.frame s j (12, some st, 2, 0) with _ | y
  · rfl
  have hn := frame_name x e
  cases y with
  | mulVec st' xs salt =>
    obtain rfl : st' = st := by simpa [Pay.name] using hn
    simp only [Option.map_some, Option.bind_some, Move₂.pay, stands_proc]
    rcases e2 : Ctx.stands .none x s st' 2 j with _ | pf
    · rfl
    have hk : k - 1 + 1 = k := Nat.sub_add_cancel (h.pos s k sh hl)
    have e3 : (μ.proof s st' j pf).hashes[k - 1]? = some ((μ.entry s st' j k (xs, salt)).1, (μ.entry s st' j k (xs, salt)).2) ↔
        pf.hashes[k - 1]? = some (xs, salt) := by
      rw [show (μ.proof s st' j pf).hashes = μ.hashes s st' j pf.hashes from rfl, Move₂.hashes_get, hk]
      exact (Option.map_injective (μ.entry_inj s st' j k)).eq_iff' rfl
    have e4 : (alt₃ c d).weight s pub.deals st' j (μ.proof s st' j pf).hashes = c.weight s pub.deals st' j pf.hashes :=
      h.weight s pub.deals st' j pf.hashes
    have e5 : (μ.entry s st' j k (xs, salt)).1 = μ.vec s st' j k xs := rfl
    simp only [Option.map_some, Option.bind_some, Faults.none, Bool.false_or, e3, e4]
    by_cases g : pf.hashes[k - 1]? = some (xs, salt)
    · have e6 := h.sum s k sh st' pub j pf xs salt hl hm (Option.filter_eq_some_iff.1 e2).1 g
      dsimp only at e6
      rw [e5, e6, Move₂.vec_length, apply_ite (Option.map _)]
      rfl
    · simp [g]
  | proof => simp [Pay.name] at hn
  | proofEcho => simp [Pay.name] at hn
  | _ => rfl

theorem mapM_map {α β γ : Type} (f : α → Option β) (g : β → γ) :
    ∀ l : List α, (l.mapM fun a => (f a).map g) = (l.mapM f).map (List.map g)
  | [] => rfl
  | a :: l => by
    simp only [List.mapM_cons, mapM_map f g l]
    rcases f a with _ | b
    · rfl
    · rcases l.mapM f with _ | bs <;> rfl
theorem lookup_map {β γ : Type} (g : ℕ → β → γ) (h : ℕ) :
    ∀ l : List (ℕ × β), (l.map fun z => (z.1, g z.1 z.2)).lookup h = (l.lookup h).map (g h)
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : h = a
    · subst e; simp
    · simp only [beq_eq_false_iff_ne.2 e, lookup_map g h l]

theorem mulKing_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ)
    (hv : (c.actMulKing .none x s st js m).isSome → Values₃ c (alt₃ c d) μ x (.arith (.mulKing s st js m))) :
    (alt₃ c d).actMulKing .none (μ.proc x) s st js m = (c.actMulKing .none x s st js m).map (μ.res x) := by
  unfold Ctx.actMulKing at hv ⊢
  refine bind_live₃ fun k sh hl => ?_
  rw [mulOn_eq h]
  rw [hl, Option.bind_some] at hv
  rcases hm : c.mulOn .none x s st 2 with _ | pub
  · rfl
  simp only [hm, Option.bind_some] at hv ⊢
  have e : (js.mapM fun j => ((alt₃ c d).takeVec .none (μ.proc x) s st k pub.deals m j).map fun z => (j, z)) =
      (js.mapM fun j => (c.takeVec .none x s st k pub.deals m j).map fun z => (j, z)).map
        (List.map fun z => (z.1, (μ.proof s st z.1 z.2.1, μ.vec s st z.1 k z.2.2))) := by
    rw [← mapM_map]
    congr 1
    funext j
    rw [takeVec_eq h hl hm, Option.map_map, Option.map_map]
    rfl
  rw [e]
  rcases hz : js.mapM fun j => (c.takeVec .none x s st k pub.deals m j).map fun z => (j, z) with _ | zs
  · rfl
  simp only [hz, Option.map_some, Option.bind_some, μ.has_proc x (y := .king s st 2) rfl] at hv ⊢
  split_ifs at hv ⊢ with g
  · have hk := (hv rfl).king s k sh st pub js m zs rfl hl hm hz
    simp only [Option.map_some, res, List.map_cons, List.map_append, List.map_nil, List.map_map,
      μ.map_toAll _ s k (pay := fun _ => .fromKing st 2 _) fun _ => rfl]
    congr 5
    funext _
    congr 1
    refine List.map_congr_left fun g hg => ?_
    rw [← hk g (List.mem_range.1 hg)]
    refine congrArg (c.I.interp js · 0) (funext fun h => ?_)
    rw [lookup_map (fun j (z : Proof P A × List A) => (μ.proof s st j z.1, μ.vec s st j k z.2)), Option.map_map]
    rfl
  · rfl

theorem mulSend_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (salts : List ℕ)
    (hv : (c.actMulSend .none x s st salts).isSome → Values₃ c (alt₃ c d) μ x (.arith (.mulSend s st salts))) :
    (alt₃ c d).actMulSend .none (μ.proc x) s st (salts.mapIdx fun k v =>
      if μ.hon s (position x s) && μ.hon s (k + 1) then 0 else v) = (c.actMulSend .none x s st salts).map (μ.res x) := by
  unfold Ctx.actMulSend at hv ⊢
  refine bind_live₃ fun j sh hl => ?_
  rw [gate_eq h]
  rw [hl, Option.bind_some] at hv
  rcases hg : c.gate .none x s st 2 with _ | pub
  · rfl
  simp only [hg, Option.bind_some, Faults.none, Bool.false_eq_true, if_false, Bool.false_or, provedIn_proc,
    μ.has_proc x (y := .fellBack s) rfl, position_live x c hl] at hv ⊢
  by_cases g : (x.has (.fellBack s) && !x.provedIn s st 2) = true
  swap
  · rw [if_neg g, if_neg g]; rfl
  rw [if_pos g] at hv
  have e := (hv rfl).mul s j sh st pub salts rfl hl hg
  have hnil : (alt₃ c d).stepVals .none s pub st ((alt₃ c d).myPt (μ.proc x) s) = [] ↔
      c.stepVals .none s pub st (c.myPt x s) = [] := by
    rw [← List.length_eq_zero_iff, h.len s pub st (c.myPt x s), List.length_eq_zero_iff]
  have key : ∀ k ∈ s.members, ((alt₃ c d).mulVals .none s pub st j k ((alt₃ c d).myPt (μ.proc x) s),
      (salts.mapIdx fun k v => if μ.hon s j && μ.hon s (k + 1) then 0 else v).getD (k - 1) 0) =
      μ.entry s st j k (c.mulVals .none s pub st j k (c.myPt x s), salts.getD (k - 1) 0) := fun k hk => by
    have hk := List.mem_range'_1.1 (List.mem_filter.1 hk).1
    have e1 := congrArg (·.hashes[k - 1]?) e
    have e2 : s.positions[k - 1]? = some k := by
      rw [Sid.positions, List.getElem?_range' (by omega)]; congr 1; omega
    simp only [Ctx.proofOn, Ctx.mkProof, Move₂.proof, Move₂.hashes_get, List.getElem?_map, e2, Option.map_some,
      Nat.sub_add_cancel hk.1] at e1
    exact Option.some.inj e1
  rw [if_pos g, if_pos g, Option.map_some]
  simp only [res, List.map_cons, List.map_nil, openedAt_proc, if_congr hnil rfl rfl]
  refine congrArg some (congrArg₂ (fun a b => ({ facts := _ :: .proved s st 2 j a :: b } : Res P A)) e ?_)
  split_ifs
  · rfl
  · rfl
  · rw [List.map_append, μ.map_toAll_moved _ (position_live x c hl), μ.map_toAll_moved _ (position_live x c hl)]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      split_ifs with e3
      · subst e3
        exact congrArg (fun y : List A × ℕ => Fact.got s k (.mulVec st y.1 y.2)) (key k hk)
      · exact congrArg (fun y : List A × ℕ => Fact.made s k (.mulVec st y.1 y.2)) (key k hk)
    · exact congrArg (fun pf => toAll s j fun _ => Pay.proof st pf) e

theorem plain_ite_nil {p : Prop} [Decidable p] (a : List (Fact P A)) (ha : ∀ z ∈ a, calm z = true) :
    ∀ z ∈ (if p then a else []), calm z = true := by
  split_ifs
  · exact ha
  · intro z hz; cases hz

theorem part_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step)
    (hv : (c.actPart .none x s st).isSome → Values₃ c (alt₃ c d) μ x (.arith (.part s st))) :
    (alt₃ c d).actPart .none (μ.proc x) s st = (c.actPart .none x s st).map (μ.res x) := by
  unfold Ctx.actPart
  refine bind_live₃ fun j sh hl => ?_
  rw [gate_eq h]
  rcases hg : c.gate .none x s st 1 with _ | pub
  · rfl
  · simp only [Option.bind_some, usedStep_proc, hasKeys_proc, keyHere_proc, μ.has_proc x (y := .fellBack s) rfl]
    have hlen := h.len s pub st (c.myPt x s) ((alt₃ c d).myPt (μ.proc x) s)
    have hnil : (alt₃ c d).stepVals .none s pub st ((alt₃ c d).myPt (μ.proc x) s) = [] ↔
        c.stepVals .none s pub st (c.myPt x s) = [] := by
      rw [← List.length_eq_zero_iff, hlen, List.length_eq_zero_iff]
    have hd : decide ((alt₃ c d).stepVals .none s pub st ((alt₃ c d).myPt (μ.proc x) s) = []) =
        decide (c.stepVals .none s pub st (c.myPt x s) = []) := decide_eq_decide.2 hnil
    rw [hd]
    by_cases g : (decide (c.modeOn .none s pub st = .mul) && !x.usedStep s st 1 &&
        (decide (c.stepVals .none s pub st (c.myPt x s) = []) || !x.has (.fellBack s))) = true
    · have hs : (c.actPart .none x s st).isSome := by
        unfold Ctx.actPart; rw [hl, Option.bind_some, hg, Option.bind_some]; simp only [if_pos g]; rfl
      have hm : c.modeOn .none s pub st = .mul := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at g; exact g.1.1
      have hp := (hv hs).parts s j sh st pub
      have g2 : (decide ((alt₃ c d).modeOn .none s pub st = .mul) && !x.usedStep s st 1 &&
          (decide (c.stepVals .none s pub st (c.myPt x s) = []) || !x.has (.fellBack s))) = true := g
      rw [if_pos g2, if_pos g, Option.map_some]
      simp only [if_congr hnil rfl rfl, hlen]
      rw [μ.res_plain x ?_ rfl]
      · congr 4
        refine List.map_congr_left fun k hk => ?_
        obtain ⟨hk, h3⟩ := List.mem_filter.1 hk
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hk
        have e := hp k rfl hl hg hm (of_decide_eq_true h2) h1 h3
        dsimp only at e
        rw [e]
      · intro z hz
        simp only [List.mem_append] at hz
        rcases hz with (hz | hz) | hz
        · rcases List.mem_cons.1 hz with rfl | hz
          · rfl
          · exact plain_ite_nil _ (by simp [calm, still]) z hz
        · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
          split_ifs <;> rfl
        · split_ifs at hz
          · cases hz
          · rw [List.mem_singleton.1 hz]; rfl
    · have g' : ¬ (decide ((alt₃ c d).modeOn .none s pub st = .mul) && !x.usedStep s st 1 &&
          (decide (c.stepVals .none s pub st (c.myPt x s) = []) || !x.has (.fellBack s))) = true := g
      rw [if_neg g, if_neg g']; rfl

theorem check_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step)
    (hv : (c.actCheck .none x s st).isSome → Values₃ c (alt₃ c d) μ x (.arith (.check s st))) :
    (alt₃ c d).actCheck .none (μ.proc x) s st = (c.actCheck .none x s st).map (μ.res x) := by
  unfold Ctx.actCheck at hv ⊢
  refine bind_live₃ fun j sh hl => ?_
  rw [mulOn_eq h]
  rw [hl, Option.bind_some] at hv
  rcases hm : c.mulOn .none x s st 1 with _ | pub
  · rfl
  · simp only [hm, Option.bind_some, heldDigest_proc, provedIn_proc, Faults.none, if_false, Bool.false_eq_true,
      Bool.false_or] at hv ⊢
    rcases hd : x.heldDigest s st with _ | dg
    · rfl
    · simp only [hd, Option.bind_some] at hv ⊢
      by_cases g : (!x.provedIn s st 1) = true
      · rw [if_pos g] at hv
        have e := (hv rfl).check s j sh st pub dg rfl hl hm hd
        rw [if_pos g, if_pos g, Option.map_some]
        simp only [res, List.map_cons, List.map_nil, μ.map_toAll _ s j (pay := fun _ => .check st _) fun _ => rfl]
        exact congrArg (fun pf => some ({ facts := .proved s st 1 j pf :: toAll s j fun _ => .check st pf } : Res P A)) e
      · rw [if_neg g, if_neg g]; rfl

theorem endsShow_twin (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (st : Step) (run k : ℕ)
    (hv : (c.actEndsShow .none x s st run k).isSome → Values₃ c (alt₃ c d) μ x (.arith (.endsShow s st run k))) :
    (alt₃ c d).actEndsShow .none (μ.proc x) s st run k = (c.actEndsShow .none x s st run k).map (μ.res x) := by
  unfold Ctx.actEndsShow at hv ⊢
  refine bind_live₃ fun j sh hl => ?_
  rw [mulOn_eq h]
  rw [hl, Option.bind_some] at hv
  rcases hm : c.mulOn .none x s st run with _ | pub
  · rfl
  · simp only [hm, Option.bind_some, heldProof_proc, Faults.none, if_false, Bool.false_eq_true, Bool.false_or] at hv ⊢
    rcases hp : x.heldProof s st run k with _ | pf
    · rfl
    · simp only [hp, Option.map_some, Option.bind_some] at hv ⊢
      rw [μ.any_proc x]
      swap
      · intro y; cases y <;> rfl
      split_ifs with g
      · rw [if_pos g] at hv
        have e := (hv rfl).ends s j sh st run pub k pf rfl hl hm hp
        simp only [Option.map_some, res, List.map_cons, List.map_nil,
          μ.map_toAll _ s j (pay := fun _ => .ends st run k _) fun _ => rfl]
        exact congrArg (fun xs => some ({ facts := .endsOn s st run k (μ.proof s st k pf) :: toAll s j fun _ => .ends st run k xs } : Res P A)) e
      · rfl

theorem calc_twin' {c' : Ctx K A P} (h : Agrees₃ c c' μ x) {a : Calc P A}
    (hv : (c.actCalc .none au x a).isSome → Values₃ c c' μ x (.arith a)) :
    c'.act .none au (μ.proc x) (μ.act x (.arith a)) = (c.actCalc .none au x a).map (μ.res x) := by
  obtain ⟨d, rfl⟩ := h.same.eq
  cases a with
  | toKings s st => exact toKings_twin h s st hv
  | king s st js m => exact king_twin s st js m
  | opened s st js cols => exact opened_twin s st 1 js cols
  | showPts s st => exact showPts_twin h s st hv
  | showDec s st js m => exact showDec_twin s st js m
  | part s st => exact part_twin h s st hv
  | kingSum s st => exact kingSum_twin h s st
  | digestEcho s st => exact digestEcho_twin h s st
  | digestHold s st => exact digestHold_twin s st
  | check s st => exact check_twin h s st hv
  | take s st js => exact take_twin h s st js
  | fallback s => exact fallback_twin s
  | mulSend s st salts => exact mulSend_twin h s st salts hv
  | proofEcho s st run j => exact proofEcho_twin h s st run j
  | proofHold s st run j => exact proofHold_twin h s st run j
  | endsShow s st run j => exact endsShow_twin h s st run j hv
  | endsDec s st run j js => exact endsDec_twin s st run j js
  | mulKing s st js m => exact mulKing_twin h s st js m hv
  | mulTake s st js cols => exact opened_twin s st 2 js cols

end Gyre.Async.Both.Three
