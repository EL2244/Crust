import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Quantum.Proof.Hashed.Keep
import Gyre.Async.Quantum.Proof.Hashed.SignAct
import Gyre.Async.Quantum.Statement.HashedGame
import Gyre.Async.Witness.Chance.Carry
import Gyre.Async.Witness.Keys.SignVal
import Common.Ladder.Proof.Law
import Common.Tools.Prog
open Gyre.Async.Dealing Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Sign
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Dealing Gyre.Async.Corrupt
open Gyre.Async.Game.Wit Gyre.Async.Wit48 Gyre.Async.Digests.Witness Classical
open Gyre.Async.Base
variable {c : Ctx Fq U ℕ} {σ σ' τ υ : State ℕ U} {n g k : ℕ} {x : Proc ℕ U}

theorem dealing_cor (D : Digs ℕ U) (κ au x way a) : dealing D (c.withCor κ) au x way a = dealing D c au x way a := by
  have t : totals (c.withCor κ) = totals c := by
    funext W s i prev N ks sh
    simp only [totals, mkItem_cor]
    rfl
  have h : header D (c.withCor κ) = header D c := by
    funext s i prev N ks sh
    simp only [header, t, mkItem_cor, dealTot_cor, dealPt_cor]
    rfl
  cases a <;> simp only [dealing, h, live_cor, prevFor_cor, dealPt_cor, mkItem_cor, onHeld_cor, goodFacts_cor, testHere,
    actDealing_cor] <;> rfl
theorem capped_close (p : Game.Setup K48) (O : Opn ℕ U) : p.Capped (O.state σ) ↔ p.Capped σ := by
  have : used (O.state σ) = (used σ).map fun z => (z.1, z.2.1, O.pub z.2.2) := by
    simp only [used, Opn.state, List.flatMap_map, List.map_flatMap, Opn.proc, List.filterMap_map, List.map_filterMap]
    congr 1; funext x; congr 1; funext y
    cases y <;> rfl
  simp only [Setup.Capped, this, List.filterMap_map, List.flatMap_map]
  refine and_congr ?_ (and_congr ?_ ?_) <;> refine Eq.to_iff (congrArg (fun l : List _ => l.dedup.length ≤ _) ?_)
  · exact List.filterMap_congr fun ⟨_, st, _⟩ _ => by cases st <;> rfl
  · exact List.filterMap_congr fun ⟨_, st, _⟩ _ => by cases st <;> rfl
  · exact List.flatMap_congr fun ⟨_, st, _⟩ _ => by cases st <;> rfl
theorem mem_idle (h : x ∈ (asCorrupt 3 4 σ).procs) : x ∈ σ.procs ∨ x.mem = [] := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  unfold idle
  split
  exacts [.inr rfl, .inl hy]
theorem positioned (J : Dealing.Inv c σ) (h : x ∈ σ.procs ∨ x.mem = []) : Positioned x := fun s y hy => by
  have hj := Dealing.joinedAt_mem hy
  rcases h with h | h
  swap; · simp [h] at hj
  obtain ⟨h1, h2, -⟩ := J.facts x h _ hj
  have : x.party ∈ s.committee.ps := by
    simp only [Sid.party, Committee.party] at h1
    split at h1
    · cases h1
    · exact List.mem_of_getElem? h1
  have e : positionIn s.committee x.party = some (s.committee.ps.idxOf x.party + 1) := if_pos this
  rw [Rename.Mv.position, e]
  exact Dealing.party_inj (Dealing.committeeOk_spec h2).1 (Dealing.party_positionIn e) h1
variable [Pick]
theorem named_close {O : Opn ℕ U} [Keep.Inj O] {c' : Ctx Fq U ℕ} {a υ'} (h0 : Kg.Steps c' .none .init υ) (hn : Nice a)
    (h : c'.step .none a υ = some υ') (once : ∀ x ∈ υ.procs, ∀ s l y y', .made s l y ∈ x.mem → .made s l y' ∈ x.mem →
      y'.name = y.name → y' = y) (plain : ∀ pid q s i li l ll st pf, a ≠ .inject pid q (.frame ⟨s, i, li, l, ll, .proof st pf⟩)) :
    named (capped n g k) ones 0 (O.state υ) (O.act υ a) = some (O.act υ a) := by
  have r := resolve_nice (n := n) (g := g) (k := k) h0 hn h
  cases a with
  | inject pid q m =>
    rcases m with ⟨s, i, li, l, ll, pay⟩ | _ | _ <;> try rfl
    cases pay <;> first | rfl | exact hn.elim | exact (plain _ _ _ _ _ _ _ _ _ rfl).elim
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, r', hr, -⟩ := h
    simp only [Opn.act, hx, Option.elim_some]
    rcases b with a | a | _ | _ | _ | _ | _ | ⟨s, l, y⟩
    · cases a
      case deal s b ks N =>
        obtain rfl : ks = constKeys s 0 := hn
        simp only [Opn.local, named, Setup.resolve, Setup.resolve₂, Keep.running_state, hx, Option.map_some, keys_ones]
      all_goals rfl
    · cases a <;> first | rfl | exact hn.elim
    case send =>
      have hy : Fact.made s l y ∈ x.mem := by
        simp only [Ctx.act, Ctx.actSend, Option.bind_eq_some_iff] at hr
        obtain ⟨_, -, hr⟩ := hr
        have := (ite_some hr).1
        simp only [Bool.and_eq_true, Proc.has, decide_eq_true_eq] at this
        exact this.1.1
      simp only [Opn.local, named, Digests.named, Opn.state, List.getElem?_map, (running_some.1 hx).1, Option.map_some,
        Option.bind_some, Keep.pay_name]
      refine findSome_eq_of_unique ⟨_, List.mem_map_of_mem hy, by simp [Opn.fact, Keep.pay_name]⟩ fun z hz b hb => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      cases w <;> simp only [Opn.fact, reduceCtorEq] at hb
      obtain ⟨⟨rfl, rfl, e⟩, rfl⟩ := ite_some hb
      rw [once x (running_mem hx) _ _ _ _ hy hw ((Keep.pay_name ..).symm.trans e)]
    all_goals rfl
  | read => rfl
  | approve _ y => cases y <;> exact r
  | _ => exact r
variable (hG : c.Good) (hI : c.I = nodes) (hc : ∀ q, c.cor q = false) (C : Calm c σ) (h0 : Kg.Steps c .none .init σ)
  {e : List (Leaf ℕ U) → List (Leaf ℕ U)} {W : Sid ℕ U → ℕ → Header ℕ U → Way U} (R : (flip e).Rel c c)
  (R₃ : (flip e).Rel (c.withCor fun q => decide (q = 3)) (c.withCor fun q => decide (q = 3)))
theorem dealt_later (h : Kg.Steps c .none σ τ) {s i H} (d : Dealing.Dealt σ s i H) : Dealing.Dealt τ s i H := by
  induction h with
  | refl => exact d
  | tail _ h ih =>
    obtain ⟨a, -, h⟩ := h
    obtain ⟨x, hx, ks, sh, h1, h2⟩ := ih
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨x', hx', hl⟩ := step_later h hm
    exact ⟨x', List.mem_of_getElem? hx', ks, sh, hl.mem _ h1, hl.mem _ h2⟩
set_option maxHeartbeats 400000 in
include hG hI hc C h0 R R₃ in
theorem step_close {act} (hn : Nice act) (h : c.step .none act σ = some σ') (rest : Kg.Steps c .none σ' τ)
    (cap : (capped n g k).Capped (asCorrupt 3 4 σ')) : asCorrupt 3 4 σ' = asCorrupt 3 4 σ ∨
    (capped n g k).Capped (asCorrupt 3 4 σ) ∧ ∃ y : Act ℕ U × Way U, (y.2 = bare ∨ ∃ pid b, y.1 = .loc pid b) ∧
      ∀ D, Closes D c τ e W → move (capped n g k) ones 0 (step D (c.withCor fun q => decide (q = 3)) y.2) y.1 ((flip e).state (asCorrupt 3 4 σ)) =
        some ((flip e).state (asCorrupt 3 4 σ')) := by
  have := Keep.inj_of R
  have h1 := h0.trans (Kg.Steps.act h hn)
  have I := inv_reach hG h0.reach
  rcases step_named (n := n) (g := g) (k := k) hG hI hc h0 C hn h with e1 | ⟨a, ha, -, st⟩
  · exact .inl e1
  by_cases pl : ∃ pid q s i li l ll st pf, a = .inject pid q (.frame ⟨s, i, li, l, ll, .proof st pf⟩)
  · obtain ⟨pid, q, s, i, li, l, ll, sp, pf, rfl⟩ := pl
    simp only [Ctx.step, Option.bind_eq_some_iff] at st
    obtain ⟨x, hx, st⟩ := st
    obtain ⟨-, st⟩ := ite_some st
    left
    rw [← st]
    generalize hf : Ctx.take (K := Fq) _ _ _ x q _ = fs at st
    cases fs with
    | nil => exact add_nothing hx
    | cons z fs =>
      have hz : z ∈ z :: fs := List.mem_cons_self
      obtain ⟨w, hw, hz'⟩ := had_of_asCorrupt (st ▸ JoinRun.had_add hx hz : (asCorrupt 3 4 σ').Had z)
      rw [← hf, Ctx.take] at hz
      rcases takeFrame_mem hz with rfl | ⟨_, _, -, k, -⟩
      · exact (steps_tidy hG hc h1 w hw _ hz').elim
      · cases k
  have h3 := steps_asCorrupt (p := 3) (g := 4) hc (by decide) h0
  have nm := named_close (O := flip e) (n := n) (g := g) (k := k) h3 ha st (fun x hx s l y y' a b k => by
    rcases mem_idle hx with hx | hx
    · exact C.once x hx s l y y' a b k
    · simp [hx] at a) fun _ _ _ _ _ _ _ _ _ k => pl ⟨_, _, _, _, _, _, _, _, _, k⟩
  refine .inr ⟨capped_of (Kg.Steps.act st ha) cap, ?_⟩
  suffices ∃ way, (way = bare ∨ ∃ pid b, a = .loc pid b) ∧ ∀ D, Closes D c τ e W →
      step D (c.withCor fun q => decide (q = 3)) way ((flip e).act (asCorrupt 3 4 σ) a)
        ((flip e).state (asCorrupt 3 4 σ)) = some ((flip e).state (asCorrupt 3 4 σ')) by
    obtain ⟨way, w, k⟩ := this
    refine ⟨((flip e).act (asCorrupt 3 4 σ) a, way), w.imp_right fun ⟨_, _, e⟩ => e ▸ ⟨_, _, rfl⟩, fun D he => ?_⟩
    simp only [move, nm, Option.bind_some, k D he, Option.filter_some, (capped_close ..).2 cap, decide_true, if_true]
  obtain ⟨k1, k2, k3, k4⟩ := keeps _ _ _ R₃
  by_cases hl : ∃ pid b, a = .loc pid b
  swap
  · have k := k4 (asCorrupt 3 4 σ) a fun pid b e => hl ⟨pid, b, e⟩
    rw [st] at k
    refine ⟨bare, .inl rfl, fun D _ => Eq.trans ?_ k⟩
    cases a <;> first | rfl | exact (hl ⟨_, _, rfl⟩).elim
  obtain ⟨pid, b, rfl⟩ := hl
  simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at st
  obtain ⟨x, hx, r, hr, st⟩ := st
  have hm := mem_idle (running_mem hx)
  have X := positioned I hm
  suffices ∃ way, ∀ D, Closes D c τ e W → Hashed.act D (c.withCor fun q => decide (q = 3)) .none ((c.withCor fun q => decide (q = 3)).auth
      ((flip e).state (asCorrupt 3 4 σ))) ((flip e).proc x) way ((flip e).local x.party b) = some ((flip e).res x.party r) by
    obtain ⟨way, k⟩ := this
    exact ⟨way, .inr ⟨_, _, rfl⟩, fun D he => by
      simp only [Opn.act, step, Keep.running_state, hx, Option.elim_some, Option.map_some, Option.bind_some, k D he, k3, st]⟩
  by_cases hb : Changed b
  swap
  · have k := k1 .none _ _ x b (.inl rfl) (k2 (asCorrupt 3 4 σ)) X hb
    rw [hr] at k
    refine ⟨bare, fun D _ => Eq.trans ?_ k⟩
    rcases b with a | a | _ | _ | _ | _ | _ | _
    · cases a <;> first | rfl | exact (hb trivial).elim
    · cases a <;> first | rfl | exact (hb trivial).elim
    all_goals rfl
  rw [act_cor] at hr
  rcases b with a | a | _ | _ | _ | _ | _ | _ <;> try cases hb
  · have hm : x ∈ σ.procs := hm.resolve_right fun k => by
      have : ∀ s, c.live x s = none := fun s => by
        cases e : c.live x s with
        | none => rfl
        | some y => simpa [k] using live_joined e
      cases a <;> simp [Ctx.act, Ctx.actDealing, Ctx.actDeal, Ctx.actGood, Ctx.actState, Ctx.actAsk, Ctx.actAnswer, Ctx.actForward,
        Ctx.actRebuild, Ctx.actConfirm, Ctx.actHelp, Ctx.actRelay, Ctx.actHelped, this] at hr
    have J := inv_reach hG (h1.trans rest).reach
    obtain ⟨way, k⟩ := act_close (W := W) J R hG hc h0 hm (fun _ _ _ => dealt_later ((Kg.Steps.act h hn).trans rest)) hb hr
      (au' := (c.withCor fun q => decide (q = 3)).auth ((flip e).state (asCorrupt 3 4 σ))) (k2 _) X fun s ks H y hd hy => by
      have : ({ x with mem := r.facts ++ x.mem } : Proc ℕ U) ∈ (asCorrupt 3 4 σ').procs := by
        rw [← st]
        exact List.mem_set (List.getElem?_eq_some_iff.1 (running_some.1 hx).1).1 _
      refine dealt_later rest ⟨_, (mem_idle this).resolve_right fun k => ?_, ks, y.2,
        List.mem_append_right _ (live_joined hy), List.mem_append_left _ hd⟩
      exact List.ne_nil_of_mem (List.mem_append_left x.mem hd) k
    refine ⟨way, fun D he => Eq.trans ?_ (k D he)⟩
    cases a <;> simp only [Opn.local, Hashed.act, dealing_cor]
  · cases a <;> try cases hb
    · exact ha.elim
    rename_i s sp js m
    simp only [Ctx.act, Ctx.actCalc, Ctx.actMulKing, Option.bind_eq_some_iff] at hr
    obtain ⟨y, hy, pub, -, zs, hz, hr⟩ := hr
    have t := (ite_some hr).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    have held : ∀ j, x.heldProof s sp 2 j = none := fun j => List.findSome?_eq_none_iff.2 fun z hz => by
      rcases hm with hm | hm
      · have := steps_tidy hG hc h0 x hm z hz
        cases z <;> first | rfl | exact this.elim
      · simp [hm] at hz
    rcases js with _ | ⟨j, js⟩
    · simp [quorum] at t
    · have : c.takeVec .none x s sp y.1 pub.deals m j = none := by
        simp only [Ctx.takeVec, stands, none_apply, Bool.false_eq_true, if_false, held, Option.filter_none, Option.bind_none]
        rcases x.frame s j _ with _ | p
        · rfl
        · cases p <;> rfl
      simp [List.mapM_cons, this] at hz
end Gyre.Async.Hashed.Sign
