import Gyre.Async.Proof.Model.DealingStep
import Gyre.Async.Proof.Model.DealingTrue
import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Statement.Model.Claims
open Gyre.Async.Dealing

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async

namespace Dealing

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A}

theorem counted_passers (hG : c.Good) (h : Inv c σ) {s : Sid P A} {b i : ℕ} {sts : Stmts P A} {H : Header P A}
    (hd : DealOk c σ s b sts) (hro : c.committeeOk s.committee = true) (hi : 1 ≤ i)
    (hc : Ctx.countedAt Faults.none s b sts i = some H) : s.f < (c.passers s i H).length := by
  by_cases hon : c.honest s i = true
  · obtain ⟨⟨keys, sh, hH⟩, -⟩ := dealt_honest h (counted_dealt h hd hro hi hc hon)
    exact hH.passers_length hG
  · obtain ⟨js, hset, hlt, hjs⟩ := counted_goods h hd hro hi hc
    refine lt_of_lt_of_le hlt (List.subperm_of_subset (memberSet_spec.1 hset).1 fun j hj => ?_).length_le
    obtain ⟨x, hx, hxp, -, key, item, hg⟩ := hjs j hj
    obtain ⟨-, j', sh, hjm, hor⟩ := h.facts x hx _ hg
    obtain rfl : j = j' := party_inj (committeeOk_spec hro).1 hxp (h.facts x hx _ hjm).1
    rcases hor with ⟨rfl, _⟩ | hp
    · exact absurd (by simp [Ctx.honest, hxp, h.honest x hx]) hon
    · exact (passer_of_pass hG hro hd.2.2 hp).1

theorem counted_sound (hG : c.Good) (h : Inv c σ) {s : Sid P A} {b i : ℕ} {sts : Stmts P A} {H : Header P A}
    (hd : DealOk c σ s b sts) (hro : c.committeeOk s.committee = true) (hi : 1 ≤ i)
    (hc : Ctx.countedAt Faults.none s b sts i = some H) (hl : ¬ c.Lucky s i H) : Sound c s i H :=
  sound_of_noLuck hl (counted_passers hG h hd hro hi hc)

theorem ptsFrom_true (hG : c.Good) (hO : OneHeld c) {s : Sid P A} {i j : ℕ} {H : Header P A} {xs : List A}
    (hro : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hS : Sound c s i H) (hT : ¬ c.FalseLeaf s i H)
    (hfrom : PtsFrom c s i H j xs) : xs = (c.layout s H.prev).map (c.truePt s j i H) := by
  rcases hfrom with ⟨rfl, keys, sh'', hH, rfl⟩ | ⟨key, item, hpass, rfl⟩ | ⟨lvs, hok, ha, rfl⟩ |
    ⟨hs, vec, hset, hlen, hdeg, hR, rfl⟩
  · exact List.map_congr_left fun v hv => (hH.truePt hG hv j).symm
  · exact List.map_congr_left fun v hv => sound_pass hG hro hm hS hpass hv
  · exact List.map_congr_left fun v hv => sound_rebuilt hro hT hok ha hv
  · refine List.map_congr_left fun v hv => decode_relays hro hset hlen hdeg (fun r hr hon => ?_) hv
    obtain ⟨ls, k, lf, h1, h2, h3, e⟩ := hR hO r hr hon
    rw [e]
    exact sound_relay hro hT h1 h2 h3

theorem got_relay_corrupt (h : Inv c σ) (hO : OneHeld c) {x : Proc P A} (hx : x ∈ σ.procs) {s : Sid P A}
    {j i b : ℕ} {xs : List A} (hm : Fact.got s j (.relay i b xs) ∈ x.mem) (hj : c.honest s j = true) :
    c.honest s i = false :=
  let ⟨_, _, _, k⟩ := h.facts x hx _ hm
  (k hj).1 hO

def DealingKnown (c : Ctx K A P) : Atom P A → Prop
  | .part s _ i l h => c.committeeOk s.committee = true → c.honest s i = true → c.honest s l = true →
      c.honest s h = false ∧ h ≠ 0
  | .key s _ i l | .pt s _ i l => c.committeeOk s.committee = true → c.honest s i = true → c.honest s l = true → False
  | .dealing s _ i => c.committeeOk s.committee = true → c.honest s i = true → False
  | _ => True

theorem sent_made (h : Inv c σ) {q : P} {fr : Frame P A} (hs : σ.Sent q (.frame fr)) : fr.pay = .hello ∨
    ∃ x ∈ σ.procs, ∃ sh, Fact.joined fr.sid fr.src sh ∈ x.mem ∧ MadeOk c x fr.sid fr.dst fr.pay := by
  obtain ⟨y, hy, e⟩ := hs
  exact (h.net y hy fr (by rw [e])).2.imp_right fun ⟨x, hx, sh, h1, h2⟩ => ⟨x, hx, sh, h1, h.facts x hx _ h2⟩

theorem sent_spec (h : Inv c σ) {q : P} {fr : Frame P A} (hs : σ.Sent q (.frame fr)) (hq : c.cor q = true) :
    c.honest fr.sid fr.dst = false ∧ (fr.pay = .hello ∨ ∃ x, MadeOk c x fr.sid fr.dst fr.pay) := by
  refine ⟨?_, (sent_made h hs).imp_right fun ⟨x, _, _, _, hm⟩ => ⟨x, hm⟩⟩
  obtain ⟨y, hy, e⟩ := hs
  have h1 := (h.net y hy fr (by rw [e])).1
  rw [e] at h1
  exact not_honest h1 hq

theorem sent_position (h : Inv c σ) {q : P} {fr : Frame P A} (hs : σ.Sent q (.frame fr)) : fr.dst ≠ 0 := by
  obtain ⟨y, hy, e⟩ := hs
  have := mem_positions.1 (party_position (h.net y hy fr (by rw [e])).1)
  omega

theorem dealFrame_form (h : Inv c σ) {q : P} {fr : Frame P A} {H : Header P A} {key item : List A}
    (hs : σ.Sent q (.frame fr)) (hp : fr.pay = .deal H key item) : ∃ x ∈ σ.procs, ∃ sh keys,
      Fact.joined fr.sid fr.src sh ∈ x.mem ∧ Fact.dealt fr.sid keys H ∈ x.mem ∧ key = Ctx.keyOf keys fr.dst ∧
        item = c.mkItem fr.sid fr.src H.prev H.N keys sh fr.dst := by
  rcases sent_made h hs with k | ⟨x, hx, sh, hj, hm⟩
  · rw [hp] at k
    cases k
  · rw [hp] at hm
    obtain ⟨j, sh', keys, hj', hk⟩ := hm
    obtain ⟨rfl, rfl⟩ := (h.once x hx).2 _ _ _ _ _ hj hj'
    exact ⟨x, hx, sh, keys, hj, hk⟩

theorem help_form (h : Inv c σ) {q : P} {fr : Frame P A} {i b : ℕ} {k : A} {lf : Leaf P A}
    (hs : σ.Sent q (.frame fr)) (hp : fr.pay = .help i b k lf) : ∃ sts H key item,
      σ.Had (.held (.deal fr.sid b sts)) ∧ Ctx.countedAt Faults.none fr.sid b sts i = some H ∧
      c.pass fr.sid i H fr.src key item = true ∧ k = key.headD 0 ∧
      lf = c.mkLeaf fr.sid i H.prev H.N fr.src key item fr.dst := by
  rcases sent_made h hs with k | ⟨x, hx, sh, hj, hm⟩
  · rw [hp] at k
    cases k
  · rw [hp] at hm
    obtain ⟨-, j, sh', sts, H, key, item, hj', hd, hk⟩ := hm
    obtain ⟨rfl, -⟩ := (h.once x hx).2 _ _ _ _ _ hj hj'
    exact ⟨sts, H, key, item, ⟨x, hx, hd⟩, hk⟩

theorem knows_dealingKnown (h : Inv c σ) (hO : OneHeld c) {a : Atom P A} (hk : c.Knows Faults.none σ a) :
    DealingKnown c a := by
  induction hk with
  | dealer hi => exact fun _ k => by rw [hi] at k; cases k
  | dealOff hx hj hd hn =>
    obtain ⟨-, j, sh', hj', hw⟩ := h.facts _ hx _ hd
    obtain ⟨rfl, rfl⟩ := (h.once _ hx).2 _ _ _ _ _ hj hj'
    exact absurd ⟨hw.hN, hw.hd⟩ hn
  | dealFrameOff hs hp hn => exact absurd (dealFrame_form h hs hp) hn
  | helpOff hs hp hn => exact absurd (help_form h hs hp) hn
  | dealerKey hi => exact fun _ k _ => by rw [hi] at k; cases k
  | keyPosition hl _ => exact fun _ _ k => by rw [hl] at k; cases k
  | partPosition hh hs => exact fun _ _ _ => ⟨hh, by have := mem_positions.1 hs; omega⟩
  | keyOfZero _ ih => exact fun hr hi hl => (ih hr hi hl).2 rfl
  | dealShown hs hq _ => exact fun _ _ k => by rw [(sent_spec h hs hq).1] at k; cases k
  | @leafShown q fr lf hs hq hlf =>
    obtain ⟨hd, hm⟩ := sent_spec h hs hq
    intro _ hi hl
    cases e : fr.pay <;> rw [e] at hlf hm <;> simp only [Pay.leavesIn, List.not_mem_nil, List.mem_singleton,
      reduceCtorEq, false_or] at hlf hm
    · obtain ⟨x, hm⟩ := hm
      rw [(hm lf hlf).1, (hm lf hlf).2]
      exact ⟨hd, sent_position h hs⟩
    · obtain ⟨x, hm⟩ := hm
      subst hlf
      rw [hm.1, hm.2, hd] at hl
      cases hl
    · obtain ⟨x, hm⟩ := hm
      rw [(hm.2 lf hlf).1, (hm.2 lf hlf).2, hm.1 hO] at hi
      cases hi
    · obtain ⟨x, h0, j, sh, sts, H, key, item, -, -, -, -, -, e2⟩ := hm
      subst hlf e2
      exact absurd ((h0 hO).symm.trans hi) (by simp)
  | @relayShown q fr i b xs hs hq hpay =>
    obtain ⟨-, hm⟩ := sent_spec h hs hq
    rw [hpay] at hm
    rcases hm with hm | ⟨x, hm⟩
    · cases hm
    · exact fun _ k => by rw [hm.1 hO] at k; cases k
  | @helpShown q fr i b k lf hs hq hpay =>
    obtain ⟨-, hm⟩ := sent_spec h hs hq
    rw [hpay] at hm
    rcases hm with hm | ⟨x, hm⟩
    · cases hm
    · exact fun _ k _ => by rw [hm.1 hO] at k; cases k
  | @keyOfParts s b i l hs hset hlen _ ih =>
    intro hr hi hl
    have hc := corrupt_le hr (positionSet_spec.1 hset).1 (fun j hj => mem_positions.2 ((positionSet_spec.1 hset).2 j hj))
      fun j hj => (ih j hj hr hi hl).1
    omega
  | partOfKey _ ih => exact fun hr hi hl => (ih hr hi hl).elim
  | ptOfKey _ _ ih => exact ih
  | @dealingOfPts s b i ls hset hlen _ ih =>
    intro hr hi
    have hc := corrupt_le hr (positionSet_spec.1 hset).1 (fun j hj => mem_positions.2 ((positionSet_spec.1 hset).2 j hj))
      fun j hj => Bool.eq_false_iff.2 fun k => ih j hj hr hi k
    omega
  | ptOfDealing _ ih => exact fun hr hi _ => ih hr hi
  | _ => exact True.intro

end Dealing

namespace Ctx

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem always_neverFails (c : Ctx K A P) (hO : c.Always State.OneDecision) : c.Always c.NeverFails := by
  intro hG σ hr
  have h := Dealing.inv_reach hG hr
  refine ⟨fun s b i q ⟨x, hx, hm⟩ => (h.facts x hx _ hm).imp_left fun k => k (hO hG), fun s l i b hm => ?_⟩
  rcases hm with ⟨lvs, x, hx, hm⟩ | ⟨k, lf, x, hx, hm⟩ | ⟨xs, x, hx, hm⟩
  · exact (h.facts x hx _ hm).1 (hO hG)
  · exact (h.facts x hx _ hm).1 (hO hG)
  · exact (h.facts x hx _ hm).1 (hO hG)

theorem always_neverNamed (c : Ctx K A P) : c.Always (c.NeverNamed Faults.none) := by
  intro hG σ hr s b sts i H l lvs hro hop hst hc hon hok
  have h := Dealing.inv_reach hG hr
  have hm : s.t ≤ s.m := by
    simp only [Ctx.openOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hop
    exact hop.1.2
  have hi : 1 ≤ i := by
    obtain ⟨p, hp, -⟩ := (Option.any_eq_true _ _).mp hon
    exact (mem_positions.1 (party_position hp)).1
  obtain ⟨⟨keys, sh, hH⟩, -⟩ := Dealing.dealt_honest h (Dealing.signed_dealt h ⟨hst, hm⟩ hro hi hc hon)
  exact Dealing.honest_stubs_agree hH hok

theorem always_countedGood (c : Ctx K A P) : c.Always (c.CountedGood Faults.none) := by
  intro hG σ hr s b sts ⟨x, hx, he⟩ d hd
  have h := Dealing.inv_reach hG hr
  obtain ⟨hdo, hro⟩ := h.facts x hx _ he s b sts rfl
  obtain ⟨hi, hc⟩ := Dealing.counted_mem hd
  obtain ⟨js, hset, hlt, hjs⟩ := Dealing.counted_goods h hdo hro (Dealing.members_bounds hi).1 hc
  refine ⟨⟨js, hset, hlt, fun j hj => (hjs j hj).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩⟩, ?_⟩
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (by omega : 0 < js.length)
  obtain ⟨z, hz, -, -, key, item, hg⟩ := hjs j hj
  obtain ⟨ds, h1, h2⟩ := (h.facts z hz _ hg).1
  exact ⟨ds, h2, fun b' D e => ⟨z, hz, h1 b' D e⟩⟩

theorem noLuck_oneFamily (c : Ctx K A P) (hO : c.Always State.OneDecision) : c.AlwaysNoLuck (c.OneFamily Faults.none) := by
  intro hG σ hr hnl s b sts he d hd
  have h := Dealing.inv_reach hG hr
  have hl := hnl.1 s b sts he d hd
  obtain ⟨x, hx, he⟩ := he
  obtain ⟨hdo, hro⟩ := h.facts x hx _ he s b sts rfl
  obtain ⟨hi, hc⟩ := Dealing.counted_mem hd
  have hS := Dealing.counted_sound hG h hdo hro (Dealing.members_bounds hi).1 hc hl
  refine ⟨hS.2, fun y hy j sh xs hj hp => ?_⟩
  obtain ⟨-, j', sh', hj', hfrom⟩ := h.facts y hy _ hp
  obtain ⟨rfl, -⟩ := (h.once y hy).2 _ _ _ _ _ hj hj'
  exact Dealing.ptsFrom_true hG (hO hG) hro hdo.2.2 hS (Dealing.tight_of_noLuck hl
    (Dealing.counted_passers hG h hdo hro (Dealing.members_bounds hi).1 hc)) hfrom

theorem always_dealingsHidden (c : Ctx K A P) (hO : c.Always State.OneDecision) :
    c.Always (c.DealingsHidden Faults.none) := fun hG σ hr s b i l hro hi hl =>
  have h := Dealing.inv_reach hG hr
  ⟨fun k => Dealing.knows_dealingKnown h (hO hG) k hro hi hl, fun k => Dealing.knows_dealingKnown h (hO hG) k hro hi hl⟩

theorem always_keysBound (c : Ctx K A P) : c.Always c.KeysBound := by
  intro hG σ hr x hx s j sh hj
  have h := Dealing.inv_reach hG hr
  obtain ⟨-, hro, -, -, hm⟩ := h.facts x hx _ hj
  refine ⟨fun i H key item hg hij => ?_, fun keys H hd l hl hlj => ?_, fun i H k hk => ?_⟩
  · obtain ⟨-, j', sh', hj', hor⟩ := h.facts x hx _ hg
    obtain ⟨rfl, -⟩ := (h.once x hx).2 _ _ _ _ _ hj hj'
    rcases hor with ⟨e, -⟩ | hp
    · exact absurd e.symm hij
    · exact ⟨(Dealing.headLeaves_of_pass hG hro hm hp).1.symm, Dealing.hashedKey_of_pass hp⟩
  · obtain ⟨-, j', sh', hj', hH⟩ := h.facts x hx _ hd
    obtain ⟨rfl, -⟩ := (h.once x hx).2 _ _ _ _ _ hj hj'
    exact ⟨(Dealing.headLeaves_of_pass hG hro hm (Dealing.honest_pass hG hH hl hlj)).1.symm,
      Dealing.hashedKey_of_pass (Dealing.honest_pass hG hH hl hlj)⟩
  · obtain ⟨-, j', sh', hj', lvs, -, ha, rfl⟩ := h.facts x hx _ hk
    obtain ⟨rfl, -⟩ := (h.once x hx).2 _ _ _ _ _ hj hj'
    exact (Dealing.hashedKey_of_agree ha).symm

theorem always_pointsOnHeld (c : Ctx K A P) : c.Always (c.PointsOnHeld Faults.none) :=
  fun hG σ hr x hx s i H xs hp => ((Dealing.inv_reach hG hr).facts x hx _ hp).1

end Ctx

end Gyre.Async
