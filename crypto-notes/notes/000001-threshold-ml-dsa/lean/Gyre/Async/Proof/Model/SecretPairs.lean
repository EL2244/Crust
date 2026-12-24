import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Proof.Model.SecretCount
import Gyre.Async.Statement.Model.Claims
open Gyre.Async.Output

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Secret

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

structure ShareFacts (c : Ctx K A P) (σ : State P A) : Prop where
  dealings : c.DealingsHidden Faults.none σ
  points : c.PointsTrue Faults.none σ
  used : c.UsedCounted Faults.none σ
  joined : c.JoinedOk σ
  after : σ.AfterHold
  fix : Ctx.FixCounted σ
  shown : c.HeldShown σ
  oneDec : σ.OneDecision
  decoded : c.DecodedTrue Faults.none σ
  acks : c.AcksEncrypted σ

def Hidden (c : Ctx K A P) (σ : State P A) : Atom P A → Prop
  | .pad s _ i l => c.committeeOk s.committee = true → c.honest s i = true → c.honest s l = true → False
  | .zero s _ l => c.committeeOk s.committee = true → c.honest s l = false
  | .spt s l => c.committeeOk s.committee = true → c.honest s l = false
  | .pairs s => c.committeeOk s.committee = true → False
  | .nonce s => c.committeeOk s.committee = true → False
  | .share s j => σ.Joined s → s.hd.kind ≠ .sign → c.honest' s j = true →
      ∃ acks, σ.Had (.held (.fix s acks)) ∧ j ∈ unacked s acks ∧ (unacked s acks).length ≤ s.a'
  | .val _ .s1 => False
  | .val _ .s2 => False
  | .val g .omega => σ.OpenedFrom g .rho
  | .val g .tee => σ.OpenedFrom g .pub
  | _ => True

theorem committee_of_out {s : Sid P A} {o : Out P A} (ho : s.out = some o) : s.committee = o.body.committee := by
  cases e : s.src with
  | nil => simp [Sid.out, e] at ho
  | cons x rest =>
    simp only [Sid.out, e, Option.some.injEq] at ho
    subst ho
    simp [Sid.committee, e]

theorem origin_of_out {s : Sid P A} {o : Out P A} (ho : s.out = some o) (hs : o.sid.src = []) : o.sid = s.origin := by
  cases e : s.src with
  | nil => simp [Sid.out, e] at ho
  | cons x rest =>
    simp only [Sid.out, e, Option.some.injEq] at ho
    subst ho
    dsimp only at hs
    subst hs
    simp [Sid.origin, e]

theorem honest'_of_out {c : Ctx K A P} {s : Sid P A} {o : Out P A} (ho : s.out = some o)
    (hro : o.body.committee = o.sid.hd.target) (i : ℕ) : c.honest' o.sid i = c.honest s i := by
  unfold Ctx.honest' Ctx.honest Sid.party' Sid.party
  rw [committee_of_out ho, hro]

theorem used_joined {c : Ctx K A P} {σ : State P A} (R : ShareFacts c σ) {s : Sid P A} {st : Step} {run : ℕ}
    {pub : Pub P A} (hu : σ.Had (.used s st run pub)) : σ.Joined s := by
  obtain ⟨x, hx, hm⟩ := hu
  obtain ⟨⟨j, sh, hj⟩, -⟩ := R.after x hx s st run pub hm
  exact ⟨j, sh, x, hx, hj⟩

theorem used_fix {c : Ctx K A P} {σ : State P A} (R : ShareFacts c σ) {s : Sid P A} {st : Step} {run : ℕ}
    {pub : Pub P A} (hu : σ.Had (.used s st run pub)) (hst : st.needs = some .fix) :
    ∃ acks, pub.acks = some acks ∧ σ.Had (.held (.fix s acks)) := by
  obtain ⟨x, hx, hm⟩ := hu
  obtain ⟨-, -, -, -, hfix, -⟩ := R.after x hx s st run pub hm
  obtain ⟨acks, hacks, hheld⟩ := hfix hst
  exact ⟨acks, hacks, x, hx, hheld⟩

theorem fromBlank_of_step {c : Ctx K A P} {s : Sid P A} {pub : Pub P A} {st : Step}
    (hst : st = .rho ∨ st = .pub) (h : c.hasStep Faults.none s pub st = true) : s.fromBlank = true := by
  simp only [Ctx.hasStep_none, Ctx.steps, decide_eq_true_eq, List.mem_append, List.mem_map] at h
  by_contra hb
  rcases hst with rfl | rfl <;> rcases h with (⟨k, -, e⟩ | h) | ⟨e, -⟩ <;> first | cases e | skip
  all_goals split at h <;> simp [hb] at h

theorem openedFrom {c : Ctx K A P} {σ : State P A} (R : ShareFacts c σ) {s : Sid P A} {st : Step} {run : ℕ}
    {pub : Pub P A} (hst : st = .rho ∨ st = .pub) (hu : σ.Had (.used s st run pub)) : σ.OpenedFrom s.origin st := by
  have hb := fromBlank_of_step hst (R.used s st run pub hu).2.1
  obtain ⟨acks, hacks, hheld⟩ := used_fix R hu (by rcases hst with rfl | rfl <;> rfl)
  have hb' := hb
  simp only [Sid.fromBlank, Bool.and_eq_true, Option.any_eq_true] at hb'
  obtain ⟨-, o, ho, hk⟩ := hb'
  obtain ⟨-, -, hkey, -⟩ := R.shown o ((R.joined s (used_joined R hu)).2.2.2.1 o ho)
  have hsrc : o.sid.src = [] := by
    by_contra hne
    have := hkey.2 hne
    cases e : o.body.key <;> simp [e] at hk this
  exact ⟨s, o, run, pub, acks, hb, ho, origin_of_out ho hsrc, hu, hacks, hheld⟩

theorem shares_le {c : Ctx K A P} {σ : State P A} (R : ShareFacts c σ) {s : Sid P A} {js : List ℕ}
    (hj : σ.Joined s) (hk : s.hd.kind ≠ .sign) (hset : positionSet s.n' js = true)
    (ih : ∀ j ∈ js, Hidden c σ (.share s j)) : js.length ≤ s.d' := by
  have hr := (R.joined s hj).2.1 hk
  have e1 := filter_split (c.honest' s) js
  have hC : (js.filter fun j => !c.honest' s j).length ≤ s.f' := by
    refine corrupt_positions' hr (positionSet_filter _ hset) fun j hj => ?_
    simpa using (List.mem_filter.1 hj).2
  have hH : (js.filter (c.honest' s)).length ≤ s.a' := by
    cases hF : js.filter (c.honest' s) with
    | nil => simp
    | cons j0 rest =>
      have hj0 : j0 ∈ js.filter (c.honest' s) := by
        rw [hF]
        exact List.mem_cons_self ..
      obtain ⟨hj0js, hj0h⟩ := List.mem_filter.1 hj0
      obtain ⟨js0, hh0, -, hl0⟩ := ih j0 hj0js hj hk hj0h
      rw [← hF]
      have hsub : ∀ j ∈ js.filter (c.honest' s), j ∈ unacked s js0 := by
        intro j hjm
        obtain ⟨hjs, hjh⟩ := List.mem_filter.1 hjm
        obtain ⟨js1, hh1, hu1, -⟩ := ih j hjs hj hk hjh
        have he := R.oneDec _ _ hh1 hh0 rfl
        cases he
        exact hu1
      have hnd : (js.filter (c.honest' s)).Nodup := by
        simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq] at hset
        exact hset.1.filter _
      exact le_trans (List.subperm_of_subset hnd hsub).length_le hl0
  have e2 : s.d' = s.f' + s.a' := rfl
  omega

theorem knows_hidden {c : Ctx K A P} {σ : State P A} (R : ShareFacts c σ) {a : Atom P A}
    (h : c.Knows Faults.none σ a) : Hidden c σ a := by
  induction h with
  | dealer => exact True.intro
  | dealOff => exact True.intro
  | dealFrameOff => exact True.intro
  | helpOff => exact True.intro
  | dealerKey => exact True.intro
  | keyPosition => exact True.intro
  | partPosition => exact True.intro
  | dealShown => exact True.intro
  | leafShown => exact True.intro
  | helpShown => exact True.intro
  | relayShown => exact True.intro
  | keyOfZero => exact True.intro
  | keyOfParts => exact True.intro
  | partOfKey => exact True.intro
  | ptOfKey => exact True.intro
  | dealingOfPts => exact True.intro
  | ptOfDealing => exact True.intro
  | @padOfKey s st i l hk _ => exact fun hr hi hl => (R.dealings s 1 i l hr hi hl).2 hk
  | partSent => exact True.intro
  | checkSent => exact True.intro
  | zeroOfSpt _ ih => exact ih
  | sptPosition hl _ => exact fun _ => hl
  | @sptOfPt s b i l hi hk _ => exact fun hr => Bool.eq_false_iff.2 fun hl => (R.dealings s b i l hr hi hl).1 hk
  | sptOfPad hi hl _ ih => exact fun hr => (ih hr hi hl).elim
  | @sptOff s l ho => exact ((R.points s).1 ho).elim
  | @sptTwo s l ht => exact ((R.points s).2 ht).elim
  | @sptFew s l st run pub b D hu hD hlt => exact fun _ => absurd hlt (Nat.not_lt.2 ((R.used s st run pub hu).1 b D hD))
  | @pairsOfPts s ls hset hlen _ ih =>
    intro hr
    have hc := corrupt_positions hr hset fun l hl => ih l hl hr
    omega
  | nonceOfPairs _ ih => exact ih
  | @valOfPairs s v hj _ ih => exact (ih (R.joined s hj).1).elim
  | @s1OfNonce s r run pub hu _ ih => exact ih (R.joined s (used_joined R hu)).1
  | nonceOfS1 _ _ ih => exact fun _ => ih.elim
  | @shareDealt s i o hj ho hi hk _ =>
    intro _ _ hh
    obtain ⟨hr, -, -, hheld, -⟩ := R.joined s hj
    obtain ⟨-, hro, -⟩ := R.shown o (hheld o ho)
    rw [honest'_of_out ho hro] at hh
    exact ((R.dealings s 1 i i hr hh hh).1 (.ptOfDealing hk)).elim
  | @shareOfPairs s j _ ih => exact fun hj _ _ => (ih (R.joined s hj).1).elim
  | @sharePosition s j hj => exact fun _ _ h => by rw [hj] at h; cases h
  | @shareGiven q s j v hs hq =>
    intro _ _ h
    obtain ⟨y, hy, e⟩ := hs
    have hp : s.party' j = some q := by
      by_contra hne
      refine (R.points s).1 (Or.inr ⟨y, hy, j, v, by rw [e], fun hc => hne ?_⟩)
      simpa [e] using hc.1
    simp [Ctx.honest', hp, hq] at h
  | @shareAcked p s j r z hs hp hz =>
    intro hj hk _
    have hnd := (committeeOk_spec c ((R.joined s hj).2.1 hk)).1
    obtain ⟨x, hx, rfl, j0, v, h0, hv, rfl⟩ := R.acks p s r z hs
    obtain ⟨j1, pub, h1, hpub, rfl⟩ := R.decoded.2.1 x hx s v hv
    cases (positionIn_of_party hnd hp).symm.trans h0
    cases Output.party_inj hnd h1 hp
    exact (hz ⟨pub, hpub, rfl⟩).elim
  | @shareOpened s j run pub hu hj =>
    intro _ _ _
    obtain ⟨acks, hacks, hheld⟩ := used_fix R hu rfl
    rw [hacks] at hj
    have hf := R.fix s acks hheld
    exact ⟨acks, hheld, hj, Output.unacked_le hf.1 hf.2⟩
  | @valOfShares s js v hj hk hset hlen _ ih => exact absurd (shares_le R hj hk hset ih) (by omega)
  | shareOfVal _ _ _ _ _ hv _ _ ih => rcases hv with rfl | rfl <;> exact ih.elim
  | omegaOpened hu => exact openedFrom R (Or.inl rfl) hu
  | teeOpened hu => exact openedFrom R (Or.inr rfl) hu
  | teeOfVals _ _ _ ih _ _ => exact ih.elim
  | s1OfS2 _ _ _ ih => exact ih
  | s2OfS1 _ _ _ ih => exact ih

end Secret

end Gyre.Async
