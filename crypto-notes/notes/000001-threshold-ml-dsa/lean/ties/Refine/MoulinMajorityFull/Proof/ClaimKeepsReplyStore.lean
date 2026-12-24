import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.JoinBase
import Refine.MoulinMajorityFull.Proof.PartyGate
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

theorem digOf_inj {y y' : Bytes} (hy : y.length = 64) (hy' : y'.length = 64) (h : digOf y = digOf y') : y = y' := by
  refine List.ext_getElem (by rw [hy, hy']) fun i h1 h2 => ?_
  have := congrFun h ⟨i, by omega⟩
  simp only [digOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

theorem partyTie_stored {X : Tables} {D B' : Type} {s s' : St G} {h : Party G} {p p' : Proc G} {q q' : PartyQ D B' ApprovalsQ}
    (hm : PartyTie X s h p q) {e : KeptShare G}
    (hs : s'.committees = s.committees ∧ s'.stored = e :: s.stored ∧ s'.pk = s.pk) (hhost : e.host = h)
    (hr : q'.committee = q.committee ∧ p'.committee = p.committee) (hd : q'.host.sound = q.host.sound ∧ p'.dead = p.dead)
    (he : q'.host.seed = q.host.seed) (hk : q'.keyGens = p'.keygens)
    (ha : q'.approvals = q.approvals ∧ p'.resharing = p.resharing ∧ p'.joining = p.joining)
    {r0 : Saved} (hfit : r0.Fits) (hf : q'.host.files = update q.host.files (digOf e.committee) (some (r0.bytes X)))
    (hlack : q.host.files (digOf e.committee) = none) (hcalled : r0.called = e.called) (hlen : e.committee.length = 64)
    (hrec : q'.keyShareOf X e.committee e.called = some (r0.clear, r0.bytes X))
    (hval : r0.clear.party = G.point e.party ∧ r0.clear.rho = e.rho ∧ r0.clear.t = e.t)
    (hros : ∃ ρ, s.committeeBy e.committee = some (ρ, r0.clear.committee)) : PartyTie X s' h p' q' := by
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hs.1]
  have hek : q'.host.ek X = q.host.ek X := by simp only [Host.ek, he]
  have hsi : ∀ d, q'.partyIn X d = q.partyIn X d := fun d => by simp only [PartyQ.partyIn, hek]
  have hother : ∀ y nm, y.length = 64 → y ≠ e.committee → q'.keyShareOf X y nm = q.keyShareOf X y nm := by
    intro y nm hy hne
    have hne' : digOf y ≠ digOf e.committee := fun hh => hne (digOf_inj hy hlen hh)
    simp only [PartyQ.keyShareOf, hsi, hf, update_of_ne hne']
  have hnone : ∀ nm, nm ≠ e.called → q'.keyShareOf X e.committee nm = none := by
    intro nm hne
    simp only [PartyQ.keyShareOf, hf, update_self]
    rw [savedIn_other X hfit (by rw [hcalled]; exact hne)]
  have hold : ∀ nm, q.keyShareOf X e.committee nm = none := by
    intro nm; simp only [PartyQ.keyShareOf, hlack]
  obtain ⟨r1, d1, o1, -, hh, hj, rc, ro, hm1, la⟩ := hm
  refine ⟨hr.1.trans (r1.trans hr.2.symm), by rw [hd.2, d1, hd.1], by rw [hek, o1, hs.2.2], hk, fun nm y l1 l2 => ?_,
    fun nm y l1 l2 => ?_, fun y nm l1 l2 => ?_, fun y nm r' b hl hb => ?_, ?_, fun y ρ d hρ => ?_⟩
  · rw [ha.1, ha.2.1]; obtain ⟨a, b⟩ := hh nm y l1 l2; exact ⟨a, fun d n hq => by rw [hby]; exact b d n hq⟩
  · rw [ha.1, ha.2.2]; obtain ⟨a, b⟩ := hj nm y l1 l2
    refine ⟨a, fun jq n hq => ?_⟩
    obtain ⟨c1, e0, x1, x2, x3, x4⟩ := b jq n hq
    exact ⟨fun ρ d' hρ => c1 ρ d' (by rw [← hby]; exact hρ), e0, x1, x2, fun ρ d' hρ => x3 ρ d' (by rw [← hby]; exact hρ), x4⟩
  · rw [hs.2.1, List.find?_cons]
    by_cases ey : y = e.committee
    · subst ey
      by_cases en : nm = e.called
      · subst en
        rw [hrec]
        simp [hhost, hval.1, hval.2.1, hval.2.2]
      · rw [hnone nm en]
        have h0 := rc e.committee nm l1 l2
        rw [hold nm] at h0
        have en' : ¬ (e.called = nm) := fun hh => en hh.symm
        simp only [en', and_false, decide_false]
        simpa using h0
    · rw [hother y nm l1 ey]
      simp only [decide_eq_true_eq, Ne.symm ey, false_and, if_false]
      exact rc y nm l1 l2
  · by_cases ey : y = e.committee
    · subst ey
      by_cases en : nm = e.called
      · subst en
        rw [hrec] at hb
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_inj.mp hb)
        rw [hby]; exact hros
      · rw [hnone nm en] at hb; cases hb
    · rw [hother y nm hl ey] at hb; rw [hby]; exact ro y nm r' b hl hb
  · rw [hby, hr.1]; exact hm1
  · rw [hby] at hρ; exact la y ρ d hρ
theorem onHost_hostW (l : Line) (is : Answer → Bool) (make : Host → Answer × Host) :
    (l.onHost is make).2.host = l.host ∨ ∃ h, l.host = some h ∧ (l.onHost is make).2.host = some (make h).2 := by
  unfold Line.onHost
  split_ifs
  · exact Or.inl rfl
  · rcases hp : l.past with _ | ⟨b, rest⟩
    · rcases hh : l.host with _ | hst
      · left; simp [hp, hh]
      · right; exact ⟨hst, rfl, by simp [hp, hh]⟩
    · left; simp only [hp]; split_ifs <;> rfl

theorem next_hedge_gen {γ : Type} (X : Tables) (q : Prog Query Query.Ans γ) (hd : Bytes) : ∀ (l : Line),
    (∀ h, l.host = some h → h.hedge = hd) →
    match next X q l with | .wait _ _ l' => ∀ h, l'.host = some h → h.hedge = hd | _ => True := by
  have step : ∀ (l : Line) (is : Answer → Bool) (make : Host → Answer × Host) (res : Option Answer × Line),
      l.onHost is make = res → (∀ h, l.host = some h → h.hedge = hd) → (∀ h, (make h).2.hedge = h.hedge) →
      ∀ h, res.2.host = some h → h.hedge = hd := by
    intro l is make res hres hl hm h hh
    subst hres
    rcases onHost_hostW l is make with e | ⟨h0, e0, e⟩
    · rw [e] at hh; exact hl h hh
    · rw [e] at hh; obtain rfl := Option.some_inj.mp hh; rw [hm]; exact hl h0 e0
  induction q with
  | ret a => intro l _; simp [next]
  | draw p k ih => intro l hl; simp only [next]; exact ih _ l hl
  | ask qq k ih =>
    intro l hl
    cases qq with
    | trade m => simp only [next]; exact hl
    | fn f => simp only [next]; exact ih _ l hl
    | ora z => simp only [next]; exact ih _ l hl
    | leave m =>
      simp only [next]
      refine ih _ (l.leave m) ?_
      intro h hh; unfold Line.leave at hh; split_ifs at hh <;> exact hl h hh
    | fresh pu =>
      simp only [next]
      rcases hf : l.fresh pu with ⟨_ | ⟨_ | y | _ | _ | _ | _⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      unfold Line.fresh at hf
      exact step l _ _ _ hf hl (fun h => by simp only [Host.fresh]; split_ifs <;> rfl)
    | lacks a =>
      simp only [next]
      rcases hf : l.lacks a with ⟨_ | ⟨_ | _ | b | _ | _ | _⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      unfold Line.lacks at hf
      exact step l _ _ _ hf hl (fun h => rfl)
    | create a x =>
      simp only [next]
      rcases hf : l.create a x with ⟨_ | ⟨_ | _ | _ | b | _ | _⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      unfold Line.create at hf
      exact step l _ _ _ hf hl (fun h => by simp only [Host.create]; split_ifs <;> rfl)
    | filled e =>
      simp only [next]
      rcases hf : l.filled e with ⟨_ | ⟨_ | _ | _ | _ | b | _⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      unfold Line.filled at hf
      exact step l _ _ _ hf hl (fun h => by simp only; split_ifs <;> rfl)
    | dec ct =>
      simp only [next]
      rcases hf : l.dec X ct with ⟨_ | ⟨_ | _ | _ | _ | _ | cc⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      unfold Line.dec at hf
      exact step l _ _ _ hf hl (fun h => rfl)
    | spent => simp [next]

end Refine.MoulinMajorityFull
