import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordA1Relay
open Refine.MoulinMajorityFull.Words _root_.Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type} {k : Kit G} {X : Tables}

theorem own_eq {hist asked : List Point} (hc : ¬ Collides X hist asked) {d : Hosts G} {h : Party G} {x : Report}
    {e : Party G × Report} (o : OwnOk k X d h x e) {m : Bytes} (a : Asked' X e.2 x m asked) : e.2 = x := by
  obtain ⟨he, -, e1, e2, e3⟩ := o
  have hp := List.find?_some he
  simp only [decide_eq_true_eq] at hp
  obtain ⟨e4, e5⟩ := key_apart hc a.1 a.2.1 e3
  obtain ⟨j, ro, nm, rho, T, old⟩ := e
  obtain ⟨ro', nm', rho', T', old'⟩ := x
  simp only at e1 e2 e4 e5 hp
  rw [hp.2, e1, e2, e4, e5]
theorem ownOk_self {d : Hosts G} {h : Party G} {x : Report} {e : Party G × Report} (hx : x.Reads)
    (he : Hosts.read k d h x.committee = some e) (ee : e.2 = x) : OwnOk k X d h x e :=
  ⟨he, hx, by rw [ee], by rw [ee], by rw [ee]⟩

section
variable {d : Hosts G} {h : Party G} {q : SignerQ B W}
def OwnAgree (k : Kit G) (X : Tables) (d : Hosts G) (h : Party G) (q : SignerQ B W) : Prop :=
  ∀ x : Report, x.Reads → (Words.holds X q x.write ↔ ∃ e, Hosts.read k d h x.committee = some e ∧ e.2 = x)
theorem q_approve_true (hK : ∀ b, committeeTakes X b ↔ KeysOk k b) (ho : OwnAgree k X d h q) {df c : Bytes} (m : Bytes)
    {x : Report} {e : Party G × Report} (a : Approves k X d h df c x e) (ee : e.2 = x) :
    Words.approve X q df c m = .ok (.word true, Words.enter X q (fix 64 x.name) (formatted c m) none) := by
  obtain ⟨hc, ⟨old, y, σ, hv, cert⟩, o⟩ := a
  obtain ⟨_, -, -, -, rfl, -⟩ := fileVal_eq_some.1 hv
  have hs := (file_agree hK).2 ⟨rfl, σ, hv, cert⟩
  unfold Words.approve
  simp only [hs]
  rw [if_neg (not_lt.2 hc), if_neg (by simp [formatted]), if_pos ((ho x o.2.1).2 ⟨e, o.1, ee⟩)]
theorem q_approve_false (hK : ∀ b, committeeTakes X b ↔ KeysOk k b) (ho : OwnAgree k X d h q) {df c : Bytes} (m : Bytes)
    (a : ∀ x e, ¬ Approves k X d h df c x e) : Words.approve X q df c m = .ok (.word false, q) := by
  unfold Words.approve
  rcases hs : Words.fromStored X df with _ | ⟨old, x, rep⟩
  · rfl
  obtain ⟨rfl, σ, hv, cert⟩ := (file_agree hK).1 hs
  simp only []
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · obtain ⟨e, he, ee⟩ := (ho x cert.1).1 h3
    exact absurd ⟨not_lt.1 h1, ⟨old, _, σ, hv, cert⟩, ownOk_self cert.1 he ee⟩ (a x e)
  · rfl
theorem q_vouch_true (ho : OwnAgree k X d h q) {rb : Bytes} {x : Report} {e : Party G × Report}
    (a : Vouches k X d h rb x e) (ee : e.2 = x) (hm : q.party.host.fault 2 = true) :
    Words.vouch X q rb = .ok (.word true, Words.enter X q (fix 64 x.name) (X.holding rb) (some (X.holding rb))) := by
  obtain ⟨rfl, o⟩ := a
  obtain ⟨⟨rc, wr⟩, hr, rfl⟩ := (ho x o.2.1).2 ⟨e, o.1, ee⟩
  have hr' : ownKeyShare X q x.write = some (rc, x.write) := hr
  obtain ⟨er, -⟩ := own_report o.2.1 hr'
  unfold Words.vouch
  simp only [hr', hm, and_self, if_true]
  rw [show rc.called = x.name from by rw [← er]; rfl]
theorem q_vouch_false (ho : OwnAgree k X d h q) {rb : Bytes} (a : q.party.host.fault 2 = true → ∀ x e, ¬ Vouches k X d h rb x e) :
    Words.vouch X q rb = .ok (.word false, q) := by
  unfold Words.vouch
  rcases hr : ownKeyShare X q rb with _ | ⟨rc, wr⟩
  · rfl
  simp only []
  split_ifs with h1
  swap
  · rfl
  rcases hx : reportIn rb with _ | x
  · simp [ownKeyShare, hx] at hr
  obtain ⟨reads, rfl⟩ := reportIn_eq_some.1 hx
  obtain ⟨e, he, ee⟩ := (ho x reads).1 ⟨(rc, wr), hr, h1.1⟩
  exact absurd ⟨rfl, ownOk_self reads he ee⟩ (a h1.2 x e)
end

theorem approvedTied_add {hist hist' : List Point} {d d' : Hosts G} {h : Party G} {p p' : Proc G} {q : SignerQ B W}
    (hA : ApprovedTied X hist d h p q) (hh : ∀ z ∈ hist, z ∈ hist') {n m : Bytes} {o : Option Bytes} (hn : n.length = 64)
    (hm : m.length < 2 ^ 100) (ho : o = none ∧ m.take 1 ≠ [255] ∨ o = some m ∧ m.take 1 = [255]) (hpt : approvalPt n m ∈ hist')
    (hsep : ∀ x ∈ p.approved, X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [n, m] → x = (n, m))
    (h1 : p'.approved = (n, m) :: p.approved) (h2 : p'.runs = p.runs) (h3 : p'.calls = p.calls + 1)
    (hd : d'.approved = (h, n, m) :: d.approved) : ApprovedTied X hist' d' h p' (Words.enter X q (fix 64 n) m o) := by
  have ea : Words.approval X (fix 64 n) m = X.hashOf "approval" [n, m] := by rw [Words.approval, ofFn_fix 64 n hn]
  have em : (Words.enter X q (fix 64 n) m o).messages = update q.messages (X.hashOf "approval" [n, m]) (some (fix 64 n, o)) := by
    rw [← ea]; rfl
  have eb : (Words.enter X q (fix 64 n) m o).party.messages = update q.party.messages (X.hashOf "approval" [n, m]) true := by
    rw [← ea]; rfl
  refine {
    names := fun x hx => ?_
    pairs := fun x hx => ?_
    held := fun a v hv => ?_
    party := fun a => ?_
    duty := fun nm m' => by rw [h1, hd, List.mem_cons, List.mem_cons, hA.duty]; simp
    seen := fun x hx => ?_
    inj := fun x hx x' hx' e => ?_
    phases := fun r a hw hs => h2 ▸ hA.phases r a hw hs
    lens := fun x hx => ?_
    size := by rw [h1, h3, List.length_cons]; exact Nat.succ_le_succ hA.size
    phasesHeld := fun r a hw hs e he e1 e2 => h1 ▸ List.mem_cons_of_mem _ (hA.phasesHeld r a hw hs e (h2 ▸ he) e1 e2)
    runsOnline := fun e he => hA.runsOnline e (h2 ▸ he) }
  · rcases List.mem_cons.1 (h1 ▸ hx) with rfl | hx
    exacts [hn, hA.names x hx]
  · rw [em]
    by_cases e : X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [n, m]
    · rw [e, update_self]; rfl
    · rw [update_of_ne e]
      rcases List.mem_cons.1 (h1 ▸ hx) with rfl | hx
      exacts [absurd rfl e, hA.pairs x hx]
  · rw [em] at hv
    by_cases e : a = X.hashOf "approval" [n, m]
    · rw [e, update_self] at hv
      cases hv
      exact ⟨m, by rw [h1, ofFn_fix 64 n hn]; exact List.mem_cons_self .., by rw [ofFn_fix 64 n hn]; exact e, ho⟩
    · rw [update_of_ne e] at hv
      obtain ⟨m₀, a1, a2, a3⟩ := hA.held a v hv
      exact ⟨m₀, h1 ▸ List.mem_cons_of_mem _ a1, a2, a3⟩
  · rw [em, eb]
    by_cases e : a = X.hashOf "approval" [n, m]
    · rw [e, update_self, update_self]; rfl
    · rw [update_of_ne e, update_of_ne e]; exact hA.party a
  · rcases List.mem_cons.1 (h1 ▸ hx) with rfl | hx
    exacts [hpt, hh _ (hA.seen x hx)]
  · rcases List.mem_cons.1 (h1 ▸ hx) with rfl | hx <;> rcases List.mem_cons.1 (h1 ▸ hx') with rfl | hx'
    exacts [rfl, (hsep x' hx' e.symm).symm, hsep x hx e, hA.inj x hx x' hx' e]
  · rcases List.mem_cons.1 (h1 ▸ hx) with rfl | hx
    exacts [hm, hA.lens x hx]
theorem approvedTied_beside {hist hist' : List Point} {d d' : Hosts G} {h h' : Party G} {p : Proc G} {q : SignerQ B W}
    (hA : ApprovedTied X hist d h' p q) (hh : ∀ z ∈ hist, z ∈ hist') (ne : h' ≠ h) {n m : Bytes}
    (hd : d'.approved = (h, n, m) :: d.approved) : ApprovedTied X hist' d' h' p q :=
  { hA with
    duty := fun nm m' => by rw [hd, List.mem_cons, hA.duty]; simp [ne]
    seen := fun x hx => hh _ (hA.seen x hx) }
end Refine.MoulinMajorityFull
