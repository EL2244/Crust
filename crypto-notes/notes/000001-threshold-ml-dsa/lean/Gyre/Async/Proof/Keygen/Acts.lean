import Gyre.Async.Proof.Keygen.ActsOut
import Gyre.Async.Proof.Keygen.ActsStep
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {μ : Move₃ K A P} {x : Proc P A} {au : P → Signed P A → Bool}
theorem act_twin₃ (h : Agrees₃ c c' μ x) {b : Local P A} (hv : (c.act .none au x b).isSome → Values₃ c c' μ x b) :
    c'.act (if b matches .join _ then .only .joinAnyShare else .none) au (μ.proc x) (μ.toMove₂.act x b) =
      (c.act .none au x b).map (μ.res x) := by
  obtain ⟨d, rfl⟩ := h.same.eq
  cases b with
  | deal a => exact Three.dealing_eq h hv
  | arith a => exact Three.calc_twin' (au := au) h hv
  | join s => exact Three.join_eq h s
  | echo s k => exact Three.echo_eq s k
  | hold s k => exact Three.hold_eq s k
  | send s l pay => exact Three.send_eq s l pay
  | attempts a => cases a; exact Three.result_eq h _ _
  | out a =>
    cases a with
    | holdOut o r js => exact Three.holdOut_eq o r js
    | give s j => exact Three.give_eq h s j hv
    | decode s js => exact Three.decode_eq h s js
    | ack s => exact Three.ack_eq h s hv
    | endorse s => exact Three.cert_eq s
theorem start_used₃ (h : Agrees₃ c c' μ x) (s : Sid P A) (st : Step) (b : Calc P A) (hb : b = .showPts s st ∨ b = .toKings s st) :
    (c'.actCalc .none au (μ.proc x) b).map (fun r => (r.facts.head?, r.facts.tail.all (fun y => !(y matches .used ..)), r.posts, r.sigs)) =
      (c.actCalc .none au x b).map fun r => (r.facts.head?, true, r.posts, r.sigs) := by
  obtain ⟨d, rfl⟩ := h.same.eq
  rcases hb with rfl | rfl
  · exact Three.show_alt h s st
  · exact Three.kings_alt h s st
theorem add_twin₃ (h : Agrees₃ c c' μ x) {σ : State P A} {pid : ℕ} (_hx : σ.running pid = some x) {b : Local P A} {r : Res P A}
    (hr : c.act .none au x b = some r) : (μ.state σ).add pid (μ.proc x) (μ.res x r) = μ.state (σ.add pid x r) := by
  obtain ⟨d, rfl⟩ := h.same.eq
  exact Three.add_eq h hr
theorem step_twin₃ (h : Same₃ c c') {σ : State P A} {a : Act P A} (ha : ∀ pid b, a ≠ .loc pid b)
    (hi : ∀ pid q m, a ≠ .inject pid q m) (ht : ∀ x ∈ σ.procs, ∀ s j, x.approvesTask s → s.party' j = some x.party →
      positionIn s.hd.target x.party = some j ∨ μ.Γ s j = 0 ∧ μ.Γ s ((positionIn s.hd.target x.party).getD 0) = 0) :
    c'.step .none a (μ.state σ) = (c.step .none a σ).map μ.state := by
  obtain ⟨d, rfl⟩ := h.eq
  exact Three.step_eq ha hi ht
theorem inject_twin₃ (h : Same₃ c c') {σ : State P A} {pid : ℕ} {q : P} {m m' : Msg P A}
    (hl : ∀ x ∈ σ.procs, ∀ s, x.approvesTask s → q ∈ s.committee.ps → c.cor q → μ.lag s ((positionIn s.committee q).getD 0) = 0)
    (hm : m' = m ∧ (∀ fr, m ≠ .frame fr) ∨ ∃ fr y, m = .frame fr ∧ m' = .frame { fr with pay := y } ∧
      (c.honest fr.sid fr.src = false → y = μ.toMove₂.pay fr.sid fr.src fr.dst fr.pay)) :
    c'.step .none (.inject pid q m') (μ.state σ) = (c.step .none (.inject pid q m) σ).map μ.state := by
  obtain ⟨d, rfl⟩ := h.eq
  exact Three.inject_eq hl hm
end Gyre.Async.Both
