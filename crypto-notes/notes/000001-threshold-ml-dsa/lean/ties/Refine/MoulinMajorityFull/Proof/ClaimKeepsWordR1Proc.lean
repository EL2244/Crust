import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordR1Fresh
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Common
variable {G : Setup} {B W : Type} {X : Tables}

theorem PartyTie.registered {D B' : Type} {k : Kit G} (hk : k.Ok) {hist : List Point} {s : St G} {h : Party G} {p : Proc G}
    {q : PartyQ D B' ApprovalsQ} (hm : PartyTie X s h p q) {ρ : ℕ} {data : Bytes} (hL : Laid G ρ data)
    (hf : ∀ x ∈ s.committees, x.2.2 ≠ hashOf X data) (hab : ApprovalBytes X hist q.approvals)
    (same : ∀ b : Bytes, b.length < 2 ^ 100 → committeePt b ∈ hist → hashOf X data = hashOf X b → data = b) :
    PartyTie X (s.registered ρ data (hashOf X data)) h p q := by
  have dig : ∀ y : Bytes, y.length = 64 → List.ofFn (digOf y) = y := fun y hy => Rust.ofFn_fix 64 y hy
  refine { hm with
    resharing := fun nm y hn hy => ⟨(hm.resharing nm y hn hy).1, fun d n hd ρ' d' e => ?_⟩
    joining := fun nm y hn hy => ⟨(hm.joining nm y hn hy).1, fun jq n hj => ⟨fun ρ' d' e => ?_, ?_⟩⟩
    committees := fun y nm r b hl e => let ⟨ρ', e'⟩ := hm.committees y nm r b hl e; ⟨ρ', committeeBy_cons hf e'⟩
    home := let ⟨ρ', e'⟩ := hm.home; ⟨ρ', committeeBy_cons hf e'⟩
    laid := fun y ρ' d e => ?_ }
  · rcases committeeBy_of_cons e with ⟨e1, e2⟩ | e1
    · obtain ⟨a1, a2, a3⟩ := hab.1 _ d n hd
      rw [(Prod.mk.inj e1).2]; exact same d a2 a3 (e2.symm.trans ((dig y hy).symm.trans a1))
    · exact (hm.resharing nm y hn hy).2 d n hd ρ' d' e1
  · rcases committeeBy_of_cons e with ⟨e1, e2⟩ | e1
    · obtain ⟨a1, a2, -, a3, -⟩ := hab.2 _ jq n hj
      rw [(Prod.mk.inj e1).2]; exact same _ a2 a3 (e2.symm.trans ((dig y hy).symm.trans a1))
    · exact ((hm.joining nm y hn hy).2 jq n hj).1 ρ' d' e1
  · obtain ⟨e, e1, e2, e3, e4⟩ := ((hm.joining nm y hn hy).2 jq n hj).2
    refine ⟨e, e1, e2, fun ρ' d' e5 => ?_, e4⟩
    rcases committeeBy_of_cons e5 with ⟨e6, e7⟩ | e6
    · obtain ⟨-, -, a2, -, a3⟩ := hab.2 _ jq n hj
      rw [(Prod.mk.inj e6).2]; exact same _ a2 a3 (e7.symm.trans e2)
    · exact e3 ρ' d' e6
  · rcases committeeBy_of_cons e with ⟨e1, -⟩ | e1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1; exact laid_parties hk hL
    · exact hm.laid y ρ' d e1

def OnState.registered (os : OnState G) (ρ : ℕ) (data y : Bytes) : OnState G :=
  (({ os.1.1 with committees := (ρ, data, y) :: os.1.1.committees }, os.1.2), os.2)

theorem chainTied_registered {pq : QParts B W} {rs rs' : List (ℕ × Bytes × Bytes)} {K : Kem} {os : OnState G} {c : RunOf G}
    {ch : Chain (DutyQ B W)} (h : ChainTied pq K X rs os c ch) (ρ : ℕ) (data y : Bytes) (sub : ∀ x ∈ rs, x ∈ rs') :
    ChainTied pq K X rs' (os.registered ρ data y) c ch := by
  obtain ⟨γ, P, p, R, view, d, t, hR, hm, hc, hmir, hhelp, hpts, hns, hsw, hfp, hat, hst, hls, htp, hv, hw⟩ := h
  exact ⟨γ, P, p, R, view, d, t, hR, hm, hc, hmir, hhelp, hpts, hns, hsw, hfp, hat, hst, hls.mono sub, htp, hv, hw.mono sub⟩

theorem readyTied_registered {pq : QParts B W} {d : Hosts G} {os : OnState G} {p : Proc G} {q : SignerQ B W}
    (h : ReadyTied X pq d os p q) (ρ : ℕ) (data y : Bytes) :
    ReadyTied X pq (dutyCommittee d ρ data y) (os.registered ρ data y) p q := by
  refine ⟨fun b rb hb => ?_, h.2⟩
  obtain ⟨rd, h1, h2, h3, ⟨H, keep, pool, ⟨l, e, a, h4⟩, h5⟩, h6⟩ := h.1 b rb hb
  exact ⟨rd, h1, h2, h3, ⟨H, keep, pool, ⟨l, e, a, h4⟩, h5⟩, h6⟩

theorem ProcTied.registered {pq : QParts B W} {K : Kem} {s : St G} {d : Hosts G} {os : OnState G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} (hp : ProcTied pq K X s d os h p q) {ρ : ℕ} {data y : Bytes}
    (hm : PartyTie X (s.registered ρ data y) h p q.party) :
    ProcTied pq K X (s.registered ρ data y) (dutyCommittee d ρ data y) (os.registered ρ data y) h p q :=
  { hp with
    mem := hm
    runs := fun c o f ch hw => let ⟨r, hr, e1, e2, e3, e4⟩ := hp.runs c o f ch hw
      ⟨r, hr, e1, e2, e3, chainTied_registered e4 ρ data y (fun x hx => List.mem_cons_of_mem _ hx)⟩
    closed := hp.closed }

theorem GrantBytes.registered {hist hist' : List Point} {rs : List (ℕ × Bytes × Bytes)} {gs : List (Grant G)}
    (hg : GrantBytes X hist rs gs) (hh : ∀ z ∈ hist, z ∈ hist') {ρ : ℕ} {data : Bytes}
    (same : ∀ b : Bytes, b.length < 2 ^ 100 → committeePt b ∈ hist → hashOf X data = hashOf X b → data = b) :
    GrantBytes X hist' ((ρ, data, hashOf X data) :: rs) gs := by
  intro g hgs hn
  obtain ⟨old, new, l1, l2, e1, e2, e3, e4, p1, p2, c1, c2⟩ := hg g hgs hn
  refine ⟨old, new, l1, l2, e1, e2, e3, e4, hh _ p1, hh _ p2, fun x hx e => ?_, fun x hx e => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    exacts [same old l1 p1 (e.trans e1.symm), c1 x hx e]
  · rcases List.mem_cons.1 hx with rfl | hx
    exacts [same new l2 p2 (e.trans e2.symm), c2 x hx e]
theorem titles_of_bytes {hist : List Point} {rs : List (ℕ × Bytes × Bytes)} {gs : List (Grant G)}
    (hg : GrantBytes X hist rs gs) : ∀ g ∈ gs, g.r.name ≠ [] → ∀ x ∈ rs, ∀ y ∈ rs, x.2.2 = g.r.committee → y.2.2 = g.new →
      titleOf x.2.1 = titleOf y.2.1 ∧ (g.apart ↔ labelOf x.2.1 ≠ labelOf y.2.1) := by
  intro g hgs hn x hx y hy ex ey
  obtain ⟨old, new, -, -, -, -, e3, e4, -, -, c1, c2⟩ := hg g hgs hn
  rw [c1 x hx ex, c2 y hy ey]
  exact ⟨e3.1, e4⟩
end Refine.MoulinMajorityFull
