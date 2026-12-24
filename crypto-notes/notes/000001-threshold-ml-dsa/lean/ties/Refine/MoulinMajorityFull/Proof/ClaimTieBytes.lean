import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.PartyState
open Common MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
variable {G : Setup} {X : Tables}

def committeePt (data : Bytes) : Point := Sum.inr (Fun.hash (encode [label "cohort", data]))

def ApprovalBytes (X : Tables) (hist : List Point) (a : ApprovalsQ) : Prop :=
  (∀ key d n, a.old key = some (d, n) → List.ofFn key.2 = hashOf X d ∧ d.length < 2 ^ 100 ∧ committeePt d ∈ hist) ∧
    ∀ key jq n, a.new key = some (jq, n) → List.ofFn key.2 = hashOf X jq.new ∧ jq.new.length < 2 ^ 100 ∧
      jq.old.length < 2 ^ 100 ∧ committeePt jq.new ∈ hist ∧ committeePt jq.old ∈ hist
theorem ApprovalBytes.mono {hist hist' : List Point} {a : ApprovalsQ} (h : ApprovalBytes X hist a) (hh : ∀ z ∈ hist, z ∈ hist') :
    ApprovalBytes X hist' a :=
  ⟨fun key d n e => let ⟨a1, a2, a3⟩ := h.1 key d n e; ⟨a1, a2, hh _ a3⟩,
    fun key jq n e => let ⟨a1, a2, a3, a4, a5⟩ := h.2 key jq n e; ⟨a1, a2, a3, hh _ a4, hh _ a5⟩⟩
theorem ApprovalBytes.sub {hist : List Point} {a a' : ApprovalsQ} (h : ApprovalBytes X hist a)
    (ho : ∀ key d n, a'.old key = some (d, n) → ∃ m, a.old key = some (d, m))
    (hn : ∀ key jq n, a'.new key = some (jq, n) → ∃ m, a.new key = some (jq, m)) : ApprovalBytes X hist a' :=
  ⟨fun key d n e => let ⟨m, e'⟩ := ho key d n e; h.1 key d m e', fun key jq n e => let ⟨m, e'⟩ := hn key jq n e; h.2 key jq m e'⟩
theorem ApprovalBytes.empty (hist : List Point) : ApprovalBytes X hist {} :=
  ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩

def GrantFrom (X : Tables) (hist : List Point) (rosters : List (ℕ × Bytes × Bytes)) (g : Grant G) : Prop :=
  ∃ old new : Bytes, old.length < 2 ^ 100 ∧ new.length < 2 ^ 100 ∧ hashOf X old = g.r.committee ∧ hashOf X new = g.new ∧
    (titleOf old = titleOf new ∧ orderNo (labelOf old) < orderNo (labelOf new)) ∧ (g.apart ↔ labelOf old ≠ labelOf new) ∧ committeePt old ∈ hist ∧
    committeePt new ∈ hist ∧ (∀ x ∈ rosters, x.2.2 = g.r.committee → x.2.1 = old) ∧ ∀ x ∈ rosters, x.2.2 = g.new → x.2.1 = new
theorem GrantFrom.mono {hist hist' : List Point} {rosters : List (ℕ × Bytes × Bytes)} {g : Grant G}
    (h : GrantFrom X hist rosters g) (hh : ∀ z ∈ hist, z ∈ hist') : GrantFrom X hist' rosters g :=
  let ⟨old, new, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h; ⟨old, new, a1, a2, a3, a4, a5, a6, hh _ a7, hh _ a8, a9⟩
def GrantBytes (X : Tables) (hist : List Point) (rosters : List (ℕ × Bytes × Bytes)) (grants : List (Grant G)) : Prop :=
  ∀ g ∈ grants, g.r.name ≠ [] → GrantFrom X hist rosters g
theorem GrantBytes.mono {hist hist' : List Point} {rosters : List (ℕ × Bytes × Bytes)} {gs gs' : List (Grant G)}
    (h : GrantBytes X hist rosters gs) (hh : ∀ z ∈ hist, z ∈ hist') (hs : ∀ g ∈ gs', g.r.name ≠ [] → g ∈ gs) :
    GrantBytes X hist' rosters gs' := fun g hg hn => (h g (hs g hg hn) hn).mono hh
theorem GrantBytes.rises {hist : List Point} {rs : List (ℕ × Bytes × Bytes)} {gs : List (Grant G)}
    (hg : GrantBytes X hist rs gs) : ∀ g ∈ gs, g.r.name ≠ [] → ∀ x ∈ rs, ∀ y ∈ rs, x.2.2 = g.r.committee → y.2.2 = g.new →
      orderNo (labelOf x.2.1) < orderNo (labelOf y.2.1) := by
  intro g hgs hn x hx y hy ex ey
  obtain ⟨old, new, -, -, -, -, e3, -, -, -, c1, c2⟩ := hg g hgs hn
  rw [c1 x hx ex, c2 y hy ey]
  exact e3.2
end Refine.MoulinMajorityFull
