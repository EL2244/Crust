import MoulinMajority.Proof.AllKeys.EnterStep
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.OneKey (spot spotted Cells fixed_sample' fixed_via' fixed_second' hashX)
open scoped ENNReal
variable (C : Caps)

def lastR (a : Box.Output) (s : (toKeys C).σ × Store) : Prog (Ora ⊕ Bytes) Cells Bool :=
  ((toKeys C).last a s.1).serve (Hop.under Ora.Ans (reply C fun _ => .real)) s.2 >>= fun r =>
    second (ending r.1 r.2)

theorem apart_congr {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (pk : PK) {mus mus' : List Bytes}
    (hm : ∀ x, x ∈ mus ↔ x ∈ mus') (m : Bytes) (σ : Sig) : apart H pk mus m σ = apart H pk mus' m σ := by
  simp only [apart, hm]
theorem apart_via {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (pk : PK) (mus : List Bytes) (m : Bytes)
    (σ : Sig) : (apart (call : Bytes → P Out) pk mus m σ).via H = apart H pk mus m σ := by
  simp only [apart, Common.via_bind, Common.via_pure, Common.via_map, via_call,
    Listed.via_digest, Listed.via_verify]

namespace Fits
variable {l : List KeyState} {js : List ℕ} {ks : List Kept} (h : Fits l (l.map AllKeys.untried) js false ks fun _ => none)
include h
theorem good : ∀ k ∈ l, ∀ x ∈ k.live, Good k.cls x.1.A := by
  intro k mk x hx
  obtain ⟨κ, e⟩ := List.mem_iff_getElem?.1 mk
  by_cases m : κ ∈ js
  · obtain ⟨kk, k', -, hk', hm⟩ := h.at_of_mem m
    rw [e] at hk'; cases hk'
    rw [hm.live] at hx; cases hx
    rw [hm.cls]; exact hm.good
  · rw [(h.rest κ k e m).1] at hx; cases hx
theorem guessed (gs : List (ℕ × Pair)) :
    (∃ g ∈ gs, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2) ↔
      ∃ g ∈ (gs.filter (·.1 ∈ js)).map (fun g => (js.idxOf g.1, g.2)), ∃ k ∈ ks[g.1]?, Finds k.A k.T g.2 := by
  constructor
  · rintro ⟨g, mg, k, hk, x, hx, hf⟩
    have m : g.1 ∈ js := by
      by_contra n
      rw [(h.rest _ k (Option.mem_def.1 hk) n).1] at hx; cases hx
    obtain ⟨kk, k', hkk, hk', hm⟩ := h.at_of_mem m
    rw [Option.mem_def.1 hk] at hk'; cases hk'
    rw [hm.live] at hx; cases hx
    exact ⟨_, List.mem_map.2 ⟨g, List.mem_filter.2 ⟨mg, by simpa using m⟩, rfl⟩, kk, hkk, hf⟩
  · rintro ⟨_, mg, kk, hkk, hf⟩
    obtain ⟨g, mg', rfl⟩ := List.mem_map.1 mg
    obtain ⟨mg, m⟩ := List.mem_filter.1 mg'
    have m : g.1 ∈ js := by simpa using m
    obtain ⟨kk', k, hkk', hk, hm⟩ := h.at_of_mem m
    rw [Option.mem_def.1 hkk] at hkk'; cases hkk'
    exact ⟨g, mg, k, hk, _, hm.live, hf⟩
end Fits

theorem strict_le (g : (z : Ora ⊕ Bytes) → Cells z) (o : Box.Output) (l : List KeyState) (t : (toKeys C).σ × Store)
    (h : Rel l t) : fixed (seen g) (strict true o l) true ≤ fixed g (lastR C o t) true := by
  obtain ⟨⟨l', js, bad⟩, ks, cov⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := rel_form h
  have hf : Fits l (l.map untried) js false ks fun _ => none := h
  show _ ≤ fixed g (second (ending _ _)) true
  rw [fixed_second']
  have hd : ∀ k ∈ l, ∀ x ∈ k.live, Good k.cls x.1.A := hf.good
  have hd' : decide (True → ∀ k ∈ l, ∀ x ∈ k.live, Good k.cls x.1.A) = true := decide_eq_true fun _ => hd
  have rd : Chain.read (fun _ => none) = (call : Bytes → P Out) := rfl
  rcases o with ⟨_ | ⟨κ, m, sig⟩, gs⟩
  · rw [strict, ending]
    simp only [fixed_bind, fixed_pure, PMF.pure_bind, Bool.false_or, Option.bind_none, Bool.false_eq_true, ↓reduceIte,
      hf.guessed gs, hd', Bool.and_true]
    exact le_rfl
  by_cases mj : κ ∈ js
  · obtain ⟨kk, k, hkk, hk, hm⟩ := hf.at_of_mem mj
    obtain ⟨cls, s, runs, shown, live, tries⟩ := k
    obtain ⟨-, -, hl, -, -⟩ := hm
    dsimp only at hl
    subst hl
    rw [strict, ending]
    simp only [Option.bind_some, mj, ↓reduceIte, Bool.false_eq_true, hk, hkk, rd, hf.guessed gs,
      apart_congr _ _ (hf.mem_mus) m sig, fixed_bind, fixed_pure]
    rw [← apart_via hashX, fixed_via' (seen g) (fun y => g (.inr y)) (fun _ => rfl)]
    simp only [hd', Bool.and_true]
    exact le_rfl
  · rw [strict, ending]
    have e : ∀ k, l[κ]? = some k → k.live = none := fun k e => (hf.rest κ k e mj).1
    simp only [Option.bind_some, mj, ↓reduceIte, Bool.false_eq_true]
    rcases e' : l[κ]? with _ | ⟨cls, s, runs, shown, live, tries⟩
    · simp only [fixed_bind, fixed_pure, PMF.pure_bind, Bool.false_or, hf.guessed gs, hd', Bool.and_true]
      exact le_rfl
    · obtain rfl : live = none := e _ e'
      simp only [fixed_bind, fixed_pure, PMF.pure_bind, Bool.false_or, hf.guessed gs, hd', Bool.and_true]
      exact le_rfl
end MoulinMajority.AllKeys
