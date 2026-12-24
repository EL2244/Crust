import Gyre.Late.Proof.StepGrow
import Gyre.Late.Proof.Translate
/-! # Claims under the translation -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- A claim that a member of the batch `sid` can make: its transcripts and bodies are in the record. -/
def ClaimOk (ρ : Record κ) (sid : κ.Digest) : Claim κ → Prop
  | .vote => True
  | .vouch V => ∃ D h u head rest, .datum (.first sid D h u) head ∈ ρ.log ∧ Chain ρ.log head rest V
  | .shares V d => (∃ D h u head rest, .datum (.first sid D h u) head ∈ ρ.log ∧ Chain ρ.log head rest V) ∧
      ∃ v, .datum (.body v) d ∈ ρ.log

theorem viewAt_chain {ν} {ρ : Record κ} (hf : Facts F Γ H E ν ρ) {sid D h u head rest V}
    (hfi : .datum (.first sid D h u) head ∈ ρ.log) (hc : Chain ρ.log head rest V) : viewAt ρ V = view ρ head rest :=
  hf.viewAt_eq _ _ _ ⟨_, _, _, _, hfi⟩ hc

theorem claim_inj (hp : p.Ok) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) {sid : κ.Digest} {y₁ y₂ : Claim κ}
    (h₁ : ClaimOk ρ sid y₁) (h₂ : ClaimOk ρ sid y₂) (e : claim' ρ y₁ = claim' ρ y₂) : y₁ = y₂ := by
  have key : ∀ {V₁ V₂}, (∃ D h u head rest, .datum (.first sid D h u) head ∈ ρ.log ∧ Chain ρ.log head rest V₁) →
      (∃ D h u head rest, .datum (.first sid D h u) head ∈ ρ.log ∧ Chain ρ.log head rest V₂) → viewAt ρ V₁ = viewAt ρ V₂ → V₁ = V₂ := by
    rintro V₁ V₂ ⟨D₁, g₁, u₁, a₁, r₁, f₁, c₁⟩ ⟨D₂, g₂, u₂, a₂, r₂, f₂, c₂⟩ e
    rw [viewAt_chain hf f₁ c₁, viewAt_chain hf f₂ c₂] at e
    obtain ⟨rfl, rfl⟩ := hf.view_inj _ _ _ _ _ _ _ _ _ _ _ f₁ f₂ e
    exact chain_det hS.2.1 c₁ c₂
  cases y₁ with
  | vouch V₁ =>
    cases y₂ with
    | vouch V₂ => simp only [claim', Statement.vouch.injEq] at e; rw [key h₁ h₂ e]
    | shares V₂ d₂ => simp [claim'] at e
    | vote => simp [claim'] at e
  | shares V₁ d₁ =>
    cases y₂ with
    | shares V₂ d₂ =>
      simp only [claim', Statement.shares.injEq] at e
      obtain ⟨e1, e2⟩ := e
      obtain ⟨v₁, hv₁⟩ := h₁.2; obtain ⟨v₂, hv₂⟩ := h₂.2
      rw [body_eq hS.2.2.1 hv₁, body_eq hS.2.2.1 hv₂] at e2
      subst e2
      rw [key h₁.1 h₂.1 e1, hS.2.1.data _ _ _ hv₁ hv₂]
    | vouch V₂ => simp [claim'] at e
    | vote => simp [claim'] at e
  | vote =>
    cases y₂ with
    | vote => rfl
    | vouch V₂ => simp [claim'] at e
    | shares V₂ d₂ => simp [claim'] at e

/-- The claims of a process are claims of its batch. -/
theorem claimOk_of_said {ν} {ρ : Record κ} {s : State κ} (hi : Inv ν s) (hu : Under ρ s) {x : Proc κ} (hx : x ∈ s.procs)
    {sid M} (hb : x.batch = some (sid, M)) {c : Claim κ × View p} (hc : c ∈ x.said) : ClaimOk ρ sid c.1 := by
  have hs := hi.said x hx c.1 c.2 hc
  have hW : ∀ {V}, (∃ W ∈ x.seen, c.2 <+: W.rest ∧ Chain s.log W.head c.2 V) →
      ∃ D h u head rest, .datum (.first sid D h u) head ∈ ρ.log ∧ Chain ρ.log head rest V := by
    rintro V ⟨W, hW, -, hch⟩
    obtain ⟨-, -, -, h, u, hfirst, -⟩ := hi.tested x hx (sid, M) hb W hW
    exact ⟨_, _, _, _, _, log_sub hu hfirst, hch.mono_s fun e he => log_sub hu he⟩
  rcases c with ⟨y, r⟩
  cases y with
  | vote => trivial
  | vouch V => exact hW hs
  | shares V d => exact ⟨hW hs.1, hs.2.elim fun v hv => ⟨v, log_sub hu hv⟩⟩

/-- One process of a party is in a batch. -/
theorem member_of {ν} {ρ : Record κ} (hS : Sane ν ρ) {s : State κ} (hi : Inv ν s) (hu : Under ρ s) {x : Proc κ} (hx : x ∈ s.procs)
    {sid M} (hb : x.batch = some (sid, M)) : ∃ m, s.member sid x.party = some (x, m) := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  have hfind : (s.member sid x.party).isSome := by
    unfold State.member
    rw [List.find?_isSome]
    exact ⟨(x, n), List.mem_zipIdx_iff_getElem?.2 (by simpa using hn), by simp [hb]⟩
  obtain ⟨⟨y, m⟩, hy⟩ := Option.isSome_iff_exists.1 hfind
  obtain ⟨hy1, hy2, hy3⟩ := member_idx hy
  obtain ⟨M', hM'⟩ : ∃ M', y.batch = some (sid, M') := by
    cases e : y.batch with
    | none => simp [e] at hy3
    | some b => exact ⟨b.2, by simp [e] at hy3; rw [← hy3]⟩
  have hMM := hellos_eq hu hi hS.2.2.1 hx (List.mem_of_getElem? hy1) hb hM'
  subst hMM
  have h1 := hi.listed x hx (sid, M) hb
  have h2 := hi.listed y (List.mem_of_getElem? hy1) (sid, M) hM'
  rw [hy2] at h2
  have hh : x.hello = y.hello := Option.some.inj (h1.symm.trans h2)
  obtain ⟨-, ⟨hn1, e1⟩, -⟩ := hi.honest n x hn
  obtain ⟨-, ⟨hm1, e2⟩, -⟩ := hi.honest m y hy1
  have : n = m := by
    have := hS.1 (e1.symm.trans ((congrArg Prod.fst hh).trans e2))
    simpa using this
  subst this
  rw [hn] at hy1; cases hy1
  exact ⟨n, hy⟩

/-- A claim of batch `sid` in `Gyre.Engine` is a claim of the party's process there. -/
theorem said_iff (hp : p.Ok) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) {ω : Coins p} {s : State κ}
    {s' : Engine.State p} (hr : Rel ρ ω s s') (hu : Under ρ s) (hi : Inv ν s) {sid : κ.Digest}
    (hsid : ∃ job M obj key, .datum (.list job M obj key) sid ∈ ρ.log) {y : Claim κ} (hy : ClaimOk ρ sid y) (i : Party p) :
    (i, sid' ρ sid, claim' ρ y) ∈ s'.said ↔ ∃ x ∈ s.member sid i, y ∈ x.1.said.map (·.1) := by
  rw [hr.said]
  constructor
  · rintro ⟨x, hx, rfl, b, hb, e, c, hc, e'⟩
    obtain ⟨obj, hl, -⟩ := hi.joined x hx b.1 b.2 hb
    obtain ⟨j, M, o, k, hl'⟩ := hsid
    have hsb : b.1 = sid := hf.sid_inj _ _ _ _ _ _ _ _ _ _ (log_sub hu hl) hl' e.symm
    have hc' := claimOk_of_said hi hu hx (sid := b.1) (M := b.2) hb hc
    rw [hsb] at hc'
    have := claim_inj hp hS hf hy hc' e'
    subst this
    obtain ⟨m, hm⟩ := member_of hS hi hu hx (sid := b.1) (M := b.2) hb
    rw [hsb] at hm
    exact ⟨(x, m), hm, List.mem_map.2 ⟨c, hc, rfl⟩⟩
  · rintro ⟨⟨x, m⟩, hm, hy'⟩
    obtain ⟨hm1, rfl, hm3⟩ := member_idx hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy'
    obtain ⟨b, hb⟩ : ∃ b, x.batch = some b := by
      cases e : x.batch with
      | none => simp [e] at hm3
      | some b => exact ⟨b, rfl⟩
    have : b.1 = sid := by simpa [hb] using hm3
    exact ⟨x, List.mem_of_getElem? hm1, rfl, b, hb, by rw [this], c, hc, rfl⟩

/-- Counts of valid claims agree. -/
theorem count_eq (hp : p.Ok) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) {ω : Coins p} {s : State κ}
    {s' : Engine.State p} (hr : Rel ρ ω s s') (hu : Under ρ s) (hi : Inv ν s) {job M obj key sid}
    (hl : .datum (.list job M obj key) sid ∈ ρ.log) {y : Claim κ} (hy : ClaimOk ρ sid y) :
    s'.count (sid' ρ sid) (claim' ρ y) = #{i | s.valid sid M y i} := by
  have key : ∀ i, s'.valid (sid' ρ sid) (claim' ρ y) i ↔ s.valid sid M y i := by
    intro i
    unfold Engine.State.valid State.valid
    rw [said_iff hp hS hf hr hu hi ⟨_, _, _, _, hl⟩ hy i]
    have hm := (hf.members_eq _ _ _ _ _ hl i).1
    rw [sid'_eq hf hl]
    simp only at hm ⊢
    rw [hm]
  unfold Engine.State.count
  exact congrArg Finset.card (Finset.filter_congr fun i _ => key i)

theorem member_blank_s (s : State κ) (sid : κ.Digest) (i : Party p) :
    s.blank.member sid i = (s.member sid i).map fun y => (y.1.blank, y.2) := by
  unfold State.member
  simp only [blank_procs_s, List.zipIdx_map, List.find?_map]
  rfl
theorem valid_blank (s : State κ) (sid : κ.Digest) (M : Hellos κ) (y : Claim κ) (i : Party p) :
    s.blank.valid sid M y i ↔ s.valid sid M y i := by
  unfold State.valid; rw [member_blank_s]; cases s.member sid i <;> simp
end Gyre.Late
