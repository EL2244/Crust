import MoulinMajority.Sealed.Identify.Proof.SureBase
import MoulinMajority.Proof.Blame.Early
/-! # Facts on the steps of a batch up to the commit point -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common
open MoulinMajority.Packed
open Shared.Games Moulin.Proof
variable {G : Setup} {β : Type} {t : Task G} {i j : Party G} {l : List (Broadcast G)}
  {s s' : Outgoing G (PartyState G)} {k k' : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}

theorem along_after {O Q : Type} {R : Q → Type} {P : ℕ → Outgoing G O → Prop} {E : ℕ → β → Prop} {p : PartySteps G O Q R β} {n γ s k}
    (h : Along P E n p) (e : p.after γ = .send s k) : P (n + γ.length) s ∧ ∀ r x, Along P E (n + γ.length + 1) (k r x) := by
  induction γ generalizing p n with
  | nil => rw [PartySteps.after_nil] at e; subst e; exact h
  | cons g γ ih =>
    obtain ⟨s₀, k₀, rfl⟩ := PartySteps.eq_fly_of_after g e
    have := ih (h.2 g.1 g.2) e
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm n γ.length 1]
theorem each_after {O Q : Type} {R : Q → Type} {P : Message G → Prop} {p : PartySteps G O Q R β} {γ s k} (h : Sealed.Each P p) (e : p.after γ = .send s k) (o) :
    P (s.body o) := by
  induction γ generalizing p with
  | nil => rw [PartySteps.after_nil] at e; subst e; exact h.1 o
  | cons g γ ih => obtain ⟨s₀, k₀, rfl⟩ := PartySteps.eq_fly_of_after g e; exact ih (h.2 g.1 g.2) e
theorem batched : t.Batch → t matches .batch .. := fun hb => by obtain ⟨-, S, key, K, rfl⟩ := hb; rfl
theorem length_heard (l : List (Broadcast G)) : (heardOf l).length = l.length := by simp [heardOf]
/-- All parties send, or none does. -/
theorem follows (hG : G.Ok) (hb : t.Batch) (e : (t.plan.party t i).after (heardOf l) = .send s k) (j : Party G) :
    ∃ s' k', (t.plan.party t j).after (heardOf l) = .send s' k' := by
  by_cases hk : t.slots = 0
  · obtain ⟨σ, hσ, -⟩ := (member_fly hk).1 ⟨k, e⟩
    obtain ⟨k', e'⟩ := (member_fly (i := j) hk).2 ⟨σ, hσ, rfl⟩
    exact ⟨_, k', e'⟩
  · have ok : Ok t := ⟨hG, hb.1, hk⟩
    obtain ⟨lt, go, -⟩ := Call.stage_fly stages ok e
    rcases Call.stage_cases stages ok t.plan j l with ⟨-, -, k', c⟩ | ⟨b, -⟩ | ⟨b, -⟩
    · exact ⟨_, k', c⟩
    · omega
    · exact (b (by rw [min_eq_left (by omega)]; exact go)).elim
/-- A party from which j awaits a tag sends one, and each message has one entry for all. -/
theorem echo_mine (hG : G.Ok) (hb : t.Batch) (e : (t.plan.party t j).after (heardOf l) = .send s k) (e' : (t.plan.party t i).after (heardOf l) = .send s' k')
    (hj : j ∈ t.parties) (u : i ∈ s.echo) : i ∈ s'.echo := by
  by_cases hk : t.slots = 0
  · obtain ⟨σ, hσ, rfl⟩ := (member_fly hk).1 ⟨k, e⟩
    obtain ⟨σ', hσ', rfl⟩ := (member_fly hk).1 ⟨k', e'⟩
    cases hσ.symm.trans hσ'
    rwa [(MoulinMajority.sentAt_echo (i := i) j _ σ).1]
  · have ok : Ok t := ⟨hG, hb.1, hk⟩
    obtain ⟨-, -, rfl⟩ := Call.stage_fly stages ok e
    obtain ⟨-, -, rfl⟩ := Call.stage_fly stages ok e'
    have sub := Name.sentAt_echo_old (t := t) (Call.replyOf l) hj (l.length + 1) u
    rw [Packed.sentAt_echo] at u ⊢
    split_ifs at u ⊢
    · unfold echo; split_ifs <;> simp [sub]
    · cases u
theorem echo_signer (hG : G.Ok) (hb : t.Batch) (e : (t.plan.party t j).after (heardOf l) = .send s k) (hj : j ∈ t.parties) (u : i ∈ s.echo.erase j) : j ∈ t.signers := by
  by_cases hk : t.slots = 0
  · rwa [signers_plain hk]
  obtain ⟨-, -, rfl⟩ := Call.stage_fly stages ⟨hG, hb.1, hk⟩ e
  by_contra n
  rw [Packed.sentAt_echo] at u
  split_ifs at u
  · simp [echo, n] at u
  · simp at u
theorem entry_same (hG : G.Ok) (hb : t.Batch) (e : (t.plan.party t j).after (heardOf l) = .send s k) (o) (a : Party G) : (s.body o).entry a = (s.body o).entry j := by
  by_cases hk : t.slots = 0
  · obtain ⟨σ, -, rfl⟩ := (member_fly hk).1 ⟨k, e⟩; exact MoulinMajority.sentAt_entry ..
  · obtain ⟨-, -, rfl⟩ := Call.stage_fly stages ⟨hG, hb.1, hk⟩ e; exact Name.sentAt_entry ..
theorem shape (hb : t.Batch) (hj : j ∈ t.parties) {γ} (e : (t.plan.party t j).after γ = .send s k) :
    s.echo ⊆ t.parties ∧ s.spread = false ∧ (γ.length ≤ 1 → s.echo = ∅) ∧ γ.length ≤ lock t ∧ (s.step matches .commit ↔ γ.length = lock t) ∧ Dry t j s.body := by
  have a := (along_after (along_party (batched hb) hj) e).1
  have b := (along_after (along_lock (batched hb) hb.1 hj) e).1
  have c := (along_after (along_dry (i := j) (batched hb) 0) e).1
  rw [zero_add] at a b
  exact ⟨a.1, a.2.2.1, fun u => (a.2.1 u).1, b.1, b.2, c⟩
theorem done_length (hb : t.Batch) (hj : j ∈ t.parties) {γ κ} {g : Got G} (e : (t.plan.party t j).after γ = .send s k) (e' : k g.1 g.2 = .done κ) : γ.length = lock t := by
  have b := (along_after (along_lock (batched hb) hb.1 hj) e).2 g.1 g.2
  rw [e'] at b
  have : 0 + γ.length + 1 = lock t + 1 := b
  omega
/-- A signer passes the reply to the echo committed. -/
theorem lock_done (hG : G.Ok) (hb : t.Batch) (hi : i ∈ t.signers) (e : (t.plan.party t i).after (heardOf l) = .send s k) (len : l.length = lock t) (r : Broadcast G) :
    ∃ κ, k r r.list = .done κ := by
  by_cases hk : t.slots = 0
  · have c := (shape hb (signers_sub hi) e).2.2.2.2.1.2 (by rw [length_heard, len])
    obtain ⟨σ, hσ, rfl⟩ := (member_fly hk).1 ⟨k, e⟩
    cases σ with
    | lock echo κ => exact ⟨κ, member_lock hk hσ e r _⟩
    | _ => cases c
  · exact ⟨_, Call.lock_done stages ⟨hG, hb.1, hk⟩ e (by rw [len, lock, if_neg hk]) hi r⟩
/-- A message reads the streams, the dithers from round 3 on, and the private parts of the replies before it. -/
theorem sight (hG : G.Ok) (hb : t.Batch) (e : (t.plan.party t j).after (heardOf l) = .send s k) (n1 : 1 ≤ l.length) {o o' : PartyState G}
    (hk : o.streams = o'.streams) (h2 : 2 ≤ l.length → o.dither = o'.dither ∧ (t.slots = 0 → o.received = o'.received))
    (h3 : t.slots ≠ 0 → ∀ b x, x < place t b (l.length + 1) → o.received b j x = o'.received b j x) : s.body o = s.body o' := by
  by_cases h0 : t.slots = 0
  swap
  · obtain ⟨-, go, rfl⟩ := Call.stage_fly stages ⟨hG, hb.1, h0⟩ e
    exact causal G t ⟨hG, hb.1, h0⟩ _ _ _ _ _ go hk (fun h => (h2 (by omega)).1) (h3 h0)
  obtain ⟨σ, h1, rfl⟩ := (member_fly h0).1 ⟨k, e⟩
  match l, n1 with
  | [g], _ =>
    cases h1
    simp only [Plan.sentAt]
    congr 1; funext b a; simp only [Plan.entry, PartyState.curve, hk]
  | _ :: _ :: _, _ =>
    have : o = o' := by
      cases o; cases o'; congr
      exacts [(h2 (by simp)).2 h0, (h2 (by simp)).1]
    rw [this]
/-- Round 4 holds the audited dithers of a rounding party. -/
theorem audit_seeds (hG : G.Ok) (hb : t.Batch) {r₁ r₂ r₃ : Broadcast G} (e : (t.plan.party t j).after (heardOf [r₁, r₂, r₃]) = .send s k) (hj : j ∈ t.rounders) {c}
    (hc : c ∈ r₃.audited) (o) : (s.body o).seeds c = some (o.dither c) := by
  by_cases h0 : t.slots = 0
  swap
  · obtain ⟨-, -, rfl⟩ := Call.stage_fly stages ⟨hG, hb.1, h0⟩ e
    show (if j ∈ t.rounders ∧ c ∈ r₃.audited then some (o.dither c) else none) = _
    rw [if_pos ⟨hj, hc⟩]
  obtain ⟨σ, h1, rfl⟩ := (member_fly h0).1 ⟨k, e⟩
  simp only [heardOf, List.map_cons, List.map_nil, Plan.stage, if_pos hb.new, Plan.engineStage] at h1
  split_ifs at h1
  have ex : ∃ d, Exact (fun _ => True) (t.plan.program (signsOf r₃.sum) (candidateOf t r₃)) (d + 1) := by
    obtain ⟨ok, S, key, ⟨K, k₀, w⟩, rfl⟩ := hb
    exact ⟨6, exact_batch _ _ _ ok.2.2.2.1 _⟩
  obtain ⟨d, ex⟩ := ex
  generalize t.plan.program (signsOf r₃.sum) (candidateOf t r₃) = p at h1 ex
  cases p with
  | done b => cases ex.1
  | fail => cases h1
  | step c' k₁ =>
    simp only [reach] at h1
    cases h1
    simp [Plan.sentAt, hb.tries, Plan.audit, hj, hc]
end MoulinMajority.Sealed.Identify.Sure
