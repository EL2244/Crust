import MoulinHelped.Fallback.Witness.Gathers
/-! The four rounds of a short phase beside the coordinator. -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Fast.Witness
open Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Packed.CoordinatorWitness.Run (walk_afterH)
variable {G : Setup} {g : Oracles} (t : Task G) (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (i : Party G) (S : Finset (Party G)) (held : OutputShares)

theorem short_phase (sig : ∀ j ∈ hon (t.among t.signers), j ∈ t.signers) (hH : ∀ y, g (.h y) = Chain.full) (mute : ∀ n, e < n → (A n).mute = ∅)
    {c : Party G → ℕ} (inj : Set.InjOn c (hon (t.among t.signers))) {R : Party G → OnlineRun G} {p : Party G → ReadyBatch} {ts : List ℕ} (msg : Bytes)
    (x₁ : Party G → Vals) (w₀ : World G) (s : State G) (z : PadsZero s) (met : s.attemptsSpent + G.n * ts.length ≤ G.maxAttempts)
    (hts : ts ≠ [] ∧ ts.Pairwise (· < ·)) (low : ∃ τ ∈ ts, τ < 32) (img : ∀ j ∈ hon (t.among t.signers), ∀ τ ∈ ts, (p j).image τ ≠ none)
    (runs : ∀ j ∈ hon (t.among t.signers), s.runs[c j]? = some (R j) ∧ (R j).party = j ∧ (R j).transcript.task = t ∧ (R j).result = some (some (p j)))
    (m : CoordRuns G) (m₁ m₂ m₃ m₄ : Party G → Vals) (r₁ r₂ r₃ : Broadcast G)
    (out : ∀ j ∉ hon (t.among t.signers), j ∉ G.corrupt → m₁ j = 0 ∧ m₂ j = 0 ∧ m₃ j = 0 ∧ m₄ j = 0) :
    let a (j) := shortRun (R j) ts msg; let d₂ (j) := (heardRun (a j) r₁).transcript; let d₃ (j) := (heardRun (heardRun (a j) r₁) r₂).transcript
    let d₄ (j) := (heardRun (heardRun (heardRun (a j) r₁) r₂) r₃).transcript
    let ch (j) := chOf (pickAt g t.row (p j).A (muOf g (p j) msg) (tildes (p j) ts r₁.sum)); let live (j) := ts.filter (ch j · ≠ none)
    let f₁ (j) := sentW (G := G) (p j).A ts ((p j).on ts); let f₂ (j) := sentGv t (p j).maskedKey (ch j) ts (live j) r₁.sum
    let f₃ (j) := sentAcc t j (ch j) (live j) r₂.sum; let f₄ (j) := sentShut t j (ch j) (live j) r₂.sum r₃.sum
    let y₃ (j) := formed (d₃ j) j (R j).own.2 (f₃ j) (Fallback.sharedPad t (A (e + 2)) j)
    r₁ = { sum := ∑ j ∈ t.signers, m₁ j + ((f₁ i).body held).sum } → r₂ = { sum := ∑ j ∈ t.signers, m₂ j + ((f₂ i).body held).sum } →
    r₃ = { sum := ∑ j ∈ t.signers, m₃ j + ((f₃ i).body held).sum } →
    (∀ j ∈ G.corrupt, (A (e + 1)).said j = .sent { sum := m₁ j } ∧ (A (e + 2)).said j = .sent { sum := m₂ j } ∧ (A (e + 3)).said j = .sent { sum := m₃ j } ∧
      (A (e + 4)).said j = .sent { sum := m₄ j }) →
    (∀ j ∈ hon (t.among t.signers), m₁ j = (f₁ j).shown (formed (a j).transcript j (R j).own.2 (f₁ j) (x₁ j)) ∧
      m₂ j = (f₂ j).shown (formed (d₂ j) j (R j).own.2 (f₂ j) (Fallback.sharedPad t (A (e + 1)) j)) ∧ m₃ j = (f₃ j).shown (y₃ j) ∧
      m₄ j = (f₄ j).shown (formed (d₄ j) j (R j).own.2 (f₄ j) (Fallback.sharedPad t (A (e + 3)) j)) ∧ ∀ k, ownAt t j (live j) k → (r₃.sum k).2 + (y₃ j k).2 = 0) →
    ∃ m' s', Goes g (listed xs A) (Fallback.seenFourRounds t i S held (fastSigning t i (p i) ts msg) {} (fun j => move (.online (.fastSign (c j) ts msg (x₁ j)))) true c)
      m ((e + 1 : ℕ), (w₀, s)) (none, [(m₁, r₁, ((f₁ i).body held).sum), (m₂, r₂, ((f₂ i).body held).sum), (m₃, r₃, ((f₃ i).body held).sum),
        (m₄, {}, ((f₄ i).body held).sum)]) m' ((e + 5 : ℕ), (w₀, s')) ∧ s'.reports = s.reports ∧
      s'.attemptsSpent ≤ s.attemptsSpent + G.n * ts.length ∧
      (∀ n < s.runs.length, (∀ j ∈ hon (t.among t.signers), n ≠ c j) → s'.runs[n]? = s.runs[n]?) ∧ ∀ j ∈ hon (t.among t.signers),
        s'.runs[c j]? = some { R j with result := some (some { p j with image := fun τ => if τ ∈ ts then none else (p j).image τ }) } ∧
        ∃ b ∈ s'.runs[More.slot (t.among t.signers) s.runs.length j]?, b.party = j ∧ b.transcript = d₄ j ∧ b.log.length = 4 := by
  intro a d₂ d₃ d₄ ch live f₁ f₂ f₃ f₄ y₃ h₁ h₂ h₃ hC hh
  set u := t.among t.signers
  have apart (j) (hj : j ∈ hon u) : ∀ l ∈ hon u, c j ≠ More.slot u s.runs.length l := fun l _ =>
    ((List.getElem?_eq_some_iff.1 (runs j hj).1).1.trans_le (Nat.le_add_right ..)).ne
  have early (n) (a : n < s.runs.length) : ∀ l ∈ hon u, n ≠ More.slot u s.runs.length l := fun l _ => (a.trans_le (Nat.le_add_right ..)).ne
  let a₁ (j) := sentRun (a j) (f₁ j) (formed (a j).transcript j (R j).own.2 (f₁ j) (x₁ j))
  let a₂ (j) := sentRun (heardRun (a₁ j) r₁) (f₂ j) (formed (d₂ j) j (R j).own.2 (f₂ j) (Fallback.sharedPad t (A (e + 1)) j))
  let a₃ (j) := sentRun (heardRun (a₂ j) r₂) (f₃ j) (y₃ j)
  obtain ⟨w₁, at₁, n₁, s₁, g₁, C₁, O₁, z₁, rp₁, mt₁, o₁, H₁⟩ := gather_short (g := g) u xs A e (mute _ (by omega)) inj ts msg x₁ w₀ s z (t' := t) sig met hts img runs {} m
  have e₁ : Heard u w₁ m₁ := heard_of (fun j u => (C₁ j u).trans (hC j u).1) (fun j u => by rw [(H₁ j u).1, (hh j u).1]) O₁ fun j a b => (out j a b).1
  obtain ⟨w₂, at₂, n₂, s₂, g₂, C₂, O₂, z₂, rp₂, mt₂, o₂, H₂⟩ := gather_onward (g := g) u xs A (e + 1) (mute _ (by omega)) (slot_inj u _) (c := fun j => (at₁ j).2)
    (fun j u => (H₁ j u).2.1) r₁ (Fallback.sharedPad t (A (e + 1))) w₀ s₁ z₁ (a := a₁) (fun j u => ⟨(runs j u).2.1, (H₁ j u).2.2.1⟩) (f := f₂)
    (k' := fun j r' _ => shortAcc t j (ch j) (live j) r'.sum) (fun j u s' h => onward_gv g s' _ _ h.1 t j (p j) ts _ h.2.1 r₁ _ hH low) { broadcast := r₁ } n₁
  have e₂ : Heard u w₂ m₂ := heard_of (fun j u => (C₂ j u).trans (hC j u).2.1) (fun j u => by rw [(H₂ j u).1, (hh j u).2.1]; rfl) O₂ fun j a b => (out j a b).2.1
  obtain ⟨w₃, at₃, n₃, s₃, g₃, C₃, O₃, z₃, rp₃, mt₃, o₃, H₃⟩ := gather_onward (g := g) u xs A (e + 2) (mute _ (by omega)) (slot_inj u _) (c := fun j => (at₁ j).2)
    (fun j u => (H₁ j u).2.1) r₂ (Fallback.sharedPad t (A (e + 2))) w₀ s₂ z₂ (a := a₂) (fun j u => ⟨(runs j u).2.1, (H₂ j u).2⟩) (f := f₃)
    (k' := fun j r' _ => shortShut t j (ch j) (live j) r₂.sum r'.sum) (fun j u s' h => onward_acc g s' _ _ h.1 t j _ _ h.2.1 r₂ _) { broadcast := r₂ } n₂
  have e₃ : Heard u w₃ m₃ := heard_of (fun j u => (C₃ j u).trans (hC j u).2.2.1) (fun j u => by rw [(H₃ j u).1, (hh j u).2.2.1]; rfl) O₃ fun j a b => (out j a b).2.2.1
  obtain ⟨w₄, at₄, n₄, s₄, g₄, C₄, O₄, -, rp₄, mt₄, o₄, H₄⟩ := gather_onward (g := g) u xs A (e + 3) (mute _ (by omega)) (slot_inj u _) (c := fun j => (at₁ j).2)
    (fun j u => (H₁ j u).2.1) r₃ (Fallback.sharedPad t (A (e + 3))) w₀ s₃ z₃ (a := a₃) (fun j u => ⟨(runs j u).2.1, (H₃ j u).2⟩) (f := f₄) (k' := fun _ _ _ => .fail)
    (fun j u s' h => onward_shut g s' _ _ h.1 t j _ _ _ h.2.1 r₃ _ fun k hk => by
      rw [h.last]; exact (hh j u).2.2.2.2 k hk) { broadcast := r₃ } n₃
  have e₄ : Heard u w₄ m₄ := heard_of (fun j u => (C₄ j u).trans (hC j u).2.2.2) (fun j u => by rw [(H₄ j u).1, (hh j u).2.2.2.1]; rfl) O₄ fun j a b => (out j a b).2.2.2
  refine ⟨n₄, s₄, ?_, rp₄.trans (rp₃.trans (rp₂.trans rp₁)), by omega, fun n a b => (o₄ _ (early n a)).trans ((o₃ _ (early n a)).trans ((o₂ _ (early n a)).trans (o₁ n a b))),
    fun j u => ⟨(o₄ _ (apart j u)).trans ((o₃ _ (apart j u)).trans ((o₂ _ (apart j u)).trans (H₁ j u).2.2.2)), _, (H₄ j u).2.1, (runs j u).2.1, rfl, rfl⟩⟩
  obtain ⟨τ, hτ, h32⟩ := low
  exact four_walk t i S held rfl rfl (List.ne_nil_of_mem (List.mem_filter.2 ⟨hτ, decide_eq_true (pickAt_some g hH t.row (p i).A _ (p i) ts _ hτ h32)⟩))
    h₁ h₂ h₃ g₁ e₁ g₂ e₂ g₃ e₃ g₄ e₄
end MoulinHelped.Witness.Beside
