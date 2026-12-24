import MoulinHelped.Proof.Fast.NameBrief
open Common Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof
namespace Fast.Name
variable {G : Setup} {t : Task G} {g : Oracles}

theorem shortGv_congr {i : Party G} {p p' : ReadyBatch} {ts : List ℕ} {mu : Bytes} {w : Vals} (A : p.A = p'.A) (e : p.maskedKey = p'.maskedKey)
    (ho : p.on ts = p'.on ts) : shortGv t i p ts mu w = shortGv t i p' ts mu w := by
  have : tildes p ts w = tildes p' ts w := by unfold tildes; rw [ho]
  rw [shortGv, shortGv, A, e, this]
theorem short_congr {i : Party G} {p p' : ReadyBatch} {ts : List ℕ} {m : Bytes} (k : p.key = p'.key) (A : p.A = p'.A) (e : p.maskedKey = p'.maskedKey)
    (ho : p.on ts = p'.on ts) : fastSigning t i p ts m = fastSigning t i p' ts m := by
  obtain ⟨k₁, A₁, d₁, m₁⟩ := p
  obtain ⟨k₂, A₂, d₂, m₂⟩ := p'
  obtain rfl : k₁ = k₂ := k
  obtain rfl : A₁ = A₂ := A
  rw [short_eq, short_eq, ho]
  simp only [shortGv_congr (p := ⟨k₁, A₁, d₁, m₁⟩) (p' := ⟨k₁, A₁, d₂, m₂⟩) rfl e ho]
theorem shortCovers : ShortCovers := fun _ _ _ _ _ _ _ h hts => short_congr h.1 h.2.1 h.2.2.1 (h.on hts)

theorem along_shut (i : Party G) (c : ℕ → Option Chal) (live : List ℕ) (x y : Vals) :
    Along t g (shortShut t i c live x y) fun j => shortShut t j c live x y :=
  ⟨fun _ _ _ => .fail, fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ _ h => by cases h⟩
theorem along_acc (i : Party G) (c : ℕ → Option Chal) (live : List ℕ) (x : Vals) :
    Along t g (shortAcc t i c live x) fun j => shortAcc t j c live x :=
  ⟨fun j r _ => shortShut t j c live x r.sum, fun _ _ => ⟨_, rfl⟩, fun r => along_shut i c live x r.sum⟩
theorem along_gv (i : Party G) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) (w : Vals) :
    Along t g (shortGv t i p ts mu w) fun j => shortGv t j p ts mu w := by
  unfold shortGv
  rw [Along]
  dsimp only
  split_ifs with h
  · refine ⟨fun j r _ => shortAcc t j _ _ r.sum, fun j _ => ?_, fun r => along_acc i _ _ r.sum⟩
    rw [PartySteps.run]
    dsimp only
    rw [if_pos h]
    exact ⟨_, rfl⟩
  · intro j _ f k e
    simp only [PartySteps.run, if_neg h] at e
    cases e
theorem alongShort : AlongShort := by
  intro G t g i p ts msg
  rw [short_eq]
  simp only [short_eq]
  rw [Along]
  exact ⟨fun j r _ => shortGv t j p ts _ r.sum, fun j _ => ⟨_, rfl⟩, fun r => along_gv i p ts _ r.sum⟩
end Fast.Name
end MoulinHelped
