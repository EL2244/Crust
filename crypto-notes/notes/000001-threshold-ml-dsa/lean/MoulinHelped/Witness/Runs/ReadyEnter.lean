import MoulinHelped.Witness.Runs.PassRound
import MoulinHelped.Witness.Runs.ReadyBase
import MoulinHelped.Witness.Runs.ReadyInv
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem recs_path {xs : List (Move G)} {z z' : Play G} (h : Path Task.plan g z xs z') : ∀ x ∈ z.2.1.stored, x ∈ z'.2.1.stored :=
  recs_path' h

variable (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (S : Finset (Party G)) (key : KeyInfo) (K : Size)

def keepB (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (s : State G) (j : Party G) : OutputShares :=
  update (entryAt (.batch S key K) T δ r P n j (κ j)).out .key (MoulinMajority.cut (2944, 1280) ((s.share (.batch S key K) j).getD 0))

def enterAll (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (s₀ : State G) :
    List (Party G) → State G → State G
  | [], s => s
  | j :: l, s => enterAll P n κ s₀ l (enteredBatch S key K (entryAt (.batch S key K) T δ r P n j (κ j)) (keepB T δ r S key K P n κ s₀ j) s)

theorem batchTags_sup (t : Task G) (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Moulin.Fp)) (o : OutputShares) (j : Party G)
    (tags : List (Tag G)) : (∀ x ∈ tags, x ∈ batchTags t key D₀ told o j tags) ∧
      ∀ x ∈ batchTags t key D₀ told o j [], x ∈ batchTags t key D₀ told o j tags := by
  unfold batchTags; split
  · split_ifs
    · exact ⟨fun x hx => List.mem_cons_of_mem _ hx, fun x hx => by simp at hx; subst hx; exact List.mem_cons_self⟩
    · exact ⟨fun x hx => hx, fun x hx => by simp at hx⟩
  · exact ⟨fun x hx => hx, fun x hx => by simp at hx⟩

theorem entryAt_fields (t : Task G) (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (j : Party G) (κ : PrepResult G) :
    (entryAt t T δ r P n j κ).party = j ∧ (entryAt t T δ r P n j κ).revealed = κ.revealed := ⟨rfl, rfl⟩

theorem enterAll_facts (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (s₀ : State G) :
    ∀ (l : List (Party G)) (s : State G), s.stored = s₀.stored →
    (enterAll T δ r S key K P n κ s₀ l s).stored = s₀.stored ∧ (enterAll T δ r S key K P n κ s₀ l s).reports = s.reports ∧
    (enterAll T δ r S key K P n κ s₀ l s).runs = s.runs ++ l.map (fun j => batchRun0 (.batch S key K) key
      (entryAt (.batch S key K) T δ r P n j (κ j)).transcript (κ j).revealed (entryAt (.batch S key K) T δ r P n j (κ j)).runNo
      (keepB T δ r S key K P n κ s₀ j) j) ∧
    (∀ x ∈ s.tags, x ∈ (enterAll T δ r S key K P n κ s₀ l s).tags) ∧
    (∀ j ∈ l, ∀ x ∈ batchTags (.batch S key K) key (entryAt (.batch S key K) T δ r P n j (κ j)).transcript (κ j).revealed
      (keepB T δ r S key K P n κ s₀ j) j [], x ∈ (enterAll T δ r S key K P n κ s₀ l s).tags)
  | [], s, h => ⟨h, rfl, by simp [enterAll], fun _ h => h, fun _ h => by simp at h⟩
  | j :: l, s, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := enterAll_facts P n κ s₀ l (enteredBatch S key K (entryAt (.batch S key K) T δ r P n j (κ j))
      (keepB T δ r S key K P n κ s₀ j) s) h
    refine ⟨h1, h2, ?_, fun x hx => h4 x ?_, fun j' hj' x hx => ?_⟩
    · simp only [enterAll]; rw [h3]; simp [enteredBatch, entryAt_fields]
    · exact (batchTags_sup (.batch S key K) key _ (entryAt (.batch S key K) T δ r P n j (κ j)).revealed _ _ s.tags).1 x hx
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · apply h4
        simp only [enteredBatch, entryAt_fields]
        exact (batchTags_sup (.batch S key K) key _ (κ j').revealed _ _ s.tags).2 x hx
      · exact h5 j' hj' x hx

theorem enters_batch (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (s₀ : State G)
    (hS : ∀ j, (entryAt (.batch S key K) T δ r P n j (κ j)).transcript.task = .batch S key K) :
    ∀ (l : List (Party G)) (s : State G), s.stored = s₀.stored →
    Enters g (.batch S key K) T δ r P n κ l s (enterAll T δ r S key K P n κ s₀ l s)
  | [], s, _ => rfl
  | j :: l, s, h => by
    obtain ⟨said, hy⟩ := enter_batch g (entryAt (.batch S key K) T δ r P n j (κ j)) S key K (hS j) s
    have hsh : s.share (.batch S key K) (entryAt (.batch S key K) T δ r P n j (κ j)).party = s₀.share (.batch S key K) j := by
      simp only [State.share, h, (entryAt_fields T δ r _ P n j (κ j)).1]
    rw [hsh] at hy
    exact ⟨_, hy, enters_batch P n κ s₀ hS l _ h⟩
end MoulinHelped.Witness
