import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.MoreJudgeFly
import MoulinHelped.Witness.Runs.ReadyAll
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {B : Cheaters G} (t : Task G)

theorem late_fly {β : Type} (i : Party G) {S : Finset (Party G)} {s : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G β}
    {v : View G} {x : Party G → Coordinator G (Response G)} {new opens : Bool} {c : Party G → ℕ} {due : Option Vals} {m m₁ m₂ : CoordRuns G}
    {σ σ₁ σ₂ : B.σ × GameState G} {a : CorruptReply G} {w : Party G → Response G} {at' : Party G → ℕ × ℕ} {y : Finding G ⊕ Option β × (Party G → ℕ)}
    (hg : More.Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) (hw : ∀ j ∈ t.parties, ∃ b, w j = .sent b)
    (hdue : ∀ j ∈ t.sortedParties, ∀ d ∈ due, (if s.spread ∨ s.echo = ∅ then (w j).body.toCoordinator else (w j).body.entry j) = codeword t.f d (G.point j))
    {f : ℕ → Vals} (hf : (if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f (fun j => if s.spread ∨ s.echo = ∅ then (w j).body.toCoordinator
      else (w j).body.entry j) else some 0) = some f) (he : s.echo ≠ ∅)
    (next : More.Goes g B (coordAfterCommit t i S (k (formReply t s.spread a (fun j => (w j).body) {}).broadcast (if s.spread then
        ((formReply t s.spread a (fun j => (w j).body) {}).priv i).received false else (formReply t s.spread a (fun j => (w j).body) {}).broadcast.list))
      (formReply t s.spread a (fun j => (w j).body) {})
      (fun j => move (.online (.next ((if new then fun j => (at' j).2 else c) j) (formReply t s.spread a (fun j => (w j).body) {}).broadcast
        ((formReply t s.spread a (fun j => (w j).body) {}).priv j)))) false false (if new then fun j => (at' j).2 else c)
      (if s.spread then f 0 else none)) m₁ σ₁ y m₂ σ₂) :
    More.Goes g B (coordAfterCommit t i S (.send s k) v x new opens c due) m σ y m₂ σ₂ := by
  rw [coordAfterCommit]
  refine hg.bind ?_
  dsimp only
  refine Goes.neg (taken_sent t hw _ (fun _ => rfl) S) ?_
  have hn : (t.sortedParties.filter fun j => ∃ d ∈ due, (if s.spread ∨ s.echo = ∅ then (w j).body.toCoordinator else (w j).body.entry j) ≠
      codeword t.f d (G.point j)) = [] :=
    List.filter_eq_nil_iff.2 fun j hj => by simpa using fun d hd => hdue j hj d hd
  simp only [hn, ne_eq, not_true_eq_false, if_false]
  rw [hf]
  simp only [he, if_false]
  exact next

theorem late_ask {β : Type} (i : Party G) {S : Finset (Party G)} (rho : Shared.Gauss.Key) {k : Mat → PostCommit G β}
    {v : View G} {x : Party G → Coordinator G (Response G)} {new opens : Bool} {c : Party G → ℕ} {due : Option Vals} {m m₂ : CoordRuns G}
    {σ σ₂ : B.σ × GameState G} {y : Finding G ⊕ Option β × (Party G → ℕ)}
    (next : More.Goes g B (coordAfterCommit t i S (k (g (Ora.a rho))) v x new opens c due) m σ y m₂ σ₂) :
    More.Goes g B (coordAfterCommit t i S (.ask (.matrix rho) k) v x new opens c due) m σ y m₂ σ₂ := by
  rw [coordAfterCommit]
  exact ((More.Goes.ora _ _ _).bind (More.Goes.pure _ _ _)).bind next

theorem late_done {β : Type} (i : Party G) {S : Finset (Party G)} (b : β) {v : View G} {x : Party G → Coordinator G (Response G)}
    {new opens : Bool} {c : Party G → ℕ} {due : Option Vals} {m m₁ : CoordRuns G} {σ σ₁ : B.σ × GameState G} {a : CorruptReply G}
    {w : Party G → Response G} {at' : Party G → ℕ × ℕ} (hg : More.Goes g B (gather t v false x) m σ (a, w, at') m₁ σ₁)
    (hw : ∀ j ∈ t.parties, ∀ i', w j ≠ .complaint i') (hh : ∀ j ∈ t.parties \ t.signers, ∃ b, w j = .sent b) :
    More.Goes g B (coordAfterCommit t i S (.done b) v x new opens c due) m σ (.inr (b, c)) m₁ σ₁ := by
  rw [coordAfterCommit]
  refine hg.bind ?_
  dsimp only
  have hp : (sortMessages t w (fun _ => True) S).disputes = [] := by
    refine List.filterMap_eq_nil_iff.2 fun j hj => ?_
    have hj' : j ∈ t.parties := (mem_sort _).1 hj
    cases hwj : w j with
    | complaint i' => exact absurd hwj (hw j hj' i')
    | _ => rfl
  have hin : ∀ j ∈ (t.among (t.parties \ t.signers)).sortedParties, ∃ b, w j = .sent b := fun j hj => by
    refine hh j ?_
    rcases t with ρ | ⟨S', key', K'⟩ | ⟨S', key', ρ'⟩ <;> simp [Task.sortedParties, Task.among, Task.signers, Task.parties] at hj ⊢ <;> simpa using hj
  rw [if_neg]
  · exact More.Goes.pure _ _ _
  · intro hsome
    simp only [if_true, Finding.Nonempty, hp] at hsome
    rcases hsome with h | h | h | h
    · exact h (List.filter_eq_nil_iff.2 fun j hj => by obtain ⟨b', hb'⟩ := hin j hj; simp [hb'])
    · exact h rfl
    · exact h (List.filter_eq_nil_iff.2 fun j hj => by obtain ⟨b', hb'⟩ := hin j hj; simp [hb'])
    · simp [sortMessages] at h

end MoulinHelped.Packed.CoordinatorWitness.Run
