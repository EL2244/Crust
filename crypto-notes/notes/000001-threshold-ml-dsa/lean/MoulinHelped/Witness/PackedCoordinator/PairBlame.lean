import Moulin.Proof.Signer.Engine.LinkWitWalk
import MoulinHelped.Witness.Packed.View
import MoulinHelped.Witness.Runs.LiarsHost
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinHelped MoulinHelped.Packed Shared.Games Moulin.Proof Common
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup} (t : Task G)

theorem sentAt_three_lists (γ : ℕ → Broadcast G) (i : Party G) : (sentAt t γ i 3).lists = false := by simp [sentAt]

theorem sentAt_three_echo (γ : ℕ → Broadcast G) {i : Party G} (hi : i ∈ t.holders) : (sentAt t γ i 3).echo = t.parties := by
  rw [sentAt_echo, if_pos (by omega)]; unfold echo; rw [if_pos hi]

theorem take_blame {a : PrepRun G} {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)} {γ : ℕ → Broadcast G}
    {bd : Message G} {tags : List (Tag G)} {apart : Party G → Prop} {r : Broadcast G} {p : Private G} {i8 : Party G}
    (hwait : a.wait = some k) (hlog : a.log.head? = some (sentAt t γ a.party 3, bd)) (hkeep : a.party ∈ t.holders)
    (hbad : p.spoiled = {i8}) (hi8 : i8 ∈ G.corrupt) (hi8o : i8 ∈ t.parties) (hi8a : i8 ≠ a.party)
    (htag : ∀ i ∈ t.parties \ G.corrupt, i ≠ a.party → ¬ apart i ∧ ∃ τ ∈ tags, τ.1 = i ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list i) :
    a.take tags apart r p = some (.inl (.complaint i8)) := by
  have hs : (sentAt t γ a.party 3).spread = false := Wit.sentAt_spread _ _ _
  have hf : ((t.parties.erase a.party).filter fun j => j ∈ p.spoiled ∨ j ∉ G.corrupt ∧
      (apart j ∨ ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j))) = {i8} := by
    ext i
    simp only [mem_filter, mem_erase, hbad, mem_singleton]
    constructor
    · rintro ⟨⟨hia, hio⟩, h | ⟨hiC, h⟩⟩
      · exact h
      · exfalso
        obtain ⟨hna, τ, hτ, h1, h2, h3⟩ := htag i (mem_sdiff.2 ⟨hio, hiC⟩) hia
        rcases h with h | h
        · exact hna h
        · exact h τ hτ ⟨h1, h2, h3⟩
    · rintro rfl; exact ⟨⟨hi8a, hi8o⟩, .inl rfl⟩
  unfold Run.take
  simp only [hwait, hlog, hs, sentAt_three_lists, sentAt_three_echo t γ hkeep, Bool.false_eq_true, false_and, if_false,
    Option.bind_some, Option.pure_def, Option.bind_eq_bind]
  rw [hf]
  simp only [min_singleton]
  rfl

theorem walk_reply_inl {g : Oracles} {w : World G} {s : State G} {c : ℕ} {r : Broadcast G} {p : Private G}
    {a : PrepRun G} {said : Response G} (hc : w.runs[c]? = some a)
    (ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inl said)) (hn : a.transcript.past.length ≠ 0) :
    Walk g (host (Witness.μR (G := G)) (.reply c r p) (w, s)) (said, ({ w with runs := w.runs.set c { a with wait := none } }, s)) := by
  simp only [host, answer, hc, ht, hn, false_and, if_false]
  exact .ret _
end MoulinHelped.Packed.CoordinatorWitness.Pair
