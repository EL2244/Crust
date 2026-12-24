import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsEval
/-! # Transcripts of a party beside those of the game -/
open Common.Threshold
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
variable {G : Setup} {V : Type}
abbrev Root (G : Setup) := Party G → ℕ ⊕ ℕ
def up (root : Root G) (d : Transcript G) : Transcript G := ⟨d.task, d.past.dropLast ++ [{ nonces := root }]⟩
def Rooted (l : List (Broadcast G)) : Prop := ∃ p, l = p ++ [({} : Broadcast G)]
variable {root : Root G} {d : Transcript G} {r : Broadcast G}
theorem Rooted.cons {l : List (Broadcast G)} (h : Rooted l) : Rooted (r :: l) := let ⟨p, e⟩ := h; ⟨r :: p, by rw [e]; rfl⟩
theorem up_after (h : Rooted d.past) : up root d.afterCommit = (up root d).afterCommit ∧ Rooted d.afterCommit.past ∧
    (up root d.afterCommit).reply 4 = d.afterCommit.reply 4 := by
  obtain ⟨t, past⟩ := d
  obtain ⟨p, rfl⟩ : ∃ p, past = p ++ [({} : Broadcast G)] := h
  have (t : Task G) (q : List (Broadcast G)) : (up root ⟨t, q ++ [({} : Broadcast G)]⟩).reply 4 = (⟨t, q ++ [({} : Broadcast G)]⟩ : Transcript G).reply 4 := by
    simp [up, Transcript.reply]
  by_cases k : t.slots = 0
  · simp only [Transcript.afterCommit, up, if_pos k]; exact ⟨(if_pos k).symm, ⟨p, rfl⟩, this t p⟩
  have e (x : Broadcast G) : (⟨t, p ++ [x]⟩ : Transcript G).afterCommit =
      ⟨t.afterCommit, (p.reverse.take 2 ++ p.reverse.getD 5 {} :: p.reverse.drop 4).reverse ++ [x]⟩ := by
    simp [Transcript.afterCommit, k, Transcript.reply]
  rw [e]
  exact ⟨by simp only [up, List.dropLast_concat, e], ⟨_, rfl⟩, this ..⟩
def ownWith [Bad] (T : Table G) (a : PrepRun G) : PartyState G :=
  ⟨fun j => (a.own.1.named j).getD (if j ∈ G.corrupt then 0 else (T a.party j, T j a.party)), a.own.1.received, a.own.2⟩
theorem own_eq [Bad] {w : World G} {a : PrepRun G} {I T} (e : a.transcript.sid = some I) (h : w.tables.lookup I = some T) :
    w.own a = ownWith T a := by simp only [World.own, e, Option.bind_some, h, Option.getD_some]; rfl
def freshRun (j : Party G) (t : Task G) : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩
end MoulinMajority.Adaptive.Sessions
