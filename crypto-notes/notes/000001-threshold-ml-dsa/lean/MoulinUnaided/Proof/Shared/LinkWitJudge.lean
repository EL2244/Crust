import MoulinUnaided.Proof.Shared.LinkWitLift
import MoulinUnaided.Proof.Shared.RingEarlyTop
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredKey
open Moulin.Proof MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.Parts.Link.Wit
open Classical Finset MoulinUnaided.Join MoulinUnaided.Whole.Parts.Ring
open Moulin.Engine hiding Fq q
open Moulin.Proof.Late.Wit (E W Board inside Wrote)
open MoulinUnaided.Box (State Many)
open MoulinUnaided.Box.Wit (duet duet_ok)
variable {G : Box.Setup} {α : Type} {k : Kit G} {last : α → State G → Box.X Bool} {s : Crs (E G)}
  {g₀ : List (Option (ℕ × Piece × ℕ))} {dr : Pairwise.Drawn k.N} {z : (W G).K.σ} {X : Board (late k)} {y : Spot k last}

theorem agree_of (ok : G.Ok) (hr : Reached k last y) (hf : ¬ Flagged y.1) :
    ∀ x ∈ (Ring.inner y.1).stored, Ring.Agree y.1.2.1 y.1.2.2.2.2 x.2 := fun x hx => by
  obtain ⟨Good, view, Has, hB⟩ := stack_lawful k last ok
  obtain hl | ⟨hg, hi⟩ := (reached_gated ok hB hr).1
  · exact (hf hl).elim
  obtain ⟨u, hu, ht⟩ := hg.2.2.2.named x hx
  have e := congrArg (·[x.2.run]?) hg.2.2.2.same
  simp only [List.getElem?_map, show _ = some u from hu, Option.map_some, ht] at e
  obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 e.symm
  have := hi.records _ t h1
  rwa [Task.new, h2] at this
theorem stores_two {key key' : StoredShare} {κ A} (ok : G.Ok) (hr : Reached k last y) (B : Beside k last s g₀ (Late.Wit.pack 0 dr s z X) y.1)
    (h1 : X.v.lost = false) (h2 : ¬ X.b.Lost k.A (Late.stack (late k) Late.Wit.idle))
    (recs : ∀ x ∈ (Late.Wit.inside z).stored, x.2 = key ∨ x.2 = key') (reports : ∀ x ∈ (Late.Wit.inside z).reports, x.2 = key ∨ x.2 = key')
    (e1 : key'.rho = key.rho) (e2 : key'.T = key.T) (w : (Late.Wit.inside z).Whole A key κ) (w' : (Late.Wit.inside z).Whole A key' κ)
    (many : Many G key) (many' : Many G key') (fair : key'.run ∈ (Late.Wit.inside z).fair)
    (told : ∀ j ∈ G.on key'.home \ G.C, (j, key') ∈ (Late.Wit.inside z).reports) (hT : y.2 (expand key') = some A) : Stores y key' := by
  have nf : ¬ Flagged y.1 := fun h => (B.flagged.1 h).elim (fun h => by simp [Late.Wit.pack, h1] at h) h2
  obtain ⟨j, hj⟩ : (G.on key'.home \ G.C).Nonempty := card_pos.1 (lt_of_lt_of_le (lt_of_lt_of_le two_pos (ok.2 key'.home).2.1) many')
  refine ⟨nf, B.inner ▸ fair, many', fun i hi => B.inner ▸ ⟨w'.1 i hi, told i hi⟩, agree_of ok hr nf (j, key') (B.inner ▸ w'.1 j hj), _, hT,
    fun O e => B.inner ▸ Late.Wit.Carry.no_wins ok (rho := key'.rho) (T := key'.T) (κ := κ) fun x hx => ?_⟩
  rcases (List.mem_append.1 hx).elim (recs x) (reports x) with q | q <;> rw [q, e]
  exacts [⟨e1.symm, e2.symm, many, w⟩, ⟨rfl, rfl, many', w'⟩]
theorem stores_of {ρ₀ OK s₀ key κ} (ok : G.Ok) (hr : Reached k last y) (B : Beside k last s g₀ (Late.Wit.pack 0 dr s z X) y.1)
    (h1 : X.v.lost = false) (h2 : ¬ X.b.Lost k.A (Late.stack (late k) Late.Wit.idle)) (w : Wrote ρ₀ OK s₀ (Late.Wit.inside z) key κ)
    (e1 : s₀.stored = []) (e2 : s₀.reports = []) (fair : 0 ∈ s₀.fair) (many : Many G key)
    (hT : y.2 (expand key) = some (OK (.a key.rho))) : Stores y key := by
  have kept : s₀.fair = (Late.Wit.inside z).fair := by obtain ⟨_, _, _, _, e⟩ := w.same; rw [e]
  exact stores_two ok hr B h1 h2 (fun x hx => .inl ((w.recs x hx).resolve_left (by simp [e1])))
    (fun x hx => .inl ((w.reports x hx).resolve_left (by simp [e2]))) rfl rfl w.whole.1 w.whole.1 many many
    (w.place.1 ▸ kept ▸ fair) (fun j hj => w.whole.2 j (mem_sdiff.1 hj).1) hT
end MoulinUnaided.Whole.Parts.Link.Wit
