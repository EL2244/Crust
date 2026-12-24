import Ml87.Nilas.Statement.Sent
import Ml87.Nilas.Proof.SentNotes
import Ml87.Nilas.Witness.Vouches
import Ml87.Nilas.Witness.Host
-- A copy of `Nilas.Witness.Sent` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Witnesses for the wins at Answer, at an end with a finished run -/
noncomputable section
namespace Nilas.Sent.Witness
open Common ShortLived ShortLived.Witness Nilas.Witness Classical Function

variable (P : Params) (O : (x : Point Unit P.b) → x.Ans) (a : Rho × Mat)
/-- The notes after a list of moves with their replies. -/
def notesOf (l : List (Σ x : Move P lax, x.Reply × State P lax)) : Notes :=
  l.foldl (fun N e => note (.inl e.1) e.2.1 N) ⟨fun _ => [], []⟩
/-- **Witness: a played run.** Under any fixed hash functions, the Offers, Opens, Finishes and Commits of two parties and one Reveal
pass through the game's host. Then run 0 has finished on a vouch and its party has one approval in Nilas's own count, while
the clause on responses holds for one signature. After both Reveals and run 0's Answer the notes hold that one response. -/
def Played : Prop := ∀ (P : Params) (O : Oracles Unit P.b) (a : Rho × Mat), P.T = 2 → 0 < P.cap → 3602 ≤ P.B →
  ∃ (l : List (Σ x : Move P lax, x.Reply × State P lax)) (g : State P lax) (p : ℕ) (v : Vouch),
    Runs P O a (startTwo P) l ∧ (∀ e ∈ l, Move.Passed e.1 e.2.1) ∧ (l.take 11).map (·.1.kind) = [1, 1, 2, 2, 4, 4, 3, 3, 5, 5, 6] ∧
    l[8]?.map (·.2.2) = some g ∧ Late.FinishedOn a g p v 0 ∧ 1 ≤ g.approvals p v (formatted [] []) ∧
    Few a ((g, []), notesOf P (l.take 9)) p v (formatted [] []) 1 ∧ (notesOf P (l.take 11)).sent = [(0, formatted [] [])]
theorem played : Played := fun P O a hT hc hB => by
  obtain ⟨l, S, ds, salt, sum, terms, ops, salt', ds', sum', ops', r, g, runs, pass, shape, -⟩ := hostRun P O a hT hc hB
  rcases l with _ | ⟨⟨x1, y1⟩, _ | ⟨⟨x2, y2⟩, _ | ⟨⟨x3, y3⟩, _ | ⟨⟨x4, y4⟩, _ | ⟨⟨x5, y5⟩, _ | ⟨⟨x6, y6⟩, _ | ⟨⟨x7, y7⟩,
    _ | ⟨⟨x8, y8⟩, _ | ⟨⟨x9, y9⟩, _ | ⟨⟨x10, y10⟩, _ | ⟨⟨x11, y11⟩, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at shape
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := shape
  have ok9 : y9.1.isOk = true := pass ⟨_, y9⟩ (by simp)
  have ok10 : y10.1.isOk = true := pass ⟨_, y10⟩ (by simp)
  have ok11 : y11.1.isOk = true := pass ⟨_, y11⟩ (by simp)
  rcases reveal_effect (P := P) (I := lax) (γ := O) (a := a) (K := keys2) y8.2 0 0 salt' ds' sum' [] [] y9
      (by exact runs.2.2.2.2.2.2.2.2.1) with
    ⟨no, -⟩ | ⟨-, q, q', v, -, e, lg, hv, hp, -⟩
  · exact nomatch no.symm.trans ok9
  have fin : Late.FinishedOn a y9.2 q.p v 0 := ⟨q', by rw [e]; exact update_self .., hp, hv⟩
  refine ⟨_, y9.2, q.p, v, runs, pass, rfl, rfl, fin, by simp [State.approvals, lg], fun _ => ⟨0, List.not_mem_nil, fin, ?_⟩, ?_⟩
  · simp [notesOf, note, ok9]
  · simp [notesOf, note, ok9, ok10, ok11]
end Nilas.Sent.Witness
