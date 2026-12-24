import MoulinHelped.Proof.Blame.LateDoor
import MoulinHelped.Proof.CallLateMoves
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.CallWire
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.ByteBlame MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Fix'} {s : State G} {z z' : GameState G} {j : Party G} {t : Task G} {o : OutputShares} {e : ℕ} {y : Response G}

theorem noDraw_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) : ∀ s : State G, NoDraw (State.fastSettle bared c x p s) := by
  induction p with
  | ask z k ih =>
    intro s; rw [State.fastSettle]
    cases s.runs[c]? with
    | none => exact noDraw_pure _
    | some a => exact noDraw_bind (noDraw_serve' a z) fun y => ih _ _
  | send f k _ =>
    intro s; rw [State.fastSettle]
    cases s.runs[c]? with
    | none => exact noDraw_pure _
    | some a => exact noDraw_map _ (by simp only [bared, State.bare]; exact noDraw_pure _)
  | done _ => exact fun _ => noDraw_pure _
  | fail => exact fun _ => noDraw_pure _
theorem brief_at {c : ℕ} {a : OnlineRun G} (x : Vals) (p : PostCommit G Unit) : ∀ s : State G, s.runs[c]? = some a →
    let r := eval (Road.oras g) (State.fastSettle bared c x p s)
    (r.2.runs.length = s.runs.length ∧ ∀ e ≠ c, r.2.runs[e]? = s.runs[e]?) ∧
    (∃ a', r.2.runs[c]? = some a' ∧ a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ a'.result = a.result) ∧
    match p.run (Road.oras g) with
    | .send f k => (∃ v, r.1 = .sent { sum := v } ∧ ∃ a', r.2.runs[c]? = some a' ∧ a'.log.head? = some (f, { sum := v })) ∧
        r.2.fast.waits.lookup c = some k
    | _ => r.1 = .quiet := by
  induction p with
  | done b => exact fun s h => ⟨⟨rfl, fun _ _ => rfl⟩, ⟨a, h, rfl, rfl, rfl, rfl⟩, rfl⟩
  | fail => exact fun s h => ⟨⟨rfl, fun _ _ => rfl⟩, ⟨a, h, rfl, rfl, rfl, rfl⟩, rfl⟩
  | send f k _ =>
    intro s h
    have lt := (List.getElem?_eq_some_iff.1 h).1
    simp only [State.fastSettle, h, Option.elim, bared, State.bare]
    split_ifs
    all_goals
      refine ⟨⟨List.length_set .., fun e n => List.getElem?_set_ne (Ne.symm n)⟩, ⟨_, List.getElem?_set_self lt, rfl, rfl, rfl, rfl⟩,
        ⟨_, rfl, _, List.getElem?_set_self lt, rfl⟩, ?_⟩
      simp
  | ask z k ih =>
    intro s h
    simp only [State.fastSettle, h, Option.elim]
    rw [eval_bind, show (bared : Hooks G X).lift (s.serve a z) = s.serve a z from rfl, eval_serve]
    obtain ⟨e1, -⟩ := served_spec (s := s) a z (z.at (Road.oras g))
    have := ih (z.at (Road.oras g)) (s.served a z (z.at (Road.oras g))) (e1 ▸ h)
    exact ⟨⟨this.1.1.trans (congrArg List.length e1), fun e n => (this.1.2 e n).trans (by rw [e1])⟩, this.2.1, this.2.2⟩
def ShortAt (j : Party G) (t : Task G) (e : ℕ) (p : PostCommit G Unit) (y : Response G) (s : State G) : Prop :=
  ∃ a, s.runs[e]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ match p with
  | .send f k => (∃ v, y = .sent { sum := v } ∧ a.log.head? = some (f, { sum := v })) ∧ s.fast.waits.lookup e = some k
  | _ => y = .quiet
theorem brief_moves {q : ReadyBatch} {ts : List ℕ} {msg : Bytes} {x : Vals} {b : Message G} (ha : Road.Lies j t o e (some q) z.2)
    (h : Keep.Moves g (.fastSign e ts msg x) z (.sent b) z') :
    Road.Lies j t o e (some (q.left ts)) z'.2 ∧ z'.1 = z.1 ∧
      ShortAt j t z.2.runs.length ((fastSigning t j q ts msg).run (Road.oras g)) (.sent b) z'.2 := by
  obtain ⟨w, s⟩ := z
  obtain ⟨a, ha, rfl, rfl, rfl, kept⟩ := ha
  unfold Keep.Moves at h
  rw [show (StepCall.fastSign e ts msg x).answer (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer bared (.fastSign e ts msg x) s from rfl,
    answer_brief, show s.runs[e]? = some a from ha] at h
  dsimp only at h
  have quiet {s' : State G} (u : (Response.sent b, z') ∈ (fixed (Road.oras g) ((fun r => (r.1, w, r.2)) <$> (pure (Response.quiet, s') :
      X (Response G × State G)))).support) : False := by
    rw [fixed_eval _ (noDraw_map _ (noDraw_pure _)), PMF.mem_support_pure_iff] at u
    cases (Prod.mk.inj u).1
  rcases kept with kept | kept <;> rw [kept] at h <;> dsimp only [Option.map] at h
  · exact (quiet h).elim
  split_ifs at h with hop
  swap
  · exact (quiet h).elim
  rw [fixed_eval _ (noDraw_map _ (noDraw_brief ..)), eval_map, PMF.mem_support_pure_iff] at h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨⟨-, other⟩, ⟨a', a1, a2, a3, -, -⟩, a5⟩ := brief_at (g := g) x (fastSigning a.transcript.task a.party q ts msg) _ (briefed_get s e a q ts msg)
  refine ⟨⟨a.left q ts, (other e lt.ne).trans ?_, rfl, rfl, rfl, .inr rfl⟩, rfl, a', a1, a2, by rw [a3]; rfl, ?_⟩
  · exact (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
  · revert a5; generalize (fastSigning a.transcript.task a.party q ts msg).run (Road.oras g) = p
    cases p <;> intro a5 <;> dsimp only [Road.oras] at a5 ⊢ <;> rw [← h1] at a5 <;>
      first | exact a5 | (obtain ⟨⟨v, hv, a'', h1', h2'⟩, hw⟩ := a5; cases a1.symm.trans h1'; exact ⟨⟨v, hv, h2'⟩, hw⟩)
theorem brief_none {ts : List ℕ} {msg : Bytes} {x : Vals} {b : Message G} (ha : Road.Lies j t o e none z.2)
    (h : Keep.Moves g (.fastSign e ts msg x) z (.sent b) z') : False := by
  obtain ⟨w, s⟩ := z
  obtain ⟨a, ha, rfl, rfl, rfl, kept⟩ := ha
  unfold Keep.Moves at h
  rw [show (StepCall.fastSign e ts msg x).answer (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer bared (.fastSign e ts msg x) s from rfl,
    answer_brief, show s.runs[e]? = some a from ha] at h
  dsimp only at h
  rcases kept with kept | kept <;> rw [kept] at h <;> dsimp only [Option.map] at h <;>
    rw [fixed_eval _ (noDraw_map _ (noDraw_pure _)), PMF.mem_support_pure_iff] at h <;> cases (Prod.mk.inj h).1
theorem short_first {t : Task G} {i : Party G} {p : ReadyBatch} {ts : List ℕ} {msg : Bytes} {go : Oracles} {f : Outgoing G OutputShares}
    {k : Broadcast G → (Party G → Vals) → PostCommit G Unit} (h : (fastSigning t i p ts msg).run go = .send f k) (n : ℕ) : liveAt f n = n := by
  cases h; rfl
theorem onward_moves {a : OnlineRun G} {k : Broadcast G → (Party G → Vals) → PostCommit G Unit} {r : Broadcast G} {x : Vals}
    (ha : z.2.runs[e]? = some a) (hw : z.2.fast.waits.lookup e = some k) (h : Keep.Moves g (.fastNext e r x) z y z') :
    z'.1 = z.1 ∧ z'.2.runs.length = z.2.runs.length ∧ ShortAt a.party a.transcript.task e ((k r 0).run (Road.oras g)) y z'.2 := by
  obtain ⟨w, s⟩ := z
  unfold Keep.Moves at h
  rw [show (StepCall.fastNext e r x).answer (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer bared (.fastNext e r x) s from rfl,
    answer_onward, show s.runs[e]? = some a from ha, show s.fast.waits.lookup e = some k from hw] at h
  dsimp only at h
  rw [fixed_eval _ (noDraw_map _ (noDraw_brief ..)), eval_map, PMF.mem_support_pure_iff] at h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  obtain ⟨⟨len, -⟩, ⟨a', a1, a2, a3, -, -⟩, a5⟩ := brief_at (g := g) x (k r 0) _ (onward_get ha r)
  refine ⟨rfl, len.trans List.length_set, a', a1, a2, by rw [a3]; rfl, ?_⟩
  revert a5; generalize (k r 0).run (Road.oras g) = p
  cases p <;> intro a5 <;> dsimp only [Road.oras] at a5 ⊢ <;> rw [← h1] at a5 <;>
      first | exact a5 | (obtain ⟨⟨v, hv, a'', h1', h2'⟩, hw⟩ := a5; cases a1.symm.trans h1'; exact ⟨⟨v, hv, h2'⟩, hw⟩)
end MoulinHelped.Fast.CallWire
