import MoulinHelped.Witness.PackedOnBytes.PassOnPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass.Duty
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.Pass
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' namedOf)
open MoulinHelped.ByteMove.PkWit.R5.OnBytes (Sup took' bare_reply heard_ok sup_pure sup_bind sup_settle sup_pass settle_wide wideAt passedAt flown)
open MoulinHelped.Witness (servedLog logged)

theorem load_fly (g : Oracles) (t : Task Tri) (j : Sit) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) :
    ∃ f k, servedLog g (some <$> openMaskedKey t j key word told) = ([], .send f k) := ⟨_, _, rfl⟩

theorem sup_enter_batch {o : Oracles} {s : State Tri} {e : Entry Tri} {S' : Finset Sit} {key : KeyInfo} {K : Size} {v : Vals}
    {f : Outgoing Tri OutputShares} {k} (t : e.transcript.task = .batch S' key K)
    (u : servedLog o (some <$> openMaskedKey e.transcript.task e.party key (e.transcript.reply 4).word e.revealed) = ([], .send f k)) :
    let a : OnlineRun Tri := ⟨e.party, e.transcript, (e.runNo, update e.out .key (cut (2944, 1280) ((s.share e.transcript.task e.party).getD 0))), [], none, none⟩
    Sup o (State.enter (wideAt v) e s) (.sent (f.body a.own.2), flown (logged { s with runs := s.runs ++ [a] } a []) s.runs.length a f k) := by
  obtain ⟨j, ⟨t', past⟩, no, of, told, out⟩ := e
  dsimp only at t
  subst t
  refine sup_bind (sup_pure _) ?_
  show Sup o (State.settle (wideAt v) _ _ _) _
  rw [settle_wide]
  exact sup_settle (by simp) u
theorem pk_lock : PkLock := by
  intro S ok z j c hj ht u
  obtain ⟨w, s⟩ := z
  obtain ⟨-, x, hx, x1, x2, x3, m, k, pm, xw, xl⟩ := u
  obtain ⟨m', k', pm', sp, ls, -, done⟩ := ok.lock j
  rw [pm] at pm'; cases pm'
  have hk : x.heard (S.got 17) (S.mine 17 j) = some (.inr (.done (S.κ j))) := by
    rw [heard_ok x _ _ xw xl (by rw [ls]; intro h; cases h) rfl, sp, ← done hj]; rfl
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  set a := took' x (S.got 17) (S.mine 17 j) 0 with ha
  set a' : PrepRun Tri := { a with result := some (S.κ j) } with ha'
  obtain ⟨I, hI⟩ : ∃ I, a'.transcript.sid = some I := ⟨_, by simp only [ha', ha, took', x2, Transcript.sid]; rfl⟩
  set w₁ : World Tri := { w with runs := w.runs.set c a' } with hw₁
  set en := (passedAt w₁ I).entryAt I a' (S.κ j) with hen
  have et : en.transcript.task = .batch (tP S.key).holders S.key ⟨4, 0, 0, {1, 2, 3}⟩ := by
    simp only [hen, World.entryAt, ha', ha, took', x2, Transcript.afterCommit]; rfl
  obtain ⟨f, kk, hf⟩ := load_fly S.g en.transcript.task en.party S.key (en.transcript.reply 4).word en.revealed
  have se := sup_enter_batch (o := S.g) (s := s) (e := en) (v := 0) et hf
  have sp := sup_pass (o := S.g) (w := w₁) (s := s) (a := a') (κ := S.κ j) (v := 0) hI se
  refine ⟨(passedAt w₁ I, _), _, bare_reply hx hk (by rw [settle_done]; exact sp), ?_, ⟨fun c' ne => ?_, fun e le _ => ?_, ?_⟩,
    ?_, ?_⟩
  · simp only [passedAt]; split_ifs <;> exact ht
  · simp only [passedAt]; split_ifs <;> exact List.getElem?_set_ne (by simpa using ne)
  · simp [flown, List.getElem?_append_left le, logged]
  · intro y m; simpa [flown, logged] using m
  · simp [flown, logged]
  · simp [flown, logged]
end MoulinHelped.ByteMove.PkWit.Pass.Duty
