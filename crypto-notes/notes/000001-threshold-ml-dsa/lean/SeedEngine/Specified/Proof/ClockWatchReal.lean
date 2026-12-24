import SeedEngine.Specified.Proof.ClockWatch
/-! The runs of honest parties can be followed from public values. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open Keyed.Proof (Hp Within hp_leaves Ends.seq Ends.pure Ends.map Ends.bind)
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile}

/-- What is public of a run. -/
def runTrail : G.Run → Option (Trail G)
  | .joining L => some (trailOf false L.req.prog L.view L.got)
  | .live L => some (trailOf true L.req.prog L.view L.got)
  | _ => none

/-- The notes on the honest parties. -/
def realWatch (s : G.Real) : Watch G := ⟨s.count, fun i n => runTrail (s.runs i n)⟩

theorem send_stays (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) :
    Common.Leaves (fun o => o.1 ≠ .stop ∧ o.2.req = L.req ∧ o.2.view = L.view ∧ o.2.got = L.got) (L.send X t j y) := by
  unfold Live.send
  dsimp only
  split
  · split <;> exact Ends.seq _ fun _ => Ends.pure (by exact ⟨nofun, rfl, rfl, rfl⟩)
  · exact Ends.pure (by exact ⟨nofun, rfl, rfl, rfl⟩)

theorem real_idle {s : G.Real} {i : G.H} {n : ℕ} (f : Trail G → Option (Trail G)) :
    ((∀ L, s.runs i n ≠ .live L) → realWatch s = (realWatch s).move i n true f) ∧
      ((∀ L, s.runs i n ≠ .joining L) → realWatch s = (realWatch s).move i n false f) := by
  constructor <;> refine fun no => (move_idle fun t e => ?_).symm
  all_goals
    dsimp only [realWatch] at e
    cases k : s.runs i n <;> rw [k] at e <;> cases e <;> first | exact absurd k (no _) | exact nofun

theorem real_plain (c : G.Call) (hc : ∀ i n x y, c ≠ .reply i n x y) (s : G.Real) :
    Common.Leaves (fun r => realWatch r.2 = watchNext X c (realWatch s) r.1 (Classical.arbitrary _)) (engine X c s) := by
  cases c with
  | reply i n x y => exact absurd rfl (hc i n x y)
  | hash z => exact fun _ => rfl
  | draw i =>
    rw [engine]
    split
    · exact Ends.map _ fun _ => rfl
    · rfl
  | start i x priv =>
    rw [engine]
    split
    · rfl
    · next y hy =>
      split
      · refine fun rid => Ends.pure ?_
        simp only [watchNext, hy, realWatch, put_through runTrail, ← trail_first]
        rfl
      · rfl
  | join i n y entry =>
    rw [engine]
    split
    · next L hL =>
      have k : runTrail (s.runs i n) = some (trailOf false L.req.prog L.view L.got) := by rw [hL]; rfl
      split
      · refine Ends.bind (send_stays ..) fun o ho => Ends.pure (move_put runTrail s.count k rfl ?_)
        rw [if_neg ho.1, runTrail, ho.2.1, ho.2.2.1, ho.2.2.2]
        rfl
      · exact Ends.pure (move_put runTrail s.count k rfl (if_pos rfl).symm)
    · next no => exact (real_idle _).2 fun L e => no L e
  | aside i n p y =>
    rw [engine]
    split
    · next L hL =>
      have k : runTrail (s.runs i n) = some (trailOf true L.req.prog L.view L.got) := by rw [hL]; rfl
      refine Ends.pure (move_put runTrail s.count k rfl ?_)
      obtain ⟨a, b⟩ := trail_aside i L.req.prog L.view L.got p
      by_cases d : L.req.prog.target p = some i ∧ L.got p = none
      · rw [if_pos d, if_pos (a.1 d), ← b y]; rfl
      · rw [if_neg d, if_neg (mt a.2 d)]; rfl
    · next no => exact (real_idle _).1 fun L e => no L e
  | verdict i n y =>
    rw [engine]
    split
    · next L hL =>
      have k : runTrail (s.runs i n) = some (trailOf true L.req.prog L.view L.got) := by rw [hL]; rfl
      split <;> exact Ends.pure (move_put runTrail s.count k rfl rfl)
    · next no => exact (real_idle _).1 fun L e => no L e
  | _ => rfl

theorem real_reply (i : G.H) (n : ℕ) (x : G.Str) (y : G.Entry) (s : G.Real) (T : G.oracle.σ) :
    Hp G.oracle.answer (engine X (.reply i n x y) s) T fun r T' => WatchFollows X (.reply i n x y) (realWatch s) r.1 T' (realWatch r.2) := by
  rw [engine]
  split
  · next L hL =>
    have k : runTrail (s.runs i n) = some (trailOf true L.req.prog L.view L.got) := by rw [hL]; rfl
    have stop (T') : WatchFollows X (.reply i n x y) (realWatch s) .stop T' (realWatch { s with runs := put s.runs i n .stopped }) :=
      follows_plain _ (asks_stop ..) (move_put runTrail s.count k rfl (if_pos rfl).symm)
    split
    · refine hp_bind (hp_chain ..) fun o T' a => ?_
      cases o with
      | none => exact stop _
      | some v =>
        obtain ⟨a₁, a₂, h, a₃, a₄⟩ := a v rfl
        refine hp_bind (hp_leaves (send_stays ..) T') fun o T'' b => ?_
        refine follows_reply (h := h) k rfl b.1.1 (b.2 _ _ a₃) (move_put runTrail s.count k rfl ?_)
        rw [if_neg b.1.1, runTrail, b.1.2.1, b.1.2.2.1, b.1.2.2.2]
        simp only [trailOf, a₁, a₂, a₄]
    · exact stop _
  · next no => exact follows_plain _ (asks_stop ..) ((real_idle _).1 fun L e => no L e)

theorem realWatchFit : WatchFit X (engine X) realStage realWatch fun _ => True where
  hash _ _ := rfl
  look s i n := by
    unfold realStage realWatch
    dsimp only
    cases s.runs i n <;> rfl
  step c s T _ := by
    by_cases hc : ∃ i n x y, c = .reply i n x y
    · obtain ⟨i, n, x, y, rfl⟩ := hc
      exact (real_reply i n x y s T).mono fun _ _ e => ⟨trivial, e⟩
    · refine (hp_leaves (real_plain c (fun i n x y e => hc ⟨i, n, x, y, e⟩) s) T).mono fun r T' e => ⟨trivial, follows_plain _ ?_ e.1⟩
      cases c <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ hc

theorem watchReal : WatchReal := fun _ _ _ _ _ B => watch_law realWatchFit trivial rfl B

end SeedEngine.Specified.Proof
