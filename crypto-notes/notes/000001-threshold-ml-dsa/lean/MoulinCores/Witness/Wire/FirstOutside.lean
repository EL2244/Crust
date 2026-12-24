import MoulinCores.Statement.Wire.First
import Common.Tools.Prog

/-! # The first kind: Check on a last reply outside the window -/
noncomputable section
namespace MoulinCores.Wire.First.Witness
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (key : Key)

/-- Signer `j` has opened the last stage of the attempt `(n, i)` on the view `v`, and waits for the reply. -/
def Waits (s : State R) (n i : ℕ) (j : p.Party) (v : View) : Prop := s.desk.book.key ≠ none ∧ s.desk.book.requests[n]? ≠ none ∧
  s.desk.book.phase j (n, i) = some (.after p.last, v) ∧ s.desk.book.opens (n, i) p.last j = some v
/-- Some value of the last stage lies outside the window. -/
def Outside (p : Profile) (ψ : Vec 6 Fq) : Prop := ∃ l, p.stage (p.slot l) = p.last ∧ ¬ p.Inside l (ψ l)

/-- **Check runs outside the window.** The attempt closes, and the answer shows. Under each table of tag keys it is true for one reply and
false for all others. -/
theorem outside {s : State R} {n i j v ψ} (h : Waits s n i j v) (out : Outside p ψ) (D : Fp) :
    ∃ t : (p.Party → R.Weights) → Tag R, ∀ named pool reply,
      (fun o => (o.1.2.2, o.2.desk.book.phase j (n, i))) <$> move panel C C' N key (.call (.act n (.tell i j ψ D)) named pool reply) s =
        (fun K => (reply = t K, none)) <$> look .tagKeys := by
  obtain ⟨hk, hr, ph, o⟩ := h
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hr
  have no : ¬ ∀ l, p.stage (p.slot l) = p.last → p.Inside l (ψ l) := fun z => let ⟨l, a, b⟩ := out; b (z l a)
  have st : Book.step C N (.act n (.tell i j ψ D)) s.desk.book = pure (some (), s.desk.book.close j (n, i)) := by
    simp only [Book.step, hk, hr, Book.act, ph, if_neg no]
  have ts : testing (s.desk.book.close j (n, i)) (.act n (.tell i j ψ D)) (some ()) =
      some ((n, i), j, { v with low := fun l => if p.stage (p.slot l) = p.last then ψ l else v.low l, mask := D }) := congrArg (Option.map _) o
  refine ⟨fun K => tagOf (tagKey C' (s.desk.at' none 0).tagKey K j) (fun e => R.upTop (R.digitsOf (s.desk.lead (n, i)) v.top e))
    (fun l => R.upLow (if p.stage (p.slot l) = p.last then ψ l else v.low l)) - s.kept (n, i) j, fun named pool reply => ?_⟩
  simp only [move, Desk.Admits, if_true, st, serve_pure, pure_bind, Desk.note, Option.bind_none, ts, bind_pure_comp, Functor.map_map, eq_sub_iff_add_eq]
  congr 1
  funext K
  exact Prod.ext rfl (by simp [Book.close, Book.setPhase])

/-- The premises can be met under each profile with a place in the last stage, since zero lies outside each window. -/
theorem outside_met (key : Key) (c : p.Crew) (l : Place) (hl : p.stage (p.slot l) = p.last) (j : p.Party) (v : View) :
    Outside p 0 ∧ ∃ s : State R, Waits s 0 0 j v :=
  ⟨⟨l, hl, fun h => by simpa using h.1⟩, { desk := { book := {
    key := some key.pub, requests := [⟨.attempts, c, 1, 0, fun _ _ => none⟩], phase := fun _ _ => some (.after p.last, v)
    opens := fun _ _ _ => some v } } }, nofun, nofun, rfl, rfl⟩

end MoulinCores.Wire.First.Witness
