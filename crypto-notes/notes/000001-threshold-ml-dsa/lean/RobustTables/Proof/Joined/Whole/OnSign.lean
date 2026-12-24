import RobustTables.Proof.Joined.Whole.Shared

/-! # An end signs the sketch of its pair -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open MoulinCores (coupled_maps)
namespace Signing
variable {Z : Setup E J} {g g' : Fns E J} {N : Note C J} {ε : ℝ}

/-- The test on a held list changes the record of ideal signatures alone. -/
theorem false_holds (move : KeepsMove) (good : Good Z ε) {l : Left E J} {L O A b s} (h : Tied Z g l ((L, O), A, b, N, s, ())) (j n i) :
    ∃ s', lawWith (inner Z g) ((falsePorts L).holds j n i) (N, s, ()) = .pure (Holding s j n i, N, s', ()) ∧ Tied Z g l ((L, O), A, b, N, s', ()) := by
  obtain ⟨S, e⟩ := acted_sign Z (s := s) h.kept.ties (mid g) j n i
  obtain ⟨k, c⟩ := move p F Y C C' E J Z ε good (.late (.sign j n i)) (mid g) s L h.kept _ (by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  refine ⟨(({ s.1.1 with home := { s.1.1.home with held := { s.1.1.home.held with signed := S } } }, s.1.2), s.2), ?_, h.state, h.log, h.oath, h.said, h.book, k, h.books.grow (List.Subset.refl _) c h.kept.ties k.ties⟩
  show lawWith _ (asking (.late (.sign j n i)) False) _ = _
  rw [asking, lawWith_map, inner_play, e, PMF.pure_map, PMF.pure_map]
  rfl
/-- A signature on the sketch of the pair. -/
theorem signed {s L O A} {b : Keys J.Y} (h : Books Z g s L O A b N) {j l d} (a : Asked g N (.sketch s(j, l) d)) : Books Z g s L O A { b with
    signed := (j, J.Y.code (.sketch j (more g (.sketch s(j, l) d)) (After.sketchOf C (wiresOf (mid g).low) (latesOf (mid g).low) d s(j, l)))) :: b.signed } N := by
  refine ⟨h.fair, h.shown, fun i m e => ?_, h.proved, h.first⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨l, d, rfl, a⟩
  · exact h.signed i m e
end Signing
open Signing

theorem onSign_of (move : KeepsMove) : OnSign := by
  rintro p F Y C C' E J _ _ Z ε good g g' _ k ⟨j, l, d, mine, ψ, rfl⟩ ⟨⟨s₀, L₀, O₀⟩, A, b₀, ⟨⟩⟩ ⟨⟨L, O⟩, A', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = wiped s := h.state
  obtain rfl : L₀ = L := h.log
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  rw [left_deed (x := .sign ..) fun _ => nofun, right_deed (x := .sign ..) fun _ => nofun]
  simp only [deed, lawWith_map, PMF.map_comp, signing]
  by_cases hj : j ∈ C
  · simp only [if_pos hj, lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  obtain ⟨s', e, h'⟩ := false_holds move good h j d.view.list.coin l
  simp only [if_neg hj]
  rw [tower_port_seq (v := Sent' s j (.inr (.row d mine ψ))) (t' := ()) _ _ _ _ _ rfl,
    tower_port_seq (v := Holding s j d.view.list.coin l) (t' := ()) _ _ _ _ _ rfl,
    tower_port_seq _ _ _ _ _ (false_told Z g' N s L₀ _ _), tower_port_seq _ _ _ _ _ e]
  split_ifs with c
  swap
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h'⟩)
  have v : ψ l = After.sketchOf C (wiresOf (mid g').low) (latesOf (mid g').low) d s(j, l) := by
    have e' := (h.kept.rear.rows j d mine ψ c.1.2).2
    obtain ⟨y, x, -, z⟩ := c.2
    obtain rfl : y = (d, ψ) := Option.some.inj ((Option.mem_def.1 x).symm.trans e')
    exact h.kept.rear.answered j _ d ψ e' l z
  rw [tower_port_seq (x := (honest Z (wiped s) L₀).extra (.inl (.sketch s(j, l) d))) _ _ _ _ _ (true_more k (z := .sketch s(j, l) d) (fun _ _ _ => nofun) ()),
    tower_port_seq _ _ _ _ _ (false_more L₀ (z := .sketch s(j, l) d) (fun _ _ _ => nofun) N s'), tower_sign, tower_sign, PMF.map_comp, PMF.map_comp, v]
  refine coupled_maps _ fun σ _ => .inr ⟨rfl, ?_⟩
  have h'' := h'.note (subset_noted (.sketch s(j, l) d) (more g' (.sketch s(j, l) d)) N)
  exact ⟨h''.state, rfl, rfl, h''.said, rfl, h''.kept, signed h''.books List.mem_cons_self⟩

end RobustTables.Whole.Knit.Hop
