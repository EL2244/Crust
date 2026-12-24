import RobustTables.Proof.Joined.Whole.Shared

/-! # Calls of the hash and moves of the game below -/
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
open RobustTables.Sworn (law_byFun)
open MoulinCores (coupled_maps coupled_binds)
variable {Z : Setup E J} {g g' : Fns E J}
namespace Moving

/-- The real move, as code. -/
abbrev real (Z : Setup E J) (s : Inside E J.toJoint) (x : Chain.Act E J.R) := inside Z.X Z.N Z.code Z.key Z.υ Z.w Z.t x s
/-- A move on batches that is passed on. -/
theorem onBatch {x : Batch.Turn Y E} (blind : ∀ s, fixed g (real Z (wiped s) (.batch x)) = (acted Z (mid g') (.batch x) s).map fun r => (r.1, wiped r.2))
    (keeps : Keeps Z (.batch x)) {β : Type} (f : x.Reply → β) {O L A A' b N s} (after : x.Reply → Book' C C' J) (e : ∀ r, after r = L.after Z.X (.batch x) r)
    (h : Tied Z g' ((wiped s, L, O), A, b, ()) ((L, O), A', b, N, s, ())) :
    Coupled (fun a c => a.1.1 = c.1.1 ∧ Tied Z g' (a.1.2, a.2) (c.1.2, c.2)) 1 0
      (lawWith (tower extra (byFun g)) ((fun r => (r.1, r.2.1, r.2.2, O)) <$> port ((fun r => (f r.1, r.2, after r.1)) <$> real Z (wiped s) (.batch x))) (A, b, ()))
      (lawWith (tower (own (V := Added.Val)) (inner Z g')) ((fun r => (r.1, r.2.2, O)) <$>
        port ((fun r => (f r.1, r.2, after r.1)) <$> (·, ()) <$> play (.batch x))) (A', b, N, s, ())) := by
  rw [lawWith_map, lawWith_map, tower_port, tower_port, lawWith_map, lawWith_map, lawWith_map, law_byFun, blind, inner_play]
  simp only [PMF.map_comp]
  refine coupled_maps _ fun r hr => ⟨rfl, ?_⟩
  obtain ⟨a, c⟩ := keeps (mid g') s L h.kept r hr
  have e' : logAfter Z (mid g') L (.batch x) r.1 = after r.1 := (e _).symm
  rw [e'] at a c
  exact ⟨rfl, rfl, rfl, h.said, rfl, a, h.books.grow (List.Subset.refl _) c h.kept.ties a.ties⟩
/-- A step of a run, with the records after it. -/
theorem onTurn (k : Linked g g') {x : J.R.Turn C} (blind : ∀ s, fixed g (real Z (wiped s) (.run x)) = (acted Z (mid g') (.run x) s).map fun r => (r.1, wiped r.2))
    (keeps : Keeps Z (.run x))
    (start : ∀ s j b y, ∀ r ∈ (acted Z (mid g') (.run (.start j b y)) s).support, r.1 ≠ none → r.2.1.1.track.offers b ≠ none) {O L A A' b N s}
    (h : Tied Z g' ((wiped s, L, O), A, b, ()) ((L, O), A', b, N, s, ())) :
    Coupled (fun a c => a.1.1 = c.1.1 ∧ Tied Z g' (a.1.2, a.2) (c.1.2, c.2)) 1 0
      (lawWith (tower extra (byFun g)) ((fun r => (r.1, r.2.1, r.2.2, O)) <$>
        port (moving Z.X (honest Z (wiped s) L) L (real Z (wiped s)) (wiped s) (.run x))) (A, b, ()))
      (lawWith (tower (own (V := Added.Val)) (inner Z g')) ((fun r => (r.1, r.2.2, O)) <$>
        port (moving Z.X (falsePorts L) L (fun x => (·, ()) <$> play x) () (.run x))) (A', b, N, s, ())) := by
  rw [lawWith_map, lawWith_map, tower_port, tower_port, moving, moving, lawWith_seq, lawWith_seq, lawWith_map, law_byFun, blind, inner_play]
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine coupled_binds _ fun r hr => ?_
  obtain ⟨a, c⟩ := keeps (mid g') s L h.kept r hr
  simp only [comp_apply]
  rw [lawWith_seq, lawWith_seq, law_recorded (c := (mid g').links) _ x r.1 (fun _ _ _ => true_chain k _ _ _ ()) fun _ _ _ _ _ => true_chain k _ _ _ (),
    law_recorded (c := (mid g').links) _ x r.1 (fun _ _ _ => false_chain Z g' N r.2 L nofun) fun j i y e ne => false_chain Z g' N r.2 L ?_]
  · simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, h.said, rfl, a, h.books.grow (List.Subset.refl _) c h.kept.ties a.ties⟩
  · rintro _ _ ⟨⟩
    subst e
    exact start s j i y r hr fun z => ne (heq_of_eq z)
end Moving
open Moving

theorem onMove_of (blind : Blind) (first : KeepsBatch) (move : KeepsMove) (run : KeepsRun) : OnMove := by
  rintro p F Y C C' E J _ _ Z ε good g g' x k hx ⟨⟨s₀, L₀, O₀⟩, A, b₀, ⟨⟩⟩ ⟨⟨L, O⟩, A', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = wiped s := h.state
  obtain rfl : L₀ = L := h.log
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  have blind (x) (hx : Passed x) (s) := blind p F Y C C' E J Z ε good g g' x s k hx
  have first := (first p F Y C C' E J Z ε good).2
  have move := move p F Y C C' E J Z ε good
  obtain ⟨run, start⟩ := run p F Y C C' E J Z ε good
  have still {β : Type} (v : β) : Coupled (fun a c => a.1.1 = c.1.1 ∧ Tied Z g' (a.1.2, a.2) (c.1.2, c.2)) 1 0
      (lawWith (tower extra (byFun g)) ((fun r => (r.1, r.2.1, r.2.2, O₀)) <$> port (pure (v, wiped s, L₀))) (A, b₀, ()))
      (lawWith (tower (own (V := Added.Val)) (inner Z g')) ((fun r => (r.1, r.2.2, O₀)) <$> port (pure (v, (), L₀))) (A', b₀, N, s, ())) := by
    rw [tower_port_map (t' := ()) _ _ _ _ _ (lawWith_pure ..), tower_port_map _ _ _ _ _ (lawWith_pure ..)]
    exact .pure ⟨rfl, h⟩
  rcases hx with ⟨z, rfl⟩ | ⟨x | x | ⟨j, c⟩, rfl⟩
  · simp only [left, right, under, host, feigned]
    erw [tower_port_map (v := g (atH z)) (t' := ()) _ _ _ _ _ (lawWith_call (byFun g) (atH z) ()), tower_port_map _ _ _ _ _ (inner_hash Z g' N s z),
      PMF.pure_map, PMF.pure_map]
    exact .pure (.inr ⟨k.base (.inl (.inl (.inl z))) (by rintro ⟨l, e | e⟩ <;> cases e), h⟩)
  · refine Coupled.map (Coupled.mono (Rel := fun a c => a.1.1 = c.1.1 ∧ Tied Z g' (a.1.2, a.2) (c.1.2, c.2)) ?_ (fun _ _ e => .inr e) le_rfl le_rfl)
    have gen (x : Batch.Turn Y E) (hp : Passed (J := J) (.batch x)) (hm : ∀ y, x ≠ .move y) (ht : Trim (J := J) (.batch x)) :=
      onBatch (A := A) (A' := A') (blind _ hp) (first x hm ht) some (L₀.after Z.X (.batch x)) (fun _ => rfl) h
    cases x with
    | key named => exact gen (.key fun k => { named k with gram := fun i j => F.R.up (F.R.pr ((named k).gram i j)) }) trivial nofun fun _ _ _ => ⟨_, rfl⟩
    | move y =>
      simp only [host, feigned, moving]
      by_cases gone : Ledger.Gone y
      · simp only [if_pos gone]; exact still _
      · simp only [if_neg gone]; exact onBatch (blind (.batch (.move y)) gone) (move y) some (fun _ => L₀) (fun _ => rfl) h
    | hash z => exact gen (.hash z) trivial nofun trivial
    | fix a c d => exact gen (.fix a c d) trivial nofun trivial
    | read a c => exact gen (.read a c) trivial nofun trivial
    | draw a => exact gen (.draw a) trivial nofun trivial
    | start a c => exact gen (.start a c) trivial nofun trivial
    | post a c d => exact gen (.post a c d) trivial nofun trivial
    | collect a c => exact gen (.collect a c) trivial nofun trivial
    | cover a => exact gen (.cover a) trivial nofun trivial
  · exact Coupled.map ((onTurn k (blind (.run x) trivial) (run x) (start _) h).mono (fun _ _ e => .inr e) le_rfl le_rfl)
  · exact Coupled.map ((still _).mono (fun _ _ e => .inr e) le_rfl le_rfl)

end RobustTables.Whole.Knit.Hop
