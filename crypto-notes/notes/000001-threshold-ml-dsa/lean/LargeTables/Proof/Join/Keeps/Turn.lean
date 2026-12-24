import LargeTables.Proof.Join.Keeps.Turn.Any

/-! # Each turn of each game is a move -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable {ν : Shares → PMF Pair}
theorem result_outs (j n) (f : F.setting.Func) : Lands (fun r => ∀ a, r.1 = some a → a.2 = f.outs j a.1) (engineL C C' X (.inl (.result j n)) f) := fun a e => by
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
theorem shown_of {dealer : Bool} {key key' : KeyOnly.Key} (h : (if dealer then some key else none) = some key') : shownKey key = shownKey key' := by
  split_ifs at h; cases h; rfl
theorem left_moves (dealer : Bool) (key : KeyOnly.Key) (x : Move' F) (s : F.Home × F.setting.Func) :
    Lands (fun r => Moves C C' N X (plain dealer key) (shownKey key) s r.2) (left C C' N X ν dealer key x s) :=
  .map (turns (M := plain dealer key) (π := id) (e := engineL C C' X) (wire := onWire) (s := s.1) (t := s.2) x (fun c u => engineL_did (.inl c) u)
    (fun c => engineL_did (.inr c) s.2) (fun _ _ => shown_of) fun j n _ _ _ => result_outs j n s.2)
theorem middle_moves (dealer : Bool) (key : KeyOnly.Key) (x : Move' F) (s : Mid F) (h : Reach C C' X (star C' dealer key) (shownKey key) (s.1, s.2.1)) :
    Lands (fun r => Moves C C' N X (star C' dealer key) (shownKey key) (s.1, s.2.1) (r.2.1, r.2.2.1)) (middle C C' N X ν dealer key x s) :=
  .map (turns (M := star C' dealer key) (π := Prod.fst) (e := engineM C C' X key) (wire := onWire) (s := s.1) (t := s.2) x
    (fun c u => engineM_did (.inl c) u nofun) (fun c => engineM_did (.inr c) s.2 fun _ => fed_of (fun f g _ => by simp [star, setKey]) h.1) (fun _ _ => shown_of)
    fun j n o ho hs => ((engineM_did (N := N) (k₀ := none) (dealer := dealer) (.inl (.result j n)) s.2 nofun).mono fun r d a e =>
      (d.2 a e).2 (by rw [h.2.runs j n o ho]; exact hs)))
theorem played_moves (hw : Rewrites C' M.change) {x : Move' F} (hx : x ≠ .key) (s : F.Home × F.setting.Func) (h : Reach C C' X M k₀ s) :
    Lands (fun r => Moves C C' N X M k₀ s r.2) (playedO C C' N X M x s) :=
  .map (turns (π := id) (e := copyBy C C' X M.change) (wire := onSpare) (s := s.1) (t := s.2) x (fun c u => copyBy_did (.inl c) u nofun)
    (fun c => copyBy_did (.inr c) s.2 fun _ => fed_of hw.feeds h.1) (fun e => absurd e hx) fun j n _ _ _ => result_outs (C' := C') j n s.2)
theorem right_moves (hw : Rewrites C' M.change) {dealer : Bool} (key : KeyOnly.Key) (hM : M.dealt.isSome = dealer) (x : Move' F) (s : Right F)
    (h : Reach C C' X M (shownKey key) s.1) : Lands (fun r => Moves C C' N X M (shownKey key) s.1 r.2.1) (right C C' N X ν key dealer M x s) := by
  have pl {x : Move' F} (hx : x ≠ .key) := played_moves (N := N) hw hx s.1 h
  cases x with
  | key =>
    show Moves C C' N X M _ _ _
    cases dealer with
    | false => exact .same _
    | true => exact .key s.1.1 s.1.2 hM
  | share y r => exact .after _ fun _ => .map (pl nofun)
  | collect j n => exact .after _ fun _ => .map (pl nofun)
  | take j a y => exact (pl (x := .take j a y) nofun).bind fun o ho => .map (.all _ fun _ => ho)
  | draw | start | weights | matrix | engine => exact .map (pl nofun)
  | move x =>
    have other : Lands (fun r : (Move'.Ans (.move x)) × Right F => Moves C C' N X M (shownKey key) s.1 r.2.1)
        (if s.1.1.desk.book.key = none then (fun o => (o.1, o.2, s.2)) <$> playedO C C' N X M (.move x) s.1
          else (fun o => (o.1, s.1, o.2)) <$> wiredO C C' N ν key (.move x) s.2) :=
      .ite (fun _ => .map (pl nofun)) fun _ => .map (.all _ fun _ => .same _)
    rcases x with _ | _ | _ | _ | x
    · exact .map (.all _ fun _ => .same _)
    iterate 3 exact other
    cases x <;> first | exact other | exact .map (.all _ fun _ => .same _)

end LargeTables.Run.Over
