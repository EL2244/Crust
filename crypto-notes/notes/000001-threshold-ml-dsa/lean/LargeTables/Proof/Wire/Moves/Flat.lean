import LargeTables.Proof.Wire.Moves.Defs

/-! # A board under the second host is a host on cells -/
noncomputable section
namespace LargeTables.Wire.Moves
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open LargeTables.Wire.Rare
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party}

/-- All cells. -/
abbrev All : Cell R → Prop := fun _ => True
theorem all_op (x : Op R) (h : Mild All x) : Still All (op x) := still_op h
theorem all_covers (v : View p) : Still (All (R := R)) (coversO v) := still_each fun _ => by split_ifs; exacts [still_op trivial, trivial]
theorem all_keys (S : Finset p.Party) (u : Use) (v : View p) (i : ℕ) : Still (All (R := R)) (keysO C S u v i) :=
  still_each fun l => by split_ifs; exacts [still_op trivial, trivial]
theorem all_blinds (l : Label p) : Still (All (R := R)) (blindsO l) := by
  cases l with
  | number v | release v => exact still_each fun _ => by split_ifs; exacts [still_op trivial, trivial]
  | _ => trivial
theorem all_allKeys (l : Label p) : Still (All (R := R)) (allKeys C l) := by
  cases l with
  | number v => exact all_keys ..
  | release v => exact still_each fun _ => (all_keys ..).bind fun _ => (all_keys ..).bind fun _ => trivial
  | _ => trivial
theorem all_bodies (j : p.Party) (l : Label p) : Still (All (R := R)) (bodiesO j l) := by
  cases l with
  | release v => exact Still.map _ (still_each fun _ => by split_ifs; exacts [still_op trivial, trivial])
  | _ => trivial
theorem all_shut (j : p.Party) (J : Job R) (chals : List Chal) (l : Label p) : Still All (shutO C C' j J chals l) := by
  cases l with
  | number v => exact (all_covers v).bind fun _ => (still_macs fun _ => trivial).bind fun _ => Still.bind (all_op (.own (.wrap v j)) trivial) fun _ => still_pure _
  | release v => exact still_each fun i => by split_ifs; exacts [Still.map _ (still_op (x := .own (.lock v i j)) trivial), trivial]
  | _ => trivial
theorem all_total (B : Rec R) (j : p.Party) (J : Job R) (chals : List Chal) (l : Label p) : Still All (namedTotal C B j J chals l) := by
  cases l with
  | number v => unfold namedTotal; dsimp only; split_ifs; exacts [all_keys .., still_sample _]
  | release v =>
    refine (still_sample _).bind fun u => still_each fun i => ?_
    split_ifs; exacts [Still.map _ (all_keys ..), Still.map _ (all_keys ..), trivial]
  | _ => trivial
theorem all_pad (j l J chals B M) : Still All (padSend (R := R) C C' j l J chals B M) := by
  have rest (b k) : Still (All (R := R)) (do
      let m := completed C B M j l J (J.total C b l k) (← sample (l.any R))
      let z ← shutO C C' j J chals l
      pure ((m, z) + (← bodiesO j l), M.keep j l m z)) :=
    (still_sample _).bind fun _ => (all_shut ..).bind fun _ => (all_bodies ..).bind fun _ => trivial
  unfold padSend; dsimp only; split_ifs
  · exact (all_blinds l).bind fun _ => (all_allKeys l).bind fun _ => rest _ _
  · exact rest _ _
theorem all_lock (j l J chals B M) : Still All (lockSend (R := R) C C' byCovers j l J chals B M) := by
  refine (all_total ..).bind fun total => (still_sample _).bind fun u => (still_sample _).bind fun w => (all_bodies j l).bind fun b => ?_
  cases l with
  | number v =>
    dsimp only; split_ifs
    · refine (Still.map _ (all_covers v)).bind fun y => Still.bind ?_ fun _ => trivial
      unfold unwrapO
      refine still_fold _ (fun M l _ => ?_) _
      exact Still.bind (all_op (.cell (.table (.key .wrap v 0 l))) trivial) fun k => Still.bind (still_macs fun _ => trivial) fun _ => still_pure _
    · trivial
  | release v =>
    refine Still.bind (still_fold _ (fun M i _ => ?_) _) fun _ => trivial
    split_ifs
    · unfold unlockO
      refine still_fold _ (fun M l _ => ?_) _
      exact Still.bind (all_op (.cell (.table (.key .lock v i l))) trivial) fun k => still_pure _
    · trivial
  | _ => trivial

/-- A true probe implies its mark. -/
theorem probe_cut (strict ok : Prop) (q : Probe R) (S : Side R) :
    (fun r : Prop × Side R => (r.1 ∧ (strict → ok), r.2)) <$> second C C' (.probe ok q) S = second C C' (.probe ok q) S := by
  simp only [second]
  split_ifs with h
  · rw [Functor.map_map]; exact congrArg (· <$> _) (funext fun t => by simp [h])
  · rw [map_pure]; simp
theorem probed_eq (strict : Prop) (j v π) (B : Rec R) (M : Mem R) (S : Side R) :
    (probed C C' strict j v π B M).serve (second C C') S = testC C C' j v π B S := by
  unfold probed testC
  rcases B.jobs (.number (numbered v)) with _ | y
  · rfl
  dsimp only [Option.elim]
  split_ifs
  · rw [serve_seq, serve_map, (all_covers v).serve, covers_via]
    simp only [Functor.map_map, bind_map_left, serve_map, op, serve_call]
    exact congrArg _ (funext fun z => probe_cut strict _ _ S)
  · simp only [pure_bind, serve_map, op, serve_call]
    exact probe_cut strict _ _ S
theorem step_eq {f : Sender R} (hf : ∀ j l J chals B M, Still All (f j l J chals B M)) (strict : Prop) (x : Post R) (u : (Rec R × Mem R) × Side R) :
    (fun r => (r.1, (r.2.1.1, r.2.1.2, r.2.2))) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (board C f (probed C C' strict) strict x u.1).serve (second C C') u.2) = host C C' f x (u.1.1, u.1.2, u.2) := by
  obtain ⟨⟨B, M⟩, S⟩ := u
  unfold board host
  dsimp only
  split_ifs
  swap
  · rfl
  cases x with
  | hash z =>
    dsimp only [hashC]
    rcases M.set z with _ | y
    · simp only [Option.elim, serve_map, op, serve_call, Functor.map_map]
    · rfl
  | send j l J chals =>
    dsimp only
    rw [serve_seq, (hf ..).serve]
    simp only [bind_map_left, serve_seq, op, serve_call, second, pure_bind, serve_pure, map_bind, map_pure, bind_pure_comp]
    rfl
  | test j v π => simp only [serve_map, probed_eq, Functor.map_map]
  | «show» j v i k =>
    dsimp only [showC]
    rw [← probe_cut strict]
    simp only [serve_map, op, serve_call, Functor.map_map]
theorem flat {f : Sender R} (hf : ∀ j l J chals B M, Still All (f j l J chals B M)) (strict : Prop) (D : Env R Prop) (test : Prop → Side R → OnCells R Prop) :
    mean (under' (second C C') (beside' (board C f (probed C C' strict) strict) D)) (fun r => lazy Cell.law (test r.1.1 r.1.2) r.2 True) =
      score C C' f D test := by
  unfold under' beside' score
  rw [serve_map, serve_serve_pair, mean_lawWith_map, mean_lawWith_map,
    ← mean_lawWith_serve (ro Cell.law) (host C C' f) D ({}, {}, {}) (fun _ => none) fun r => lazy Cell.law (test r.1.1 r.1.2.2.2) r.2 True]
  have := serve_abs (fun u : (Rec R × Mem R) × Side R => ((u.1.1, u.1.2, u.2) : St R)) (step_eq (C := C) (C' := C') hf strict) D (({}, {}), {})
  dsimp only at this
  rw [← this, mean_lawWith_map]
theorem lazy_ind (a : Prop) (T : Cells R) : lazy Cell.law (pure a : OnCells R Prop) T True = ind a := by
  rw [← mean_ind_true]; exact mean_pure _ _

theorem stepFlat : StepFlat := fun p R C C' D => by
  have w {f : Sender R} (hf : ∀ j l J chals B M, Still All (f j l J chals B M)) (strict : Prop) :
      win₂ C C' (beside' (board C f (probed C C' strict) strict) D) = score C C' f D fun a _ => pure a := by
    rw [← flat hf strict]; simp only [lazy_ind]; rfl
  exact ⟨⟨w all_pad False, flat all_pad False D fun _ S => anyTrue C C' S.log⟩, w all_lock True, flat all_lock True D fun _ S => anyTrue C C' S.log⟩

end LargeTables.Wire.Moves
