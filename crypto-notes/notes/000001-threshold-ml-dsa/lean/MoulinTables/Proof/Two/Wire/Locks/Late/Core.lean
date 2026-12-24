import MoulinTables.Proof.Two.Wire.Locks.Late.Tiny
import MoulinTables.Proof.Two.Wire.Locks.Facts

/-! # One board around the small hosts -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Late
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (ω : Kept R) {α β : Type}

abbrev early : Stage := ⟨true, true, false⟩
abbrev late : Stage := ⟨true, true, true⟩
def up (x : Code R α) : Core R α := x.via fun c => call (R := Two Slot.Val fun _ => V5) (.inl c)
def small (t : Tiny p) : Core R V5 := call (R := Two Slot.Val fun _ => V5) (.inr t)
def spotT : (y : Spot p) → Core R (y.Val R)
  | .body v i j => do pure (← up (cell (.terms v i j)), ← small (.point (v, i, j)))
  | .lock v i j => small (.lock (v, i, j))
  | y => up (cell (.spot y))
def hashT (z : Hash R) (S : Side R) : Core R (z.Val × Side R) := if (spotOf z).Mine R C' ∧ Shaped z then
    match (guesses C' z).find? fun g => decide (g.1 ∉ S.opened) with
    | some g => (·, { S with log := g :: S.log }) <$> up (cell (.plain z))
    | none => (·, S) <$> if S.pointAt C C' ω (spotOf z) = z then uncast z <$> spotT (spotOf z) else up (cell (.plain z))
  else (·, S) <$> up (cell (.plain z))
def IsLock : Hash R → Prop | .lock .. => True | _ => False
def readTerms (v : View p) (j : p.Party) : Code R (Fin 16 → Body R) := each 16 fun i => if Released v i then cell (.terms v i j) else pure 0
/-- The message from its terms, the streams over them and the covered points. -/
def joined (j : p.Party) (v : View p) (m : (Label.step v).Msg R) (τ : Fin 16 → Body R) (y : Fin 16 → V5) : (Label.step v).Msg R × Bare R :=
  (m + Label.gather j (.step v) fun _ => (0, τ), y, 0)
def plainDress (J : Job R) (S : Side R) (j : p.Party) (l : Label p) (m : l.Msg R) : Code R ((l.Msg R × Bare R) × (Fin 16 → V5)) :=
  (dress C C' early J (secs ω l) 0 j l m).via (still ω S)
def dressT (J : Job R) (S : Side R) (j : p.Party) : (l : Label p) → l.Msg R → Core R (l.Msg R × Bare R)
  | .step v, m => if j ∈ C' then Prod.fst <$> up (plainDress C C' ω J S j (.step v) m) else do
      let τ ← up (readTerms v j)
      let y ← each 16 fun i => if Released v i then
        small (.send (v, i, j) (J.setting.response C' v J.values i j) (tieKey R C' (attemptAt v i) j true ∉ S.opened)) else pure 0
      pure (joined j v m τ y)
  | l, m => Prod.fst <$> up (plainDress C C' ω J S j l m)
/-- The passes among the positions `L` of a view, for each signer outside `C⁺`, with its point of the response. -/
def passList (σ : Setting R) (v : View p) (A : Fin 16 → Option (Fm p.seeds × Option V5)) (L : List (Fin 16)) : List (Pos p × V5) :=
  L.flatMap fun i => ((A i).bind (·.2)).elim [] fun z =>
    (v.list.signers \ C').toList.map fun k => ((v, i, k), σ.response C' v { μ := fun _ => z } i k)
def passesOf (σ : Setting R) (M : Notes R) : Label p → List (Pos p × V5)
  | .step v => passList C' σ v (M.answers v) (List.finRange 16)
  | _ => []
def sendT (j : p.Party) (l : Label p) (J : Job R) (B : Board R) (S : Side R) : Core R ((l.Msg R × Bare R) × Board R × Side R) := do
  let S := S.naming J l; let M := opening C J B.toNotes j l
  let u ← sample (uniform l); let m := terms C C' ω early J M j l u
  let out ← dressT C C' ω J S j l m
  let M' ← up ((unlocks C C' early J.setting (noted M j l m 0) l).via (still ω S))
  (passesOf C' J.setting M l).forM fun y => (fun _ => ()) <$> small (.pass y.1 y.2)
  pure (out, B.note C M' j l J, S.closing C J M' l)
def core (x : Post R) (s : Board R × Side R) : Core R (x.Reply × Board R × Side R) :=
  if s.1.Allows C x ∧ ¬ s.1.broken then match x with
    | .hash z => (if IsLock z then none else s.1.set z).elim ((fun r => (r.1, s.1, r.2)) <$> hashT C C' ω z s.2) fun y => pure (y, s)
    | .send j l J => sendT C C' ω j l J s.1 s.2
    | .show j a k => up (full C C' ω early (.show j a k) s)
  else pure (x.refuse, { s.1 with broken := True }, s.2)
abbrev rigOf (h : Small R) : Rig R := ⟨(Board R × Side R) × Kept' p, fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (core C C' ω x s.1).serve (atop h) s.2,
  (({}, {}), fun _ => none), (·.1.1.broken), (·.1.2.log)⟩

theorem serve_up (h : Small R) (x : Code R α) (s : Kept' p) : (up x).serve (atop h) s = (·, s) <$> x := by
  rw [up, serve_via]
  have : (fun c s => (call (R := Two Slot.Val fun _ => V5) (.inl c) : Core R _).serve (atop h) s) = fun (c : Slot R) s => (·, s) <$> cell c := by
    funext c s; exact serve_call ..
  rw [this, serve_still]; exact congrArg _ (via_self x)
theorem serve_small (h : Small R) (t : Tiny p) (s : Kept' p) : (small t).serve (atop h) s = h t s := serve_call ..

/-! ## Notes with other points and locks -/
abbrev Points' (p : Profile) := Label p → p.Party → Fin 16 → V5
abbrev Sets (R : Rings p) := (z : Hash R) → Option z.Val
def swap (P : Points' p) (T : Sets R) (M : Notes R) : Notes R := { M with points := P, set := fun z => if IsLock z then T z else M.set z }
def swapB (P : Points' p) (T : Sets R) (B : Board R) : Board R := { B with toNotes := swap P T B.toNotes }
variable {C C' ω} {P : Points' p} {T : Sets R} {M : Notes R}
theorem put_swap {z : Hash R} (h : ¬ IsLock z) (y : z.Val) : (swap P T M).put z y = swap P T (M.put z y) := by
  simp only [Notes.put, swap, Notes.mk.injEq, true_and]
  funext x
  by_cases e : x = z
  · subst e; simp [h]
  · simp [update_of_ne e]
theorem lock_swap {z : Hash R} (h : IsLock z) (y : z.Val) : (swap P T M).put z y = swap P (update T z (some y)) M := by
  simp only [Notes.put, swap, Notes.mk.injEq, true_and]
  funext x
  by_cases e : x = z
  · subst e; simp [h]
  · simp [update_of_ne e]
theorem foldl_swap {ι : Type} {f : Notes R → ι → Notes R} (h : ∀ M a, f (swap P T M) a = swap P T (f M a)) (l : List ι) (M : Notes R) :
    l.foldl f (swap P T M) = swap P T (l.foldl f M) := by
  induction l generalizing M with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, h, ih, List.foldl_cons]
theorem path_swap (m s a x b g y) : (swap P T M).path C C' m s a x b g y = swap P T (M.path C C' m s a x b g y) := by
  simp only [Notes.path]
  rw [foldl_swap fun _ _ => put_swap (by exact id) _, put_swap (by exact id), put_swap (by exact id)]
theorem unlock_swap (σ : Setting R) (v i x z) : unlockO C C' early σ v i x z (swap P T M) = swap P T <$> unlockO C C' early σ v i x z M := by
  simp only [unlockO, if_true, map_bind, bind_assoc, pure_bind, map_pure, Bool.false_eq_true, if_false]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rows => congrArg _ (funext fun tables => congrArg pure ?_)))
  rw [foldl_swap fun _ _ => path_swap .., foldl_swap fun _ _ => put_swap (by exact id) _]
  cases z <;> rfl
/-- The locks that a list of passes sets. -/
def lockAll (σ : Setting R) (v : View p) (s : Secrets R) (P : Points' p) (T : Sets R) (L : List (Pos p × V5)) : Sets R :=
  L.foldl (fun T y => update T (.lock y.1.1 y.1.2.1 y.1.2.2 (σ.bunch C C' v s y.1.2.1 y.1.2.2 true)) (some (P (.step v) y.1.2.2 y.1.2.1 - y.2))) T
theorem unlock_late (σ : Setting R) (v i x z) (S : Side R) (A : Fin 16 → Option (Fm p.seeds × Option V5)) (hA : A i = some (x, z)) :
    (unlockO C C' late σ v i x z (swap P T M)).via (still ω S) =
      swap P (lockAll (C := C) (C' := C') σ v (secs ω (.step v)) P T (passList C' σ v A [i])) <$> (unlockO C C' early σ v i x z M).via (still ω S) := by
  simp only [unlockO, if_true, map_bind, bind_assoc, pure_bind, map_pure, Bool.false_eq_true, if_false, via_bind, still_secrets, via_pure]
  refine congrArg _ (funext fun rows => congrArg _ (funext fun tables => congrArg pure ?_))
  rw [foldl_swap fun _ _ => path_swap .., foldl_swap fun _ _ => put_swap (by exact id) _]
  generalize List.foldl _ _ _ = N
  cases z with
  | none => simp [passList, hA, lockAll]
  | some z =>
    simp only [passList, hA, lockAll, Option.elim_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.bind_some, List.foldl_map]
    show List.foldl _ (swap P T { N with passed := insert (attemptAt v i) N.passed }) _ = _
    generalize ({ N with passed := insert (attemptAt v i) N.passed } : Notes R) = N'
    generalize (v.list.signers \ C').toList = L
    induction L generalizing T with
    | nil => rfl
    | cons k L ih => rw [List.foldl_cons, List.foldl_cons, lock_swap (by trivial)]; exact ih
theorem leaves_congr {Q : Type} {A : Q → Type} {x : Prog Q A α} {I : α → Prop} (h : Leaves I x) {f f' : α → Prog Q A β} (e : ∀ a, I a → f a = f' a) :
    x >>= f = x >>= f' := by
  induction x with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
attribute [local irreducible] Leaves in
theorem unlock_answers (σ : Setting R) (v i x z) (S : Side R) :
    Leaves (·.answers = M.answers) ((unlockO C C' early σ v i x z M).via (still ω S)) :=
  leaves_via (leaves_mono (unlock_leaves early σ v i x z (Like.refl M)) fun _ h => h.answers) _
theorem unlocks_early (σ : Setting R) (l : Label p) : unlocks C C' early σ (swap P T M) l = swap P T <$> unlocks C C' early σ M l := by
  cases l with
  | commit | list => rfl
  | step v =>
    simp only [unlocks]
    generalize List.finRange 16 = L
    induction L generalizing M with
    | nil => rfl
    | cons i L ih =>
      simp only [List.foldlM_cons, map_bind]
      show Option.elim (M.answers v i) _ _ >>= _ = _
      cases M.answers v i with
      | none => exact ih
      | some y => simp only [Option.elim_some, unlock_swap, bind_map_left, ih]
def locksOf (σ : Setting R) (P : Points' p) (T : Sets R) (M : Notes R) : Label p → Sets R
  | .step v => lockAll (C := C) (C' := C') σ v (secs ω (.step v)) P T (passesOf C' σ M (.step v))
  | _ => T
attribute [local irreducible] Leaves in
theorem unlocks_late (σ : Setting R) (l : Label p) (S : Side R) : (unlocks C C' late σ (swap P T M) l).via (still ω S) =
    swap P (locksOf (C := C) (C' := C') (ω := ω) σ P T M l) <$> (unlocks C C' early σ M l).via (still ω S) := by
  cases l with
  | commit | list => rfl
  | step v =>
    simp only [unlocks, locksOf, passesOf, via_foldlM]
    generalize List.finRange 16 = L
    generalize hA : M.answers v = A
    induction L generalizing M T with
    | nil => rfl
    | cons i L ih =>
      simp only [List.foldlM_cons, map_bind]
      rw [show (swap P T M).answers v i = A i from congrFun hA i, show M.answers v i = A i from congrFun hA i]
      rcases e : A i with _ | ⟨x, z⟩
      · simp only [Option.elim_none, via_pure, pure_bind, ih hA]
        simp [passList, e]
      · simp only [Option.elim_some, unlock_late σ v i x z S A e, bind_map_left]
        have hl := unlock_answers (C := C) (C' := C') (ω := ω) (M := M) σ v i x z S
        generalize Prog.via (still ω S) (unlockO C C' early σ v i x z M) = q at hl ⊢
        refine leaves_congr hl fun N hN => ?_
        rw [ih (show N.answers v = A from (congrFun hN v).trans hA)]
        simp only [lockAll, passList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append]
theorem opening_swap (J : Job R) (j l) : opening C J (swap P T M) j l = swap P T (opening C J M j l) := by cases l <;> rfl
theorem terms_swap (g : Stage) (J : Job R) (j l u) : terms C C' ω g J (swap P T M) j l u = terms C C' ω g J M j l u := by cases l <;> rfl
theorem noted_swap (j l m z z') : noted (swap P T M) j l m z = swap (update P l (update (P l) j z)) T (noted M j l m z') := rfl
theorem note_swap {P' T'} (B : Board R) (j l J) : (swapB P T B).note C (swap P' T' M) j l J = swapB P' T' (B.note C M j l J) := by cases l <;> rfl
theorem closing_swap (S : Side R) (J l) : S.closing C J (swap P T M) l = S.closing C J M l := by cases l <;> rfl
theorem allows_swap (B : Board R) (x : Post R) : (swapB P T B).Allows C x = B.Allows C x := by
  cases x with
  | send j l J => cases l <;> rfl
  | _ => rfl
/-- Off the bodies of signers outside `C⁺`, a message reads neither the draw `w` nor the last change. -/
theorem dress_plain (b : Bool) (J : Job R) (S : Side R) (w j) (l : Label p) (m) (h : ∀ v, l = .step v → j ∈ C') :
    (dress C C' ⟨true, true, b⟩ J (secs ω l) w j l m).via (still ω S) = plainDress C C' ω J S j l m := by
  cases l with
  | commit | list => rfl
  | step v => simp only [plainDress, dress, if_pos (h v rfl)]
theorem dressT_plain (J : Job R) (S : Side R) (j) (l : Label p) (m) (h : ∀ v, l = .step v → j ∈ C') :
    dressT C C' ω J S j l m = Prod.fst <$> up (plainDress C C' ω J S j l m) := by
  cases l with
  | commit | list => rfl
  | step v => simp only [dressT, if_pos (h v rfl)]

/-! ## Code that reads no cell of the small hosts -/
def Away : Op R → Prop | .own _ => False | _ => True
theorem reads_any {Q : Type} {A : Q → Type} (x : Prog Q A α) : Reads (fun _ => True) x := by
  induction x with
  | ret => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem away_toOp (z : Table R) : Reads Away (toOp C' z) := by
  cases z with
  | rows a g => exact reads_ite (fun _ => reads_op trivial) fun _ => reads_op trivial
  | _ => exact reads_op trivial
theorem away_lift (x : With R Empty Nothing α) : Reads Away (lift C' x) :=
  reads_via (fun | .inl e, _ => e.elim | .inr z, _ => away_toOp z) (reads_any x)
theorem away_still {x : Ops R α} (h : Reads Away x) (S : Side R) : Reads (¬ Ours ·) (x.via (still ω S)) :=
  reads_via (fun z hz => by cases z <;> first | exact hz.elim | exact ⟨id, fun _ => trivial⟩ | trivial) h
theorem away_dress (J : Job R) (S : Side R) (j) (l : Label p) (m) (h : ∀ v, l = .step v → j ∈ C') : Reads (¬ Ours ·) (plainDress C C' ω J S j l m) := by
  refine away_still ?_ S
  cases l with
  | commit a =>
    simp only [dress, if_true]
    refine Reads.bind (reads_ite (fun _ => away_lift _) fun _ => trivial) fun _ => (away_toOp _).bind fun _ =>
      Reads.bind (reads_ite (fun _ => trivial) fun n => ?_) fun _ => Reads.bind (reads_ite (fun _ => Reads.map _ (reads_op trivial)) fun _ => trivial) fun _ => trivial
    simp only [streamsO, if_neg n]; exact away_lift _
  | list => trivial
  | step v =>
    simp only [dress, streamsO, if_pos (h v rfl)]
    exact (away_lift _).bind fun _ => (away_lift _).bind fun _ => trivial
theorem away_unlocks (σ : Setting R) (M : Notes R) (l : Label p) (S : Side R) : Reads (¬ Ours ·) ((unlocks C C' early σ M l).via (still ω S)) := by
  refine away_still ?_ S
  cases l with
  | step v =>
    refine reads_foldlM (fun M i => ?_) _ _
    cases M.answers v i with
    | none => trivial
    | some y =>
      simp only [Option.elim_some, unlockO, if_true]
      refine (away_lift _).bind fun _ => Reads.bind (Reads.bind ?_ fun _ => Reads.bind ?_ fun _ => reads_pure _) fun _ => reads_pure _
      exacts [reads_every fun _ => away_toOp _, reads_every fun _ => reads_op trivial]
  | _ => trivial

end MoulinTables.Two.Wire.Locks.Late
