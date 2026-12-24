import MoulinTables.Proof.Two.Wire.Locks.Steps
import MoulinTables.Proof.Wire.Locks.Rare.Tools

/-! # Bodies with no answer: a board that reads the stream of one signer late -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Dead
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (ω : Kept R) {α β : Type}

abbrev before' : Stage := ⟨true, false, false⟩
abbrev after' : Stage := ⟨true, true, false⟩
/-- The first signer outside `C⁺`, or `d` if there is none. -/
def lead (v : View p) (d : p.Party) : p.Party := if h : ∃ g, Apart C' v.list.signers g then h.choose else d
theorem apart_unique {S : Finset p.Party} {a b : p.Party} (h : Apart C' S a) (h' : Apart C' S b) : a = b := le_antisymm (h.2 b h'.1) (h'.2 a h.1)
theorem lead_eq {v : View p} {g : p.Party} (h : Apart C' v.list.signers g) (d) : lead C' v d = g := by
  rw [lead, dif_pos ⟨g, h⟩]; exact apart_unique C' (Exists.choose_spec (⟨g, h⟩ : ∃ g, Apart C' v.list.signers g)) h
def Void (J : Job R) (v : View p) (i : ℕ) : Prop := Released v i ∧ ¬ J.Live v i
abbrev Last (M : Notes R) (j : p.Party) (v : View p) : Prop := (v.list.signers \ C).erase j ⊆ M.who (.step v)
/-- The entries of bodies, as a message. -/
def bodies (j : p.Party) (v : View p) (b : Fin 16 → Body R) : (Label.step v).Msg R := Label.gather j (.step v) fun _ => (0, b)
def wrap (j : p.Party) (v : View p) (b : Fin 16 → Body R × Vec 5 Fq) : (Label.step v).Msg R × Bare R :=
  (bodies j v fun i => (b i).1, fun i => (b i).2, 0)
/-- The locked points. -/
def pointsC (J : Job R) (S : Side R) (j : p.Party) (v : View p) : Code R (Bare R) :=
  (if j ∈ C' then lift C' (bare C C' J.setting {} (secs ω (.step v)) j (.step v)) else (·, 0) <$> each 16 fun i =>
    if Released v i then (J.setting.response C' v J.values i j + ·) <$> op (.own (.lock v i j)) else pure 0).via (still ω S)
def streamsC (J : Job R) (S : Side R) (j : p.Party) (v : View p) : Code R ((Label.step v).Msg R × Bare R) :=
  (streamsO C C' J.setting (secs ω (.step v)) j (.step v)).via (still ω S)
/-- All that follows the message. -/
def tailC (j : p.Party) (l : Label p) (J : Job R) (B : Board R) (S : Side R) (out : l.Msg R × Bare R) (M : Notes R) :
    Code R ((l.Msg R × Bare R) × Board R × Side R) := do
  let M ← (unlocks C C' before' J.setting M l).via (still ω S)
  pure (out, B.note C M j l J, S.closing C J M l)
/-- One stream of the first signer outside `C⁺`, with no part over the terms of a body with no answer. -/
def shortOne (eager : Bool) (J : Job R) (j : p.Party) (v : View p) (i : Fin 16) : Code R (Body R × Vec 5 Fq) := if Released v i then do
    let a : Body R ← (if J.Live v i then cell (.terms v i j) else if eager then cell (.terms v i j) >>= fun _ => pure 0 else pure 0)
    pure (a, ← cell (.point v i j))
  else pure 0
/-- The parts that were left out, read at the last message. -/
def lateC (J : Job R) (j : p.Party) (v : View p) : Code R (Fin 16 → Body R) :=
  each 16 fun i => if Void J v i then cell (.terms v i (lead C' v j)) else sample (unif (Body R))
def stepC (eager : Bool) (j : p.Party) (v : View p) (J : Job R) (B : Board R) (S : Side R) :
    Code R (((Label.step v).Msg R × Bare R) × Board R × Side R) := do
  let l := Label.step v; let S := S.naming J l; let M := opening C J B.toNotes j l
  let u ← sample (uniform l)
  let z ← pointsC C C' ω J S j v
  let b ← (if Apart C' v.list.signers j then wrap j v <$> each 16 (shortOne eager J j v) else streamsC C C' ω J S j v)
  let y ← (if Last C B.toNotes j v then lateC C' J j v else pure 0)
  let m := terms C C' ω before' J M j l u + bodies j v fun i => if Void J v i then y i else 0
  tailC C C' ω j l J B S ((m, z) + b) (noted M j l m z.1)
def midRun (eager : Bool) : (x : Post R) → Board R × Side R → Code R (x.Reply × Board R × Side R)
  | .send j (.step v) J, s => if s.1.Allows C (.send j (.step v) J) ∧ ¬ s.1.broken then stepC C C' ω eager j v J s.1 s.2
      else full C C' ω after' (.send j (.step v) J) s
  | x, s => full C C' ω after' x s
abbrev mid (eager : Bool) : Rig R := { rig C C' ω after' with run := midRun C C' ω eager }

theorem blur_each {n : ℕ} {f f' : Fin n → Code R α} (h : ∀ i, Blur Slot.law (f i) (f' i)) : Blur Slot.law (each n f) (each n f') := by
  induction n with
  | zero => exact MoulinCores.Blur.refl _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).left _
theorem blur_mid (x : Post R) (s : Board R × Side R) : Blur Slot.law (midRun C C' ω true x s) (midRun C C' ω false x s) := by
  unfold midRun
  split
  swap; · exact MoulinCores.Blur.refl _
  split_ifs; swap; · exact MoulinCores.Blur.refl _
  refine MoulinCores.Blur.right _ fun u => MoulinCores.Blur.right _ fun z => MoulinCores.Blur.left ?_ _
  split_ifs; swap; · exact MoulinCores.Blur.refl _
  refine MoulinCores.Blur.left (blur_each fun i => ?_) _
  unfold shortOne
  split_ifs <;> first | exact MoulinCores.Blur.refl _ | contradiction | exact MoulinCores.Blur.left (MoulinCores.Blur.drop _ _) _
theorem mid_le : (mid C C' ω true).Le C' ω (mid C C' ω false) := (Rig.le_of_blur (mid C C' ω true) _ (blur_mid C C' ω)).1

/-! ## A message on a view, in the two stages -/
theorem send_step (d : Bool) (j : p.Party) (v : View p) (J : Job R) (B : Board R) (S : Side R) :
    sendC C C' ω ⟨true, d, false⟩ j (.step v) J B S = (do
      let l := Label.step v; let S := S.naming J l; let M := opening C J B.toNotes j l
      let u ← sample (uniform l); let _ ← sample (unif (Fin 16 → Vec 5 Fq))
      let z ← pointsC C C' ω J S j v; let b ← streamsC C C' ω J S j v
      let m := terms C C' ω ⟨true, d, false⟩ J M j l u
      tailC C C' ω j l J B S ((m, z) + b) (noted M j l m z.1)) := by
  simp only [sendC, dress, via_bind, via_pure, bind_assoc, pure_bind, Bool.false_eq_true, if_false]
  rfl
theorem streams_out {j : p.Party} (h : j ∉ C') (J : Job R) (S : Side R) (v : View p) :
    streamsC C C' ω J S j v = wrap j v <$> each 16 fun i => if Released v i then ownC S (.body v i j) else pure 0 := by
  simp only [streamsC, streamsO, if_neg h, via_map, via_each]
  refine congrArg₂ _ rfl (congrArg _ (funext fun i => ?_))
  split_ifs; exacts [still_op ω S _, rfl]

/-! ## The terms that were sent are read by `terms` alone -/
def resent (M : Notes R) (x : (l : Label p) → p.Party → l.Msg R) : Notes R := { M with sent := x }
def rebase (B : Board R) (x : (l : Label p) → p.Party → l.Msg R) : Board R := { B with toNotes := resent B.toNotes x }
theorem path_resent (M : Notes R) (x m s a y b g t) : (resent M x).path C C' m s a y b g t = resent (M.path C C' m s a y b g t) x := by
  simp only [Notes.path]
  rw [List.foldl_hom (f := (resent · x)) (g₁ := fun M i => M.put (.first a g i (y i) (m.labelAt C' s g y i)) (t.1 i (y i) - (s.1 g).2.2.2.step i (y i)))
    (H := fun _ _ => rfl)]
  rfl
theorem unlock_resent (σ : Setting R) (v i y z) (M : Notes R) (x) :
    unlockO C C' before' σ v i y z (resent M x) = (resent · x) <$> unlockO C C' before' σ v i y z M := by
  have key {γ : Type} {f : Notes R → γ → Notes R} (l : List γ) (M : Notes R) (h : ∀ M a, f (resent M x) a = resent (f M a) x) :
      l.foldl f (resent M x) = resent (l.foldl f M) x := List.foldl_hom (f := (resent · x)) (H := h)
  simp only [unlockO, if_true, map_bind, map_pure, bind_assoc, pure_bind, Bool.false_eq_true, if_false]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rows => congrArg _ (funext fun tables => congrArg _ ?_)))
  rw [key _ _ fun M g => path_resent C C' M x .., key]
  · cases z <;> rfl
  · exact fun _ _ => rfl
theorem unlocks_resent (σ : Setting R) (M : Notes R) (x l) : unlocks C C' before' σ (resent M x) l = (resent · x) <$> unlocks C C' before' σ M l := by
  cases l with
  | commit a | list l => rfl
  | step v =>
    simp only [unlocks]
    generalize List.finRange 16 = L
    induction L generalizing M with
    | nil => rfl
    | cons i L ih =>
      simp only [List.foldlM_cons, map_bind]
      show ((M.answers v i).elim _ _ >>= _) = _
      cases M.answers v i with
      | none => exact ih M
      | some y => simp only [Option.elim_some, unlock_resent, bind_map_left, ih]
theorem tail_resent (j l J) (B : Board R) (S out M x y) :
    tailC C C' ω j l J (rebase B y) S out (resent M x) = (fun r => (r.1, rebase r.2.1 x, r.2.2)) <$> tailC C C' ω j l J B S out M := by
  simp only [tailC, unlocks_resent, via_map, bind_map_left, map_bind, map_pure]
  refine congrArg _ (funext fun M => ?_)
  cases l <;> rfl
theorem allows_rebase (B : Board R) (y) (x : Post R) : (rebase B y).Allows C x ↔ B.Allows C x := by
  rcases x with z | ⟨j, _ | _ | _, J⟩ | _ <;> rfl

/-! ## What the parts read -/
def NoTerms : Slot R → Prop | .terms .. => False | _ => True
def NoBody : Op R → Prop | .own (.body ..) => False | _ => True
theorem reads_any {Q : Type} {A : Q → Type} (x : Prog Q A α) : Reads (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem reads_cell {A : Slot R → Prop} {c : Slot R} (h : A c) : Reads A (cell c) := ⟨h, fun _ => trivial⟩
theorem noBody_toOp (z : Table R) : Reads NoBody (toOp C' z) := by
  cases z with
  | rows a g => exact reads_ite (fun _ => reads_op trivial) fun _ => reads_op trivial
  | _ => exact reads_op trivial
theorem noBody_lift (x : With R Empty Nothing α) : Reads NoBody (lift C' x) :=
  reads_via (fun | .inl e, _ => e.elim | .inr z, _ => noBody_toOp C' z) (reads_any x)
theorem noTerms_still {x : Ops R α} (h : Reads NoBody x) (S : Side R) : Reads NoTerms (x.via (still ω S)) := by
  refine reads_via (fun z hz => ?_) h
  cases z with
  | own y =>
    refine reads_ite (fun _ => ?_) fun _ => trivial
    cases y with
    | body v i k => exact hz.elim
    | _ => exact reads_cell trivial
  | rows | tables | hash => exact reads_cell trivial
  | _ => trivial
theorem noTerms_points (J : Job R) (S j v) : Reads NoTerms (pointsC C C' ω J S j v) := by
  unfold pointsC
  exact noTerms_still ω (reads_ite (fun _ => noBody_lift C' _) fun _ => Reads.map _ (reads_each fun _ =>
    reads_ite (fun _ => Reads.map _ (reads_op (by trivial))) fun _ => by trivial)) S
theorem noTerms_tail (j l J) (B : Board R) (S out M) : Reads NoTerms (tailC C C' ω j l J B S out M) := by
  refine (noTerms_still ω ?_ S).bind fun _ => by trivial
  cases l with
  | commit | list => trivial
  | step v =>
    refine reads_foldlM (fun M i => ?_) _ _
    cases M.answers v i with
    | none => trivial
    | some y =>
      simp only [Option.elim_some, unlockO, if_true]
      refine (noBody_lift C' _).bind fun _ => Reads.bind (Reads.bind ?_ fun _ => Reads.bind ?_ fun _ => by trivial) fun _ => by trivial
      exacts [reads_every fun _ => noBody_toOp C' _, reads_every fun _ => reads_op (by trivial)]
theorem noTerms_commit (d : Bool) (J : Job R) (S s w j a m) :
    Reads NoTerms ((dress C C' ⟨true, d, false⟩ J s w j (.commit a) m).via (still ω S)) := by
  have st : Reads NoBody (streamsO C C' J.setting s j (.commit a)) := by
    simp only [streamsO]
    exact reads_ite (fun _ => Reads.map _ (reads_every fun _ => reads_op (by trivial))) fun _ => noBody_lift C' _
  simp only [dress, if_true]
  refine noTerms_still ω ?_ S
  exact (reads_ite (fun _ => noBody_lift C' _) fun _ => by trivial).bind fun _ => (noBody_toOp C' _).bind fun _ =>
    (reads_ite (fun _ => by trivial) fun _ => st).bind fun _ => (reads_ite (fun _ => Reads.map _ (reads_op (by trivial))) fun _ => by trivial).bind
      fun _ => by trivial
/-- The streams of a signer read its own cells. -/
theorem reads_streams (J : Job R) (S j v) : Reads (fun c => NoTerms c ∨ ∃ i, c = .terms v i j) (streamsC C C' ω J S j v) := by
  by_cases h : j ∈ C'
  · refine MoulinTables.Wire.Locks.reads_mono (fun _ => .inl) (noTerms_still ω ?_ S)
    simp only [streamsO, if_pos h]; exact noBody_lift C' _
  · rw [streams_out C C' ω h]
    refine Reads.map _ (reads_each fun i => reads_ite (fun _ => reads_ite (fun _ => ?_) fun _ => by trivial) fun _ => by trivial)
    exact (reads_cell (.inr ⟨i, rfl⟩)).bind fun _ => (reads_cell (.inl trivial)).bind fun _ => by trivial

end MoulinTables.Two.Wire.Locks.Dead
