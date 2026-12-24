import MoulinCores.Proof.Wire.Locks.Algebra

/-! # The boards and the middle boards, call by call -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Board R} {T : Tbl R}

theorem tab_look (z : Table R) (T : Tbl R) : lawWith tab (look z) T = ro Table.law z T := lawWith_call _ _ _
theorem secP_release (a : Name) (v : View) (T : Tbl R) : secP (.release a v) T = (ro Table.law (.secrets a v) T).bind fun r =>
    (ro Table.law (.hash (.weights a v)) r.2).map fun r' => ((r.1, r'.1), r'.2) := by
  simp only [secP, secretsOf, lawWith_seq, lawWith_pure, ← tab_look]; rfl

section Boards
variable {f : (j : p.Party) → (l : Label) → Job R → Notes R → With (R := R) Bytes (fun _ => Out) (l.Msg R × Notes R)}
theorem board_refuse {x : Post R} (h : ¬ B.Allows C x) : onTable (board C f) x (B, T) = .pure (x.refuse, B, T) := by
  simp only [onTable, under, board, if_neg h, lawWith_pure, PMF.pure_map]
theorem board_fix {a y} (h : B.Allows C (.fix a y)) :
    onTable (board C f) (.fix a y) (B, T) = .pure ((), { B with fixed := update B.fixed a (some y) }, T) := by
  simp only [onTable, under, board, if_pos h, lawWith_pure, PMF.pure_map]
theorem board_set {z y} (h : B.Allows C (.hash z)) (e : B.set z = some y) : onTable (board C f) (.hash z) (B, T) = .pure (some y, B, T) := by
  simp only [onTable, under, board, if_pos h, e, Option.elim, map_pure, lawWith_pure, PMF.pure_map]
theorem board_hash {z} (h : B.Allows C (.hash z)) (e : B.set z = none) :
    onTable (board C f) (.hash z) (B, T) = (ro Table.law (.hash z) T).map fun r => (some r.1, B, r.2) := by
  simp only [onTable, under, board, if_pos h, e, Option.elim, lawWith_map, ← tab_look, PMF.map_comp]; rfl
theorem board_send {j l J} (h : B.Allows C (.send j l J)) : onTable (board C f) (.send j l J) (B, T) =
    (lawWith tab (f j l J B.toNotes) T).map fun r => (r.1.1, { B with toNotes := r.1.2, jobs := update B.jobs l (some J) }, r.2) := by
  simp only [onTable, under, board, if_pos h, lawWith_map, PMF.map_comp]; rfl
end Boards

theorem pad_release {j a v J} (h : B.Allows C (.send j (.release a v) J)) :
    onTable (padBoard C C') (.send j (.release a v) J) (B, T) = (secP (.release a v) T).bind fun r => (unif (Last R)).bind fun u =>
      let m : Last R := if (crowd C J).erase j ⊆ B.who (.release a v) then
        J.total C C' r.1 (.release a v) - theirs C C' J r.1 a v - ∑ i ∈ (crowd C J).erase j, B.sent (.release a v) i else u
      (lawWith tab (cover C' J.setting r.1.1 j (.release a v) m) r.2).map fun o => (o.1, noted B j (.release a v) J m, o.2) := by
  rw [padBoard, board_send h]
  simp only [lawWith_seq, PMF.map_bind, lawWith_pure, PMF.pure_map]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_sample, PMF.bind_map]; rfl
theorem pad_plain {j l J} (hl : ∀ a v, l ≠ .release a v) (h : B.Allows C (.send j l J)) :
    onTable (padBoard C C') (.send j l J) (B, T) = (plainSend C C' B j l J).map fun m => (m, noted B j l J m, T) := by
  rw [padBoard, board_send h]
  cases l with
  | release a v => exact absurd rfl (hl a v)
  | _ =>
    refine ext_mean fun φ => ?_
    simp only [secretsOf, cover, pure_bind, mean_map, mean_lawWith_sample_seq, mean_lawWith_pure, plainSend, mean_bind', mean_pure']
    rfl
/-- The board with the true values of the attempt in its notes. -/
def learnt (B : Board R) (J : Job R) (l : Label) : Board R := { B with toNotes := J.notes B.toNotes l }
theorem lock_release {j a v J} (h : B.Allows C (.send j (.release a v) J)) :
    onTable (lockBoard C C') (.send j (.release a v) J) (B, T) = (secP (.release a v) T).bind fun r => (unif (Last R)).bind fun u =>
      let m : Last R := put (if (crowd C J).erase j ⊆ B.who (.release a v) then
        J.total C C' r.1 (.release a v) - theirs C C' J r.1 a v - ∑ i ∈ (crowd C J).erase j, B.sent (.release a v) i else u) (hid u)
      let B' := noted (learnt B J (.release a v)) j (.release a v) J m
      (covP C' J r.1.1 j a v m r.2).map fun o => (o.1, if (crowd C J).erase j ⊆ B.who (.release a v) ∧ J.True v then
        { B' with toNotes := B'.toNotes.unlock C C' J.setting r.1 a v (J.verdict C v) } else B', o.2) := by
  have hw : crowd C J ⊆ insert j (B.who (.release a v)) ↔ (crowd C J).erase j ⊆ B.who (.release a v) := subset_insert_iff
  rw [lockBoard, board_send h]
  refine ext_mean fun φ => ?_
  simp only [fake, mean_map, mean_lawWith_seq, mean_lawWith_pure, mean_bind, mean_lawWith_sample]
  refine congrArg _ (funext fun r => congrArg _ (funext fun u => ?_))
  have em : Label.hide (.release a v) (Label.gather J.setting.crew j (.release a v) fun O =>
      if (O \ C).erase j ⊆ (J.notes B.toNotes (.release a v)).who (.release a v) then
        (J.notes B.toNotes (.release a v)).total C' J.setting r.1 (.release a v) - ∑ i ∈ O ∩ C, term C' J.setting 0 0 r.1 i (.release a v) O -
          ∑ i ∈ (O \ C).erase j, (J.notes B.toNotes (.release a v)).sent (.release a v) i else u) u =
      put (if (crowd C J).erase j ⊆ B.who (.release a v) then J.total C C' r.1 (.release a v) - theirs C C' J r.1 a v -
        ∑ i ∈ (crowd C J).erase j, B.sent (.release a v) i else u) (hid u) := by
    refine (hide_eq a v _ u).trans (put_congr (fun t ht => ?_) _)
    show Prod.fst (if (crowd C J).erase j ⊆ B.who (.release a v) then _ else u) t = _
    split_ifs
    · have := notes_total (C := C) (C' := C') J h.2.2.2.1 B.toNotes r.1 a v ht
      simp only [Prod.fst_sub, Pi.sub_apply, this]; rfl
    · rfl
  rw [em]
  generalize put _ (hid u) = m
  unfold covP
  by_cases hj : j = lone C' J
  · rw [if_pos hj, if_pos (show j = R.keeper _ _ from hj), pure_bind, mean_lawWith_pure, mean_pure']
    congr 3
    by_cases c : (crowd C J).erase j ⊆ B.who (.release a v) ∧ J.True v
    · rw [if_pos c, if_pos (by simpa [crowd, Job.notes, subset_insert_iff] using c)]; rfl
    · rw [if_neg c, if_neg (by simpa [crowd, Job.notes, subset_insert_iff] using c)]; rfl
  · rw [if_neg hj, if_neg (show ¬ j = R.keeper _ _ from hj), mean_lawWith_seq]
    simp only [mean_lawWith_pure]
    refine congrArg _ (funext fun o => ?_)
    congr 3
    by_cases c : (crowd C J).erase j ⊆ B.who (.release a v) ∧ J.True v
    · rw [if_pos c, if_pos (by simpa [crowd, Job.notes, subset_insert_iff] using c)]; rfl
    · rw [if_neg c, if_neg (by simpa [crowd, Job.notes, subset_insert_iff] using c)]; rfl
theorem lock_plain {j l J} (hl : ∀ a v, l ≠ .release a v) (h : B.Allows C (.send j l J)) :
    onTable (lockBoard C C') (.send j l J) (B, T) = (plainSend C C' B j l J).map fun m => (m, noted (learnt B J l) j l J m, T) := by
  rw [lockBoard, board_send h]
  have e := fun sχ => notes_total_plain (C := C) (C' := C') J h.2.2.2.1 B.toNotes sχ sχ l hl
  cases l with
  | release a v => exact absurd rfl (hl a v)
  | _ =>
    refine ext_mean fun φ => ?_
    simp only [fake, secretsOf, cover, ite_self, pure_bind, bind_assoc, mean_map, mean_lawWith_sample_seq, mean_lawWith_pure, plainSend,
      mean_bind', mean_pure', e, Label.hide]
    rfl

/-! ## The middle boards -/
variable {S : St R} {K : Cells R} {mode : Mode}
theorem run_cell (c : Cell) (K : Cells R) : lawWith (ro (Cell.law R)) (cell c) K = ro (Cell.law R) c K := lawWith_call _ _ _
theorem mid_refuse {x : Post R} (h : ¬ S.B.Allows C x) (ws : List Touch) : host C C' ws mode x (S, K) = .pure (x.refuse, S, K) := by
  have : mid C C' ws mode x S = pure (x.refuse, S) := by
    induction ws with
    | nil => exact if_neg h
    | cons w ws ih => simp only [mid, List.foldr, touch, if_neg h, pure_bind] at ih ⊢; exact ih
  simp only [host, under, this, lawWith_pure, PMF.pure_map]
/-- No cell is touched at a call that is no Release. -/
theorem mid_other {x : Post R} (hx : ∀ j a v J, x ≠ .send j (.release a v) J) (ws : List Touch) :
    mid C C' ws mode x S = core C C' mode x S := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have : touch C C' w x S = pure () := by
      unfold touch; split_ifs
      · split <;> first | rfl | exact absurd rfl (hx _ _ _ _)
      · rfl
    simp only [mid, List.foldr, this, pure_bind] at ih ⊢; exact ih
theorem mid_fix {a y} (h : S.B.Allows C (.fix a y)) (ws : List Touch) : host C C' ws mode (.fix a y) (S, K) =
    .pure ((), { S with B := { S.B with fixed := update S.B.fixed a (some y) } }, K) := by
  have e : mid C C' ws mode (.fix a y) S = _ := mid_other (fun _ _ _ _ e => by cases e) ws
  simp only [host, under, e, core, if_pos h, lawWith_pure, PMF.pure_map]
theorem mid_set {z y} (h : S.B.Allows C (.hash z)) (e : S.B.set z = some y) (ws : List Touch) :
    host C C' ws mode (.hash z) (S, K) = .pure (some y, S, K) := by
  have e' : mid C C' ws mode (.hash z) S = _ := mid_other (fun _ _ _ _ e => by cases e) ws
  simp only [host, under, e', core, if_pos h, e, lawWith_pure, PMF.pure_map]
theorem mid_hash {z} (h : S.B.Allows C (.hash z)) (e : S.B.set z = none) (ws : List Touch) : host C C' ws mode (.hash z) (S, K) =
    (ro Table.law (.hash z) S.T).map fun r => (some r.1, { S with T := r.2, log := z :: S.log }, K) := by
  have e' : mid C C' ws mode (.hash z) S = _ := mid_other (fun _ _ _ _ e => by cases e) ws
  simp only [host, under, e', core, if_pos h, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem mid_plain {j l J} (hl : ∀ a v, l ≠ .release a v) (h : S.B.Allows C (.send j l J)) (ws : List Touch) :
    host C C' ws mode (.send j l J) (S, K) = (plainSend C C' S.B j l J).map fun m => (m, { S with B := noted S.B j l J m }, K) := by
  have e : mid C C' ws mode (.send j l J) S = _ := mid_other (fun _ a v _ e => hl a v (by cases e; rfl)) ws
  cases l with
  | release a v => exact absurd rfl (hl a v)
  | _ => simp only [host, under, e, core, if_pos h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem core_release {j a v J} (h : S.B.Allows C (.send j (.release a v) J)) :
    core C C' mode (.send j (.release a v) J) S = release C C' mode S j a v J := by simp only [core, if_pos h]

end MoulinCores.Wire.Locks
