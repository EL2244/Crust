import MoulinTables.Proof.Two.Wire.Locks.Late.Obeys

/-! # The board with late locks is the common board around the last small host -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Late
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur coupled_maps coupled_binds coupled_seq coupled_left coupled_right)
open MoulinCores.Wire.Locks (Reads)
open _root_.MoulinTables.Wire.Locks (blur_of_drawn reads_couple reads_mono coupled_and)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β : Type} {B : Board R} {S : Side R} {J : Job R} {j : p.Party} {v : View p}
  {X : Kept' p} {K K' : Cells R} {P : Points' p}

/-! ## The two sides, with reads in one order -/
def readPoints (v : View p) (j : p.Party) : Code R (Fin 16 → V5) := each 16 fun i => if Released v i then getPoint (v, i, j) else pure 0
def readMarks (v : View p) (j : p.Party) : Code R (Fin 16 → V5) := each 16 fun i => if Released v i then getMark (v, i, j) else pure 0
def dressR (j : p.Party) (v : View p) (m : (Label.step v).Msg R) : Code R ((Label.step v).Msg R × Bare R) := do
  let τ ← readTerms v j; let b ← readPoints v j; let w ← readMarks v j
  pure (joined j v m τ fun i => w i + b i)
def dressLate (j : p.Party) (v : View p) (m : (Label.step v).Msg R) : Code R (((Label.step v).Msg R × Bare R) × (Fin 16 → V5)) := do
  let τ ← readTerms v j; let b ← readPoints v j; let w ← sample (unif (Fin 16 → V5))
  let z := fun i : Fin 16 => if Released v i then w i else 0
  pure (joined j v m τ fun i => z i + b i, z)
variable (C C' ω) in
def formR (J : Job R) (S : Side R) (j : p.Party) : (l : Label p) → l.Msg R → Code R (l.Msg R × Bare R)
  | .step v, m => if j ∈ C' then Prod.fst <$> plainDress C C' ω J S j (.step v) m else dressR j v m
  | l, m => Prod.fst <$> plainDress C C' ω J S j l m
variable (C C' ω) in
def formLate (J : Job R) (S : Side R) (j : p.Party) : (l : Label p) → l.Msg R → Code R ((l.Msg R × Bare R) × (Fin 16 → V5))
  | .step v, m => if j ∈ C' then plainDress C C' ω J S j (.step v) m else dressLate j v m
  | l, m => plainDress C C' ω J S j l m
theorem points_now {a : Fin 16 → Four R} (h : ∀ i, Holds K v j i (a i)) :
    lawWith (ro Slot.law) (readPoints v j) K = .pure (fun i => if Released v i then (a i).2.1 else 0, K) := each_if 0 fun i => point_some (h i).2.1
theorem marks_now {a : Fin 16 → Four R} (h : ∀ i, Holds K v j i (a i)) :
    lawWith (ro Slot.law) (readMarks v j) K = .pure (fun i => if Released v i then (a i).2.2.2 else 0, K) :=
  each_if 0 fun i => by obtain ⟨_, e⟩ := (h i).2.2.2; rw [mark_some e]
def passAll (X : Kept' p) (L : List (Pos p × V5)) : Kept' p := L.foldl (fun X y => update X y.1 (some y.2)) X
theorem pass_right (L : List (Pos p × V5)) (X : Kept' p) :
    (L.forM fun y => (fun _ => ()) <$> small (.pass y.1 y.2)).serve (atop (right (R := R) false)) X = pure ((), passAll X L) := by
  induction L generalizing X with
  | nil => rfl
  | cons y L ih => exact ih _
theorem dress_right {l : Label p} (X : Kept' p) : ∃ d : l.Msg R → Code R (l.Msg R × Bare R),
    (∀ m, (dressT C C' ω J S j l m).serve (atop (right false)) X = (·, X) <$> d m) ∧ ∀ m, Blur Slot.law (d m) (formR C C' ω J S j l m) := by
  by_cases c : ∀ v, l = .step v → j ∈ C'
  · refine ⟨fun m => Prod.fst <$> plainDress C C' ω J S j l m,
      fun m => by rw [dressT_plain _ _ _ _ _ c, serve_map, serve_up, Functor.map_map, Functor.map_map], fun m => ?_⟩
    cases l with
    | step v => simp only [formR, if_pos (c v rfl)]; exact .refl _
    | _ => exact .refl _
  obtain ⟨v, rfl, hj⟩ : ∃ v, l = .step v ∧ j ∉ C' := by simpa using c
  refine ⟨fun m => do
    let τ ← readTerms v j
    let y ← each 16 fun i => if Released v i then (do let w ← getMark (v, i, j); let b ← getPoint (v, i, j); pure (w + b)) else pure 0
    pure (joined j v m τ y), fun m => ?_, fun m => ?_⟩
  · simp only [dressT, if_neg hj, serve_seq, serve_up, bind_map_left, map_bind, serve_pure, map_pure]
    refine congrArg _ (funext fun τ => ?_)
    rw [each_still (g := fun i => if Released v i then (do let w ← getMark (v, i, j); let b ← getPoint (v, i, j); pure (w + b)) else pure 0) fun i => ?_,
      bind_map_left]
    split_ifs
    · simp only [serve_small, right, ahead, Bool.false_eq_true, if_false, pure_bind, map_bind, map_pure]
    · rfl
  · simp only [formR, if_neg hj]
    refine blur_of_drawn (grab v j) fun K r hr => ?_
    have g := grab_holds hr
    simp only [dressR, lawWith_seq, terms_now g, points_now g, marks_now g, PMF.pure_bind, lawWith_pure]
    rw [each_if (a := fun i => (r.1 i).2.2.2 + (r.1 i).2.1) 0 fun i => by
      obtain ⟨_, e⟩ := (g i).2.2.2
      rw [lawWith_seq, mark_some e, PMF.pure_bind, lawWith_seq, point_some (g i).2.1, PMF.pure_bind]; rfl, PMF.pure_bind]
    refine congrArg (fun x => PMF.pure (x, r.2)) (congrArg _ (funext fun i => ?_))
    dsimp only; split_ifs <;> simp
variable (C C' ω) in
def rightRun (x : Post R) (s : (Board R × Side R) × Kept' p) : Code R (x.Reply × (Board R × Side R) × Kept' p) := match x with
  | .send j l J => if s.1.1.Allows C (.send j l J) ∧ ¬ s.1.1.broken then
      (fun r => (r.1, r.2, passAll s.2 (passesOf C' J.setting (opening C J s.1.1.toNotes j l) l))) <$>
        sendG C C' ω j l J s.1.1 s.1.2 (formR C C' ω J (s.1.2.naming J l) j l)
    else (rigOf C C' ω (right false)).run (.send j l J) s
  | x => (rigOf C C' ω (right false)).run x s
theorem blur_rightRun (x : Post R) (s) : Blur Slot.law ((rigOf C C' ω (right false)).run x s) (rightRun C C' ω x s) := by
  obtain ⟨⟨B, S⟩, X⟩ := s
  cases x with
  | send j l J =>
    simp only [rightRun]
    split_ifs with c
    · obtain ⟨d, d₁, d₂⟩ := dress_right (C := C) (C' := C') (ω := ω) (S := S.naming J l) (J := J) (j := j) (l := l) X
      simp only [core, if_pos c, serve_sendT d₁ (pass_right _ X), Functor.map_map]
      exact blur_map _ (blur_sendG d₂)
    · exact .refl _
  | _ => exact .refl _
variable (C C' ω) in
def sendH (j : p.Party) (l : Label p) (J : Job R) (B : Board R) (S : Side R) (d : l.Msg R → Code R ((l.Msg R × Bare R) × (Fin 16 → V5))) :
    Code R ((l.Msg R × Bare R) × Board R × Side R) := do
  let S := S.naming J l; let M := opening C J B.toNotes j l
  let u ← sample (uniform l); let m := terms C C' ω early J M j l u
  let r ← d m
  let M ← (unlocks C C' late J.setting (noted M j l m r.2) l).via (still ω S)
  pure (r.1, B.note C M j l J, S.closing C J M l)
variable (C C' ω) in
def lateRun (x : Post R) (s : Board R × Side R) : Code R (x.Reply × Board R × Side R) := match x with
  | .send j l J => if Inv C s.1 s.2 ∧ s.1.Allows C (.send j l J) ∧ ¬ s.1.broken then sendH C C' ω j l J s.1 s.2 (formLate C C' ω J (s.2.naming J l) j l)
    else full C C' ω late (.send j l J) s
  | x => full C C' ω late x s
theorem blur_late {l : Label p} (h : Inv C B S) (a : B.Allows C (.send j l J)) (m) : Blur Slot.law
    (sample (unif (Fin 16 → V5)) >>= fun w => (dress C C' late J (secs ω l) w j l m).via (still ω (S.naming J l))) (formLate C C' ω J (S.naming J l) j l m) := by
  by_cases c : ∀ v, l = .step v → j ∈ C'
  · simp only [dress_plain true J _ _ j l m c]
    have : formLate C C' ω J (S.naming J l) j l m = plainDress C C' ω J (S.naming J l) j l m := by
      cases l with
      | step v => simp only [formLate, if_pos (c v rfl)]
      | _ => rfl
    rw [this]; exact Blur.drop _ _
  obtain ⟨v, rfl, hj⟩ : ∃ v, l = .step v ∧ j ∉ C' := by simpa using c
  simp only [formLate, dress, if_neg hj, if_true, pure_bind, via_bind, streams_form h a hj, via_pure, bind_map_left]
  refine blur_of_drawn (grab v j) fun K r hr => ?_
  have g := grab_holds hr
  simp only [dressLate, lawWith_seq, terms_now g, points_now g, bodies_now g, PMF.pure_bind, lawWith_pure, lawWith_sample, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun w => congrArg (fun x => PMF.pure ((x, _), r.2)) ((joined_eq ..).trans ?_))
  refine congrArg₂ _ (funext fun i => ?_) (funext fun i => ?_) <;> split_ifs <;> rfl
theorem blur_lateRun (x : Post R) (s) : Blur Slot.law (full C C' ω late x s) (lateRun C C' ω x s) := by
  obtain ⟨B, S⟩ := s
  cases x with
  | send j l J =>
    simp only [lateRun]
    split_ifs with c
    · rw [full_send c.2]
      have : sendC C C' ω late j l J B S = sendH C C' ω j l J B S fun m =>
          sample (unif (Fin 16 → V5)) >>= fun w => (dress C C' late J (secs ω l) w j l m).via (still ω (S.naming J l)) := by
        simp only [sendC, sendH, bind_assoc]; rfl
      rw [this]
      exact Blur.right _ fun _ => (blur_late c.1 c.2.1 _).left _
    · exact .refl _
  | _ => exact .refl _

/-! ## The relation -/
def IsMark : Slot R → Prop | .spot (.body ..) => True | _ => False
def Off (K K' : Cells R) : Prop := ∀ c, ¬ IsMark c → K c = K' c
abbrev markOf (K : Cells R) (y : Pos p) : Option V5 := (Trio K y).2.2
theorem off_couple {x : Code R α} (h : Reads (¬ IsMark ·) x) (e : Off K K') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Off r.2 r'.2 ∧ markOf r.2 = markOf K) 1 0 (lawWith (ro Slot.law) x K) (lawWith (ro Slot.law) x K') :=
  (reads_couple h e).mono (fun _ _ c => ⟨c.1, c.2.1, funext fun y => congrArg (Option.map Prod.snd) (c.2.2 (markCell y) (not_not.2 trivial)).1⟩) le_rfl le_rfl
theorem away_mark {x : Code R α} (h : Reads (¬ Ours ·) x) : Reads (¬ IsMark ·) x :=
  reads_mono (fun c hc m => hc (by rcases c with _ | y | _ | _ | _ | _ <;> first | exact m.elim | (cases y <;> first | exact m.elim | trivial))) h
theorem marks_new {n : ℕ} (y : Fin n → Pos p) (inj : Injective y) (Q : Fin n → Prop) (new : ∀ i, Q i → markOf K (y i) = none) :
    Coupled (fun r w => (r.1 = fun i => if Q i then w i else 0) ∧ Off r.2 K ∧ (∀ i, Q i → markOf r.2 (y i) = some (w i)) ∧
      ∀ z, (∀ i, Q i → y i ≠ z) → markOf r.2 z = markOf K z) 1 0
      (lawWith (ro Slot.law) (each n fun i => if Q i then getMark (y i) else pure 0) K) (each n fun _ => unif V5) := by
  induction n generalizing K with
  | zero => exact Coupled.pure ⟨Subsingleton.elim _ _, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have one : Coupled (fun r w => (r.1 = if Q 0 then w else 0) ∧ Off r.2 K ∧ (Q 0 → markOf r.2 (y 0) = some w) ∧
        ∀ z, (Q 0 → y 0 ≠ z) → markOf r.2 z = markOf K z) 1 0 (lawWith (ro Slot.law) (if Q 0 then getMark (y 0) else pure 0) K) (unif V5) := by
      split_ifs with e
      · rw [mark_new (new 0 e) (.refl _)]
        conv_rhs => rw [← PMF.bind_pure (unif V5)]
        refine coupled_binds _ fun w _ => coupled_left _ fun b _ => Coupled.pure ⟨rfl, fun c hc => update_of_ne (fun q : c = markCell _ => hc (q ▸ trivial)) _ _,
          fun _ => by simp only [markOf, comp_apply, trio_mark, update_self]; rfl, fun z hz => ?_⟩
        simp only [markOf, comp_apply, trio_mark, update_of_ne (hz e).symm]
      · conv_rhs => rw [← PMF.bind_pure (unif V5)]
        exact coupled_right _ fun w _ => Coupled.pure ⟨rfl, fun _ _ => rfl, (absurd · e), fun _ _ => rfl⟩
    have ne (i : Fin n) : y 0 ≠ y i.succ := fun e => Fin.succ_ne_zero i (inj e).symm
    rw [each_succ, each_succ, lawWith_seq]
    refine coupled_seq one ?_
    rintro ⟨a, K₁⟩ w ⟨a₁, a₂, a₃, a₄⟩
    rw [lawWith_seq]
    refine coupled_seq (ih (K := K₁) (fun i => y i.succ) (fun _ _ e => Fin.succ_injective _ (inj e)) (fun i => Q i.succ)
      fun i e => (a₄ _ fun _ => ne i).trans (new _ e)) ?_
    rintro ⟨b, K₂⟩ w' ⟨b₁, b₂, b₃, b₄⟩
    refine Coupled.pure ⟨funext fun i => ?_, fun c hc => (b₂ c hc).trans (a₂ c hc), fun i e => ?_, fun z hz => (b₄ z fun i => hz i.succ).trans (a₄ z (hz 0))⟩
    · cases i using Fin.cases with
      | zero => exact a₁
      | succ i => exact congrFun b₁ i
    · cases i using Fin.cases with
      | zero => exact (b₄ _ fun i _ => (ne i).symm).trans (a₃ e)
      | succ i => exact b₃ i e
theorem form_couple {l : Label p} (e : Off K K') (new : ∀ v i, l = .step v → markOf K (v, i, j) = none) (m) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Off r.2 r'.2 ∧ ∀ v (i : Fin 16) k, markOf r.2 (v, i, k) =
      if l = .step v ∧ j ∉ C' ∧ Released v i ∧ k = j then some (r'.1.2 i) else markOf K (v, i, k)) 1 0
      (lawWith (ro Slot.law) (formR C C' ω J S j l m) K) (lawWith (ro Slot.law) (formLate C C' ω J S j l m) K') := by
  by_cases c : ∀ v, l = .step v → j ∈ C'
  · have : formR C C' ω J S j l m = Prod.fst <$> plainDress C C' ω J S j l m ∧ formLate C C' ω J S j l m = plainDress C C' ω J S j l m := by
      cases l with
      | step v => simp only [formR, formLate, if_pos (c v rfl), and_self]
      | _ => exact ⟨rfl, rfl⟩
    rw [this.1, this.2, lawWith_map, ← PMF.map_id (lawWith _ _ K')]
    exact Coupled.map ((off_couple (away_mark (away_dress J S j l m c)) e).mono (fun _ _ q => ⟨congrArg Prod.fst q.1, q.2.1, fun v i k => by
      rw [if_neg fun n => n.2.1 (c v n.1)]; exact congrFun q.2.2 _⟩) le_rfl le_rfl)
  obtain ⟨v, rfl, hj⟩ : ∃ v, l = .step v ∧ j ∉ C' := by simpa using c
  simp only [formR, formLate, if_neg hj, dressR, dressLate, lawWith_seq, lawWith_pure, lawWith_sample, PMF.bind_map, comp_def]
  refine coupled_seq (off_couple (away_mark (away_terms v j)) e) ?_
  rintro ⟨τ, K₁⟩ ⟨_, K₁'⟩ ⟨rfl, e₁, m₁⟩
  have rp : Reads (¬ IsMark ·) (readPoints (R := R) v j) := reads_each fun i => by split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]
  refine coupled_seq (off_couple rp e₁) ?_
  rintro ⟨b, K₂⟩ ⟨_, K₂'⟩ ⟨rfl, e₂, m₂⟩
  dsimp only at m₁ m₂ e₂ ⊢
  rw [unif_pi]
  refine coupled_seq (marks_new (K := K₂) (fun i => (v, i, j)) (fun _ _ q => by cases q; rfl) _ fun i _ => by rw [m₂, m₁]; exact new v i rfl) ?_
  rintro ⟨_, K₃⟩ w ⟨rfl, a₂, a₃, a₄⟩
  refine Coupled.pure ⟨rfl, fun c hc => (a₂ c hc).trans (e₂ c hc), fun u i k => ?_⟩
  split_ifs with n
  · obtain ⟨q, -, r, rfl⟩ := n
    cases q; rw [a₃ i r]; exact congrArg some (if_pos r).symm
  · rw [a₄ _ fun i' r q => n (by cases q; exact ⟨rfl, hj, r, rfl⟩), m₂, m₁]
variable (C C' ω) in
/-- The values that stand over the locks. -/
def lockSet (N : Name → Option (Named R)) (P : Points' p) (X : Kept' p) : Sets R
  | .lock v i j k => (X (v, i, j)).bind fun r =>
      if k = ((N (attemptAt v i)).getD {}).bunch C C' (hid ω (attemptAt v i)) (attemptAt v i) j true then some (P (.step v) j i - r) else none
  | _ => none
variable (C C') in
structure Tied (B : Board R) (S : Side R) (X : Kept' p) (K : Cells R) (P : Points' p) : Prop where
  inv : Inv C B S
  marks : ∀ v (i : Fin 16) j, j ∉ C' → j ∈ B.who (.step v) → Released v i → markOf K (v, i, j) = some (P (.step v) j i)
  new : ∀ v i j, j ∉ B.who (.step v) → markOf K (v, i, j) = none
  kept : ∀ v i j r, X (v, i, j) = some r → j ∉ C' ∧ j ∈ B.who (.step v) ∧ Released v i ∧ tieKey R C' (attemptAt v i) j true ∈ S.opened ∧
    S.named (attemptAt v i) ≠ none
variable (C C' ω) in
def RightRel (t : ((Board R × Side R) × Kept' p) × Cells R) (s : (Board R × Side R) × Cells R) : Prop :=
  ∃ P, s.1.1 = swapB P (lockSet C C' ω t.1.1.2.named P t.1.2) t.1.1.1 ∧ s.1.2 = t.1.1.2 ∧ Off t.2 s.2 ∧ Tied C C' t.1.1.1 t.1.1.2 t.1.2 t.2 P
theorem Tied.side (h : Tied C C' B S X K P) {S' : Side R} (n : S'.named = S.named) (o : S'.opened = S.opened) {K₁ : Cells R} (m : markOf K₁ = markOf K) :
    Tied C C' B S' X K₁ P := ⟨h.inv.side n o, m ▸ h.marks, m ▸ h.new, n ▸ o ▸ h.kept⟩
theorem hashG_congr {rd rd' : (y : Spot p) → Code R (y.Val R)} {z : Hash R} (h : S.pointAt C C' ω (spotOf z) = z → rd (spotOf z) = rd' (spotOf z)) :
    hashG C C' ω rd z S = hashG C C' ω rd' z S := by
  unfold hashG
  by_cases e : S.pointAt C C' ω (spotOf z) = z
  · rw [h e]
  · simp only [if_neg e]
theorem hash_reads (z : Hash R) : Reads (¬ IsMark ·) (hashC C C' ω z S) ∧ Leaves (fun r => r.2.named = S.named ∧ r.2.opened = S.opened) (hashC C C' ω z S) := by
  have plain : Reads (¬ IsMark ·) (cell (.plain z)) := ⟨id, fun _ => trivial⟩
  unfold hashC
  by_cases c : (spotOf z).Mine R C' ∧ Shaped z
  swap
  · rw [if_neg c]; exact ⟨plain.map _, leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
  rw [if_pos c]
  cases (guesses C' z).find? fun g => decide (g.1 ∉ S.opened) with
  | some g => exact ⟨plain.map _, leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
  | none =>
    refine ⟨Reads.map _ (reads_ite (fun _ => Reads.map _ ?_) fun _ => plain), leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
    cases z <;> first | exact ⟨id, fun _ => trivial⟩ | exact ⟨id, fun _ => ⟨id, fun _ => trivial⟩⟩
def spotR (X : Kept' p) : (y : Spot p) → Code R (y.Val R)
  | .lock v i j => (X (v, i, j)).elim (getLock (v, i, j)) fun r => (· - r) <$> getMark (v, i, j)
  | y => spotC y
theorem hash_right (z : Hash R) : (hashT C C' ω z S).serve (atop (right false)) X = (·, X) <$> hashG C C' ω (spotR X) z S :=
  serve_hashT (fun y => by
    cases y <;> simp only [spotT, spotR, spotC, serve_seq, serve_up, serve_small, right, bind_map_left, map_bind, serve_pure, map_pure] <;> rfl) z
theorem lock_all (N : Name → Option (Named R)) (σ : Setting R) (s) (L : List (Pos p × V5)) (h : ∀ y ∈ L, y.1.1 = v ∧ σ.bunch C C' v s y.1.2.1 y.1.2.2 true =
      ((N (attemptAt v y.1.2.1)).getD {}).bunch C C' (hid ω (attemptAt v y.1.2.1)) (attemptAt v y.1.2.1) y.1.2.2 true) :
    lockAll (C := C) (C' := C') σ v s P (lockSet C C' ω N P X) L = lockSet C C' ω N P (passAll X L) := by
  induction L generalizing X with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨⟨u, i, k⟩, r⟩ := y
    obtain ⟨rfl, e⟩ := h _ List.mem_cons_self
    refine Eq.trans ?_ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine congrArg (lockAll σ u s P · L) (funext fun z => ?_)
    dsimp only at e ⊢
    by_cases q : z = .lock u i k (σ.bunch C C' u s i k true)
    · subst q; simp only [update_self, lockSet, Option.bind_some, if_pos e]
    · rw [update_of_ne q]
      cases z with
      | lock u' i' k' b =>
        by_cases o : (u', i', k') = (u, i, k)
        · cases o
          have n : b ≠ _ := fun x => q (by rw [x, e])
          simp only [lockSet, update_self, Option.bind_some, if_neg n]
          cases X (u, i, k) <;> simp [n]
        · simp only [lockSet, update_of_ne o]
      | _ => rfl
theorem pass_some {L : List (Pos p × V5)} {y r} (h : passAll X L y = some r) : X y = some r ∨ (y, r) ∈ L := by
  induction L generalizing X with
  | nil => exact .inl h
  | cons z L ih =>
    refine (ih h).elim (fun e => ?_) fun e => .inr (List.mem_cons_of_mem _ e)
    dsimp only at e
    by_cases q : y = z.1
    · subst q; rw [update_self] at e; cases e; exact .inr List.mem_cons_self
    · exact .inl (by rwa [update_of_ne q] at e)
theorem Tied.send (hC : C ⊆ C') (h : Tied C C' B S X K P) {l : Label p} (a : B.Allows C (.send j l J)) {M : Notes R} (hM : Leaving C B j l J M) {z : Fin 16 → V5}
    {K₁ : Cells R} (m : ∀ v (i : Fin 16) k, markOf K₁ (v, i, k) = if l = .step v ∧ j ∉ C' ∧ Released v i ∧ k = j then some (z i) else markOf K (v, i, k)) :
    let P' := update P l (update (P l) j z); let X' := passAll X (passesOf C' J.setting (opening C J B.toNotes j l) l)
    Tied C C' (B.note C M j l J) ((S.naming J l).closing C J M l) X' K₁ P' ∧ ∀ mm,
      locksOf (C := C) (C' := C') (ω := ω) J.setting P' (lockSet C C' ω S.named P X) (noted (opening C J B.toNotes j l) j l mm 0) l =
        lockSet C C' ω ((S.naming J l).closing C J M l).named P' X' := by
  intro P' X'
  obtain ⟨c₁, c₂, -⟩ := h.inv.closing a hM
  have who (k l') : k ∈ (B.note C M j l J).who l' ↔ k ∈ B.who l' ∨ (l' = l ∧ k = j) := by
    rw [show (B.note C M j l J).who = M.who by cases l <;> rfl, hM.who]
    by_cases e : l' = l
    · subst e; simp [or_comm]
    · simp [e]
  have old {v k} (w : k ∈ B.who (.step v)) : P' (.step v) k = P (.step v) k := by
    by_cases e : Label.step v = l
    · subst e; simp only [P', update_self, update_of_ne fun q : k = j => a.2.1 (q ▸ w)]
    · simp only [P', update_of_ne e]
  have named {v} {i : Fin 16} (e : l = .step v) (r : Released v i) : (S.naming J l).named (attemptAt v i) = some (J.setting.attempt v i) := by
    subst e
    rw [naming_named h.inv a, if_pos (show (Label.step v).Reads _ from attempt_mem ((h.inv.formed a).1.lt r).1)]; rfl
  refine ⟨⟨h.inv.send a hM, fun v i k hk w r => ?_, fun v i k w => ?_, fun v i k r e => ?_⟩, fun mm => ?_⟩
  · rw [m]; split_ifs with n
    · obtain ⟨rfl, -, -, rfl⟩ := n; simp only [P', update_self]
    · have w' := ((who _ _).1 w).resolve_right fun y => n ⟨y.1.symm, y.2 ▸ hk, r, y.2⟩
      rw [old w']; exact h.marks v i k hk w' r
  · rw [m, if_neg fun n => w ((who _ _).2 (.inr ⟨n.1.symm, n.2.2.2⟩))]
    exact h.new v i k fun y => w ((who _ _).2 (.inl y))
  · rcases pass_some e with e | e
    · obtain ⟨x₁, x₂, x₃, x₄, x₅⟩ := h.kept _ _ _ _ e
      exact ⟨x₁, (who _ _).2 (.inl x₂), x₃, c₁ ▸ .inl x₄, by rwa [c₂, h.inv.named_stays a x₅]⟩
    · obtain ⟨q, hk, o, y, -⟩ := pass_iff.1 e
      dsimp only at q hk o y
      refine ⟨(mem_sdiff.1 hk).2, (who _ _).2 ?_, o.1, c₁ ▸ .inr ⟨v, q, o.2.1, .inr ⟨i, o.1, o.2.2, tie_shown.2 ⟨rfl, (answer_isSome.2 y).symm⟩⟩⟩,
        by rw [c₂, named q o.1]; nofun⟩
      by_cases n : k = j
      · exact .inr ⟨q.symm, n⟩
      · exact .inl (o.2.1 (mem_erase.2 ⟨n, mem_sdiff.2 ⟨(mem_sdiff.1 hk).1, fun x => (mem_sdiff.1 hk).2 (hC x)⟩⟩))
  · have e : lockSet C C' ω S.named P X = lockSet C C' ω (S.naming J l).named P' X := by
      funext z
      cases z with
      | lock v i k b =>
        simp only [lockSet]
        rcases q : X (v, i, k) with _ | r
        · rfl
        · obtain ⟨-, x₂, -, -, x₅⟩ := h.kept _ _ _ _ q
          rw [h.inv.named_stays a x₅, old x₂]
      | _ => rfl
    rw [c₂, e]
    cases l with
    | commit | list => rfl
    | step v =>
      refine lock_all _ _ _ _ fun y hy => ?_
      obtain ⟨q, -, o, -⟩ := (pass_iff (C := C) (B := B) (j := j) (J := J) (l := .step v)).1 hy
      cases q
      exact ⟨rfl, bunch_point (named rfl o.1) _ _⟩
theorem right_sim (hC : C ⊆ C') :
    MoulinCores.Sim (RightRel C C' ω) (under (ro Slot.law) (rightRun C C' ω)) (under (ro Slot.law) (lateRun C C' ω)) := by
  rintro x ⟨⟨⟨B, S⟩, X⟩, K⟩ ⟨⟨B', S'⟩, K'⟩ ⟨P, e₁, e₂, e, h⟩
  dsimp only at e₁ e₂ e h
  subst B' S'
  refine Coupled.map ?_
  dsimp only
  set T := lockSet C C' ω S.named P X with hT
  by_cases c : B.Allows C x ∧ ¬ B.broken
  swap
  · have c' : ¬ ((swapB P T B).Allows C x ∧ ¬ (swapB P T B).broken) := by rwa [allows_swap]
    have a : rightRun C C' ω x ((B, S), X) = pure (x.refuse, ({ B with broken := True }, S), X) := by
      cases x <;> simp only [rightRun, core, if_neg c] <;> rfl
    have b : lateRun C C' ω x (swapB P T B, S) = pure (x.refuse, { swapB P T B with broken := True }, S) := by
      cases x <;> simp only [lateRun, c', and_false, if_false, full_refuse c']
    rw [a, b]; exact Coupled.pure ⟨rfl, P, rfl, rfl, e, { h with inv := h.inv.breaks }⟩
  have c' : (swapB P T B).Allows C x ∧ ¬ (swapB P T B).broken := by rwa [allows_swap]
  cases x with
  | hash z =>
    simp only [rightRun, lateRun, core, if_pos c, full_hash c'.2]
    have same (q : S.pointAt C C' ω (spotOf z) = z → spotR X (spotOf z) = spotC (R := R) (spotOf z)) :
        Coupled (fun r r' => r.1.1 = r'.1.1 ∧ RightRel C C' ω (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
          (lawWith (ro Slot.law) ((fun r => (r.1.1, r.1.2, r.2)) <$>
            ((fun r => (r.1, B, r.2)) <$> hashT C C' ω z S).serve (atop (right false)) X) K)
          (lawWith (ro Slot.law) ((fun r => (r.1, swapB P T B, r.2)) <$> hashC C C' ω z S) K') := by
      simp only [serve_map, hash_right, Functor.map_map, hashG_congr q, lawWith_map]
      refine Coupled.map ((coupled_and (off_couple (hash_reads z).1 e) (lawWith_leaves (hash_reads z).2 K)).mono ?_ le_rfl le_rfl)
      rintro ⟨⟨y, S₁⟩, K₁⟩ ⟨_, K₁'⟩ ⟨⟨rfl, e₁, m₁⟩, n, o⟩
      exact ⟨rfl, P, by dsimp only at n ⊢; rw [n], rfl, e₁, h.side n o m₁⟩
    rw [show (swapB P T B).set z = if IsLock z then T z else B.set z from rfl]
    by_cases k : IsLock z
    swap
    · rw [if_neg k, if_neg k]
      cases B.set z with
      | none => exact same fun _ => by cases z <;> first | rfl | exact absurd trivial k
      | some y => exact Coupled.pure ⟨rfl, P, rfl, rfl, e, h⟩
    rw [if_pos k, if_pos k]
    obtain ⟨v, i, j, b, rfl⟩ : ∃ v i j b, z = .lock v i j b := by cases z <;> first | exact ⟨_, _, _, _, rfl⟩ | exact k.elim
    rcases q : X (v, i, j) with _ | r
    · rw [show T (.lock v i j b) = none by simp only [hT, lockSet, q, Option.bind_none]]
      exact same fun _ => by simp only [spotOf, spotR, q]; rfl
    by_cases t : b = S.bunchAt C C' ω (attemptAt v i) j true
    swap
    · rw [show T (.lock v i j b) = none by simp only [hT, lockSet, q, Option.bind_some]; exact if_neg t]
      exact same fun u => absurd (by injection u with _ _ _ u; exact u.symm) t
    obtain ⟨x₁, x₂, x₃, x₄, -⟩ := h.kept _ _ _ _ q
    obtain ⟨d, hd⟩ := mark_of (h.marks v i j x₁ x₂ x₃)
    rw [show T (.lock v i j b) = some (P (.step v) j i - r) by simp only [hT, lockSet, q, Option.bind_some]; exact if_pos t]
    have f : (guesses C' (.lock v i j b)).find? (fun g => decide (g.1 ∉ S.opened)) = none := by simp [guesses, tieGuess_key, x₄]
    have g : hashG C C' ω (spotR X) (.lock v i j b) S = (fun w => (w - r, S)) <$> getMark (v, i, j) := by
      unfold hashG
      rw [if_pos (And.intro (show (spotOf (Hash.lock v i j b)).Mine R C' from x₁) (show Shaped (Hash.lock v i j b) from trivial)), f]
      dsimp only
      rw [if_pos (by rw [t]; rfl)]
      simp only [spotOf, spotR, q, Option.elim_some, Functor.map_map]; rfl
    have w : lawWith (ro Slot.law) ((hashT C C' ω (.lock v i j b) S).serve (atop (right false)) X) K = .pure (((P (.step v) j i - r, S), X), K) := by
      rw [hash_right, g]; erw [Functor.map_map, lawWith_map, mark_some hd, PMF.pure_map]
    simp only [Option.elim_none, Option.elim_some, serve_map, Functor.map_map, lawWith_map]
    erw [w, PMF.pure_map]
    exact Coupled.pure ⟨rfl, P, rfl, rfl, e, h⟩
  | «show» j a k =>
    simp only [rightRun, lateRun, core, if_pos c, serve_up, full_show c, full_show c', map_pure]
    by_cases n : j ∈ C'
    · simp only [if_pos n]; exact Coupled.pure ⟨rfl, P, rfl, rfl, e, h⟩
    simp only [if_neg n]
    by_cases o : tieKey R C' a j true ∈ S.opened
    · have : a ∈ (swapB P T B).passed := h.inv.accept_iff.1 o
      simp only [testC, o, not_true, if_false, this]
      exact Coupled.pure ⟨by simp, P, rfl, rfl, e, h⟩
    · simp only [testC, o, not_false_iff, if_true]
      exact Coupled.pure ⟨by simp, P, rfl, rfl, e, h.side (S' := { S with log := tieGuess C' a j true k :: S.log }) rfl rfl rfl⟩
  | send j l J =>
    simp only [rightRun, lateRun, if_pos c, if_pos (And.intro (inv_swap.2 h.inv) c'), sendG, sendH, map_bind, map_pure, lawWith_seq, lawWith_sample,
      PMF.bind_map, comp_def]
    refine coupled_binds _ fun u _ => ?_
    rw [show (swapB P T B).toNotes = swap P T B.toNotes from rfl, opening_swap, terms_swap]
    refine coupled_seq (form_couple e (fun v i q => h.new v i j (q ▸ c.1.2.1)) _) ?_
    rintro ⟨_, K₁⟩ ⟨⟨out, z⟩, K₁'⟩ ⟨rfl, e₁, m₁⟩
    dsimp only at e₁ m₁ ⊢
    rw [noted_swap _ _ _ _ 0, unlocks_late, lawWith_map, PMF.bind_map]
    refine coupled_seq (coupled_and (off_couple (away_mark (away_unlocks _ _ l _)) e₁)
      (lawWith_leaves (leaves_via (unlocks_leave early h.inv c.1 _ 0) _) K₁)) ?_
    rintro ⟨M, K₂⟩ ⟨_, K₂'⟩ ⟨⟨rfl, e₂, m₂⟩, hM, -⟩
    obtain ⟨t₁, t₂⟩ := h.send (ω := ω) hC c.1 hM (K₁ := K₂) (z := z) fun v i k => (congrFun m₂ _).trans (m₁ v i k)
    exact Coupled.pure ⟨rfl, _, (note_swap B j l J).trans (congrArg (swapB _ · _) (t₂ _)), closing_swap _ J l, e₂, t₁⟩
theorem right_le (hC : C ⊆ C') : (rigOf C C' ω (right false)).Le C' ω (rig C C' ω late) := by
  refine (Rig.le_of_blur _ _ blur_rightRun).1.trans (Rig.Le.trans (b := { rig C C' ω late with run := lateRun C C' ω })
    (Rig.le_of_sim (right_sim hC) ⟨0, ?_, rfl, fun _ _ => rfl, Inv.start, nofun, fun _ _ _ _ => rfl, nofun⟩ ?_) (Rig.le_of_blur _ _ blur_lateRun).2)
  · simp only [swapB, swap]
    congr 2; funext z; cases z <;> simp [lockSet]
  · rintro s t ⟨P, e₁, e₂, -⟩
    exact ⟨fun b => by have := congrArg Board.broken e₁; exact Eq.mpr this b, (congrArg Side.log e₂).symm⟩
/-- **Locks are set late.** -/
theorem movesLate : Moves ⟨true, true, false⟩ ⟨true, true, true⟩ :=
  moves_of fun _ _ _ _ _ _ F => left_le.trans ((middle_le F.sub).trans (right_le F.sub))

end MoulinTables.Two.Wire.Locks.Late
