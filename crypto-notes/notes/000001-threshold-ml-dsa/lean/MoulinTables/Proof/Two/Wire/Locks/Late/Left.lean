import MoulinTables.Proof.Two.Wire.Locks.Late.Core
import MoulinTables.Proof.Two.Wire.Locks.Sets
import MoulinTables.Proof.Wire.Locks.Rare.Blinds

/-! # The board with true locks is the common board around the first small host -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Late
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur coupled_maps coupled_binds coupled_seq coupled_left coupled_right)
open _root_.MoulinTables.Wire.Locks (blur_of_drawn each_held each_leaves keeps_drawn coupled_and)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β : Type} {B : Board R} {S : Side R} {J : Job R} {j : p.Party} {v : View p}

theorem each_still {h : Small R} {s : Kept' p} {n : ℕ} {f : Fin n → Core R α} {g : Fin n → Code R α} (e : ∀ i, (f i).serve (atop h) s = (·, s) <$> g i) :
    (each n f).serve (atop h) s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, bind_map_left, ih fun i => e i.succ, map_bind, serve_pure, map_pure]
variable (C C' ω) in
/-- A message with the code `d` for its dress. -/
def sendG (j : p.Party) (l : Label p) (J : Job R) (B : Board R) (S : Side R) (d : l.Msg R → Code R (l.Msg R × Bare R)) :
    Code R ((l.Msg R × Bare R) × Board R × Side R) := do
  let S := S.naming J l; let M := opening C J B.toNotes j l
  let u ← sample (uniform l); let m := terms C C' ω early J M j l u
  let out ← d m
  let M' ← (unlocks C C' early J.setting (noted M j l m 0) l).via (still ω S)
  pure (out, B.note C M' j l J, S.closing C J M' l)
theorem serve_sendT {h : Small R} {X X' : Kept' p} {l : Label p} {d} (hd : ∀ m, (dressT C C' ω J (S.naming J l) j l m).serve (atop h) X = (·, X) <$> d m)
    (hp : ((passesOf C' J.setting (opening C J B.toNotes j l) l).forM fun y => (fun _ => ()) <$> small (.pass y.1 y.2)).serve (atop h) X = pure ((), X')) :
    (sendT C C' ω j l J B S).serve (atop h) X = (·, X') <$> sendG C C' ω j l J B S d := by
  simp only [sendT, sendG, serve_seq, serve_sample, bind_map_left, hd, serve_up, hp, pure_bind, serve_pure, map_bind, map_pure]
theorem blur_sendG {l : Label p} {d d'} (e : ∀ m, Blur Slot.law (d m) (d' m)) : Blur Slot.law (sendG C C' ω j l J B S d) (sendG C C' ω j l J B S d') :=
  Blur.right _ fun _ => (e _).left _
theorem blur_map (f : α → β) {x y : Code R α} (e : Blur Slot.law x y) : Blur Slot.law (f <$> x) (f <$> y) := e.left fun a => pure (f a)

/-! ## All cells of a message -/
abbrev Four (R : Rings p) := V5 × V5 × Body R × V5
def grab (v : View p) (j : p.Party) : Code R (Fin 16 → Four R) := each 16 fun i => do
  let a ← getLock (v, i, j); let b ← getPoint (v, i, j); let t : Body R ← cell (.terms v i j); let w : Body R × V5 ← cell (markCell (v, i, j))
  pure (a, b, t, w.2)
def Holds (K : Cells R) (v : View p) (j : p.Party) (i : Fin 16) (a : Four R) : Prop := K (lockCell (v, i, j)) = some a.1 ∧
  K (pointCell (v, i, j)) = some a.2.1 ∧ K (.terms v i j) = some a.2.2.1 ∧ ∃ b, K (markCell (v, i, j)) = some (b, a.2.2.2)
theorem cell_leaves {c : Slot R} {K : Cells R} {r} (hr : r ∈ (lawWith (ro Slot.law) (cell c) K).support) : r.2 c = some r.1 := by
  rw [run_cell] at hr; rw [(mem_ro _ hr).1, update_self]
theorem grab_holds {K : Cells R} {r} (hr : r ∈ (lawWith (ro Slot.law) (grab v j) K).support) (i : Fin 16) : Holds r.2 v j i (r.1 i) := by
  refine each_leaves (P := fun i a K => Holds K v j i a) (fun i K r hr => ?_)
    (fun i a K K' m e => ⟨m _ _ e.1, m _ _ e.2.1, m _ _ e.2.2.1, e.2.2.2.imp fun _ => m _ _⟩) hr i
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  exact ⟨keeps_drawn hd (keeps_drawn hc (keeps_drawn hb (cell_leaves ha))), keeps_drawn hd (keeps_drawn hc (cell_leaves hb)),
    keeps_drawn hd (cell_leaves hc), _, cell_leaves hd⟩
theorem each_if {K : Cells R} {P : Fin 16 → Prop} {f : Fin 16 → Code R α} {a : Fin 16 → α} (d : α)
    (h : ∀ i, lawWith (ro Slot.law) (f i) K = .pure (a i, K)) :
    lawWith (ro Slot.law) (each 16 fun i => if P i then f i else pure d) K = .pure (fun i => if P i then a i else d, K) :=
  each_held fun i => by split_ifs; exacts [h i, rfl]
theorem terms_now {K : Cells R} {a : Fin 16 → Four R} (h : ∀ i, Holds K v j i (a i)) :
    lawWith (ro Slot.law) (readTerms v j) K = .pure (fun i => if Released v i then (a i).2.2.1 else 0, K) :=
  each_if 0 fun i => (run_cell _ _).trans (ro_some _ (h i).2.2.1)
/-- The streams over the bodies of a signer outside `C⁺`. -/
def readBodies (v : View p) (j : p.Party) : Code R (Fin 16 → Body R × V5) := each 16 fun i => if Released v i then spotC (.body v i j) else pure 0
theorem bodies_now {K : Cells R} {a : Fin 16 → Four R} (h : ∀ i, Holds K v j i (a i)) :
    lawWith (ro Slot.law) (readBodies v j) K = .pure (fun i => if Released v i then ((a i).2.2.1, (a i).2.1) else 0, K) :=
  each_if 0 fun i => by
    rw [spotC, lawWith_seq, run_cell, ro_some _ (h i).2.2.1, PMF.pure_bind, lawWith_seq, run_cell, ro_some _ (h i).2.1, PMF.pure_bind]; rfl
theorem streams_form (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (hj : j ∉ C') (s) :
    (streamsO C C' J.setting s j (.step v)).via (still ω (S.naming J (.step v))) =
      (fun b => (Label.gather j (.step v) fun _ => (0, fun i => (b i).1), fun i => (b i).2, 0)) <$> readBodies v j := by
  simp only [streamsO, if_neg hj, via_map, via_each, readBodies]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  split_ifs with r
  · rw [still_op]; exact if_pos (h.ready a r j).1
  · rfl
theorem joined_eq (m : (Label.step v).Msg R) (z : Fin 16 → V5) (b : Fin 16 → Body R × V5) :
    ((m, z, 0) : (Label.step v).Msg R × Bare R) + (Label.gather j (.step v) fun _ => (0, fun i => (b i).1), fun i => (b i).2, 0) =
      joined j v m (fun i => (b i).1) fun i => z i + (b i).2 := Prod.ext rfl (Prod.ext rfl (add_zero _))

/-! ## The first small host -/
variable (C') in
def dressL (J : Job R) (j : p.Party) (v : View p) (m : (Label.step v).Msg R) : Code R ((Label.step v).Msg R × Bare R) := do
  let τ ← readTerms v j
  let y ← each 16 fun i => if Released v i then
    (do let a ← getLock (v, i, j); let b ← getPoint (v, i, j); pure (J.setting.response C' v J.values i j + a + b)) else pure 0
  pure (joined j v m τ y)
theorem blur_left (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (hj : j ∉ C') (m) :
    Blur Slot.law (dressL C' J j v m) (Prod.fst <$> plainDress C C' ω J (S.naming J (.step v)) j (.step v) m) := by
  have e : Prod.fst <$> plainDress C C' ω J (S.naming J (.step v)) j (.step v) m = (do
      let z ← each 16 fun i => if Released v i then (J.setting.response C' v J.values i j + ·) <$> getLock (v, i, j) else pure 0
      let b ← readBodies v j
      pure (joined j v m (fun i => (b i).1) fun i => z i + (b i).2)) := by
    simp only [plainDress, dress, if_neg hj, Bool.false_eq_true, if_false, via_bind, via_map, via_each, streams_form h a hj, via_pure, map_bind,
      bind_map_left, map_pure]
    refine congrArg₂ _ (congrArg _ (funext fun i => ?_)) (funext fun z => congrArg _ (funext fun b => congrArg pure (joined_eq ..)))
    split_ifs with r
    · rw [via_map, still_op]; exact congrArg _ (if_pos (h.ready a r j).2)
    · rfl
  rw [e]
  refine blur_of_drawn (grab v j) fun K r hr => ?_
  have g := grab_holds hr
  simp only [dressL, lawWith_seq, terms_now g, PMF.pure_bind, lawWith_pure]
  rw [each_if (a := fun i => J.setting.response C' v J.values i j + (r.1 i).1 + (r.1 i).2.1) 0 fun i => by
      rw [lawWith_seq, lock_some (g i).1, PMF.pure_bind, lawWith_seq, point_some (g i).2.1, PMF.pure_bind]; rfl,
    each_if (a := fun i => J.setting.response C' v J.values i j + (r.1 i).1) 0 fun i => by rw [lawWith_map, lock_some (g i).1, PMF.pure_map],
    PMF.pure_bind, PMF.pure_bind, bodies_now g, PMF.pure_bind]
  refine congrArg (fun x => PMF.pure (x, r.2)) (congrArg₂ _ (funext fun i => ?_) (funext fun i => ?_)) <;> dsimp only <;> split_ifs <;> simp
theorem pass_left (L : List (Pos p × V5)) (X : Kept' p) :
    (L.forM fun y => (fun _ => ()) <$> small (.pass y.1 y.2)).serve (atop (left (R := R) false)) X = pure ((), X) := by
  induction L with
  | nil => rfl
  | cons y L ih => exact ih
theorem dress_left {l : Label p} (X : Kept' p) : ∃ d : l.Msg R → Code R (l.Msg R × Bare R),
    (∀ m, (dressT C C' ω J (S.naming J l) j l m).serve (atop (left false)) X = (·, X) <$> d m) ∧ (Inv C B S → B.Allows C (.send j l J) →
      ∀ m, Blur Slot.law (d m) (Prod.fst <$> plainDress C C' ω J (S.naming J l) j l m)) := by
  by_cases c : ∀ v, l = .step v → j ∈ C'
  · exact ⟨_, fun m => by rw [dressT_plain _ _ _ _ _ c, serve_map, serve_up, Functor.map_map, Functor.map_map], fun _ _ _ => .refl _⟩
  · obtain ⟨v, rfl, hj⟩ : ∃ v, l = .step v ∧ j ∉ C' := by simpa using c
    refine ⟨dressL C' J j v, fun m => ?_, fun h a m => blur_left h a hj m⟩
    simp only [dressT, if_neg hj, dressL, serve_seq, serve_up, bind_map_left, map_bind, serve_pure, map_pure]
    refine congrArg _ (funext fun τ => ?_)
    rw [each_still (g := fun i => if Released v i then (do
      let a ← getLock (v, i, j); let b ← getPoint (v, i, j); pure (J.setting.response C' v J.values i j + a + b)) else pure 0) fun i => ?_, bind_map_left]
    split_ifs
    · simp only [serve_small, left, ahead, Bool.false_eq_true, if_false, pure_bind, map_bind, map_pure]
    · rfl
variable (C C' ω) in
/-- A call of `Hash`, with the code `rd` for the streams of spots. -/
def hashG (rd : (y : Spot p) → Code R (y.Val R)) (z : Hash R) (S : Side R) : Code R (z.Val × Side R) := if (spotOf z).Mine R C' ∧ Shaped z then
    match (guesses C' z).find? fun g => decide (g.1 ∉ S.opened) with
    | some g => (·, { S with log := g :: S.log }) <$> cell (.plain z)
    | none => (·, S) <$> if S.pointAt C C' ω (spotOf z) = z then uncast z <$> rd (spotOf z) else cell (.plain z)
  else (·, S) <$> cell (.plain z)
theorem serve_hashT {h : Small R} {X : Kept' p} {rd : (y : Spot p) → Code R (y.Val R)} (e : ∀ y, (spotT y).serve (atop h) X = (·, X) <$> rd y)
    (z : Hash R) : (hashT C C' ω z S).serve (atop h) X = (·, X) <$> hashG C C' ω rd z S := by
  unfold hashT hashG
  by_cases c : (spotOf z).Mine R C' ∧ Shaped z
  · rw [if_pos c, if_pos c]
    cases (guesses C' z).find? fun g => decide (g.1 ∉ S.opened) with
    | some g => simp only [serve_map, serve_up, Functor.map_map]
    | none => dsimp only; split_ifs <;> simp only [serve_map, serve_up, e, Functor.map_map]
  · rw [if_neg c, if_neg c]; simp only [serve_map, serve_up, Functor.map_map]
theorem hash_left (z : Hash R) (X : Kept' p) : (hashT C C' ω z S).serve (atop (left false)) X = (·, X) <$> hashC C C' ω z S :=
  serve_hashT (rd := spotC) (fun y => by
    cases y <;> simp only [spotT, spotC, serve_seq, serve_up, serve_small, left, bind_map_left, map_bind, serve_pure, map_pure] <;> rfl) z
variable (C C' ω) in
/-- The common board around the first host, with reads in the order of the true board. -/
def leftRun (x : Post R) (s : (Board R × Side R) × Kept' p) : Code R (x.Reply × (Board R × Side R) × Kept' p) := match x with
  | .send j l J => if Inv C s.1.1 s.1.2 ∧ s.1.1.Allows C (.send j l J) ∧ ¬ s.1.1.broken then (fun r => (r.1, r.2, s.2)) <$>
      sendG C C' ω j l J s.1.1 s.1.2 fun m => Prod.fst <$> plainDress C C' ω J (s.1.2.naming J l) j l m
    else (rigOf C C' ω (left false)).run (.send j l J) s
  | x => (rigOf C C' ω (left false)).run x s
theorem blur_leftRun (x : Post R) (s) : Blur Slot.law ((rigOf C C' ω (left false)).run x s) (leftRun C C' ω x s) := by
  obtain ⟨⟨B, S⟩, X⟩ := s
  cases x with
  | send j l J =>
    simp only [leftRun]
    split_ifs with c
    · obtain ⟨d, d₁, d₂⟩ := dress_left (C := C) (C' := C') (ω := ω) (B := B) (S := S) (J := J) (j := j) (l := l) X
      simp only [core, if_pos c.2, serve_sendT d₁ (pass_left _ X), Functor.map_map]
      exact blur_map _ (blur_sendG (d₂ c.1 c.2.1))
    · exact .refl _
  | _ => exact .refl _
theorem inv_swap {P T} : Inv C (swapB P T B) S ↔ Inv C B S :=
  ⟨fun h => h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, fun h => h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
/-- One program, read in two ways. -/
theorem same_code {γ : Type} {Rel : α × Cells R → β × Cells R → Prop} (x : Code R γ) (K : Cells R) {f : γ → α} {g : γ → β}
    (h : ∀ c K, Rel (f c, K) (g c, K)) : Coupled Rel 1 0 (lawWith (ro Slot.law) (f <$> x) K) (lawWith (ro Slot.law) (g <$> x) K) := by
  rw [lawWith_map, lawWith_map]; exact coupled_maps _ fun c _ => h _ _
variable (C) in
def LeftRel (s : (Board R × Side R) × Cells R) (t : ((Board R × Side R) × Kept' p) × Cells R) : Prop :=
  (∃ P, s.1.1 = swapB P (fun _ => none) t.1.1.1) ∧ s.1.2 = t.1.1.2 ∧ s.2 = t.2 ∧ Inv C s.1.1 s.1.2
theorem left_sim : MoulinCores.Sim (LeftRel (R := R) C) (under (ro Slot.law) (full C C' ω early)) (under (ro Slot.law) (leftRun C C' ω)) := by
  rintro x ⟨⟨B', S'⟩, K'⟩ ⟨⟨⟨B, S⟩, X⟩, K⟩ ⟨⟨P, e₁⟩, e₂, e₃, h⟩
  dsimp only at e₁ e₂ e₃ h
  subst B' S' K'
  refine Coupled.map ?_
  suffices Coupled (fun r r' => r.1.1 = r'.1.1 ∧ (∃ P, r.1.2.1 = swapB P (fun _ => none) r'.1.2.1.1) ∧ r.1.2.2 = r'.1.2.1.2 ∧ r.2 = r'.2) 1 0
      (lawWith (ro Slot.law) (full C C' ω early x (swapB P (fun _ => none) B, S)) K) (lawWith (ro Slot.law) (leftRun C C' ω x ((B, S), X)) K) from
    (coupled_and this (lawWith_leaves (h.full ω early x) K)).mono (fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2, e.2.1⟩) le_rfl le_rfl
  have h' := inv_swap.1 h
  by_cases c : B.Allows C x ∧ ¬ B.broken
  swap
  · rw [full_refuse (by rwa [allows_swap])]
    have : leftRun C C' ω x ((B, S), X) = pure (x.refuse, ({ B with broken := True }, S), X) := by
      cases x <;> simp only [leftRun, core, if_neg c, c, and_false, if_false] <;> rfl
    rw [this]; exact Coupled.pure ⟨rfl, ⟨P, rfl⟩, rfl, rfl⟩
  have c' : (swapB P (fun _ => none) B).Allows C x ∧ ¬ (swapB P (fun _ => none) B).broken := by rwa [allows_swap]
  cases x with
  | hash z =>
    rw [full_hash c'.2]
    simp only [leftRun, core, if_pos c]
    rw [show (swapB P (fun _ => none) B).set z = if IsLock z then none else B.set z from rfl]
    cases (if IsLock z then none else B.set z) with
    | none =>
      simp only [Option.elim_none, serve_map, hash_left, Functor.map_map]
      exact same_code _ K fun _ _ => ⟨rfl, ⟨P, rfl⟩, rfl, rfl⟩
    | some y => exact Coupled.pure ⟨rfl, ⟨P, rfl⟩, rfl, rfl⟩
  | «show» j a k =>
    simp only [leftRun, core, if_pos c, serve_up, full_show c, full_show c', map_pure]
    split_ifs <;> exact Coupled.pure ⟨rfl, ⟨P, rfl⟩, rfl, rfl⟩
  | send j l J =>
    rw [full_send c']
    simp only [leftRun, if_pos (And.intro h' c), sendC, sendG, map_bind, map_pure, bind_map_left, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def]
    refine coupled_binds _ fun u _ => coupled_left _ fun w _ => ?_
    have e : (dress C C' early J (secs ω l) w j l (terms C C' ω early J (opening C J (swapB P (fun _ => none) B).toNotes j l) j l u)).via
        (still ω (S.naming J l)) = plainDress C C' ω J (S.naming J l) j l (terms C C' ω early J (opening C J B.toNotes j l) j l u) := by
      cases l <;> rfl
    rw [e]
    refine coupled_binds _ fun r _ => ?_
    rw [show (swapB P (fun _ => none) B).toNotes = swap P (fun _ => none) B.toNotes from rfl, opening_swap, terms_swap, noted_swap _ _ _ _ 0,
      unlocks_early, via_map, lawWith_map, PMF.bind_map]
    refine coupled_binds _ fun M _ => Coupled.pure ⟨rfl, ⟨_, note_swap B j l J⟩, closing_swap _ J l, rfl⟩
theorem left_le : (rig C C' ω early).Le C' ω (rigOf C C' ω (left false)) := by
  refine Rig.Le.trans (b := { rigOf C C' ω (left false) with run := leftRun C C' ω }) (Rig.le_of_sim left_sim ⟨⟨0, ?_⟩, rfl, rfl, Inv.start⟩ ?_)
    (Rig.le_of_blur _ _ blur_leftRun).2
  · simp [swapB, swap]
  · rintro s t ⟨⟨P, e₁⟩, e₂, -⟩; exact ⟨fun b => by have := congrArg Board.broken e₁; exact Eq.mp this b, congrArg Side.log e₂⟩

end MoulinTables.Two.Wire.Locks.Late
