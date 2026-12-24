import MoulinTables.Proof.Two.Wire.Locks.Forms.Mix
import MoulinCores.Proof.Wire.Pads.Cells

/-! # Both boards are callers of the operations on the first host -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Form
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables.Wire.Locks (all_bind all_pure all_map all_sample all_call all_each all_foldlM all_serve all_ite hashes bind_congr_support)
open MoulinCores (Blur coupled_maps)
open MoulinCores.Wire.Locks (Reads calls_or)
open MoulinCores.Wire.Pads (ro_eq)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β : Type} {N : Names R} {ε : ℝ}
attribute [local irreducible] each List.finRange
attribute [-instance] instDecidableEqSum

/-! ## One call -/
/-- The names are those of the record. -/
def Agrees (B : Board R) (N : Names R) : Prop := ∀ a, N a = (B.fixed a).map (·.1)
theorem note_fixed (B : Board R) (M j l J) : (B.note C M j l J).fixed = fun a => if l.Reads a then some (J.fixes a) else B.fixed a := by
  cases l <;> rfl
theorem Agrees.note {B : Board R} (h : Agrees B N) {j l J} (a : B.Allows C (.send j l J)) (M) : Agrees (B.note C M j l J) (renamed N J l) := fun b => by
  rw [note_fixed, renamed]
  dsimp only
  split_ifs with r
  · rw [h b]; rcases a.2.2.2.2.1 b r with e | e <;> rw [e] <;> rfl
  · exact h b
theorem Agrees.fits {B : Board R} (h : Agrees B N) {j l J} (a : B.Allows C (.send j l J)) : Fits (renamed N J l) J.setting l := by
  cases l with
  | commit a | list l => trivial
  | step v =>
    intro i hi
    have lt : i < v.list.positions.length := hi.trans_le a.2.2.2.2.2.2.2.2.2.1
    have r : (Label.step v).Reads (attemptAt v i) := ⟨v.list.positions[i], List.getElem_mem lt, by simp [attemptAt, lt]⟩
    rw [h.note a {} _, note_fixed]
    simp only [if_pos r]; rfl
/-- A board, seen through the map `π` on notes. -/
def seen (π : Notes R → Notes R) (B : Board R) : Board R := { B with toNotes := π B.toNotes }
theorem note_seen {π : Notes R → Notes R} (w : ∀ M, (π M).who = M.who) (B : Board R) (M j l J) :
    seen π (B.note C M j l J) = (seen π B).note C (π M) j l J := by
  cases l with
  | commit a | list l => rfl
  | step v =>
    have d : (seen π B).who = B.who := w _
    have c : (seen π B).Claims C J j v = B.Claims C J j v := funext fun a => by simp only [Board.Claims, d]; rfl
    simp only [Board.note, c, d]; rfl
theorem board_same {g : Stage} {π : Notes R → Notes R} {f t} (w : ∀ M, (π M).who = M.who) (s : ∀ M, (π M).set = M.set)
    (hf : ∀ j l (J : Job R) M N, Fits N J.setting l →
      ((fun r => (r.1, π r.2)) <$> (after C C' g j l J M).via (still C C' ω N)).Same (onCells C' ω mute (f j l J (π M))))
    (ht : ∀ M j a, t (π M) j a ↔ j ∈ C' ∨ (g.late → a ∈ M.passed)) (x : Post R) {B : Board R} (h : Agrees B N) :
    ((fun r => (r.1.1, seen π r.1.2)) <$> (mix C C' g x B).serve (named C C' ω) N).Same (onCells C' ω mute (board C C' f t x (seen π B))) ∧
      Leaves (fun r => Agrees r.1.2 r.2) ((mix C C' g x B).serve (named C C' ω) N) := by
  have al : (seen π B).Allows C x ↔ B.Allows C x := by
    cases x with
    | hash z | «show» => rfl
    | send j l J => cases l <;> simp only [Board.Allows, Board.Claims, seen, w]
  unfold mix board
  by_cases a : B.Allows C x ∧ ¬ B.broken
  swap
  · rw [if_neg a, if_neg fun c => a ⟨al.1 c.1, c.2⟩]; exact ⟨.refl _, h⟩
  rw [if_pos a, if_pos ⟨al.2 a.1, a.2⟩]
  have leaves {γ δ : Type} {P : δ → Prop} (c : Code R γ) (k : γ → δ) (e : ∀ y, P (k y)) : Leaves P (k <$> c) :=
    by
    induction c with
    | ret a => exact e a
    | draw l k ih => exact ih
    | ask x k ih => exact ih
  cases x with
  | hash z =>
    simp only [seen, s]
    rcases B.set z with _ | y
    · simp only [Option.elim_none, serve_map, op, serve_call, named, still, Functor.map_map, on_map, on_look, tb_hash]
      exact ⟨.refl _, leaves _ _ fun _ => h⟩
    · exact ⟨.refl _, h⟩
  | send j l J =>
    simp only [serve_map, serve_mixSend, Functor.map_map, on_map]
    refine ⟨fun σ k u => ?_, leaves _ _ fun _ => h.note a.1 _⟩
    have := hf j l J B.toNotes _ (h.fits a.1) σ k u
    rw [lawWith_map, lawWith_map, show (seen π B).toNotes = π B.toNotes from rfl, ← this, lawWith_map, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [comp_def, note_seen w]
  | «show» j b k =>
    have e : (lift C' (hidden b : With R Empty Nothing _)).serve (named C C' ω) N = pure (hid ω b, N) := by
      rw [serve_calm (reads_mono (fun _ h => h.1) (tame_lift _)), via_lift, on_hidden]; rfl
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 a.1.2
    simp only [on_map, on_hidden, map_pure]
    split_ifs with c
    · simp only [serve_map, e, map_pure]
      exact ⟨.of_eq (by simp only [seen, ht, c, true_or, and_true]), h⟩
    · simp only [serve_map, op, serve_call, named, still, map_pure]
      exact ⟨.of_eq (by simp only [seen, ht, c, false_or, h b, hy, hid]; simp), h⟩

/-! ## Runs on cells -/
/-- The run of an environment beside a board, on cells and kept tables. -/
def wideRun (C' : Finset p.Party) (h : Host R) (D : Env R) : Wide R Prop :=
  (fun r => r.1 ∨ r.2.broken) <$> D.serve (fun x B => (h x B).via fun | .inl _ => pure 0 | .inr z => toWide C' z) {}
theorem odds_eq {g : Stage} {π : Notes R → Notes R} {h : Host R} (π₀ : π {} = {})
    (e : ∀ x B N, Agrees B N → ((fun r => (r.1.1, seen π r.1.2)) <$> (mix C C' g x B).serve (named C C' ω) N).Same (onCells C' ω mute (h x (seen π B))) ∧
      Leaves (fun r => Agrees r.1.2 r.2) ((mix C C' g x B).serve (named C C' ω) N)) (D : Env R) :
    odds ω (wideRun C' h D) = odds ω (winning C C' false (around C C' g D)) := by
  have l : fix ω (wideRun C' h D) = (fun r => r.1 ∨ r.2.broken) <$> D.serve (fun x B => onCells C' ω mute (h x B)) {} := by
    rw [wideRun, fix_map, fix, via_serve]
    refine congrArg (fun k => _ <$> D.serve k _) (funext fun x => funext fun B => ?_)
    rw [via_via]
    exact congrArg (h x B).via (funext fun z => match z with | .inl _ | .inr _ => rfl)
  have r : fix ω (winning C C' false (around C C' g D)) = Prod.fst <$> (around C C' g D).serve (named C C' ω) fun _ => none := by
    have := serve_abs Side.named (fun x S => host_named (C := C) (C' := C') (ω := ω) x S) (around C C' g D) {}
    rw [winning, fix_map, fix, via_serve, ← show _ = Prog.serve _ _ (fun _ => none) from this, Functor.map_map]; rfl
  have key (D : Env R) (B N) (a : Agrees B N) : ((fun r => (r.1.1, seen π r.1.2)) <$> (D.serve (mix C C' g) B).serve (named C C' ω) N).Same
      (D.serve (fun x B => onCells C' ω mute (h x B)) (seen π B)) := by
    induction D generalizing B N with
    | ret y => exact .refl _
    | draw μ k ih => exact fun σ t u => congrArg μ.bind (funext fun b => ih b B N a σ t u)
    | ask x k ih =>
      intro σ t u
      show lawWith t (_ <$> (mix C C' g x B >>= fun r => (k r.1).serve _ r.2).serve _ N) u = lawWith t (onCells C' ω mute (h x (seen π B)) >>= fun r => _) u
      rw [serve_seq, map_bind, lawWith_seq, lawWith_seq, ← (e x B N a).1 σ t u, lawWith_map, PMF.bind_map]
      exact bind_congr_support fun r hr => ih _ _ _ (lawWith_leaves (e x B N a).2 u r hr) σ t _
  have := key D {} (fun _ => none) (fun _ => rfl) _ (ro Slot.law) fun _ => none
  rw [show seen π ({} : Board R) = {} by simp only [seen, π₀]] at this
  rw [odds, odds, l, r]
  simp only [around, Blur.lazy_ro, serve_map, lawWith_map, ← this, PMF.map_comp]
  rfl

/-! ## From tables to cells -/
abbrev Tbl (R : Rings p) := Tab (Table.Val (R := R))
def tab : (x : Bytes ⊕ Table R) → Tbl R → PMF (Two (fun _ => Out) Table.Val x × Tbl R)
  | .inl _, T => pure (0, T)
  | .inr z, T => ro Table.law z T
abbrev Both (R : Rings p) := Tab (Two (Slot.Val (R := R)) (Table.Val (R := R)))
/-- The tables, read from the cells. -/
def gathered (C' : Finset p.Party) (K : Both R) : Tbl R
  | .hash z => K (.inl (.plain z))
  | .rows a g => if Apart C' (R.garblers a) g then K (.inl (.rows a g)) else K (.inr (.rows a g))
  | .tables a g => K (.inl (.tables a g))
  | z => K (.inr z)
theorem tab_abs (x : Bytes ⊕ Table R) (K : Both R) :
    (lawWith (ro wideLaw) ((fun | .inl _ => pure 0 | .inr z => toWide C' z : (x : Bytes ⊕ Table R) → Wide R (Two (fun _ => Out) Table.Val x)) x) K).map
      (fun r => (r.1, gathered C' r.2)) = tab x (gathered C' K) := by
  rcases x with x | z
  · exact PMF.pure_map _ _
  have off (c : Slot R ⊕ Table R) (y) (z' : Table R) (h : match z' with
      | .hash z => c ≠ .inl (.plain z) | .tables a g => c ≠ .inl (.tables a g)
      | .rows a g => if Apart C' (R.garblers a) g then c ≠ .inl (.rows a g) else c ≠ .inr (.rows a g) | z => c ≠ .inr z) :
      gathered C' (update K c y) z' = gathered C' K z' := by
    cases z' <;> simp only [gathered] at h ⊢ <;> (try split_ifs at h ⊢) <;> exact update_of_ne (Ne.symm h) ..
  cases z with
  | rows a g =>
    simp only [toWide, tab]
    split_ifs with e
    all_goals
      simp only [slot, look]
      erw [lawWith_call]
      rw [ro_eq, ro_eq, PMF.map_comp]
      simp only [gathered, e, if_true, if_false]
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl (funext fun z' => ?_))
      dsimp only [comp_apply]
      refine (Classical.em _).elim (fun c => ?_) fun c => (Eq.trans (off _ _ _ ?_) (update_of_ne c ..).symm)
      · subst c; simp [gathered, e]
      · cases z' <;> simp only [] <;> (try split_ifs) <;> intro q <;> cases q <;> first | exact c rfl | contradiction
  | _ =>
    simp only [toWide, tab, slot, look]
    erw [lawWith_call]
    rw [ro_eq, ro_eq, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl (funext fun z' => ?_))
    dsimp only [comp_apply]
    refine (Classical.em _).elim (fun c => ?_) fun c => (Eq.trans (off _ _ _ ?_) (update_of_ne c ..).symm)
    · subst c; simp [gathered]
    · cases z' <;> simp only [] <;> (try split_ifs) <;> intro q <;> cases q <;> first | exact c rfl | contradiction

abbrev Quiet (c : Code' R α) : Prop := Reads (fun x => x.isLeft = false) c
theorem quiet_run {c : Code' R α} (h : Quiet c) (T : Tbl R) (H : Bytes → Option Out) :
    lawWith (under hashes (keeps Table.law)) c (T, H) = (lawWith tab c T).map fun r => (r.1, r.2, H) := by
  induction c generalizing T with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b) T)
  | ask x k ih =>
    cases x with
    | inl z => exact absurd h.1 (by simp)
    | inr z =>
      have e : under hashes (keeps Table.law) (.inr z) (T, H) = (ro Table.law z T).map fun r => (r.1, r.2, H) := by
        simp only [under, keeps]
        rcases e : T z with _ | y
        · simp only [ro_none _ e, lawWith_map, PMF.map_comp]; erw [lawWith_sample, PMF.map_comp]; rfl
        · simp only [ro_some _ e, lawWith_pure, PMF.pure_map]
      simp only [lawWith, PMF.map_bind]
      erw [e, PMF.bind_map]
      exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2)
theorem mean_abs {Q σ τ : Type} {A : Q → Type} {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q) → τ → PMF (A x × τ)} (abs : σ → τ)
    (D : Prog Q A α) (s : σ) (φ : α × τ → ℝ≥0∞) (e : ∀ x s, (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) :
    mean (lawWith h D s) (fun r => φ (r.1, abs r.2)) = mean (lawWith h' D (abs s)) φ := by
  rw [← lawWith_abs abs e, mean_map]
theorem pr_run {h : Host R} (q : ∀ x B, Quiet (h x B)) (D : Caller R Prop) : Pr (run h D) = (Odds (wideRun C' h (absorb D))).toReal := by
  have e : Odds (wideRun C' h (absorb D)) = mean (lawWith tab ((absorb D).serve h {}) fun _ => none) fun r => ind (r.1.1 ∨ r.1.2.broken) := by
    rw [Odds, wideRun, ← via_serve, Blur.lazy_ro, ← mean_ind_true, mean_map, mean_lawWith_map, lawWith_via,
      show (fun _ => none : Tbl R) = gathered C' fun _ => none from funext fun z => by cases z <;> simp [gathered],
      ← lawWith_abs (gathered C') tab_abs, mean_map]
  rw [e, Common.Pr, law_eq_lazy, Blur.lazy_ro, ← mean_ind_true, mean_map]
  refine congrArg ENNReal.toReal ?_
  unfold run aside absorb
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve]
  refine mean_abs (fun s : Board R × Tbl R × (Bytes → Option Out) => (s.2.2, s.1, s.2.1)) D ({}, fun _ => none, fun _ => none)
    (fun r => ind (r.1 ∨ r.2.2.1.broken)) fun x s => ?_
  cases x with
  | inl z =>
    simp only [under, keeps, lawWith_map, lawWith_sample, PMF.map_comp]
    erw [lawWith_call]
    simp only [under, keeps, lawWith_map, PMF.map_comp]
    erw [lawWith_call]; rfl
  | inr x =>
    have := quiet_run (q x s.1) s.2.1 s.2.2
    simp only [under, lawWith_map, PMF.map_comp] at this ⊢
    erw [this, lawWith_call]
    simp only [under, PMF.map_comp]; rfl

theorem quiet_look (z : Table R) : Quiet (look z) := ⟨rfl, fun _ => trivial⟩
theorem quiet_pure (a : α) : Quiet (pure a : Code' R α) := trivial
theorem quiet_sample (μ : PMF α) : Quiet (sample μ : Code' R α) := fun _ => trivial
theorem quiet_all {ι : Type} [Fintype ι] {f : ι → Code' R β} (h : ∀ i, Quiet (f i)) : Quiet (all f) := Reads.map _ (reads_each fun _ => h _)
theorem quiet_hidden (a : Name) : Quiet (hidden (R := R) a) := (quiet_look _).bind fun _ => (quiet_look _).bind fun _ => trivial
theorem quiet_secrets (l : Label p) : Quiet (secretsOf (R := R) l) := by
  cases l with
  | commit a => exact Reads.map _ (quiet_hidden a)
  | list l => trivial
  | step v => exact (quiet_look _).bind fun _ => (reads_each fun _ => quiet_hidden _).bind fun _ => trivial
section
attribute [local irreducible] Reads look all sample secretsOf
theorem quiet_bare (σ : Setting R) (o s j l) : Quiet (bare C C' σ o s j l) := by
  cases l <;> simp only [bare, garble] <;> repeat' first
    | exact quiet_look _ | exact quiet_pure _ | exact quiet_sample _ | exact quiet_secrets _
    | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine quiet_all fun _ => ?_ | refine reads_each fun _ => ?_ | refine Reads.map _ ?_
    | refine Reads.bind ?_ fun _ => ?_
theorem quiet_streams (σ : Setting R) (s j l) : Quiet (streams C C' σ s j l) := by
  cases l <;> simp only [streams] <;> repeat' first
    | exact quiet_look _ | exact quiet_pure _ | exact quiet_sample _ | exact quiet_secrets _
    | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine quiet_all fun _ => ?_ | refine reads_each fun _ => ?_ | refine Reads.map _ ?_
    | refine Reads.bind ?_ fun _ => ?_
attribute [local irreducible] bare streams
theorem quiet_ahead (J : Job R) (s j l m) : Quiet (ahead C C' J s j l m) := by
  cases l <;> simp only [ahead] <;> repeat' first
    | exact quiet_look _ | exact quiet_pure _ | exact quiet_sample _ | exact quiet_secrets _
    | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine quiet_all fun _ => ?_ | refine reads_each fun _ => ?_ | refine Reads.map _ ?_
    | refine Reads.bind ?_ fun _ => ?_
theorem quiet_cover (σ : Setting R) (s j z l m) : Quiet (cover C C' σ s j z l m) := by
  cases l <;> simp only [cover] <;> repeat' first
    | exact quiet_look _ | exact quiet_pure _ | exact quiet_sample _ | exact quiet_secrets _ | exact quiet_streams ..
    | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine quiet_all fun _ => ?_ | refine reads_each fun _ => ?_ | refine Reads.map _ ?_
    | refine Reads.bind ?_ fun _ => ?_
theorem quiet_unlock (σ : Setting R) (v i x z M) : Quiet (unlock C C' σ v i x z M) := by
  simp only [unlock]; repeat' first
    | exact quiet_look _ | exact quiet_pure _ | exact quiet_sample _ | exact quiet_secrets _
    | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine quiet_all fun _ => ?_ | refine reads_each fun _ => ?_ | refine Reads.map _ ?_
    | refine Reads.bind ?_ fun _ => ?_
attribute [local irreducible] cover ahead unlock
theorem quiet_fake (σ : Setting R) (M j l) : Quiet (fake C C' σ M j l) := by
  simp only [fake]; repeat' first
    | exact quiet_look _ | exact quiet_pure _ | exact quiet_sample _ | exact quiet_secrets _ | exact quiet_bare .. | exact quiet_cover ..
    | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine quiet_all fun _ => ?_ | refine reads_each fun _ => ?_ | refine Reads.map _ ?_
    | refine Reads.bind ?_ fun _ => ?_
end
theorem quiet_board {f g} (h : ∀ j l J M, Quiet (f j l J M)) (x : Post R) (B : Board R) : Quiet (board C C' f g x B) := by
  refine reads_ite (fun _ => ?_) fun _ => trivial
  cases x with
  | hash z => refine Reads.map _ ?_; cases B.set z; exacts [quiet_look _, trivial]
  | send j l J => exact Reads.map _ (h ..)
  | «show» j a k => exact Reads.map _ (quiet_hidden _)
theorem quiet_pad (x : Post R) (B : Board R) : Quiet (padBoard C C' x B) := by
  refine quiet_board (fun _ l _ _ => (quiet_secrets l).bind fun _ => (quiet_sample _).bind fun _ => (quiet_ahead ..).bind fun _ => ?_) x B
  refine (quiet_bare ..).bind fun _ => (quiet_streams ..).bind fun _ => ?_
  trivial
theorem quiet_lock (x : Post R) (B : Board R) : Quiet (lockBoard C C' x B) := by
  refine quiet_board (fun j l J M => (quiet_fake ..).bind fun a => Reads.map _ ?_) x B
  cases l with
  | commit a | list l => trivial
  | step v => exact reads_foldlM (fun M i => by cases M.answers v i; exacts [trivial, quiet_unlock ..]) _ _

theorem absorb_calls {D : Caller R Prop} {n : ℕ} {o : Post R → Bool} (h : Law.Calls (Sum.elim (fun _ => false) o) D n) :
    Law.Calls o (absorb D) n := by
  suffices ∀ (D : Caller R Prop) n H, Law.Calls (Sum.elim (fun _ => false) o) D n → Law.Calls o (Prod.fst <$> D.serve (σ := Bytes → Option Out)
      (fun | .inl z, T => sample (ro (fun _ => unif Out) z T) | .inr x, T => (·, T) <$> call x) H) n from this D n _ h
  intro D
  induction D with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun n H h b hb => ih b n H (h b hb)
  | ask x k ih =>
    intro n H h
    cases x with
    | inl z => exact fun r _ => ih r.1 n r.2 (h.2 _)
    | inr x => exact ⟨h.1, fun r => ih r _ H (h.2 r)⟩

theorem forms (l : Lifts) : Forms := fun p R C C' ε D F => by
  have up {x y : Wide R Prop} (h : ∀ ω, odds ω x = odds ω y) : (Odds x).toReal ≤ (Odds y).toReal := by
    have z : Odds (pure False : Wide R Prop) = 0 := by simp [Odds, MoulinCores.Wire.Locks.lazy_pure]
    have := l p R x y (pure False) fun ω => (h ω).le.trans le_self_add
    rw [z, mul_zero, add_zero] at this
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) this
  refine ⟨?_, ?_, fun g D => all_map _ (all_serve (fun x B => only_of_reads (owned_mix x B)) D _), fun h' m hD => absorb_calls ?_⟩
  · rw [pr_run (C' := C') quiet_pad]
    exact up fun ω => odds_eq (π := strip) rfl (fun x B N a => board_same (π := strip) (t := fun _ _ _ => True) (fun _ => rfl) (fun _ => rfl)
      (fun j l J M N h => by cases l <;> exact after_pad F.rings h M) (fun _ _ _ => by simp) x a) _
  · rw [pr_run (C' := C') quiet_lock]
    exact up fun ω => (odds_eq (π := id) rfl (fun x B N a => board_same (π := id) (t := fun M j a => j ∈ C' ∨ a ∈ M.passed) (fun _ => rfl) (fun _ => rfl)
      (fun j l J M N h => .of_eq ((id_map _).trans (after_lock h M))) (fun _ _ _ => by simp) x a) _).symm
  · convert calls_or hD.1 hD.2 using 1
    funext x; rcases x with _ | _ | _ | _ <;> rfl

end MoulinTables.Two.Wire.Locks.Form
