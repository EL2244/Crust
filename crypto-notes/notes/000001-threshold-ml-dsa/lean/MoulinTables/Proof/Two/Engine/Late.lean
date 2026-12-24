import MoulinTables.Proof.Two.Engine.Unread
import Common.HintMlwe.Proof.Sample

/-! # The streams of a name are drawn when it first appears, with keys from the tables -/
noncomputable section
namespace MoulinTables.Two.Run.Late
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Over Kernel Unread
open MoulinCores (coupled_maps coupled_binds coupled_seq Blur)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) (X : F.Rules C C') {α β : Type}

/-- The state after the first appearance of a name. -/
def born (s : Left F C C') (rid : F.Dg) (h : F.Sources × F.Values) (υ : F.Rounds) : Left F C C' :=
  (s.1, { s.2.1 with hid := update s.2.1.hid rid h, known := s.2.1.known.map fun n P => update (n P) rid (withRounds (n P rid) υ) }, update s.2.2 rid (some υ))
def touchP (s : Left F C C') (rid : F.Dg) : O F C C' (Left F C C') := if (s.2.2 rid).isSome then pure s else
  (fun b => born s rid b.2 b.1) <$> sample (unif (F.Rounds × (F.Sources × F.Values)))
/-- The late host, for each way to draw the streams of a new name. -/
def lateBy (touch : Left F C C' → F.Dg → O F C C' (Left F C C')) (key : Key) :
    (x : Move' F C C') → Left F C C' → O F C C' (x.Reply ℕ (Adv.Ans _) × Left F C C')
  | .read rid, s => if s.1.fixed ∧ s.1.desk.book.key ≠ none then (fun s => (s.2.2 rid, s)) <$> touch s rid else pure (none, s)
  | .start j x, s => left N X key 0 (.start j x) (s.1, s.2.1) >>= fun r : Option (F.Dg × ℕ) × _ =>
    r.1.elim (pure (none, r.2.1, r.2.2, s.2.2)) fun b => (some b, ·) <$> touch (r.2.1, r.2.2, s.2.2) b.1
  | x, s => lateLeft N X key x s
theorem late_eq (key : Key) : lateLeft N X key = lateBy N X touchL key := by
  funext x s
  cases x
  case start j x =>
    refine congrArg (left N X key 0 (.start j x) (s.1, s.2.1) >>= ·) (funext ?_)
    rintro ⟨_ | b, r⟩ <;> rfl
  all_goals rfl
variable (key : Key)
theorem by_shared (touch) (x : Move' F C C') (hx : Shared x) (s : Left F C C') :
    lateBy N X touch key x s = (fun r => (r.1, r.2.1, r.2.2, s.2.2)) <$> left N X key 0 x (s.1, s.2.1) := by
  cases x <;> first | exact hx.elim | rfl

/-! ## The moves of the left side -/
section Forms
variable (υ : F.Dg → F.Rounds) (s : F.Home) (f : (F.setting C C').Func)
theorem left_shared (x : Move' F C C') (hx : Shared x) : left N X key υ x (s, f) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (turnBy N (F.runPorts C C') key 0 x s).serve (runs X) f := by
  rw [Over.left, serveRuns_eq, turn_same N key υ s x hx]
theorem left_fix (k) : left N X key υ (.fix k) (s, f) = pure (if s.fixed then ((), s, f) else
    ((), { s with fixed := True }, { f with known := some (f.known.getD fun _ rid => withRounds (k.src rid) (υ rid)) })) := by
  simp only [Over.left, serveRuns_eq, turnBy]; split_ifs <;> rfl
theorem left_read (rid) : left N X key υ (.read rid) (s, f) = pure (if s.fixed ∧ s.desk.book.key ≠ none then some (υ rid) else none, s, f) := rfl
/-- The memory after a start. -/
def started (j : p.Party) (x : F.Order ⊕ Bytes) (b : Option (F.Dg × ℕ)) : F.Home := match b, x with
  | some b, .inl o => { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (b.1, o))) }
  | _, _ => s
theorem left_start (j x) : left N X key υ (.start j x) (s, f) = if s.fixed ∧ s.desk.book.key ≠ none then
    (fun r => (r.1, started s j x r.1, r.2)) <$> port (user X.profile (.start j x ()) f) else pure (none, s, f) := by
  simp only [Over.left, serveRuns_eq, turnBy]; split_ifs
  · rw [serve_map, Functor.map_map]
    simp only [runPorts, port, via_call, serve_call, runs]
    refine congrArg (· <$> _) (funext ?_)
    rintro ⟨_ | b, f⟩ <;> cases x <;> rfl
  · rfl
theorem started_fixed (j x b) : (started s j x b).fixed = s.fixed := by rcases b with _ | b <;> cases x <;> rfl
theorem start_kept (j x) : Leaves (fun r => r.2.hid = f.hid ∧ r.2.known = f.known ∧
    ∀ rid, (r.2.records rid).isSome → (f.records rid).isSome ∨ ∃ b ∈ (r.1 : Option (F.Dg × ℕ)), b.1 = rid) (user X.profile (.start j x ()) f) := by
  simp only [user]
  split
  · exact ⟨rfl, rfl, fun _ => .inl⟩
  · split_ifs
    · refine Kernel.leaves_bind (Kernel.leaves_true _) fun rid _ => ?_
      show (fun r : Option (F.Dg × ℕ) × (F.setting C C').Func => r.2.hid = f.hid ∧ r.2.known = f.known ∧
        ∀ rid, (r.2.records rid).isSome → (f.records rid).isSome ∨ ∃ b ∈ r.1, b.1 = rid) (ite _ _ _)
      split_ifs
      · refine ⟨rfl, rfl, fun r e => ?_⟩
        by_cases d : r = rid
        · exact .inr ⟨_, rfl, d.symm⟩
        · exact .inl (by simpa [Func.note, update_of_ne d] using e)
      · exact ⟨rfl, rfl, fun _ => .inl⟩
    · exact ⟨rfl, rfl, fun _ => .inl⟩
end Forms

/-! ## Late draws -/
abbrev Cells (F : Frame p) := F.Dg → F.Rounds × (F.Sources × F.Values)
def hidOf (c : Cells F) (ρ : F.Dg → Option F.Rounds) (t : F.Dg → F.Sources × F.Values) : F.Dg → F.Sources × F.Values :=
  fun rid => if (ρ rid).isSome then t rid else (c rid).2
def knownOf (c : Cells F) (ρ : F.Dg → Option F.Rounds) (n : Known F) : Known F :=
  fun rid => if (ρ rid).isSome then n rid else withRounds (n rid) (c rid).1
def roundsOf (c : Cells F) (ρ : F.Dg → Option F.Rounds) : F.Dg → F.Rounds := fun rid => (ρ rid).getD (c rid).1
variable (F C C') in
abbrev Early := (F.Home × (F.setting C C').Func) × (F.Dg → F.Rounds)
def fill (c : Cells F) (u : Left F C C') : Early F C C' := ((u.1, refill (hidOf c u.2.2 u.2.1.hid) (knownOf c u.2.2) u.2.1), roundsOf c u.2.2)
def early (x : Move' F C C') (s : Early F C C') : O F C C' (x.Reply ℕ (Adv.Ans _) × Early F C C') :=
  (fun r => (r.1, r.2, s.2)) <$> left N X key s.2 x s.1
structure Inv (u : Left F C C') : Prop where
  records : ∀ rid, (u.2.1.records rid).isSome → (u.2.2 rid).isSome
  fixed : u.1.fixed ↔ u.2.1.known.isSome
  touched : ∀ rid, (u.2.2 rid).isSome → u.1.fixed
theorem off {u : Left F C C'} (h : Inv u) (c : Cells F) :
    Off (fun rid => (u.2.2 rid).isSome) (hidOf c u.2.2 u.2.1.hid) (knownOf c u.2.2) u.2.1 :=
  ⟨fun rid B e => h.records rid (by rw [e]; rfl), fun rid e P => by
    simp only [Func.streams, refill]
    cases u.2.1.known <;> simp only [Option.map, Option.getD, hidOf, knownOf, if_pos e]⟩
theorem fill_born {u : Left F C C'} {rid} (no : ¬ (u.2.2 rid).isSome) (c : Cells F) (b) :
    fill c (born u rid b.2 b.1) = fill (update c rid b) u := by
  refine Prod.ext (Prod.ext rfl ?_) (funext fun r => ?_)
  · simp only [fill, born, refill, Option.map_map]
    congr 1
    · funext r
      by_cases e : r = rid
      · subst e; simp [hidOf, no]
      · simp [hidOf, update_of_ne e]
    · congr 1; funext n P r
      by_cases e : r = rid
      · subst e; simp [knownOf, no]
      · simp [knownOf, update_of_ne e]
  · by_cases e : r = rid
    · subst e; simp [fill, born, roundsOf, Option.not_isSome_iff_eq_none.1 no]
    · simp [fill, born, roundsOf, update_of_ne e]
theorem born_inv {u : Left F C C'} {rid} (a : ∀ r, (u.2.1.records r).isSome → (u.2.2 r).isSome ∨ r = rid) (b : u.1.fixed ↔ u.2.1.known.isSome)
    (c : u.1.fixed) (h υ) : Inv (born u rid h υ) :=
  ⟨fun r e => by
    by_cases d : r = rid
    · simp [born, d]
    · simpa [born, update_of_ne d] using (a r e).resolve_right d, by simpa [born] using b, fun _ _ => c⟩
theorem touch_inv {u : Left F C C'} {rid} (a : ∀ r, (u.2.1.records r).isSome → (u.2.2 r).isSome ∨ r = rid) (b : u.1.fixed ↔ u.2.1.known.isSome)
    (c : u.1.fixed) : Leaves (fun v => Inv v ∧ (v.2.2 rid).isSome) (touchP u rid) := by
  unfold touchP; split_ifs with e
  · exact ⟨⟨fun r d => (a r d).elim id (· ▸ e), b, fun _ _ => c⟩, e⟩
  · exact Kernel.leaves_map (Kernel.leaves_all _ fun _ => ⟨born_inv a b c _ _, by simp [born]⟩)
/-- A uniform table of cells, read after the first appearance of a name. -/
theorem touch_same (u : Left F C C') (rid) (k : Early F C C' → α) :
    (sample (unif (Cells F)) >>= fun c => (pure (k (fill c u)) : O F C C' α)).Same
      (touchP u rid >>= fun v => sample (unif (Cells F)) >>= fun c => pure (k (fill c v))) := by
  unfold touchP; split_ifs with e
  · exact .refl _
  · rw [bind_map_left]
    simp only [fill_born e]
    exact same_update rid _
theorem keeps (x : Move' F C C') (u : Left F C C') (h : Inv u) : Leaves (fun r => Inv r.2) (lateBy N X touchP key x u) := by
  by_cases hx : Shared x
  · rw [by_shared N X key _ x hx, left_shared N X key _ _ _ x hx]
    refine Kernel.leaves_map (Kernel.leaves_map (Kernel.leaves_mono (Kernel.leaves_and (serve_quiet X _ (turn_quiet N key 0 u.1 false x hx nofun) u.2.1).1
      (Kernel.leaves_serve (turn_steady N key 0 u.1 x hx) _ _)) fun r e => ?_))
    exact ⟨fun rid d => h.records rid (e.1.2.2 rid d), by rw [e.2.1, e.1.2.1]; exact h.fixed, fun rid d => e.2.1 ▸ h.touched rid d⟩
  cases x <;> try exact (hx trivial).elim
  case fix k => exact ⟨h.records, iff_of_true trivial rfl, fun _ _ => trivial⟩
  case read rid =>
    simp only [lateBy]; split_ifs with c
    · exact Kernel.leaves_map (Kernel.leaves_mono (touch_inv (fun r e => .inl (h.records r e)) h.fixed c.1) fun _ e => e.1)
    · exact h
  case start j x =>
    simp only [lateBy, left_start]; split_ifs with c
    · rw [bind_map_left]
      refine Kernel.leaves_bind (Kernel.leaves_via (start_kept X u.2.1 j x) _) ?_
      rintro ⟨_ | b, f⟩ ⟨-, e, d⟩
      · exact ⟨fun r a => h.records r ((d r a).resolve_right (by simp)), by rw [e]; exact h.fixed, h.touched⟩
      · refine Kernel.leaves_map (Kernel.leaves_mono (touch_inv (fun r a => (d r a).imp (h.records r) ?_) ?_ ?_) fun _ e => e.1)
        · rintro ⟨_, ⟨⟩, rfl⟩; rfl
        · rw [started_fixed, e]; exact h.fixed
        · rw [started_fixed]; exact c.1
    · exact h
theorem step (x : Move' F C C') (u : Left F C C') (h : Inv u) : (sample (unif (Cells F)) >>= fun c => early N X key x (fill c u)).Same
    (lateBy N X touchP key x u >>= fun r => sample (unif (Cells F)) >>= fun c => pure (r.1, fill c r.2)) := by
  by_cases hx : Shared x
  · obtain ⟨a, -, b⟩ := serve_quiet X _ (turn_quiet N key 0 u.1 false x hx nofun) u.2.1
    rw [by_shared N X key _ x hx, left_shared N X key _ _ _ x hx, Functor.map_map, bind_map_left]
    refine .trans (Prog.Same.right _ fun c => ?_) ((Prog.Same.sample_comm _ _ fun c r => pure (r.1.1, fill c (r.1.2, { r.2 with hid := u.2.1.hid }, u.2.2))).trans
      (same_right a fun r e => .of_eq (by rw [← e.1])))
    rw [early, fill, left_shared N X key _ _ _ x hx, Functor.map_map]
    refine ((b _ _ _ (off h c)).map _).trans (.of_eq ?_)
    rw [Functor.map_map, map_eq_pure_bind]; rfl
  cases x <;> try exact (hx trivial).elim
  case fix k =>
    refine .of_eq (congrArg _ (funext fun c => ?_))
    obtain ⟨s, f, ρ⟩ := u
    simp only [early, fill, left_fix, map_pure]
    refine congrArg pure (Prod.ext rfl (Prod.ext ?_ rfl))
    split_ifs with e
    · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h.fixed.1 e)
      refine Prod.ext ?_ ?_
      · cases s; simp only [Home.mk.injEq, true_and, and_true]; exact eq_true e
      · cases f; cases hn; rfl
    · have no : ρ = fun _ => none := funext fun rid => Option.not_isSome_iff_eq_none.1 fun d => e (h.touched rid d)
      have hn : f.known = none := Option.not_isSome_iff_eq_none.1 fun d => e (h.fixed.2 d)
      subst no
      cases f; cases hn; rfl
  case read rid =>
    have e (c : Cells F) : early N X key (.read rid) (fill c u) =
        pure (if u.1.fixed ∧ u.1.desk.book.key ≠ none then some ((fill c u).2 rid) else none, fill c u) := rfl
    simp only [lateBy, e]
    split_ifs with c
    · rw [bind_map_left]
      refine (touch_same u rid fun v => (some (v.2 rid), v)).trans (same_right (touch_inv (fun r e => .inl (h.records r e)) h.fixed c.1) fun v e => .of_eq ?_)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 e.2
      simp only [fill, roundsOf, hw, Option.getD_some]
    · exact .refl _
  case start j x =>
    simp only [lateBy, early, left_start, fill]
    split_ifs with c
    · simp only [user_refill X (.start j x ()) (fun _ _ _ e => by cases e), port, via_map, Functor.map_map, bind_map_left, LawfulMonad.bind_assoc]
      refine .trans (.of_eq (congrArg _ (funext fun c => map_eq_pure_bind ..))) ((Prog.Same.sample_comm _ _ _).trans
        (same_right (Kernel.leaves_via (start_kept X u.2.1 j x) _) ?_))
      rintro ⟨_ | b, f⟩ ⟨e, -⟩
      · exact .of_eq (by simp only [← e]; rfl)
      · simp only [Option.elim, bind_map_left, ← e]
        exact touch_same (started u.1 j x (some b), f, u.2.2) b.1 (some b, ·)
    · exact .refl _

def gameP (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); Over.whole (P w) key (lateBy N X touchP key) (·.1.desk.book) firstLeft
theorem serve_early (D : F.RunPlayer C C' α) (υ) (s : F.Home × (F.setting C C').Func) :
    D.serve (Over.host (early N X key)) (s, υ) = (fun r => (r.1, r.2, υ)) <$> D.serve (Over.host (left N X key υ)) s := by
  induction D generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih =>
    show (Over.host (early N X key) x (s, υ) >>= fun r => (k r.1).serve _ r.2) = _ <$> (Over.host (left N X key υ) x s >>= fun r => (k r.1).serve _ r.2)
    have : Over.host (early N X key) x (s, υ) = (fun r => (r.1, r.2, υ)) <$> Over.host (left N X key υ) x s := by
      cases x
      · simp only [Over.host, Functor.map_map]
      · rfl
    rw [this, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem early_same (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : (gameL N X P).Same (gameP N X P) := by
  refine Prog.Same.right _ fun key => Prog.Same.right _ fun w => ?_
  generalize P w = P
  have a := serve_fill (k := Over.host (early N X key)) (k' := Over.host (lateBy N X touchP key)) (unif (Cells F)) fill Inv
    (by rintro (z | x) u h
        exacts [Kernel.leaves_map (Kernel.leaves_all _ fun _ => h), keeps N X key x u h])
    (by rintro (z | x) u h
        · simp only [Over.host, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]; exact Prog.Same.sample_comm _ _ _
        · exact step N X key x u h) P firstLeft ⟨by simp [firstLeft, first], by simp [firstLeft, first], by simp [firstLeft]⟩
  have b := a.left fun r => Over.last (F := F) (C := C) (C' := C') key r.1 r.2.1.1.desk.book
  simp only [LawfulMonad.bind_assoc, pure_bind] at b
  refine .trans ?_ (b.trans (.trans (Prog.Same.right _ fun r => Prog.Same.sample_const _ (Over.last key r.1 r.2.1.desk.book)) (.of_eq (whole_eq P key _ (fun u : Left F C C' => u.1.desk.book) _).symm)))
  haveI : Nonempty ((F.Dg → F.Rounds) × (F.Dg → F.Sources × F.Values)) := ⟨(0, fun _ => (default, 0))⟩
  refine (Prog.Same.sample_pair _ _ _).trans ?_
  rw [← unif_prod]
  refine (Prog.Same.sample_unif_equiv (Equiv.arrowProdEquivProdArrow ..) _).symm.trans (.of_eq (congrArg _ (funext fun c => ?_)))
  rw [whole_eq, show fill c firstLeft = (({}, first fun r => (c r).2), fun r => (c r).1) from rfl, serve_early, bind_map_left]
  rfl

/-! ## The cells of attempts are read when the name appears -/
/-- The late draw, after reads of the tables of its attempts that nobody uses. -/
def touchQ (s : Left F C C') (rid : F.Dg) : O F C C' (Left F C C') := if (s.2.2 rid).isSome then pure s else
  (each F.most fun a => look (.keys (F.name rid a))) >>= fun _ => (fun b => born s rid b.2 b.1) <$> sample (unif (F.Rounds × (F.Sources × F.Values)))
theorem touch_blur (s : Left F C C') (rid) : Blur ν (touchP s rid) (touchQ s rid) := by
  unfold touchP touchQ; split_ifs
  exacts [.refl _, (Blur.drop _ _).symm]
theorem blur_map {x y : O F C C' α} (e : Blur ν x y) (f : α → β) : Blur ν (f <$> x) (f <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact e.left _
theorem move_blur (x : Move' F C C') (u : Left F C C') : Blur ν (lateBy N X touchP key x u) (lateBy N X touchQ key x u) := by
  by_cases hx : Shared x
  · rw [by_shared N X key _ x hx, by_shared N X key _ x hx]; exact .refl _
  cases x <;> try exact (hx trivial).elim
  case fix k => exact .refl _
  case read rid =>
    simp only [lateBy]; split_ifs
    exacts [blur_map (touch_blur _ _) _, .refl _]
  case start j x =>
    refine Blur.right _ ?_
    rintro ⟨_ | b, r⟩
    exacts [.refl _, blur_map (touch_blur _ _) _]
def gameQ (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); Over.whole (P w) key (lateBy N X touchQ key) (·.1.desk.book) firstLeft
theorem reads_same (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : lazy ν (gameP N X P) (fun _ => none) = lazy ν (gameQ N X P) (fun _ => none) := by
  have : Blur ν (gameP N X P) (gameQ N X P) := Blur.right _ fun key => Blur.right _ fun w => by
    rw [whole_eq, whole_eq]
    refine (Blur.serve ?_ _ _).left _
    rintro (z | x) u
    exacts [.refl _, move_blur N X key x u]
  simpa only [bind_pure] using this _ pure fun _ => none

/-- Runs and attempts at parties lie under names that have appeared. -/
structure Held (u : Left F C C') : Prop where
  runs : ∀ j n rid o, u.1.runs j n = some (rid, o) → (u.2.2 rid).isSome
  marks : ∀ j a, u.1.desk.book.mark j (.attempt a) ≠ none → ∃ rid i, (u.2.2 rid).isSome ∧ a = F.name rid i
theorem touchQ_held {u : Left F C C'} {rid} (a : ∀ j n r o, u.1.runs j n = some (r, o) → (u.2.2 r).isSome ∨ r = rid)
    (b : ∀ j a, u.1.desk.book.mark j (.attempt a) ≠ none → ∃ r i, (u.2.2 r).isSome ∧ a = F.name r i) : Leaves Held (touchQ u rid) := by
  unfold touchQ; split_ifs with e
  · exact ⟨fun j n r o d => (a j n r o d).elim id (· ▸ e), b⟩
  have up (h υ r) (d : (u.2.2 r).isSome ∨ r = rid) : ((born u rid h υ).2.2 r).isSome := by
    by_cases c : r = rid
    · simp [born, c]
    · simpa [born, update_of_ne c] using d.resolve_right c
  exact Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => Kernel.leaves_map (Kernel.leaves_all _ fun _ => ⟨fun j n r o d => up _ _ r (a j n r o d), fun j x d =>
    let ⟨r, i, c, e⟩ := b j x d; ⟨r, i, up _ _ r (.inl c), e⟩⟩)
theorem held (x : Move' F C C') (u : Left F C C') (h : Held u) : Leaves (fun r => Held r.2) (lateBy N X touchQ key x u) := by
  by_cases hx : Shared x
  · rw [by_shared N X key _ x hx, left_shared N X key _ _ _ x hx]
    refine Kernel.leaves_map (Kernel.leaves_map (Kernel.leaves_mono (Kernel.leaves_serve (turn_steady N key 0 u.1 x hx) _ _) fun r e => ?_))
    refine ⟨fun j n rid o d => h.runs j n rid o (e.2.1 ▸ d), fun j a d => (e.2.2 j a d).elim (h.marks j a) ?_⟩
    rintro ⟨l, n, rid, o, i, c, rfl⟩
    exact ⟨rid, i, h.runs l n rid o c, rfl⟩
  cases x <;> try exact (hx trivial).elim
  case fix k => exact ⟨h.runs, h.marks⟩
  case read rid =>
    simp only [lateBy]; split_ifs
    · exact Kernel.leaves_map (touchQ_held (fun j n r o d => .inl (h.runs j n r o d)) h.marks)
    · exact h
  case start j x =>
    simp only [lateBy, left_start]; split_ifs
    · rw [bind_map_left]
      refine Kernel.leaves_bind (Kernel.leaves_true _) ?_
      rintro ⟨_ | b, f⟩ -
      · exact ⟨h.runs, h.marks⟩
      · refine Kernel.leaves_map (touchQ_held (fun l n r o d => ?_) (by cases x <;> exact h.marks))
        cases x
        · by_cases c : l = j ∧ n = u.1.salts j
          · obtain ⟨rfl, rfl⟩ := c
            simp only [started, update_self, Option.some.injEq, Prod.mk.injEq] at d
            exact .inr d.1.symm
          · refine .inl (h.runs l n r o ?_)
            by_cases c' : l = j
            · subst c'; simpa only [started, update_self, update_of_ne fun e => c ⟨rfl, e⟩] using d
            · simpa only [started, update_of_ne c'] using d
        · exact .inl (h.runs l n r o d)
    · exact h

/-! ## Keys from the tables -/
/-- The table with one cell set. -/
def setAt {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem setAt_self {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (v : V z) : setAt T z v z = some v := update_self ..
theorem setAt_ne {Z : Type} {V : Z → Type} {T : Tab V} {y z : Z} {v : V z} (h : y ≠ z) : setAt T z v y = T y := update_of_ne h _ _
/-- New cells at distinct places are independent draws, and the table then holds them. -/
theorem fresh_law {Z W : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {n : ℕ} (μ : PMF W) (z : Fin n → Z) (inj : Injective z)
    (up : (i : Fin n) → W → V (z i)) (x : Fin n → Prog Z V W)
    (one : ∀ i T, T (z i) = none → lawWith (ro ν) (x i) T = μ.map fun v => (v, setAt T (z i) (up i v))) (T : Tab V) (h : ∀ i, T (z i) = none) :
    ∃ put : (Fin n → W) → Tab V, (∀ v i, put v (z i) = some (up i (v i))) ∧ (∀ v y, (∀ i, y ≠ z i) → put v y = T y) ∧
      lawWith (ro ν) (each n x) T = (each n fun _ => μ).map fun v => (v, put v) := by
  induction n generalizing T with
  | zero => exact ⟨fun _ => T, fun _ i => i.elim0, fun _ _ _ => rfl, (PMF.pure_map (fun v => (v, T)) Fin.elim0).symm⟩
  | succ n ih =>
    have ne (i : Fin n) : z i.succ ≠ z 0 := fun e => Fin.succ_ne_zero i (inj e)
    choose put a b c using fun w => ih (fun i => z i.succ) (fun i j e => Fin.succ_injective _ (inj e)) (fun i => up i.succ) (fun i => x i.succ)
      (fun i => one i.succ) (setAt T (z 0) (up 0 w)) fun i => (setAt_ne (ne i)).trans (h _)
    refine ⟨fun v => put (v 0) (Fin.tail v), fun v i => ?_, fun v y hy => (b _ _ y fun i => hy i.succ).trans (setAt_ne (hy 0)), ?_⟩
    · cases i using Fin.cases
      exacts [(b _ _ _ fun i => (ne i).symm).trans (setAt_self ..), a ..]
    · rw [each, each, lawWith_seq, one 0 T (h 0), PMF.bind_map]
      refine ext_mean fun φ => ?_
      simp only [mean_bind, mean_map, comp_def, lawWith_seq, c, mean_bind', mean_pure', lawWith_pure, mean_pure, Fin.cons_zero, Fin.tail_cons]
theorem look_law (z : Wire.Table F.R) (T : Tab (ZV F C C')) (h : T (.inr z) = none) :
    lawWith (ro ν) (look z : O F C C' _) T = z.law.map fun v => (v, setAt T (.inr z) v) := by
  rw [Wire.look, lawWith_call]; exact ro_none ν h
/-- The values of the tables that a stream gives. -/
def back (C' : Sets p.Party p.f) (k : F.Streams) (ck : F.Index → CoinKeys F.R) (kk : F.Index → Keys F.R) (dd : p.Party → Labels F.R)
    (h : F.Sources × F.Values) : (F.Index → CoinKeys F.R) × (F.Index → Keys F.R) × (p.Party → Labels F.R) :=
  let own {β : Type} [AddCommGroup β] (l : p.Party) (v : β) (g : F.Sources → β) : β :=
    if l ∈ C'.1 then v else g h.1 + ∑ U with U ≠ C' ∧ l ∉ U.1, g (k U).1
  let all {β : Type} [AddCommGroup β] (g : F.Sources → β) : β := g h.1 + ∑ U with U ≠ C', g (k U).1
  (fun a l => (own l (ck a l).1 (·.toss a (.inr (l, 0))), all (·.toss a (.inr (l, 1))), all (·.toss a (.inr (l, 2)))),
    fun a l => ((own l (kk a l).1.1 (·.seed a l false), own l (kk a l).1.2 (·.seed a l true)), own l (kk a l).2.1 (·.label a l), (kk a l).2.2),
    fun l => own l (dd l) (·.delta l))
theorem keyed_unif (k : F.Streams) (φ : (F.Index → Keys F.R) → F.Sources × F.Values → ENNReal) :
    (mean (unif (F.Index → CoinKeys F.R)) fun ck => mean (unif (F.Index → Keys F.R)) fun kk => mean (unif (p.Party → Labels F.R)) fun dd =>
      mean (unif (F.Sources × F.Values)) fun h => φ (back C' k ck kk dd h).2.1 (keyed C' k ck kk dd h)) =
      mean (unif (F.Index → Keys F.R)) fun kk => mean (unif (F.Sources × F.Values)) (φ kk) := by
  let f (x : ((F.Index → CoinKeys F.R) × (F.Index → Keys F.R) × (p.Party → Labels F.R)) × F.Sources × F.Values) :=
    (back C' k x.1.1 x.1.2.1 x.1.2.2 x.2, keyed C' k x.1.1 x.1.2.1 x.1.2.2 x.2)
  have inv : Involutive f := by
    rintro ⟨⟨ck, kk, dd⟩, h, m⟩
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ rfl)
    · funext a l; by_cases c : l ∈ C'.1 <;> simp [f, back, keyed, c]
    · funext a l; by_cases c : l ∈ C'.1 <;> simp [f, back, keyed, c]
    · funext l; by_cases c : l ∈ C'.1 <;> simp [f, back, keyed, c]
    · cases h
      simp only [f, back, keyed, Sources.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext a l b; by_cases c : l ∈ C'.1 <;> cases b <;> simp [c]
      · funext a l; by_cases c : l ∈ C'.1 <;> simp [c]
      · funext l; by_cases c : l ∈ C'.1 <;> simp [c]
      · funext a x
        rcases x with b | ⟨l, i⟩
        · rfl
        · by_cases c : l ∈ C'.1 <;> fin_cases i <;> simp [c]
  haveI : Nonempty ((F.Index → Keys F.R) × (p.Party → Labels F.R)) := ⟨(0, 0)⟩
  haveI : Nonempty ((F.Index → CoinKeys F.R) × (F.Index → Keys F.R) × (p.Party → Labels F.R)) := ⟨(0, 0, 0)⟩
  haveI : Nonempty (((F.Index → CoinKeys F.R) × (F.Index → Keys F.R) × (p.Party → Labels F.R)) × F.Sources × F.Values) := ⟨((0, 0, 0), default, 0)⟩
  have := mean_unif_equiv inv.toPerm fun x => φ x.1.2.1 x.2
  rw [mean_unif_prod, mean_unif_prod, mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_unif_prod (α := F.Index → Keys F.R), mean_const, Involutive.coe_toPerm, f] using this
theorem name_inj {r r' : F.Dg} {a a' : F.Index} (e : F.name r a = F.name r' a') : r = r' ∧ a = a' := by
  have m := congrArg (· % F.most) e
  simp only [Frame.name, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] at m
  simp only [Frame.name, m, Nat.add_right_cancel_iff] at e
  exact ⟨(Fintype.equivFin _).injective (Fin.ext (Nat.eq_of_mul_eq_mul_right a.pos e)), Fin.ext m⟩
theorem batch_inj {r r' : F.Dg} (e : batchOf r = batchOf r') : r = r' := (Fintype.equivFin _).injective (Fin.ext e)
/-- The entries that Commit reads. -/
def side (s : Keys F.R) : Aside F.R := fun g => (s g).2.2
/-- The tables agree off the cells of keys and in the entries that Commit reads, and the second has no such cell under a name that has not appeared. -/
structure Tabs (ρ : F.Dg → Option F.Rounds) (T T' : Tab (ZV F C C')) : Prop where
  off : ∀ z, keyCell z = false → T z = T' z
  sides : ∀ a, Option.map side (T (.inr (.keys a))) = Option.map side (T' (.inr (.keys a)))
  new : ∀ rid, ¬ (ρ rid).isSome → (∀ a, T' (.inr (.coinKeys (F.name rid a))) = none ∧ T' (.inr (.keys (F.name rid a))) = none) ∧
    T' (.inr (.deltas (batchOf rid))) = none
theorem and_left {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {P : α → Prop} (h : ∀ a ∈ μ.support, P a) :
    Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun G G' h1 hG => by
  rw [show mean μ G = mean μ fun a => if P a then G a else 0 from mean_congr μ fun a ha => (if_pos (h a ha)).symm]
  refine c _ G' (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => ?_
  split_ifs with x; exacts [hG a b ⟨r, x⟩, zero_le]
/-- A program that reads no marked cell leaves these cells as they are. -/
theorem quiet_cells {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {o : Z → Bool} {x : Prog Z V α} (h : x.Calls o 0) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) x T).support, ∀ z, o z = true → r.2 z = T z := by
  induction x generalizing T with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact fun _ _ => rfl
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) T r hr
  | ask y k ih =>
    intro r hr z hz
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have hy : o y = false := by simpa using h.1
    refine (ih b.1 (by simpa [hy] using h.2 b.1) b.2 r hr z hz).trans ?_
    have ne : z ≠ y := fun e => by rw [e, hy] at hz; cases hz
    rcases c : T y with _ | v
    · rw [ro_none ν c] at hb
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      exact update_of_ne ne _ _
    · rw [ro_some ν c] at hb
      rw [(PMF.mem_support_pure_iff _ _).1 hb]
theorem quiet_tabs {x : O F C C' α} (h : x.Calls keyCell 0) {ρ T T'} (t : Tabs ρ T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs ρ r.2 r'.2) 1 0 (lawWith (ro ν) x T) (lawWith (ro ν) x T') :=
  (and_left (apart ν keyCell x h t.off) (quiet_cells ν h T)).mono (fun _ _ e => ⟨e.1.1, e.1.2.1,
    fun a => by rw [e.2 _ rfl, e.1.2.2 _ rfl]; exact t.sides a,
    fun rid n => ⟨fun a => ⟨(e.1.2.2 _ rfl).trans ((t.new rid n).1 a).1, (e.1.2.2 _ rfl).trans ((t.new rid n).1 a).2⟩,
      (e.1.2.2 _ rfl).trans (t.new rid n).2⟩⟩) le_rfl le_rfl
/-- Commit reads the same entries on both sides. -/
theorem side_tabs {ρ : F.Dg → Option F.Rounds} {T T'} (t : Tabs ρ T T') {rid i} (h : (ρ rid).isSome) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs ρ r.2 r'.2) 1 0 (lawWith (ro ν) (aside' (F.name rid i) : O F C C' _) T)
      (lawWith (ro ν) (aside' (F.name rid i) : O F C C' _) T') := by
  have s := t.sides (F.name rid i)
  rw [aside', lawWith_map, lawWith_map]
  refine Coupled.map ?_
  rcases c : T (.inr (.keys (F.name rid i))) with _ | v <;> rcases c' : T' (.inr (.keys (F.name rid i))) with _ | v' <;> rw [c, c'] at s
  · rw [look_law _ T c, look_law _ T' c']
    refine coupled_maps _ fun v _ => ⟨rfl, fun z hz => ?_, fun a => ?_, fun r n => ?_⟩
    · have ne : z ≠ .inr (.keys (F.name rid i)) := fun e => by subst e; cases hz
      exact (setAt_ne ne).trans ((t.off z hz).trans (setAt_ne ne).symm)
    · by_cases e : a = F.name rid i
      · subst e; exact congrArg (Option.map side) ((setAt_self T _ v).trans (setAt_self T' _ v).symm)
      · have b : (.inr (.keys a) : Z F C C') ≠ .inr (.keys (F.name rid i)) := by simpa using e
        exact (congrArg (Option.map side) (setAt_ne b)).trans ((t.sides a).trans (congrArg (Option.map side) (setAt_ne b)).symm)
    · have ne (a) : F.name r a ≠ F.name rid i := fun e => n ((name_inj e).1 ▸ h)
      exact ⟨fun a => ⟨(setAt_ne (by simp)).trans ((t.new r n).1 a).1, (setAt_ne (by simpa using ne a)).trans ((t.new r n).1 a).2⟩,
        (setAt_ne (by simp)).trans (t.new r n).2⟩
  · cases s
  · cases s
  · rw [Wire.look, lawWith_call, lawWith_call, ro_some ν c, ro_some ν c']
    exact Coupled.pure ⟨Option.some.inj s, t⟩
theorem touch_tabs (u : Left F C C') (rid) {T T'} (t : Tabs u.2.2 T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs r.1.2.2 r.2 r'.2) 1 0 (lawWith (ro ν) (touchQ u rid) T) (lawWith (ro ν) (touchL u rid) T') := by
  unfold touchQ touchL; split_ifs with e
  · exact Coupled.pure ⟨rfl, t⟩
  obtain ⟨n₁, n₂⟩ := t.new rid e
  have none₀ (a) : T (.inr (.keys (F.name rid a))) = none := by
    have := t.sides (F.name rid a)
    rw [(n₁ a).2] at this
    exact Option.map_eq_none_iff.1 this
  have cells (T₀ : Tab (ZV F C C')) := fresh_law ν (unif (Keys F.R)) (fun a : F.Index => .inr (.keys (F.name rid a)))
    (fun a a' d => (name_inj (by simpa using d)).2) (fun _ v => v) (fun a => look (.keys (F.name rid a))) (fun a T h => look_law _ T h) T₀
  obtain ⟨put, p₁, p₂, p₃⟩ := cells T none₀
  obtain ⟨coin, -, c₂, c₃⟩ := fresh_law ν (unif (CoinKeys F.R)) (fun a : F.Index => .inr (.coinKeys (F.name rid a)))
    (fun a a' d => (name_inj (by simpa using d)).2) (fun _ v => v) (fun a => look (.coinKeys (F.name rid a))) (fun a T h => look_law _ T h) T'
    fun a => (n₁ a).1
  choose put' q₁ q₂ q₃ using fun ck => cells (coin ck) fun a => (c₂ ck _ fun _ => by simp).trans (n₁ a).2
  have d₀ (ck kk) : put' ck kk (.inr (.deltas (batchOf rid))) = none := ((q₂ ck kk _ fun _ => by simp).trans (c₂ ck _ fun _ => by simp)).trans n₂
  let k := Frame.under u.2.1 rid
  have e₁ : lawWith (ro ν) ((each F.most fun a => look (.keys (F.name rid a))) >>= fun _ =>
        (fun b => born u rid b.2 b.1) <$> sample (unif (F.Rounds × (F.Sources × F.Values))) : O F C C' _) T =
      (each F.most fun _ => unif (CoinKeys F.R)).bind fun ck => (each F.most fun _ => unif (Keys F.R)).bind fun kk =>
        (unif (p.Party → Labels F.R)).bind fun dd => (unif (F.Sources × F.Values)).bind fun h => (unif F.Rounds).map fun υ =>
          (born u rid (keyed C' k ck kk dd h) υ, put (back C' k ck kk dd h).2.1) := by
    refine ext_mean fun φ => ?_
    rw [mean_lawWith_seq, p₃]
    simp only [mean_bind, mean_map, HintMlwe.each_unif, mean_lawWith_map, mean_lawWith_sample]
    refine Eq.trans ?_ (keyed_unif k fun kk h => mean (unif F.Rounds) fun υ => φ (born u rid h υ, put kk)).symm
    exact congrArg _ (funext fun kk => by rw [mean_unif_prod, mean_comm])
  rw [e₁, lawWith_seq, c₃, PMF.bind_map]
  refine coupled_binds _ fun ck _ => ?_
  rw [comp_apply, lawWith_seq, q₃, PMF.bind_map]
  refine coupled_binds _ fun kk _ => ?_
  rw [comp_apply, lawWith_seq, look_law _ _ (d₀ ck kk), PMF.bind_map]
  refine coupled_binds _ fun dd _ => ?_
  rw [comp_apply, lawWith_sample_seq]
  refine coupled_binds _ fun h _ => ?_
  rw [lawWith_sample_seq]
  have rest (z) (a : ∀ i, z ≠ .inr (.coinKeys (F.name rid i))) (b : ∀ i, z ≠ .inr (.keys (F.name rid i))) (c : z ≠ .inr (.deltas (batchOf rid))) :
      setAt (put' ck kk) (.inr (.deltas (batchOf rid))) dd z = T' z := (setAt_ne c).trans ((q₂ ck kk z b).trans (c₂ ck z a))
  refine coupled_binds _ fun υ _ => Coupled.pure ⟨rfl, fun z hz => ?_, fun a => ?_, fun r n => ?_⟩
  · exact ((p₂ _ z fun i d => by subst d; cases hz).trans (t.off z hz)).trans
      (rest z (fun i d => by subst d; cases hz) (fun i d => by subst d; cases hz) fun d => by subst d; cases hz).symm
  · by_cases c : ∃ i, a = F.name rid i
    · obtain ⟨i, rfl⟩ := c
      exact (congrArg (Option.map side) (p₁ _ i)).trans (congrArg (Option.map side) ((setAt_ne (by simp)).trans (q₁ ck kk i))).symm
    · have b (i) : (.inr (.keys a) : Z F C C') ≠ .inr (.keys (F.name rid i)) := by simpa using fun e => c ⟨i, e⟩
      exact (congrArg (Option.map side) (p₂ _ _ b)).trans ((t.sides a).trans (congrArg (Option.map side) (rest _ (by simp) b (by simp))).symm)
  · have d : r ≠ rid := fun d => n (by simp [born, d])
    have n' : ¬ (u.2.2 r).isSome := by simpa [born, update_of_ne d] using n
    have ne (a i : F.Index) : F.name r a ≠ F.name rid i := fun c => d (name_inj c).1
    exact ⟨fun a => ⟨(rest _ (by simpa using ne a) (by simp) (by simp)).trans ((t.new r n').1 a).1,
      (rest _ (by simp) (by simpa using ne a) (by simp)).trans ((t.new r n').1 a).2⟩,
      (rest _ (by simp) (by simp) (by simpa using fun c => d (batch_inj c))).trans (t.new r n').2⟩
theorem commit_tabs (j a) (u : Left F C C') (h : Held u) {T T'} (t : Tabs u.2.2 T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs u.2.2 r.2 r'.2) 1 0
      (lawWith (ro ν) ((turnBy N (F.runPorts C C') key 0 (.commit j a) u.1).serve (runs X) u.2.1) T)
      (lawWith (ro ν) ((turnBy N (F.runPorts C C') key 0 (.commit j a) u.1).serve (runs X) u.2.1) T') := by
  simp only [turnBy]
  by_cases c : u.1.desk.Waits j a ∧ (a ∈ u.1.desk.book.committed ∨ u.1.desk.book.tries < N)
  · obtain ⟨rid, i, o, rfl⟩ := h.marks j a (by rw [c.1.1]; nofun)
    have e (f : (F.setting C C').Func) : (aside' (F.name rid i) : F.Code (F.setting C C').Both (Both.Ans _) _).serve (runs X) f =
        (·, f) <$> (aside' (F.name rid i) : O F C C' _) := by
      rw [aside', aside', serve_map, Wire.look, serve_call, runs, Functor.map_map, Functor.map_map]
    rw [if_pos c, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, lawWith_sample_seq]
    refine coupled_binds _ fun y _ => ?_
    rw [serve_seq, e, bind_map_left, lawWith_seq, lawWith_seq]
    refine coupled_seq (side_tabs t o) ?_
    rintro ⟨s, U⟩ ⟨_, U'⟩ ⟨rfl, d⟩
    refine quiet_tabs ((serve_quiet X (b := true) _ ?_ _).2.1 rfl) d
    exact zero_bind (send_quiet (loud_off _) ..) fun _ => trivial
  · rw [if_neg c]; exact Coupled.pure ⟨rfl, t⟩
theorem move_tabs (x : Move' F C C') (u : Left F C C') (h : Held u) {T T'} (t : Tabs u.2.2 T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs r.1.2.2.2 r.2 r'.2) 1 0
      (lawWith (ro ν) (lateBy N X touchQ key x u) T) (lawWith (ro ν) (lateBy N X touchL key x u) T') := by
  by_cases hx : Shared x
  · rw [by_shared N X key _ x hx, by_shared N X key _ x hx, left_shared N X key _ _ _ x hx, Functor.map_map, lawWith_map, lawWith_map]
    by_cases hc : ∃ j a, x = .commit j a
    · obtain ⟨j, a, rfl⟩ := hc
      exact Coupled.map ((commit_tabs N X key j a u h t).mono (fun _ _ e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
    · exact Coupled.map ((quiet_tabs ((serve_quiet X _ (turn_quiet N key 0 u.1 true x hx fun _ j a e => hc ⟨j, a, e⟩) u.2.1).2.1 rfl) t).mono
        (fun _ _ e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
  cases x <;> try exact (hx trivial).elim
  case fix k => exact Coupled.pure ⟨rfl, t⟩
  case read rid =>
    simp only [lateBy]; split_ifs
    · rw [lawWith_map, lawWith_map]
      exact Coupled.map ((touch_tabs u rid t).mono (fun _ _ e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
    · exact Coupled.pure ⟨rfl, t⟩
  case start j x =>
    simp only [lateBy, left_start]; split_ifs
    · rw [bind_map_left, bind_map_left, lawWith_seq, lawWith_seq]
      refine coupled_seq (quiet_tabs (port_quiet _) t) ?_
      rintro ⟨⟨_ | b, f⟩, U⟩ ⟨_, U'⟩ ⟨rfl, e⟩
      · exact Coupled.pure ⟨rfl, e⟩
      · simp only [Option.elim, lawWith_map]
        exact Coupled.map ((touch_tabs (_, f, u.2.2) b.1 e).mono (fun _ _ e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
    · exact Coupled.pure ⟨rfl, t⟩
theorem tables_le (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) :
    lazy ν (gameQ N X P) (fun _ => none) True ≤ lazy ν (gameLL N X P) (fun _ => none) True := by
  rw [gameQ, gameLL]
  simp only [late_eq]
  rw [← mean_ind_true, ← mean_ind_true, MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, mean_map, mean_map,
    mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine mean_mono _ fun key _ => ?_
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine mean_mono _ fun w _ => ?_
  generalize P w = P
  have S : MoulinCores.Sim (fun a b : Left F C C' × Tab (ZV F C C') => a.1 = b.1 ∧ Tabs a.1.2.2 a.2 b.2 ∧ Held a.1)
      (Common.under (ro ν) (Over.host (lateBy N X touchQ key))) (Common.under (ro ν) (Over.host (lateBy N X touchL key))) := by
    rintro (z | x) ⟨u, T⟩ ⟨_, T'⟩ ⟨rfl, t, h⟩
    · simp only [Common.under, Over.host, lawWith_map, PMF.map_comp]
      exact Coupled.map ((quiet_tabs (x := hashed z) (Prog.Calls.call_zero rfl 0) t).mono (fun _ _ e => ⟨e.1, rfl, e.2, h⟩) le_rfl le_rfl)
    · exact Coupled.map ((and_left (move_tabs N X key x u h t) (lawWith_leaves (held N X key x u h) T)).mono
        (fun _ _ e => ⟨by rw [e.1.1], by rw [e.1.1], e.1.2, e.2⟩) le_rfl le_rfl)
  let φ (r : (Bytes × Sig) × Left F C C' × Tab (ZV F C C')) :=
    mean (lawWith (ro ν) (Over.last (F := F) (C := C) (C' := C') key r.1 r.2.1.1.desk.book) r.2.2) fun y => ind y.1
  have := S.run P (s := (firstLeft, fun _ => none)) (t := (firstLeft, fun _ => none)) ⟨rfl, ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩⟩, nofun, fun _ _ e => (e rfl).elim⟩ φ φ
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun a b e => by
      have q : (Over.last (F := F) (C := C) (C' := C') key b.1 b.2.1.1.desk.book).Calls keyCell 0 :=
        zero_bind (by simpa using Prog.Calls.accepts (k := 0) (fun z => Prog.Calls.call_zero rfl 0) ..) fun _ => trivial
      simpa [φ, e.1, e.2.1] using (quiet_tabs q e.2.2.1).mean_fst_le (fun _ _ d => d.1) ind_le_one
  rw [one_mul, add_zero] at this
  simp only [whole_eq, mean_lawWith_seq]
  exact (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).trans_le
    (this.trans_eq (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm)
end Late

theorem stepLate [Draws] : StepLate := fun _ _ _ _ X N P => 
  ((Late.early_same N X P).lazy_eq Over.ν _ ▸ Late.reads_same N X P ▸ Late.tables_le N X P :)

end MoulinTables.Two.Run
