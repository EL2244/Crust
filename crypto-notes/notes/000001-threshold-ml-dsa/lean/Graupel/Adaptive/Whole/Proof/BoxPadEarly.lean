import Common.Hops.Proof.On
import Graupel.Adaptive.Whole.Proof.BoxPadSums
/-! # Pairwise pads: the pads among honest signers are drawn when their input is first used -/
noncomputable section
namespace Graupel.Falls.Pad
open Classical Finset Function Common Common.Hop Common.Hop.Moment Graupel.Proof Graupel.Proof.Up
open scoped ENNReal

/-! ## Written values over a lazy table -/
section
variable {Z G α β : Type}
/-- The program calls only points that meet A. -/
def Only (A : Z → Prop) : Prog Z (fun _ => G) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only A (k b)
  | .ask z k => A z ∧ ∀ v, Only A (k v)
theorem Only.bind {A : Z → Prop} {p : Prog Z (fun _ => G) α} {f : α → Prog Z (fun _ => G) β} (h : Only A p)
    (h' : ∀ a, Only A (f a)) : Only A (p >>= f) := by
  show Only A (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Only.map {A : Z → Prop} {p : Prog Z (fun _ => G) α} (f : α → β) (h : Only A p) : Only A (f <$> p) :=
  h.bind fun _ => trivial
theorem Only.each {A : Z → Prop} {n : ℕ} {f : Fin n → Prog Z (fun _ => G) α} (h : ∀ i, Only A (f i)) : Only A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
/-- The written value, or a call. -/
def reads (W : Z → Option G) (z : Z) : Prog Z (fun _ => G) G := (W z).elim (call z) pure
theorem overlay (ν : Z → PMF G) (W : Z → Option G) {A : Z → Prop} (p : Prog Z (fun _ => G) α) (hp : Only A p)
    (T T' : Tab fun _ : Z => G) (e : ∀ z, T z = (W z).or (T' z)) {F F' : α × _ → ℝ≥0∞}
    (h : ∀ a T₁ T₁', (∀ z, T₁ z = (W z).or (T₁' z)) → (∀ z, ¬ A z → T₁ z = T z) → F (a, T₁) ≤ F' (a, T₁')) :
    mean (lazyT ν p T) F ≤ mean (lazyT ν (p.via (reads W)) T') F' := by
  induction p generalizing T T' with
  | ret a => exact (mean_pure ..).trans_le ((h a T T' e fun _ _ => rfl).trans_eq (mean_pure ..).symm)
  | draw q k ih =>
    exact (mean_bind ..).trans_le ((mean_mono q fun b _ => ih b (hp b) T T' e h).trans_eq (mean_bind ..).symm)
  | ask z k ih =>
    show _ ≤ mean (lazyT ν (reads W z >>= fun v => (k v).via (reads W)) T') F'
    unfold reads
    cases w : W z with
    | some v => rw [lazyT_ask_some k (show T z = some v by rw [e, w]; rfl)]; exact ih v (hp.2 v) T T' e h
    | none =>
      have e' := e z; rw [w, Option.none_or] at e'
      show _ ≤ mean (lazyT ν (.ask z fun v => (k v).via (reads W)) T') F'
      cases t : T' z with
      | some v => rw [lazyT_ask_some k (e'.trans t), lazyT_ask_some _ t]; exact ih v (hp.2 v) T T' e h
      | none =>
        rw [lazyT_ask_none k (e'.trans t), lazyT_ask_none _ t, mean_bind, mean_bind]
        refine mean_mono _ fun v _ => ih v (hp.2 v) _ _ (fun y => ?_) fun a T₁ T₁' u u' => h a T₁ T₁' u fun y n =>
          (u' y n).trans (upd_ne fun (c : y = z) => n (c ▸ hp.1))
        by_cases c : y = z
        · subst c; rw [upd_self, upd_self, w]; rfl
        · rw [upd_ne c, upd_ne c, e]
end

variable {S : Setup}
abbrev Mat (S : Setup) := Party × Party → S.G
abbrev Written (S : Setup) := Cell S → Option S.G
/-- The point is the pad of two parties of H at the name n. -/
def Inside (n : S.M) (H : Finset Party) (z : Cell S) : Prop := z.1 = n ∧ z.2.1 ∈ H ∧ z.2.2 ∈ H ∧ z.2.1 < z.2.2
def glue (n : S.M) (H : Finset Party) (E : Mat S) (W : Written S) : Written S := fun z => if Inside n H z then some (E z.2) else W z
/-- The input that a call takes into use. -/
def Call.input : Call S → Option S.X | .pad x _ | .all x => some x | _ => none
def fresh (x : Call S) (b : Book S.X) (W : Written S) : PMF (Written S) := x.input.elim (.pure W) fun x =>
  if x ∈ b.seen then .pure W else (unif (Mat S)).map fun E => glue (S.name x) ((b.touch S.name S.set x).honest S.set x) E W
/-- The real reply. -/
def answer : (x : Call S) → Book S.X → Prog (Cell S) (fun _ => S.G) x.Reply
  | .pad x j, _ => among call (S.name x) (S.set x) j
  | .all x, b => each 128 fun j =>
      if j ∈ (b.touch S.name S.set x).honest S.set x then among call (S.name x) (S.set x) j else pure 0
  | .edge n i k, _ => call (n, i, k)
  | .mark _, _ | .drop .., _ => pure ()
theorem real_eq (x : Call S) (b : Book S.X) : realHost S call x b = (·, x.step S b) <$> answer x b := by cases x <;> rfl
def drawnHost (x : Call S) (s : Book S.X × Written S) : Prog (Cell S) (fun _ => S.G) (x.Reply × Book S.X × Written S) :=
  .draw (fresh x s.1 s.2) fun W => (·, x.step S s.1, W) <$> (answer x s.1).via (reads W)
def drawn (S : Setup) : Game Unit (Call.Reply S) Bool :=
  box (V := fun _ : Cell S => S.G) (fun _ => unif S.G) (.start, fun _ => none) drawnHost (¬ ·.1.bad)

theorem touch_bad {b : Book S.X} (x) (h : b.bad) : (b.touch S.name S.set x).bad := by
  unfold Book.touch; split_ifs <;> simp [h]
theorem step_bad {b : Book S.X} (x : Call S) (h : b.bad) : (x.step S b).bad := by
  cases x <;> simp [Call.step, Book.send, Book.all, Book.edge, Book.mark, Book.drop, touch_bad, h]
theorem real_leaves (x : Call S) (b : Book S.X) : Leaves (·.2 = x.step S b) (realHost S (V := fun _ : Cell S => S.G) call x b) :=
  real_eq x b ▸ leaves_map _ fun _ => rfl
theorem leaves_mono {Z α : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by simpa using leaves_bind (f := pure) h i
/-- The points that a call reads. -/
def Call.Reads : Call S → Cell S → Prop
  | .pad x _, z | .all x, z => z.1 = S.name x | .edge n i k, z => z = (n, i, k) | _, _ => False
theorem only_among (x : S.X) (P : Finset Party) (j : Party) :
    Only (·.1 = S.name x) (among (R := fun _ : Cell S => S.G) call (S.name x) P j) :=
  (Only.each fun k => by split_ifs; exacts [⟨rfl, fun _ => trivial⟩, trivial]).map _
theorem only_real (x : Call S) (b : Book S.X) : Only x.Reads (answer x b) := by
  cases x
  · exact only_among ..
  · exact Only.each fun j => by split_ifs; exacts [only_among .., trivial]
  · exact ⟨rfl, fun _ => trivial⟩
  all_goals trivial
theorem step_grows (x : Call S) (b : Book S.X) : b.marked ⊆ (x.step S b).marked ∧ b.seen ⊆ (x.step S b).seen ∧
    ∀ y ∈ x.input, y ∈ (x.step S b).seen := by
  have t (y) : (b.touch S.name S.set y).marked = b.marked ∧ b.seen ⊆ (b.touch S.name S.set y).seen ∧
      y ∈ (b.touch S.name S.set y).seen := by unfold Book.touch; split_ifs with h <;> simp [h]
  cases x with
  | pad y j => exact ⟨(t y).1.ge, (t y).2.1, fun _ e => Option.some.inj e ▸ (t y).2.2⟩
  | all y => exact ⟨(t y).1.ge, (t y).2.1, fun _ e => Option.some.inj e ▸ (t y).2.2⟩
  | mark i => exact ⟨subset_insert .., fun _ => id, nofun⟩
  | edge | drop => exact ⟨Subset.rfl, fun _ => id, nofun⟩
/-- Each drawn pad of two parties lies at the name of an input in use, or one of the two is corrupted. -/
def Known (b : Book S.X) (T : Written S) : Prop :=
  ∀ z, (T z).isSome → (∃ x ∈ b.seen, S.name x = z.1) ∨ z.2.1 ∈ b.marked ∨ z.2.2 ∈ b.marked
theorem Known.step {b : Book S.X} {T T₁ : Written S} {x : Call S} (h : Known (x.step S b) T) (ok : ¬ (x.step S b).bad)
    (same : ∀ z, ¬ x.Reads z → T₁ z = T z) : Known (x.step S b) T₁ := fun z u => by
  by_cases c : x.Reads z
  swap; · exact h z (same z c ▸ u)
  cases x with
  | pad y j => exact .inl ⟨y, (step_grows (.pad y j) b).2.2 y rfl, c.symm⟩
  | all y => exact .inl ⟨y, (step_grows (.all y) b).2.2 y rfl, c.symm⟩
  | edge n i k =>
    obtain rfl : z = (n, i, k) := c
    simp only [Call.step, Book.edge, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at ok
    exact .inr ok.2.1
  | mark | drop => exact c.elim
theorem Known.mono {b b' : Book S.X} {T : Written S} (h : Known b T) (m : b.marked ⊆ b'.marked) (s : b.seen ⊆ b'.seen) :
    Known b' T := fun z u => (h z u).imp (fun ⟨x, a, e⟩ => ⟨x, s a, e⟩) (Or.imp (@m _) (@m _))
theorem fill_inside {β : Type} (n : S.M) (H : Finset Party) (T : Written S) (h : ∀ z, Inside n H z → T z = none)
    (p : Prog (Cell S) (fun _ => S.G) β) (φ : β → ℝ≥0∞) : mean (lazy (fun _ => unif S.G) p T) φ =
      mean (unif (Mat S)) fun E => mean (lazy (fun _ => unif S.G) p (glue n H E T)) φ := by
  have all (l : List (Party × Party)) (T : Written S) (h : ∀ c ∈ l, T (n, c) = none) (nd : l.Nodup) :
      mean (lazy (fun _ => unif S.G) p T) φ = mean (unif (Mat S)) fun E =>
        mean (lazy (fun _ => unif S.G) p fun z => if z.1 = n ∧ z.2 ∈ l then some (E z.2) else T z) φ := by
    induction l generalizing T with
    | nil => simp
    | cons c l ih =>
      obtain ⟨hc, nd⟩ := List.nodup_cons.1 nd
      rw [redraw c, mean_comm, ← fill p (h c (by simp)), mean_bind]
      refine congrArg _ (funext fun y => (ih _ (fun d m => ?_) nd).trans (congrArg _ (funext fun E => ?_)))
      · exact (upd_ne fun e => hc (by obtain rfl : d = c := by simpa using e
                                      exact m)).trans (h d (by simp [m]))
      · congr 2; funext ⟨m, d⟩
        by_cases e : m = n ∧ d = c
        · obtain ⟨rfl, rfl⟩ := e; simp [hc]
        · rw [upd_ne (by simpa using e)]
          by_cases u : d = c
          · subst u; simp [show m ≠ n from fun v => e ⟨v, rfl⟩]
          · simp [u]
  rw [all (univ.filter fun c : Party × Party => Inside n H (n, c)).toList T (fun c m => h _ (by simpa using m)) (nodup_toList _)]
  congr 1; funext E; congr 2; funext ⟨m, d⟩
  exact if_congr (by simp only [mem_toList, mem_filter, mem_univ, true_and, Inside]) rfl rfl

theorem early_le (p : Prog (Call S) (Call.Reply S) Bool) : ∀ (b : Book S.X) (W T T' : Written S),
    (∀ z, T z = (W z).or (T' z)) → Known b T →
    lazy (fun _ => unif S.G) (rest (realHost S call) (¬ ·.bad) p b) T true ≤
      lazy (fun _ => unif S.G) (rest drawnHost (¬ ·.1.bad) p (b, W)) T' true := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => le_rfl
  | draw d k ih =>
    exact fun b W T T' e h => (bind_true ..).trans_le ((mean_mono _ fun a _ => ih a b W T T' e h).trans_eq (bind_true ..).symm)
  | ask x k ih =>
    intro b W T T' e h
    by_cases ok : (x.step S b).bad
    · exact (dead (fun y s n => leaves_mono (real_leaves y s) fun r u => by rw [u]; exact not_not.2 (step_bad y (not_not.1 n)))
        (leaves_mono (real_leaves x b) fun r u => by rw [u]; exact not_not.2 ok) k T).trans_le zero_le
    have g := step_grows x b
    have key (W T : Written S) (e : ∀ z, T z = (W z).or (T' z)) (h : Known (x.step S b) T) :
        lazy (fun _ => unif S.G) (rest (realHost S call) (¬ ·.bad) (.ask x k) b) T true ≤
        lazy (fun _ => unif S.G) (((·, x.step S b, W) <$> (answer x b).via (reads W)) >>= fun r =>
          rest drawnHost (¬ ·.1.bad) (k r.1) r.2) T' true := by
      rw [rest_ask, lazy_bind, lazy_bind, bind_true, bind_true, real_eq, lazyT_map, lazyT_map, avg_map, avg_map]
      exact overlay _ W _ (only_real x b) T T' e fun a T₁ T₁' u same => ih a _ W T₁ T₁' u (h.step ok same)
    rw [rest_ask drawnHost]
    refine le_trans ?_ (bind_true ..).ge
    have old : ∀ W', W' ∈ (PMF.pure W).support → _ := fun W' m => (PMF.mem_support_pure_iff ..).1 m ▸ key W T e (h.mono g.1 g.2.1)
    unfold fresh
    cases i : x.input with
    | none => exact le_mean _ old
    | some y =>
      by_cases m : y ∈ b.seen
      · simp only [Option.elim, if_pos m]; exact le_mean _ old
      simp only [Option.elim, if_neg m]
      have ok' : ¬ (b.touch S.name S.set y).bad := fun c => ok (by
        cases x <;> cases i <;> simp [Call.step, Book.send, Book.all, c])
      rw [← mean_ind_eq, fill_inside (S.name y) ((b.touch S.name S.set y).honest S.set y) T ?_, avg_map]
      · refine mean_mono _ fun E _ => (mean_ind_eq ..).trans_le (key _ _ (fun z => ?_) fun z u => ?_)
        · beta_reduce; unfold glue; split_ifs; exacts [rfl, e z]
        · unfold glue at u; split_ifs at u with c
          exacts [.inl ⟨y, g.2.2 y i, c.1.symm⟩, h.mono g.1 g.2.1 z u]
      · rintro z ⟨c, c1, c2, -⟩
        simp only [Book.touch, if_neg m, Book.honest, update_self, mem_sdiff, mem_inter, Bool.or_eq_true, decide_eq_true_eq,
          not_or] at ok' c1 c2
        refine Option.not_isSome_iff_eq_none.1 fun u => (h z u).elim (fun ⟨w, a, e⟩ => ok'.2 ⟨w, a, e.trans c⟩) ?_
        exact fun u => u.elim (fun u => c1.2 ⟨u, c1.1⟩) fun u => c2.2 ⟨u, c2.1⟩
theorem real_le_drawn (B) : (real S).chance B ≤ (drawn S).chance B := by
  rw [real, drawn, chance_box, chance_box]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (early_le (B ()) _ _ _ _ (fun _ => rfl) nofun)
end Graupel.Falls.Pad
