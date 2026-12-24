import Graupel.Adaptive.Whole.Proof.BoxPad
import Graupel.Moves.Proof.Boxes
/-! # Pads of many committees: the pads among honest signers are drawn when their input is first used -/
noncomputable section
namespace Graupel.Reshare.Moves.Pads
open Classical Finset Function Common Common.Hop Common.Hop.Moment Graupel.Falls Graupel.Falls.Pad Graupel.Proof Graupel.Proof.Up
open scoped ENNReal

/-! ## Two pairs of written values and lazy tables with the same values -/
section
variable {C Y G α : Type}
theorem reads_some (ν : C → PMF G) {W T : C → Option G} {z v} (h : (W z).or (T z) = some v) (k : G → Prog C (fun _ => G) α) :
    lazyT ν (Pad.reads W z >>= k) T = lazyT ν (k v) T := by
  unfold Pad.reads
  cases w : W z with
  | some u => rw [w] at h; cases h; rfl
  | none => rw [w, Option.none_or] at h; exact lazyT_ask_some k h
theorem overlay (ν : C × Y → PMF G) (c : C) (W W' : C × Y → Option G) {A : Y → Prop} (p : Prog Y (fun _ => G) α) (hp : Only A p)
    (T T' : Tab fun _ : C × Y => G) (e : ∀ z, (W z).or (T z) = (W' z).or (T' z)) {F F' : α × _ → ℝ≥0∞}
    (h : ∀ a T₁ T₁', (∀ z, (W z).or (T₁ z) = (W' z).or (T₁' z)) → (∀ z, ¬ (z.1 = c ∧ A z.2) → T₁ z = T z) → F (a, T₁) ≤ F' (a, T₁')) :
    mean (lazyT ν (p.via fun y => Pad.reads W (c, y)) T) F ≤ mean (lazyT ν (p.via fun y => Pad.reads W' (c, y)) T') F' := by
  induction p generalizing T T' with
  | ret a => exact (mean_pure ..).trans_le ((h a T T' e fun _ _ => rfl).trans_eq (mean_pure ..).symm)
  | draw q k ih =>
    exact (mean_bind ..).trans_le ((mean_mono q fun b _ => ih b (hp b) T T' e h).trans_eq (mean_bind ..).symm)
  | ask y k ih =>
    show mean (lazyT ν (Pad.reads W (c, y) >>= fun v => (k v).via _) T) F ≤ mean (lazyT ν (Pad.reads W' (c, y) >>= fun v => (k v).via _) T') F'
    cases u : (W (c, y)).or (T (c, y)) with
    | some v => rw [reads_some ν u, reads_some ν ((e _).symm.trans u)]; exact ih v (hp.2 v) T T' e h
    | none =>
      obtain ⟨w, t⟩ := Option.or_eq_none_iff.1 u
      obtain ⟨w', t'⟩ := Option.or_eq_none_iff.1 ((e _).symm.trans u)
      unfold Pad.reads; rw [w, w']
      refine (congrArg (mean · F) (lazyT_ask_none _ t)).trans_le (le_of_le_of_eq ?_ (congrArg (mean · F') (lazyT_ask_none _ t')).symm)
      rw [mean_bind, mean_bind]
      refine mean_mono _ fun v _ => ih v (hp.2 v) _ _ (fun z => ?_) fun a T₁ T₁' u u' => h a T₁ T₁' u fun z n =>
        (u' z n).trans (upd_ne fun (d : z = (c, y)) => n (d ▸ ⟨rfl, hp.1⟩))
      by_cases d : z = (c, y)
      · subst d; rw [upd_self, upd_self, w, w']
      · rw [upd_ne d, upd_ne d, e]
end

variable {S : Setup} {C : Type}
/-- Written pads of all committees, those of one committee, and a change of these. -/
abbrev Sheet (S : Setup) (C : Type) := C × Pad.Cell S → Option S.G
abbrev row (W : Sheet S C) (c : C) : Written S := fun z => W (c, z)
abbrev put (W : Sheet S C) (c : C) (V : Written S) : Sheet S C := fun z => if z.1 = c then V z.2 else W z
theorem row_put (W : Sheet S C) (c V) : row (put W c V) c = V := funext fun _ => if_pos rfl
theorem row_ne (W : Sheet S C) {c d : C} (h : d ≠ c) (V) : row (put W c V) d = row W d := funext fun _ => if_neg h
theorem put_row (W : Sheet S C) (c) : put W c (row W c) = W := funext fun z => by
  unfold put; split_ifs with h; exacts [h ▸ rfl, rfl]
theorem put_put (W : Sheet S C) (c V V') : put (put W c V) c V' = put W c V' := funext fun z => by
  unfold put; split_ifs <;> rfl
theorem put_comm (W : Sheet S C) {c d : C} (h : c ≠ d) (V V') : put (put W c V) d V' = put (put W d V') c V := funext fun z => by
  unfold put; split_ifs with a b; exacts [absurd (b.symm.trans a) h, rfl, rfl, rfl]
/-- The committee of a call, the call that its record sees, and the records after it. -/
def Call.place : Call S C → C | .run c _ | .give c .. => c
def Call.own : Call S C → Pad.Call S | .run _ x => x | .give _ z _ => .edge z.1 z.2.1 z.2.2
def Call.step (x : Call S C) (b : C → Book S.X) : C → Book S.X := update b x.place (x.own.step S (b x.place))
theorem step_bad {b : C → Book S.X} (x : Call S C) (h : ¬ ∀ c, ¬ (b c).bad) : ¬ ∀ c, ¬ (x.step b c).bad := fun u => h fun c d => by
  have := u c
  by_cases e : c = x.place
  · subst e; rw [Call.step, update_self] at this; exact this (Pad.step_bad _ d)
  · rw [Call.step, update_of_ne e] at this; exact this d
theorem real_via {Z : Type} {V : Z → Type} (cell : Pad.Cell S → Prog Z V S.G) (x : Pad.Call S) (b : Book S.X) :
    Pad.realHost S cell x b = (·, x.step S b) <$> (Pad.answer x b).via cell := by
  cases x <;> simp only [Pad.realHost, Pad.answer, among, Hop.via_map, via_each, via_ite, Common.via_call, Hop.via_pure] <;> rfl
/-- The tables of the committees. -/
abbrev cells (c : C) (z : Pad.Cell S) : Prog (C × Pad.Cell S) (fun _ => S.G) S.G := call (c, z)
theorem real_run (c : C) (x : Pad.Call S) (b W) : realHost S cells (.run c x) (b, W) =
    (·, (Call.run c x).step b, W) <$> (Pad.answer x (b c)).via fun z => Pad.reads W (c, z) := by
  rw [realHost, real_via]; exact Functor.map_map ..
theorem real_leaves (x : Call S C) (s) : Leaves (·.2.1 = x.step s.1) (realHost S cells x s) := by
  cases x
  · exact real_run .. ▸ leaves_map _ fun _ => rfl
  · exact rfl
/-- The written pads before a call is answered. -/
def Call.fresh : Call S C → (C → Book S.X) → Sheet S C → PMF (Sheet S C)
  | .run c x, b, W => (Pad.fresh x (b c) (row W c)).map (put W c)
  | .give .., _, W => .pure W
def drawnHost (x : Call S C) (s : (C → Book S.X) × Sheet S C) : Prog (C × Pad.Cell S) (fun _ => S.G) (x.Reply × (C → Book S.X) × Sheet S C) :=
  .draw (x.fresh s.1 s.2) fun W => realHost S cells x (s.1, W)
variable (S C) in
def drawn : Game Unit (Call.Reply S C) Bool :=
  box (V := fun _ : C × Pad.Cell S => S.G) (fun _ => unif S.G) (fun _ => .start, fun _ => none) drawnHost fun s => ∀ c, ¬ (s.1 c).bad

theorem fill_inside {β : Type} (c : C) (n : S.M) (H : Finset Party) (T : Sheet S C) (h : ∀ z, Inside n H z → T (c, z) = none)
    (p : Prog (C × Pad.Cell S) (fun _ => S.G) β) (φ : β → ℝ≥0∞) : mean (lazy (fun _ => unif S.G) p T) φ =
      mean (unif (Mat S)) fun E => mean (lazy (fun _ => unif S.G) p (put T c (glue n H E (row T c)))) φ := by
  have all (l : List (Party × Party)) (T : Sheet S C) (h : ∀ a ∈ l, T (c, n, a) = none) (nd : l.Nodup) :
      mean (lazy (fun _ => unif S.G) p T) φ = mean (unif (Mat S)) fun E =>
        mean (lazy (fun _ => unif S.G) p fun z => if z.1 = c ∧ z.2.1 = n ∧ z.2.2 ∈ l then some (E z.2.2) else T z) φ := by
    induction l generalizing T with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, nd⟩ := List.nodup_cons.1 nd
      rw [redraw a, mean_comm, ← Common.fill p (h a (by simp)), mean_bind]
      refine congrArg _ (funext fun y => (ih _ (fun d m => ?_) nd).trans (congrArg _ (funext fun E => ?_)))
      · exact (upd_ne fun e => ha (by obtain rfl : d = a := by simpa using e
                                      exact m)).trans (h d (by simp [m]))
      · congr 2; funext ⟨c', m, d⟩
        by_cases e : c' = c ∧ m = n ∧ d = a
        · obtain ⟨rfl, rfl, rfl⟩ := e; simp [ha]
        · rw [upd_ne (by simpa using e)]
          by_cases u : d = a
          · subst u; simp [show ¬ (c' = c ∧ m = n) from fun v => e ⟨v.1, v.2, rfl⟩, ← and_assoc]
          · simp [u]
  rw [all (univ.filter fun a : Party × Party => Inside n H (n, a)).toList T (fun a m => h _ (by simpa using m)) (nodup_toList _)]
  congr 1; funext E; congr 2; funext ⟨c', m, d⟩
  by_cases e : c' = c
  · subst e
    refine (if_congr ?_ rfl rfl).trans (if_pos rfl).symm
    simp only [mem_toList, mem_filter, mem_univ, true_and, Inside]
  · exact (if_neg fun u => e u.1).trans (if_neg e).symm

/-- The values that are written or drawn. -/
abbrev both (W T : Sheet S C) : Sheet S C := fun z => (W z).or (T z)
theorem early_le (p : Prog (Call S C) (Call.Reply S C) Bool) : ∀ (b : C → Book S.X) (W W' T T' : Sheet S C),
    (∀ z, both W T z = both W' T' z) → (∀ c, Known (b c) (row (both W T) c)) →
    lazy (fun _ => unif S.G) (rest (realHost S cells) (fun s => ∀ c, ¬ (s.1 c).bad) p (b, W)) T true ≤
      lazy (fun _ => unif S.G) (rest drawnHost (fun s => ∀ c, ¬ (s.1 c).bad) p (b, W')) T' true := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => le_rfl
  | draw d k ih =>
    exact fun b W W' T T' e h => (bind_true ..).trans_le ((mean_mono _ fun a _ => ih a b W W' T T' e h).trans_eq (bind_true ..).symm)
  | ask x k ih =>
    intro b W W' T T' e h
    by_cases ok : ∀ c, ¬ (x.step b c).bad
    swap
    · exact (dead (fun y s n => leaves_mono (real_leaves y s) fun r u => by rw [u]; exact step_bad y n)
        (leaves_mono (real_leaves x (b, W)) fun r u => by rw [u]; exact ok) k T).trans_le zero_le
    have ok' : ¬ (x.own.step S (b x.place)).bad := by simpa only [Call.step, update_self] using ok x.place
    have g := step_grows x.own (b x.place)
    have next {U U₁ : Sheet S C} (h : ∀ c, Known (x.step b c) (row U c))
        (same : ∀ z, ¬ (z.1 = x.place ∧ x.own.Reads z.2) → U₁ z = U z) (c) : Known (x.step b c) (row U₁ c) := by
      have := h c
      by_cases u : c = x.place
      · subst u; rw [Call.step, update_self] at this ⊢
        exact this.step ok' fun z n => same _ fun v => n v.2
      · rwa [show row U₁ c = row U c from funext fun z => same _ fun v => u v.1]
    have h' (c) : Known (x.step b c) (row (both W T) c) := by
      by_cases u : c = x.place
      · subst u; rw [Call.step, update_self]; exact (h _).mono g.1 g.2.1
      · rw [Call.step, update_of_ne u]; exact h c
    have key (W' T : Sheet S C) (e : ∀ z, both W T z = both W' T' z) (h : ∀ c, Known (x.step b c) (row (both W T) c)) :
        lazy (fun _ => unif S.G) (rest (realHost S cells) (fun s => ∀ c, ¬ (s.1 c).bad) (.ask x k) (b, W)) T true ≤
        lazy (fun _ => unif S.G) (realHost S cells x (b, W') >>= fun r =>
          rest drawnHost (fun s => ∀ c, ¬ (s.1 c).bad) (k r.1) r.2) T' true := by
      rw [rest_ask]
      cases x with
      | run c x =>
        rw [lazy_bind, lazy_bind, bind_true, bind_true, real_run, real_run, lazyT_map, lazyT_map, avg_map, avg_map]
        exact overlay _ c W W' _ (only_real x (b c)) T T' e fun a T₁ T₁' u same =>
          ih a _ W W' T₁ T₁' u (next h fun z n => congrArg _ (same z n))
      | give c z v =>
        refine ih () _ _ _ T T' (fun y => ?_) (next h fun y n => congrArg (Option.or · _) (update_of_ne ?_ ..))
        · by_cases d : y = (c, z)
          · subst d; simp only [both, update_self, Option.some_or]
          · simp only [both, update_of_ne d]; exact e y
        · rintro rfl; exact n ⟨rfl, rfl⟩
    rw [rest_ask drawnHost]
    refine le_trans ?_ (bind_true ..).ge
    have old : ∀ V ∈ (PMF.pure W').support, _ := fun V m => (PMF.mem_support_pure_iff ..).1 m ▸ key W' T e h'
    cases x with
    | give c z v => exact le_mean _ old
    | run c x =>
      simp only [Call.fresh, Pad.fresh]
      cases i : x.input with
      | none => simp only [Option.elim, PMF.pure_map, put_row]; exact le_mean _ old
      | some y =>
        by_cases m : y ∈ (b c).seen
        · simp only [Option.elim, if_pos m, PMF.pure_map, put_row]; exact le_mean _ old
        simp only [Option.elim, if_neg m]
        have ok'' : ¬ ((b c).touch S.name S.set y).bad := fun d => ok' (by
          cases x <;> cases i <;> simp [Call.own, Call.place, Pad.Call.step, Book.send, Book.all, d])
        have free (z) (u : Inside (S.name y) (((b c).touch S.name S.set y).honest S.set y) z) : both W T (c, z) = none := by
          obtain ⟨d, c1, c2, -⟩ := u
          simp only [Book.touch, if_neg m, Book.honest, update_self, mem_sdiff, mem_inter, Bool.or_eq_true, decide_eq_true_eq,
            not_or] at ok'' c1 c2
          refine Option.not_isSome_iff_eq_none.1 fun u => (h c z u).elim (fun ⟨w, a, e⟩ => ok''.2 ⟨w, a, e.trans d⟩) ?_
          exact fun u => u.elim (fun u => c1.2 ⟨u, c1.1⟩) fun u => c2.2 ⟨u, c2.1⟩
        rw [← mean_ind_eq, fill_inside c _ _ T fun z u => (Option.or_eq_none_iff.1 (free z u)).2, avg_map, avg_map]
        refine mean_mono _ fun E _ => (mean_ind_eq ..).trans_le (key _ _ (fun z => ?_) fun d z u => ?_)
        · obtain ⟨d, z⟩ := z
          simp only [both, put, glue]
          split_ifs with a u
          · subst a; rw [(Option.or_eq_none_iff.1 (free z u)).1]; rfl
          · subst a; exact e _
          · exact e _
        · simp only [both, put, glue, row] at u
          split_ifs at u with a v
          · subst a; exact .inl ⟨y, by simpa only [Call.step, Call.place, update_self] using g.2.2 y i, v.1.symm⟩
          · subst a; exact h' _ z u
          · exact h' _ z u
theorem real_le_drawn (B) : (real S C).chance B ≤ (drawn S C).chance B := by
  rw [real, drawn, chance_box, chance_box]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (early_le (B ()) _ _ _ _ _ (fun _ => rfl) nofun)
end Graupel.Reshare.Moves.Pads
