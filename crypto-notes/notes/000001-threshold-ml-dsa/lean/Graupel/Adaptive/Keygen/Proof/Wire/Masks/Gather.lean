import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Moved
/-! # The layer hides the secrets of h: the step of another party under the two key stores -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View)
open Graupel.Keygen.Links (Tools Seat Order Steps Part prim)
open Graupel.Keygen.Links.Counts (step_none step_some)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {e : Spare} {P : Stand} {C : Finset Party} {a : Seat Λ} {α β : Type}

/-! ## The calls of a party other than h -/
/-- These calls are neutral, and they move neither the recorded points nor the pad. -/
def Plain (h : Party) (x : Asked Λ) : Prop := Neutral h x ∧ ¬ Moves h .given x ∧ ¬ Moves h .pad x
theorem calm_mono {Q : Type} {R : Q → Type} {G G' : Q → Prop} {p : Prog Q R α} (hp : Calm G p) (u : ∀ x, G x → G' x) : Calm G' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨u x hp.1, fun r => ih r (hp.2 r)⟩
theorem plain_hear (t p) : Calm (Plain h) (a.hear N t p) :=
  calm_hear a (fun _ _ _ _ _ => ⟨trivial, id, id⟩) (fun _ => ⟨trivial, id, id⟩) t p
theorem plain_views (p : Keygen.Whole.Code α) : Calm (Plain h) (p.via fun z => (.ask (.inl z) .ret : Steps Λ _)) := by
  refine calm_via (fun z => ?_) p
  exact ⟨⟨trivial, id, id⟩, fun _ => trivial⟩
theorem plain_speak (n : a.me ≠ h) (ι : ℕ) : Calm (Plain h) (a.speak T N ι) := by
  have tags (b : Seat Λ) (x) : Calm (Plain h) (b.tagsTo N x) := calm_tags b (fun _ _ _ _ => ⟨trivial, id, id⟩) x
  have pad (d : Λ.Hist) (x) : Calm (Plain h) (Keygen.Links.used ι <$> prim (.pad a.me ι d x)) := calm_map _ (Near.call ⟨n, id, id⟩)
  unfold Seat.speak; dsimp only
  split
  · exact calm_ite (Near.seq (Near.call ⟨n, id, id⟩) fun _ => Near.seq (Near.each fun _ => calm_ite
      (Near.call ⟨.inl ⟨n, .inr rfl⟩, fun u => n u.1, id⟩) trivial) fun _ =>
      Near.seq (Near.each fun _ => calm_ite (Near.call ⟨n, n, id⟩) trivial) fun _ => trivial) trivial
  · exact Near.seq (pad ..) fun _ => trivial
  · exact Near.seq (pad ..) fun _ => Near.seq (tags ..) fun _ => trivial
  · exact Near.seq (pad ..) fun _ => trivial
  · exact Near.seq (Near.call ⟨trivial, id, n⟩) fun _ => Near.seq (tags ..) fun _ => trivial
  · exact Near.seq (Near.call ⟨trivial, id, id⟩) fun _ => Near.seq (tags ..) fun _ => trivial
  · exact Near.seq (pad ..) fun _ => trivial
theorem plain_finish (n : a.me ≠ h) (last : a.round ≠ 31) (y p s v) : Calm (Plain h) (Keygen.Links.Counts.finish T N loads a y p s v) := by
  unfold Keygen.Links.Counts.finish; dsimp only
  rw [if_neg last]
  exact calm_ite trivial (calm_map _ (plain_speak (by exact n) _))
theorem plain_step (n : a.me ≠ h) (r : a.round ≠ 28) (last : a.round ≠ 31) (o : Order Λ) : Calm (Plain h) (a.step T N loads o) := by
  rcases o with ⟨name, past, names, keys⟩ | ⟨p, s, t⟩
  · unfold Seat.step; dsimp only
    split_ifs
    · trivial
    · exact Near.seq (Near.call ⟨trivial, id, id⟩) fun _ => Near.seq (calm_map _ (Near.call ⟨n, id, id⟩)) fun _ => calm_map _ (plain_speak (by exact n) _)
    · exact Near.seq (Near.call ⟨trivial, id, id⟩) fun _ => calm_map _ (plain_speak (by exact n) _)
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q]; trivial
  rw [step_some _ _ q, if_neg r]
  exact Near.seq (plain_hear ..) fun _ => calm_ite trivial (Near.seq trivial fun _ => Near.seq (plain_views _) (plain_finish n last _ _ _))
/-- The calls that collect points move nothing, and a reply makes no link. -/
theorem still_gather (f : Field) : Calm (¬ Moves h f ·) (a.gather T N) :=
  calm_map _ (Near.each fun _ => calm_ite (calm_ite (Near.call (by cases f <;> simp [Moves])) (Near.call (by cases f <;> exact id))) trivial)
theorem still_step (n : a.me ≠ h) (last : a.round ≠ 31) (o : Order Λ) (f : Field) (u : f = .given ∨ f = .pad) :
    Calm (¬ Moves h f ·) (a.step T N loads o) := by
  have mono {γ : Type} {p : Steps Λ γ} (hp : Calm (Plain h) p) : Calm (¬ Moves h f ·) p := calm_mono hp fun _ m => by
    rcases u with rfl | rfl; exacts [m.2.1, m.2.2]
  by_cases r : a.round = 28
  swap; · exact mono (plain_step n r last o)
  rcases o with ⟨name, past, names, keys⟩ | ⟨p, s, t⟩
  · unfold Seat.step; dsimp only; rw [if_pos (by omega)]; trivial
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q]; trivial
  rw [step_some _ _ q, if_pos r]
  exact Near.seq (mono (plain_hear ..)) fun _ => calm_ite trivial
    (Near.seq (still_gather f) fun _ => Near.seq (mono (plain_views _)) fun _ => mono (plain_finish n last ..))
theorem reply_names (last : a.round ≠ 31) (p s t) : Calm (¬ Moves h .names ·) (a.step T N loads (.reply p s t)) := by
  have tags (b : Seat Λ) (x) : Calm (¬ Moves h .names ·) (b.tagsTo N x) := calm_tags b (fun _ _ _ _ => id) x
  have speak (b : Seat Λ) (ι) : Calm (¬ Moves h .names ·) (b.speak T N ι) := by
    unfold Seat.speak; dsimp only
    split
    · exact calm_ite (Near.seq (Near.call id) fun _ => Near.seq (Near.each fun _ => calm_ite (Near.call id) trivial) fun _ =>
        Near.seq (Near.each fun _ => calm_ite (Near.call id) trivial) fun _ => trivial) trivial
    · exact Near.seq (calm_map _ (Near.call id)) fun _ => trivial
    · exact Near.seq (calm_map _ (Near.call id)) fun _ => Near.seq (tags ..) fun _ => trivial
    · exact Near.seq (calm_map _ (Near.call id)) fun _ => trivial
    · exact Near.seq (Near.call id) fun _ => Near.seq (tags ..) fun _ => trivial
    · exact Near.seq (Near.call id) fun _ => Near.seq (tags ..) fun _ => trivial
    · exact Near.seq (calm_map _ (Near.call id)) fun _ => trivial
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q]; trivial
  rw [step_some _ _ q]
  refine Near.seq (calm_hear a (fun _ _ _ _ _ => id) (fun _ => id) ..) fun _ => calm_ite trivial (Near.seq
    (calm_ite (still_gather .names) trivial) fun _ => Near.seq (calm_via (fun z => by exact ⟨id, fun _ => trivial⟩) _) fun _ => ?_)
  unfold Keygen.Links.Counts.finish; dsimp only
  rw [if_neg last]
  exact calm_ite trivial (calm_map _ (speak ..))

/-! ## The sum of points -/
theorem bind_along {Q : Type} {R : Q → Type} {A : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (hp : Leaves A p)
    (u : ∀ x, A x → f x = g x) : p >>= f = p >>= g := by
  induction p with
  | ret x => exact u x hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
theorem each_shift {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} (φ : σ → τ) (I : σ → Prop) : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {d : Fin n → α → α},
    (∀ j s, I s → (f j).serve k' (φ s) = (fun r => (d j r.1, φ r.2)) <$> (f j).serve k s ∧ Leaves (fun r => I r.2) ((f j).serve k s)) →
    ∀ s, I s → (each n f).serve k' (φ s) = (fun r => (fun j => d j (r.1 j), φ r.2)) <$> (each n f).serve k s
  | 0, _, _, _, s, _ => congrArg (fun u => (pure (u, φ s) : Prog Q' R' _)) (Subsingleton.elim ..)
  | n + 1, f, d, u, s, hs => by
    simp only [each_succ, serve_seq, serve_map, serve_pure, (u 0 s hs).1, bind_map_left, _root_.map_bind, map_pure]
    refine bind_along (u 0 s hs).2 fun r hr => ?_
    rw [each_shift φ I (d := fun j => d j.succ) (fun j => u j.succ) r.2 hr, bind_map_left]
    refine congrArg _ (funext fun y => congrArg (fun z => pure (z, _)) (funext fun j => ?_))
    cases j using Fin.cases <;> rfl
theorem gather_shift (n : a.me ≠ h) (lt : h.val < T) (none : P.point = none) (Y : Point) (y) (w : Vault Λ) :
    ((a.gather T N).serve (guarded N h call C e (zeros Y)) (regive y w) : Base Λ _) =
      (fun r => (r.1 + (Y - w.given a.me), regive y r.2)) <$> (a.gather T N).serve (guarded N h call C e P) w := by
  unfold Seat.gather Keygen.Links.among
  rw [serve_map, serve_map, each_shift (regive y) (·.given = w.given) (d := fun j u => u + if j = h then Y - w.given a.me else 0) ?_ w rfl,
    Functor.map_map, Functor.map_map]
  · refine congrArg (· <$> _) (funext fun r => Prod.ext ?_ rfl)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, add_assoc]
  intro j s hs
  refine ⟨?_, leaves_mono (serve_same (h := h) .given ?_ s) fun r u => u.trans hs⟩
  swap; · exact calm_ite (calm_ite (Near.call (by simp [Moves])) (Near.call id)) trivial
  by_cases q : j = h
  · subst q
    rw [if_pos ⟨lt, n.symm⟩, if_pos rfl]
    dsimp only
    split_ifs
    · erw [serve_call, serve_call]
      simp only [guarded, Bool.false_eq_true, not_false_eq_true, and_self, if_true, none, Option.getD_some, Option.getD_none, map_pure, hs,
        add_sub_cancel]
    · erw [serve_call, serve_call]
      simp only [guarded, if_true, none, Option.getD_some, Option.getD_none, map_pure, hs]
      exact congrArg (fun u => pure (u, _)) (by abel)
  · simp only [if_neg q, add_zero]
    refine serve_neutral ?_ y s
    exact calm_ite (calm_ite (Near.call (Or.inr ⟨q, nofun⟩)) (Near.call q)) trivial

/-! ## The step -/
/-- The list of round 29 is the list on the sum of points. -/
theorem step_list (r : a.round = 28) (o : Order Λ) : Leaves (fun u => ∀ m ∈ u.1, m.list = u.2.2.view.list u.2.2.points) (a.step T N loads o) := by
  rcases o with ⟨name, past, names, keys⟩ | ⟨p, s, t⟩
  · unfold Seat.step; dsimp only; rw [if_pos (by omega)]; exact nofun
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q]; exact nofun
  rw [step_some _ _ q]
  refine leaves_seq (leaves_all _) fun ok _ => ?_
  by_cases u : ¬ ok
  · rw [if_pos u]; exact nofun
  rw [if_neg u]
  refine leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => ?_
  unfold Keygen.Links.Counts.finish; dsimp only
  rw [if_neg (show a.round ≠ 31 by omega), r]
  split_ifs
  · exact fun _ _ e => Option.some.inj e ▸ rfl
  · exact nofun
/-- The result in the layer, from the true result r: u is the sum of points of a party that does not send, and the sum moves by δ. -/
def shifted (ι : ℕ) (u δ : Point) (r : Result Λ) : Result Λ :=
  (r.1.map fun m => if ι = 28 then { m with list := r.2.2.view.list (r.2.2.points + δ) } else m, r.2.1,
    { r.2.2 with points := if r.1.isSome then r.2.2.points + δ else u })
theorem step_late (r : a.round = 0 ∨ 29 ≤ a.round) (last : a.round ≠ 31) (u : Point)
    (list : a.round = 29 → a.view.list u = a.view.list a.points) (o : Order Λ) :
    Seat.step T N loads { a with points := u } o = shifted a.round u (u - a.points) <$> a.step T N loads o := by
  have n : a.round ≠ 28 := by omega
  rcases o with ⟨name, past, names, keys⟩ | ⟨p, s, t⟩
  · unfold Seat.step; dsimp only; rw [if_pos (by omega), if_pos (by omega)]; rfl
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q, step_none (s := { a with points := u }) _ _ q]; rfl
  have := Keygen.Whole.Order.take_range q
  rw [step_some _ _ q, step_some (s := { a with points := u }) _ _ q, _root_.map_bind,
    show Seat.hear N { a with points := u } t (p.cut N) = a.hear N t (p.cut N) by cases p <;> rfl]
  refine congrArg _ (funext fun ok => ?_)
  by_cases m : ¬ ok
  · rw [if_pos m, if_pos m]; rfl
  rw [if_neg m, if_neg m, if_neg n, if_neg n, pure_bind, pure_bind, _root_.map_bind]
  refine congrArg _ (funext fun v => ?_)
  unfold Keygen.Links.Counts.finish; dsimp only
  rw [if_neg last, if_neg last]
  obtain r | r : a.round = 29 ∨ a.round = 30 := by omega
  · simp only [r, Seat.Passes, list r]
    split_ifs
    · simp only [Seat.speak, shifted, _root_.map_bind, map_pure, Seat.after, Option.map_some, Option.isSome_some, if_true, add_sub_cancel]; rfl
    · rfl
  · simp only [r, Seat.Passes, not_true, if_false, Seat.speak, shifted, _root_.map_bind, map_pure, Seat.after, Option.map_some, Option.isSome_some,
      if_true, add_sub_cancel]; rfl
theorem step_gather (n : a.me ≠ h) (lt : h.val < T) (none : P.point = none) (r : a.round = 28) (Y : Point) (y) (w : Vault Λ) (o : Order Λ) :
    ((a.step T N loads o).serve (guarded N h call C e (zeros Y)) (regive y w) : Base Λ _) =
      (fun u => (shifted 28 a.points (Y - w.given a.me) u.1, regive y u.2)) <$> (a.step T N loads o).serve (guarded N h call C e P) w := by
  rcases o with ⟨name, past, names, keys⟩ | ⟨p, s, t⟩
  · unfold Seat.step; dsimp only; rw [if_pos (by omega)]; rfl
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q]; rfl
  rw [step_some _ _ q, if_pos r, serve_seq, serve_seq, serve_neutral (P := P) (calm_mono (plain_hear ..) fun _ m => m.1), bind_map_left,
    _root_.map_bind]
  refine bind_along (serve_same .given (calm_mono (plain_hear ..) fun _ m => m.2.1) w) fun x (hx : x.2.given = w.given) => ?_
  by_cases m : ¬ x.1
  · rw [if_pos m]; rfl
  rw [if_neg m, serve_seq, serve_seq, gather_shift (P := P) n lt none, hx, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun g => ?_)
  rw [serve_seq, serve_seq, serve_views, serve_views, bind_map_left, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun v => ?_)
  have same : Keygen.Links.Counts.finish T N loads a (g.1 + (Y - w.given a.me)) (p.cut N) s v =
      shifted 28 a.points (Y - w.given a.me) <$> Keygen.Links.Counts.finish T N loads a g.1 (p.cut N) s v := by
    unfold Keygen.Links.Counts.finish; dsimp only
    simp only [r, Seat.Passes]
    split_ifs
    · omega
    · simp only [Seat.speak, shifted, _root_.map_bind, map_pure, Seat.after, Option.map_some, Option.isSome_some, if_true]; rfl
    · rfl
  rw [same, serve_map, serve_neutral (P := P) (calm_mono (plain_finish n (by omega) ..) fun _ m => m.1), Functor.map_map]
end Graupel.Adaptive.Keygen.Wire.Hide
