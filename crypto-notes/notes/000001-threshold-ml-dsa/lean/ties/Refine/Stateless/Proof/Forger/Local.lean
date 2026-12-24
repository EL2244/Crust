import Refine.Stateless.Statement.Forger
import Refine.Stateless.Proof.Pure
import Refine.Stateless.Proof.Readings
/-! # A move other than a session for attempts reads the seals only in its reports -/
noncomputable section
namespace Refine.Stateless.Code.Forger
open Common _root_.Stateless _root_.Stateless.Sessions Classical
open Refine.Nunatak (H)
open nunatak_stateless (Abort)

/-- The reported facts are those of honest parties, on digests of 64 bytes. -/
def Sound (J : Party) (made : List (ℕ × Bytes × Told)) : Prop := ∀ x ∈ made, x.1 < 4 ∧ x.1 ≠ J.val ∧ x.2.1.length = 64 ∧ x.2.2.Small
def Agree (Z Z' : Seals) (made : List (ℕ × Bytes × Told)) : Prop := ∀ x ∈ made, Z.report x.2.1 x.1 x.2.2 = Z'.report x.2.1 x.1 x.2.2
def Widens (J : Party) (N N' : Notes) : Prop := N'.forged = N.forged ∧ N.made ⊆ N'.made ∧ (Sound J N.made → Sound J N'.made)

variable {σ α β : Type} (f : (x : Ask) → σ → x.Reply × σ)
/-- A run that returns at once, and keeps the reported facts and the mark. -/
structure Still (P : Run α) : Prop where
  out : ∀ (N : Notes) (b : σ), ∃ r, sem (Q := Empty) (R := fun _ => Unit) (pureHost f) P N b = pure r ∧
    r.1.2.made = N.made ∧ r.1.2.forged = N.forged
/-- The notes and the host's state after the run are the same for all seals, and the result reads the reports alone. -/
structure Loc (J : Party) (P : Seals → Run α) : Prop where
  out : ∀ (N : Notes) (b : σ), ∃ (φ : Seals → Except (Option Abort) α) (N' : Notes) (b' : σ),
    (∀ Z, sem (Q := Empty) (R := fun _ => Unit) (pureHost f) (P Z) N b = pure ((φ Z, N'), b')) ∧ Widens J N N' ∧
    ∀ Z Z', Agree Z Z' N'.made → φ Z = φ Z'
variable {f} {J : Party}
theorem Still.pure (a : α) : Still f (Pure.pure a : Run α) := ⟨fun N b => ⟨_, sem_pure _ N b a, rfl, rfl⟩⟩
theorem Still.throw (e : Option Abort) : Still f (MonadExcept.throw e : Run α) := ⟨fun N b => ⟨_, sem_throw' _ N b e, rfl, rfl⟩⟩
theorem Still.get : Still f (MonadState.get : Run Notes) := ⟨fun N b => ⟨_, sem_get _ N b, rfl, rfl⟩⟩
theorem Still.modify {g : Notes → Notes} (h : ∀ N, (g N).made = N.made ∧ (g N).forged = N.forged) :
    Still f (_root_.modify g : Run PUnit) := ⟨fun N b => ⟨_, sem_modify _ N b g, h N⟩⟩
theorem Still.ask (x : Ask) : Still f (Code.ask x) := ⟨fun N b => ⟨_, sem_pureHost N b f x, rfl, rfl⟩⟩
theorem Still.bind {x : Run α} {g : α → Run β} (hx : Still f x) (hg : ∀ a, Still f (g a)) : Still f (x >>= g) := ⟨fun N b => by
  obtain ⟨⟨⟨r, N₁⟩, b₁⟩, e, k⟩ := hx.out N b
  rw [sem_bind, e]
  cases r with
  | ok a => obtain ⟨r', e', k'⟩ := (hg a).out N₁ b₁; exact ⟨r', e', k'.1.trans k.1, k'.2.trans k.2⟩
  | error a => exact ⟨_, rfl, k⟩⟩
theorem Still.map {x : Run α} (g : α → β) (hx : Still f x) : Still f (g <$> x) := by
  rw [← bind_pure_comp]; exact hx.bind fun a => .pure _
theorem Still.tryCatch {x : Run α} {g : Option Abort → Run α} (hx : Still f x) (hg : ∀ e, Still f (g e)) :
    Still f (MonadExcept.tryCatch x g) := ⟨fun N b => by
  obtain ⟨⟨⟨r, N₁⟩, b₁⟩, e, k⟩ := hx.out N b
  rw [sem_tryCatch, e]
  cases r with
  | ok a => exact ⟨_, rfl, k⟩
  | error a => obtain ⟨r', e', k'⟩ := (hg a).out N₁ b₁; exact ⟨r', e', k'.1.trans k.1, k'.2.trans k.2⟩⟩
theorem Still.ite {c : Prop} {d : Decidable c} {x y : Run α} (hx : Still f x) (hy : Still f y) : Still f (@ite _ c d x y) := by
  split <;> assumption
theorem Still.elim {γ : Type} (o : Option γ) {x : Run α} {g : γ → Run α} (hx : Still f x) (hg : ∀ c, Still f (g c)) :
    Still f (o.elim x g) := by cases o; exacts [hx, hg _]
theorem Still.need (e : Option Abort) {x : Run (Option α)} (hx : Still f x) : Still f (Code.need e x) :=
  hx.bind fun o => .elim o (.throw _) .pure
theorem Still.forM {g : α → Run PUnit} (hg : ∀ a, Still f (g a)) : ∀ l : List α, Still f (l.forM g)
  | [] => .pure _
  | a :: l => (hg a).bind fun _ => Still.forM hg l

theorem Widens.trans {N N' N'' : Notes} (h : Widens J N N') (h' : Widens J N' N'') : Widens J N N'' :=
  ⟨h'.1.trans h.1, List.Subset.trans h.2.1 h'.2.1, h'.2.2 ∘ h.2.2⟩
theorem widens_of {N N' : Notes} (h : N'.made = N.made ∧ N'.forged = N.forged) : Widens J N N' :=
  ⟨h.2, h.1 ▸ List.Subset.refl _, fun x => h.1 ▸ x⟩
theorem Loc.still {x : Run α} (hx : Still f x) : Loc f J fun _ => x := ⟨fun N b => by
  obtain ⟨⟨⟨r, N₁⟩, b₁⟩, e, k⟩ := hx.out N b
  exact ⟨fun _ => r, N₁, b₁, fun _ => e, widens_of k, fun _ _ _ => rfl⟩⟩
theorem Loc.after {x : Run α} {g : α → Seals → Run β} (hx : Still f x) (hg : ∀ a, Loc f J (g a)) :
    Loc f J fun Z => x >>= fun a => g a Z := ⟨fun N b => by
  obtain ⟨⟨⟨r, N₁⟩, b₁⟩, e, k⟩ := hx.out N b
  cases r with
  | ok a =>
    obtain ⟨φ, N', b', e', k', l⟩ := (hg a).out N₁ b₁
    exact ⟨φ, N', b', fun Z => (sem_bind_ok _ _ _ e).trans (e' Z), (widens_of k).trans k', l⟩
  | error a => exact ⟨fun _ => .error a, N₁, b₁, fun Z => sem_bind_error _ _ _ e, widens_of k, fun _ _ _ => rfl⟩⟩
theorem Loc.ite {c : Prop} {d : Decidable c} {x y : Seals → Run α} (hx : Loc f J x) (hy : Loc f J y) :
    Loc f J fun Z => @ite _ c d (x Z) (y Z) := by
  by_cases h : c
  · simpa only [if_pos h] using hx
  · simpa only [if_neg h] using hy
theorem Loc.last {x : Seals → Run α} (hx : Loc f J x) (g : α → β) : Loc f J fun Z => x Z >>= fun a => Pure.pure (g a) := ⟨fun N b => by
  obtain ⟨φ, N', b', e, k, l⟩ := hx.out N b
  refine ⟨fun Z => (φ Z).map g, N', b', fun Z => ?_, k, fun Z Z' h => congrArg (Except.map g) (l Z Z' h)⟩
  rw [sem_bind, e]
  dsimp only
  cases φ Z <;> rfl⟩

section Moves
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (a : Rho × Mat) (t : Vec 6 Fq) (n : Named)
theorem mu_length (s : Listing) : (muAt a t s).length = 64 := Common.length_take64 _
theorem loc_all (s : Listing) {fs : List Told} (small : ∀ x ∈ fs, x.Small) (es : List Party) (h : ∀ e ∈ es, e ≠ J) :
    Loc f J fun Z => es.mapM (reports a t Z s · fs) := ⟨fun N b => by
  suffices ∃ N', (∀ Z, sem (Q := Empty) (R := fun _ => Unit) (pureHost f) (es.mapM (reports a t Z s · fs)) N b =
      pure ((.ok (es.map fun e : Party => fs.map (Z.report (muAt a t s) e)), N'), b)) ∧ Widens J N N' ∧
      ∀ e ∈ es, ∀ x ∈ fs, (e.val, muAt a t s, x) ∈ N'.made by
    obtain ⟨N', e, k, m⟩ := this
    exact ⟨_, N', b, e, k, fun Z Z' g => congrArg Except.ok (List.map_congr_left fun e he => List.map_congr_left fun x hx =>
      g _ (m e he x hx))⟩
  induction es generalizing N with
  | nil => exact ⟨N, fun _ => rfl, widens_of ⟨rfl, rfl⟩, nofun⟩
  | cons e es ih =>
    obtain ⟨N', e', k, m⟩ := ih (fun x hx => h x (.tail _ hx)) { N with made := fs.map (e.val, muAt a t s, ·) ++ N.made }
    refine ⟨N', fun Z => ?_, Widens.trans (N' := { N with made := fs.map (e.val, muAt a t s, ·) ++ N.made })
      ⟨rfl, List.subset_append_right _ _, fun o x hx => ?_⟩ k, fun y hy x hx => ?_⟩
    · rw [sem_mapM_cons]
      exact (sem_bind_ok _ _ _ (by rfl)).trans ((sem_bind_ok _ _ _ (e' Z)).trans rfl)
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨e.2, fun z => h e (.head _) (Fin.ext z), mu_length .., small y hy⟩
      · exact o x hx
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [k.2.1 (List.mem_append_left _ (List.mem_map_of_mem hx)), m y hy x hx]⟩
theorem loc_reports (s : Listing) {fs : List Told} (small : ∀ x ∈ fs, x.Small) {e : Party} (h : e ≠ J) :
    Loc f J fun Z => reports a t Z s e fs := by
  have := (loc_all (f := f) a t s small [e] (by simpa using h)).last (·.head!)
  simpa using this
theorem still_judge (p : Passed) (W : Party) (r : Reading) (shown : Claims) (last : List Entry → Run Unit)
    (hl : ∀ l, Still f (last l)) : Still f (judge a t J n p W r shown last) := by
  unfold judge
  repeat' first
    | with_reducible exact Still.pure _ | with_reducible exact Still.throw _ | with_reducible exact Still.get
    | with_reducible exact Still.ask _ | exact hl _
    | with_reducible refine Still.bind ?_ fun _ => ?_ | with_reducible refine Still.tryCatch ?_ fun _ => ?_
    | with_reducible refine Still.need _ ?_ | with_reducible refine Still.forM (fun _ => ?_) _ | with_reducible refine Still.map _ ?_
    | with_reducible refine Still.elim _ ?_ fun _ => ?_ | with_reducible refine Still.ite ?_ ?_ | split | dsimp only
theorem still_heard6 (p : Passed) (m6 : Bytes) : Still f (heard6 a t J n p m6) :=
  .ite (.pure _) (.map _ (.need _ (.ask _)))
theorem still_seven (p : Passed) (m6 : Bytes) : Still f (seven a t J n p m6) :=
  (still_heard6 ..).bind fun _ => (still_judge _ _ _ _ _ _ _ _ fun _ => .pure _).bind fun _ => (Still.need _ (.ask _)).bind fun _ => .pure _
theorem still_eight (p : Passed) (m7 : Bytes) : Still f (eight a t J n p m7) := by
  unfold eight
  repeat' first
    | with_reducible exact Still.pure _ | with_reducible exact Still.throw _ | with_reducible exact Still.ask _
    | with_reducible apply still_seven | with_reducible refine still_judge _ _ _ _ _ _ _ _ fun _ => ?_
    | with_reducible refine Still.bind ?_ fun _ => ?_ | with_reducible refine Still.tryCatch ?_ fun _ => ?_
    | with_reducible refine Still.need _ ?_ | with_reducible refine Still.map _ ?_
    | with_reducible refine Still.ite ?_ ?_ | split | dsimp only
theorem loc_passed (k : ℕ) (speaks : Session → Party) {g : Passed → Seals → Run β} (hg : ∀ p, speaks p.s.model ≠ J → Loc f J (g p)) :
    Loc f J fun Z => passedAt J k speaks >>= fun p => g p Z := by
  simp only [passedAt, bind_assoc]
  refine .after .get fun N => .after (.need _ (.pure _)) fun p => ?_
  by_cases h : speaks p.s.model = J
  · simp only [if_pos h]
    exact ⟨fun N b => ⟨fun _ => .error none, N, b, fun _ => rfl, widens_of ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩⟩
  · simpa only [if_neg h, pure_bind] using hg p h
theorem small_high (ν : Index) : (Told.high ν).Small := by have := ν.2; show _ < _; omega
theorem loc_answer (m : Move) (h : m.isAttempts = false) : Loc f J fun Z => answer a t J n Z m := by
  cases m with
  | attempts => cases h
  | nonces rq =>
    refine .after (.need _ (.pure _)) fun x => .ite (.after (.throw _) fun _ => ?_) ?_ <;>
    exact .after (.need _ (.ask _)) fun shown => .after (.modify fun _ => ⟨rfl, rfl⟩) fun _ => (loc_all a t _ (fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      have := i.1.2; show _ < _; omega) _ fun e he => by simpa using (List.mem_filter.1 he).2).last _
  | step6 k => exact loc_passed k _ fun p _ => .still (still_heard6 ..)
  | step7 k m6 =>
    refine loc_passed k _ fun p hp => .after (still_seven ..) fun x => (loc_reports a t _ (fun y hy => ?_) hp).last _
    obtain ⟨i, -, hy⟩ := List.mem_flatMap.1 hy
    revert hy
    cases x.2 i
    · nofun
    · intro hy
      dsimp only [Option.elim] at hy
      split at hy
      · cases hy
      · exact failed_small i y hy
  | step8 k m7 =>
    refine loc_passed k _ fun p hp => .after (still_eight ..) fun x => (loc_reports a t _ (fun y hy => ?_) hp).last _
    obtain ⟨ν, -, hy⟩ := List.mem_flatMap.1 hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨e, -, hy⟩ := List.mem_flatMap.1 hy
      exact failed_small _ y hy
    · split at hy
      · obtain rfl := List.mem_singleton.1 hy; exact small_high ν
      · cases hy
  | step9 k m6 m8 =>
    refine loc_passed k _ fun p hp => .after (still_seven ..) fun x => .ite ?_ ?_
    all_goals
      refine .after (by first | exact .pure _ | exact .tryCatch (.map _ (still_eight ..)) fun _ => .throw _) fun y =>
        .after (still_judge _ _ _ _ _ _ _ _ fun _ => (Still.need _ (.ask _)).bind fun _ => .pure _) fun _ =>
        .after (.need _ (.ask _)) fun σ => (loc_reports a t _ (fun y hy => ?_) hp).last _
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
      exact small_high _
end Moves

end Refine.Stateless.Code.Forger
