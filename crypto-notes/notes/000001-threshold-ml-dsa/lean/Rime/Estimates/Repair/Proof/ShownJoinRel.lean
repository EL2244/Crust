import Rime.Estimates.Proof.ShownJoinRel
import Rime.Estimates.Repair.Proof.ShownJoinRun
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W))
abbrev Ties (ρ : Row) (W : World ρ.n) :=
  Asks ρ W → Group (Gs ρ W) → Share (Gs ρ W) → Masked.Link ρ W → Keep ρ W → Rest.Masked.Link ρ W → Prop
def bare (s : Upper ρ W) : PMF (List Pair) := match s.star with
  | some (some x) => Rest.hintLaw ρ.family x.2
  | _ => .pure []
def early (s : Upper ρ W) (kept : Fin ρ.n → Option (Loaded ρ W)) (y : List Pair) : Above ρ W × Lower ρ W :=
  (⟨s.A, y, s.img, kept, none, fun _ => ⟨none, none⟩⟩,
    ⟨s.rho, s.A, s.ks, s.star.map (·.map fun x => (y, x.2)), s.img, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩)
structure Pre (s : Upper ρ W) (kept : Fin ρ.n → Option (Loaded ρ W)) : Prop where
  group : s.group = none
  links : s.links = fun _ => ⟨none, none⟩
  log : s.log = []
  shares : (s.img = none ∧ s.shares = (fun _ => none) ∧ kept = fun _ => none) ∨
    ∃ x img, s.star = some (some x) ∧ s.img = some img ∧ img C' = Common.image s.A x.2 ∧
      ∀ i, s.shares i = (kept i).map (fun a => (starred C' x.2 i a.1, a.2)) ∧
        ∀ a ∈ kept i, i ∉ W.C ∧ ∀ C ∈ held (G := Gs ρ W) i, C ≠ C' → Common.image s.A (a.1 C) = img C
variable (Tie : Ties ρ W) (g : Table ρ W)
structure Post (s : Upper ρ W) (X : Draw ρ) (u : Above ρ W) (t : Lower ρ W) (gr : Group (Gs ρ W)) : Prop where
  group : s.group = some gr ∧ t.group = some gr ∧ u.hints ≠ none
  same : t.ks = s.ks ∧ t.log = s.log ∧ t.lost = false
  set : s.star ≠ none ∧ t.star ≠ none ∧ s.img ≠ none ∧ t.img ≠ none ∧ ∀ i ∉ W.C, s.shares i ≠ none ∧ u.kept i ≠ none
  empty : ∀ i, s.shares i = none → t.shares i = none ∧ ∀ l, (u.links (i, l)).held = none
  full : ∀ i E k, s.shares i = some (E, k) → let τ := asks g X i k; let a : Share (Gs ρ W) := ⟨i, s.ks i, E⟩
    (fun S : SignerSet (Gs ρ W) => ρ.guess i S.1 (u.hints.getD 0 i)) = centre τ gr a ∧ t.shares i = some (slots E (centre τ gr a), k) ∧
      ∀ l, Tie τ gr a (s.links (i, l)) (u.links (i, l)) (t.links (i, l))
def Mixed (s : Upper ρ W × Draw ρ) (m : PMF (Above ρ W × Lower ρ W)) : Prop :=
  (∃ kept, Pre C' s.1 kept ∧ m = (bare s.1).map (early s.1 kept)) ∨ ∃ u t gr, Post Tie g s.1 s.2 u t gr ∧ m = .pure (u, t)
abbrev nested := Law.nest (host C') (Hop.under (fun _ => Dig) (Rest.Dealt.answer C'))
structure Next {β : Type} (F : β × Upper ρ W × Draw ρ → ℝ≥0∞) (F' : β × Above ρ W × Lower ρ W → ℝ≥0∞) : Prop where
  lost : ∀ r s X, s.lost = true → F (r, s, X) = 0
  tied : ∀ r s m, Mixed C' Tie g s m → F (r, s) ≤ avg m fun t => F' (r, t)
variable {C' Tie g} {s : Upper ρ W} {X : Draw ρ} {u : Above ρ W} {t : Lower ρ W} {gr : Group (Gs ρ W)}
theorem avg_drawing {x : Dealt.Call (Up ρ W)} {F : _ → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ X', (s.group ≠ none → X' = X) → avg (fixed (tab g X') (Dealt.answer C' x s)) (fun r => F (r.1, r.2, X')) ≤ b) :
    avg (fixed g (drawing C' x (s, X))) F ≤ b := by
  have e (X') : avg (fixed g ((fun r => (r.1, r.2, X')) <$> (Dealt.answer C' x s).via (route X'))) F =
      avg (fixed (tab g X') (Dealt.answer C' x s)) fun r => F (r.1, r.2, X') := by rw [fixed_map, fixed_route, Hyb.avg_map]
  unfold drawing
  dsimp only
  split_ifs with a
  · refine (Hyb.avg_bind' ..).trans_le ((Hyb.avg_mono _ fun X' => (e X').trans_le (h X' fun n => (n a.2).elim)).trans (avg_const ..).le)
  · exact (e X).trans_le (h X fun _ => rfl)
theorem Next.post {β : Type} {F F'} (N : Next (β := β) C' Tie g F F') (h : Post Tie g s X u t gr) (r : β) : F (r, s, X) ≤ F' (r, u, t) :=
  (N.tied r (s, X) _ (.inr ⟨u, t, gr, h, rfl⟩)).trans_eq (avg_pure ..)

theorem post_still {x : Dealt.Call (Up ρ W)} {F F'} (N : Next C' Tie g F F') (h : Post Tie g s X u t gr) (r : x.Reply)
    (a : fixed (tab g X) (Dealt.answer C' x s) = .pure (r, s)) (b : run C' g (host C' x u) t = .pure ((r, u), t)) :
    avg (fixed g (drawing C' x (s, X))) F ≤ avg (fixed g (nested C' x (u, t))) F' := by
  refine avg_drawing fun X' e => ?_
  obtain rfl := e (by simp [h.group.1])
  rw [a, avg_nest, b, avg_pure, avg_pure]; exact N.post h r
theorem Post.step {i l E k m e m' n} (h : Post Tie g s X u t gr) (a : s.shares i = some (E, k))
    (b : Tie (asks g X i k) gr ⟨i, s.ks i, E⟩ m e m') :
    Post Tie g { s with links := update s.links (i, l) m, log := n ++ s.log } X { u with links := update u.links (i, l) e }
      { t with links := update t.links (i, l) m', log := n ++ t.log } gr := by
  refine ⟨h.group, ⟨h.same.1, congrArg _ h.same.2.1, h.same.2.2⟩, h.set, fun j c => ⟨(h.empty j c).1, fun l' => ?_⟩,
    fun j E' k' c => ⟨(h.full j E' k' c).1, (h.full j E' k' c).2.1, fun l' => ?_⟩⟩
  · have : (j, l') ≠ (i, l) := fun q => by cases q; exact nomatch a.symm.trans c
    exact (congrArg Keep.held (update_of_ne this ..)).trans ((h.empty j c).2 l')
  · by_cases q : (j, l') = (i, l)
    · cases q; cases a.symm.trans c; simpa only [update_self] using b
    · simpa only [update_of_ne q] using (h.full j E' k' c).2.2 l'
export Rime.Estimates.Shown (run_one after_none reply_none)
theorem host_up (i l free) (x : Rest.Masked.Req ρ W) : host C' (.request i l free (up x)) u =
    (fun r => (r.1, { u with links := update u.links (i, l) r.2 })) <$> forward i l free x (u.links (i, l)) := by cases x <;> rfl
export Rime.Estimates.Shown (space)
theorem avg_request {i l free E k} (a : s.group = some gr) (b : s.shares i = some (E, k)) (x : Masked.Req ρ W) (F : _ → ℝ≥0∞) :
    avg (fixed (tab g X) (Dealt.answer C' (.request i l free x) s)) F =
      avg (fixed (asks g X i k) (Masked.step gr ⟨i, s.ks i, E⟩ (space s.log gr.gid free) x (s.links (i, l)))) fun r =>
        F ((r.1, r.2.2), { s with links := update s.links (i, l) r.2.1, log := r.2.2.map (i, ·) ++ s.log }) := by
  simp only [Dealt.answer]
  split
  · rename_i c d; cases a.symm.trans c; cases b.symm.trans d
    exact (congrArg (avg · F) ((fixed_map ..).trans (congrArg _ (fixed_serves ..)))).trans (Hyb.avg_map ..)
  · rename_i c; exact (c _ _ _ a b).elim
export Rime.Estimates.Shown (avg_request')
theorem run_idle {i l free} (x : Rest.Masked.Req ρ W) (a : t.group = none ∨ t.shares i = none) :
    run C' g (host C' (.request i l free (up x)) u) t = .pure (((none, []), u), t) := by
  have e : run C' g (below (.request i l free x)) t = .pure ((none, []), t) := by
    rw [run_below]; simp only [Rest.Dealt.answer]
    split
    · rename_i c d; rcases a with a | a
      · cases a.symm.trans c
      · cases a.symm.trans d
    · rfl
  refine (congrArg (run C' g · t) (host_up ..)).trans ((run_map ..).trans ((congrArg _ ((run_map ..).trans
    ((congrArg _ e).trans (PMF.pure_map ..)))).trans ((PMF.pure_map ..).trans ?_)))
  simp only [after_none, update_eq_self]; rfl
theorem run_unheld {i l free v want} (a : (u.links (i, l)).held = none) :
    run C' g (host C' (.request i l free (.answer v want)) u) t = .pure (((none, []), u), t) := by
  simp only [host, request, reply_none a, Hop.via_pure, run_map, run_pure, PMF.pure_map, update_eq_self]
theorem post_sent (M : Mirrors Tie) (i l free) (x : Rest.Masked.Req ρ W) {F F'} (N : Next C' Tie g F F') (h : Post Tie g s X u t gr) :
    avg (fixed g (drawing C' (.request i l free (up x)) (s, X))) F ≤ avg (fixed g (nested C' (.request i l free (up x)) (u, t))) F' := by
  rcases a : s.shares i with _ | ⟨E, k⟩
  · exact post_still N h (none, []) (by simp only [Dealt.answer, h.group.1, a]; rfl) (run_idle x (.inr (h.empty i a).1))
  obtain ⟨-, b, c⟩ := h.full i E k a
  refine avg_drawing fun X' e => ?_
  obtain rfl := e (by simp [h.group.1])
  refine (avg_request h.group.1 a ..).trans_le (le_of_le_of_eq ?_ ((avg_nest ..).trans ((congrArg (fun p => avg (run C' g p t) _) (host_up ..)).trans
    ((congrArg (avg · _) ((run_map ..).trans (congrArg _ (run_map ..)))).trans ((Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans
      (avg_request' h.group.2.1 b ..)))))).symm)
  rw [congrFun h.same.1 i, congrArg (space · gr.gid free) h.same.2.1]
  exact M.sent _ _ gr ⟨i, s.ks i, E⟩ _ x _ _ _ _ _ (agree ..) (c l) fun r m n m' q =>
    N.post (h.step (l := l) (n := n.map (i, ·)) a q) (r.map (back x), n)
theorem post_kept (M : Mirrors Tie) (i l free v want) {F F'} (N : Next C' Tie g F F') (h : Post Tie g s X u t gr) :
    avg (fixed g (drawing C' (.request i l free (.answer v want)) (s, X))) F ≤
      avg (fixed g (nested C' (.request i l free (.answer v want)) (u, t))) F' := by
  rcases a : s.shares i with _ | ⟨E, k⟩
  · exact post_still N h (none, []) (by simp only [Dealt.answer, h.group.1, a]; rfl) (run_unheld ((h.empty i a).2 l))
  obtain ⟨d, -, c⟩ := h.full i E k a
  refine avg_drawing fun X' e => ?_
  obtain rfl := e (by simp [h.group.1])
  obtain ⟨m, p, q⟩ := M.kept _ gr _ (space s.log gr.gid free) v want _ _ _ (c l)
  refine (avg_request h.group.1 a ..).trans_le (le_of_eq_of_le ((congrArg (avg · _) p).trans (avg_pure ..)) (le_of_le_of_eq ?_
    ((avg_nest ..).trans ((congrArg (avg · _) ((run_map ..).trans (congrArg _ ((run_map ..).trans (congrArg _
      (run_hash (noDraw_reply ..))))))).trans ((Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans (avg_pure ..))))).symm))
  rw [d]
  have := N.post (h.step (l := l) (n := []) a q) ((Hop.eval (fun y => g (.inr (.f y))) (reply (centre (asks g X' i k) gr ⟨i, s.ks i, E⟩)
    v want (u.links (i, l)))).1, [])
  rw [update_eq_self] at this; exact this
theorem post_step (M : Mirrors Tie) (x : Dealt.Call (Up ρ W)) {F F'} (N : Next C' Tie g F F') (h : Post Tie g s X u t gr) :
    avg (fixed g (drawing C' x (s, X))) F ≤ avg (fixed g (nested C' x (u, t))) F' := by
  obtain ⟨a, a', b, b', c⟩ := h.set
  cases x with
  | s x => exact post_still N h _ rfl ((run_map ..).trans ((congrArg _ (run_ans (X := X) x)).trans (PMF.pure_map ..)))
  | f y => exact post_still N h _ rfl (run_one (x := .f y) rfl)
  | tries =>
    exact post_still N h none (by simp only [Dealt.answer, if_neg a]; rfl)
      (run_one (x := .tries) (r := none) (by simp only [Rest.Dealt.answer, if_neg a']; rfl))
  | deal img =>
    obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 b; obtain ⟨_, e'⟩ := Option.ne_none_iff_exists'.1 b'
    exact post_still N h none (by simp only [Dealt.answer, e]; split <;> first | rfl | contradiction)
      (run_one (x := .deal img) (r := none) (by simp only [Rest.Dealt.answer, e']; split <;> first | rfl | contradiction))
  | load i E k =>
    refine post_still N h false ?_ ?_
    · simp only [Dealt.answer]
      split
      · rw [if_neg fun q => (c i q.1).1 q.2]; rfl
      · rfl
    · simp only [host]
      split
      · rw [if_neg fun q => (c i q.1).2 q.2.1]; rfl
      · rfl
  | name gid sid vs =>
    refine post_still N h () ?_ (by simp only [host]; rw [if_neg fun q => h.group.2.2 q.2.1]; rfl)
    simp only [Dealt.answer]
    split
    · rw [if_neg fun q => by simp [h.group.1] at q]; rfl
    · rfl
  | request i l free x =>
    cases x with
    | offer => exact post_sent M i l free .offer N h
    | commit v salt => exact post_sent M i l free (.commit v salt) N h
    | reveal v S cms sealed ctx m => exact post_sent M i l free (.reveal v S cms sealed ctx m) N h
    | sign v sd => exact post_sent M i l free (.sign v sd) N h
    | answer v want => exact post_kept M i l free v want N h
end Rime.Estimates.Repair.Shown
