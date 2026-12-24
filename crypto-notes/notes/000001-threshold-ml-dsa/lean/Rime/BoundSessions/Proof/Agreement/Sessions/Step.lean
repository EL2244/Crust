import Rime.BoundSessions.Proof.Agreement.Sessions.Host
import Rime.BoundSessions.Proof.Sessions.LoosenMean
open Common.Hop Rime.Bound
noncomputable section
namespace Rime.BoundSessions.Agreement.Sessions
open Classical Shared.Games Shared.GamesRime Common Rime.Tool Rime.BoundSessions.Loosen
open Function (update update_self update_of_ne)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (g : (z : Z ρ W) → V ρ W z)

def Own (s : Dealt.State (Upper ρ W)) : Prop := ∀ i l u v c, (s.links (i, l)).revealed u = some (v, c) →
  ∃ msg, (i, Note.bind c.S c.ssid msg) ∈ s.log
def Rel (s : Dealt.State (Upper ρ W)) (t : St ρ W) : Prop := t.1 = s ∧ ¬ Apart (Gs ρ W) s.log ∧ Own s
def Won (t : St ρ W) : Prop := ∃ e ∈ t.2, g (head e.1) = e.2
theorem apart_cons {log : Log ρ W} {i : Fin ρ.n} {n : Note (Gs ρ W)} (h : ¬ Apart (Gs ρ W) log)
    (new : ∀ ct pts, n = .answer ct pts → ∃ S msg, (i, Note.bind S ct msg) ∈ log ∧ ∀ l ∈ S.1, l ∉ W.C → Bound (G := Gs ρ W) log l ct) :
    ¬ Apart (Gs ρ W) ((i, n) :: log) := by
  rintro ⟨later, j, ct, pts, earlier, e, a⟩
  cases later with
  | nil =>
    cases e
    obtain ⟨S, msg, m, b⟩ := new ct pts rfl
    obtain ⟨l, hl, o, u⟩ := a S msg m
    exact u (b l hl o)
  | cons x later => exact h ⟨later, j, ct, pts, earlier, (List.cons.inj e).2, a⟩
theorem apart_quiet {log : Log ρ W} {i : Fin ρ.n} (h : ¬ Apart (Gs ρ W) log) : ∀ ns : List (Note (Gs ρ W)),
    (∀ ct pts, Note.answer ct pts ∉ ns) → ¬ Apart (Gs ρ W) (ns.map (i, ·) ++ log)
  | [], _ => h
  | n :: ns, q => apart_cons (apart_quiet h ns fun ct pts m => q ct pts (List.mem_cons_of_mem _ m))
      fun ct pts e => (q ct pts (e ▸ List.mem_cons_self)).elim
variable {g} {s : Dealt.State (Upper ρ W)} {γ : Group (Gs ρ W)} {i : Fin ρ.n} {E k}
theorem own_upper (h : Own s) (l st ns) (new : ∀ u v c, st.revealed u = some (v, c) → (s.links (i, l)).revealed u = some (v, c) ∨
    ∃ msg, Note.bind c.S c.ssid msg ∈ ns) : Own (upper s i l st ns) := by
  intro j m u v c e
  simp only [upper] at e ⊢
  by_cases q : (j, m) = (i, l)
  · cases q
    rw [update_self] at e
    rcases new u v c e with o | ⟨msg, o⟩
    · exact (h _ _ _ _ _ o).imp fun _ => List.mem_append_right _
    · exact ⟨msg, List.mem_append_left _ (List.mem_map_of_mem o)⟩
  · rw [update_of_ne q] at e; exact (h _ _ _ _ _ e).imp fun _ => List.mem_append_right _
theorem at_some (hγ : s.group = some γ) (hs : s.shares i = some (E, k)) (keep l free y) :
    fixed g ((Dealt.answer C' (.request i l free y) s).via (route keep)) =
      (fixed (answers g keep i k) (Masked.step γ ⟨i, s.ks i, E⟩ (roomAt s.log γ free) y (s.links (i, l)))).map
        fun r => ((r.1, r.2.2), upper s i l r.2.1 r.2.2) := by
  rw [fixed_routed]
  simp only [Dealt.answer, hγ, hs]
  rw [fixed_map, Recorded.fixed_via (noDraw_serves _ i k)]
  refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl ?_)
  simp only [upper, hγ]
theorem at_none (no : s.group = none ∨ s.shares i = none) (keep l free y) :
    fixed g ((Dealt.answer C' (.request i l free y) s).via (route keep)) = .pure ((none, []), s) := by
  rw [fixed_routed]
  rcases u : s.group with _ | γ <;> rcases v : s.shares i with _ | ⟨E, k⟩ <;> simp only [Dealt.answer, u, v]
  iterate 3 rfl
  simp [u, v] at no
theorem eval_like {β : Type} (keep keep') {p : Masked.Z ρ W β} (still : Still p) (h : Law.Calls isTag p 0) :
    eval (answers g keep i k) p = eval (answers g keep' i k) p := by
  have := fixed_like (answers_plain g keep keep' i k) h
  rw [fixed_eval _ still.out, fixed_eval _ still.out] at this
  exact (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)
open Rime.Bound (none_bind none_each none_map none_call none_elim none_steer none_digest) in
theorem signing_like (keep keep') (a v c sd) :
    eval (answers g keep i k) (signing γ a v c sd) = eval (answers g keep' i k) (signing γ a v c sd) := by
  have sh (S v X k ch) : Law.Calls isTag (Masked.share a S v X k ch) 0 := by
    unfold Masked.share
    refine none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun u => ?_
    generalize accept _ _ _ _ _ _ _ = b
    cases b
    · trivial
    · exact none_bind (none_call rfl) fun _ => none_bind (none_bind (none_each fun _ =>
        calls_ite (none_map (none_call rfl)) trivial) fun _ => trivial) fun _ => trivial
  exact eval_like _ _ (still_bind (still_opened γ c sd) fun _ => still_ite (still_bind (still_picks γ _ _) fun _ => still_ite
      (still_bind (still_H _) fun _ => still_bind (still_shares a _ _ _ _) fun _ => still_pure _) (still_pure _)) (still_pure _))
    (none_bind (none_each fun _ => calls_ite (none_call rfl) trivial) fun _ => calls_ite
      (none_bind (none_each fun _ => none_steer (fun _ => none_call rfl) _ _ _ _ _) fun _ => calls_ite
        (none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_elim trivial fun _ => sh ..) fun _ => trivial)
        trivial) trivial)
theorem signing_notes (τ : Answers ρ W) (a v c sd) : (eval τ (signing γ a v c sd)).2 = [] ∨
    ∃ pts, (eval τ (signing γ a v c sd)).2 = [.answer c.ssid pts] := by
  simp only [signing, eval_bind, apply_ite (eval τ), eval_pure]
  split_ifs
  exacts [.inr ⟨_, rfl⟩, .inl rfl, .inl rfl]
theorem tags_at (keep) (S c lab j) : tagsAt (answers g keep i k) i S c lab j =
    if j ∈ S.1.erase i then eval (answers g keep i k) (Masked.tag (Masked.pair j) (c j) lab) else 0 := by
  simp only [tagsAt, Masked.tags, eval_each]; split_ifs <;> rfl
theorem gated_like (keep keep') (sd S c lab) : Masked.gated sd (tagsAt (answers g keep i k) i S c lab) =
    Masked.gated sd (tagsAt (answers g keep' i k) i S c lab) := by
  unfold Masked.gated
  congr 1; funext j s; congr 1
  rw [tags_at, tags_at]
  split_ifs
  · by_cases e : j ≠ i ∧ j ∉ W.C
    · obtain ⟨y, hy⟩ := tag_honest g i k e (c j) lab
      rw [hy, hy, drop_put, drop_put]
    · rw [tag_other g keep keep' i k e]
  · rfl
theorem shown_fixed (keep) (S ct) : fixed g (shown i S ct (tagsAt (answers g keep i k) i S (fun _ => number (G := Gs ρ W) i) ct)) =
    .pure (tagsAt (answers g (fun _ => True) i k) i S (fun _ => number (G := Gs ρ W) i) ct) := by
  rw [shown, fixed_eval _ (noDraw_each fun j => by split_ifs; exacts [fun _ => trivial, trivial])]
  congr 1; funext j
  simp only [eval_each, tags_at]
  by_cases m : j ∈ S.1.erase i
  · by_cases o : j ∉ W.C
    · obtain ⟨y, hy⟩ := tag_honest g i k ⟨(Finset.mem_erase.1 m).1, o⟩ (number (G := Gs ρ W) i) ct
      rw [if_pos ⟨m, o⟩, if_pos m, if_pos m, hy, hy, if_pos trivial]
      exact put_put ..
    · rw [if_neg fun e => o e.2, if_pos m, if_pos m]; exact tag_other g _ _ i k (fun e => o e.2) ..
  · rw [if_neg fun e => m e.1, if_neg m, if_neg m]; rfl
variable {G : List (X ρ × Key)}
theorem avg_plain (x) (F' : x.Reply × St ρ W → ℝ≥0∞) : avg (fixed g (plain C' x (s, G))) F' =
    avg (fixed g ((Dealt.answer C' x s).via (route (kept s.log)))) fun r => F' (r.1, r.2, G) := by
  rw [plain, fixed_map, avg_map]; rfl
theorem step_request (h : Rel s (s, G)) (l free y) (F : (Dealt.Call.request (T := Upper ρ W) i l free y).Reply × _ → ℝ≥0∞) (F')
    (one : ∀ r, F r ≤ 1) (won : ∀ r, Won g r.2 → 1 ≤ F' r) (le : ∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed g ((Dealt.answer C' (.request i l free y) s).via (route fun _ => True))) F ≤
      avg (fixed g (host C' (.request i l free y) (s, G))) F' := by
  obtain ⟨-, ap, own⟩ := h
  have stay (r) : F (r, s) ≤ F' (r, s, G) := le r s _ ⟨rfl, ap, own⟩
  have move {r st ns} (q : ∀ ct pts, Note.answer ct pts ∉ ns) (new : ∀ u v c, st.revealed u = some (v, c) →
      (s.links (i, l)).revealed u = some (v, c) ∨ ∃ msg, Note.bind c.S c.ssid msg ∈ ns) :
      F (r, upper s i l st ns) ≤ F' (r, upper s i l st ns, G) := le r _ _ ⟨rfl, apart_quiet ap ns q, own_upper own l st ns new⟩
  by_cases no : s.group = none ∨ s.shares i = none
  · rw [at_none C' no, avg_pure]
    cases y with
    | sign u sd t =>
      have : guessAt s i l u = none := by rcases no with e | e <;> simp [guessAt, e]
      simp only [host, this]; rw [avg_plain, at_none C' no, avg_pure]; exact stay _
    | reveal u S cms sum ctx msg =>
      rw [host, fixed_bind, Hyb.avg_bind', avg_plain, at_none C' no, avg_pure]; exact (stay _).trans (Eq.ge (avg_pure ..))
    | offer => rw [host, avg_plain, at_none C' no, avg_pure]; exact stay _; all_goals nofun
    | commit => rw [host, avg_plain, at_none C' no, avg_pure]; exact stay _; all_goals nofun
  obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 fun e => no (.inl e)
  obtain ⟨⟨E, k⟩, hs⟩ := Option.ne_none_iff_exists'.1 fun e => no (.inr e)
  rw [at_some C' hγ hs, avg_map]
  cases y with
  | offer =>
    rw [host, avg_plain, at_some C' hγ hs, avg_map, upper_offer, upper_offer]
    · split_ifs
      · rw [avg_map, avg_map]; exact avg_le_avg fun r _ => move (by simp) fun _ _ _ => .inl
      · rw [avg_pure, avg_pure]; exact move (by simp) fun _ _ _ => .inl
    all_goals nofun
  | commit u salt S hds =>
    rw [host, avg_plain, at_some C' hγ hs, avg_map]
    · by_cases c : (s.links (i, l)).offered u ∧ i ∈ S.1 ∧ hds i = u
      · rw [upper_commit _ _ _ _ c, upper_commit _ _ _ _ c]
        split_ifs
        · rw [avg_map, avg_map]
          refine avg_le_avg fun r _ => ?_
          have e (z) : eval (answers g (fun _ => True) i k) (Masked.values γ ⟨i, s.ks i, E⟩ u z) =
              eval (answers g (kept s.log) i k) (Masked.values γ ⟨i, s.ks i, E⟩ u z) := eval_like _ _ (still_values ..)
            (none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_bind (none_call rfl)
              fun _ => none_map (none_call rfl)) fun _ => none_bind (none_call rfl) fun _ =>
              none_bind (none_call rfl) fun _ => trivial)
          simp only [Function.comp, e]
          split_ifs <;> exact move (by simp) fun _ _ _ => .inl
        · rw [avg_pure, avg_pure]; exact move (by simp) fun _ _ _ => .inl
      · rw [upper_commit_none _ _ _ _ c, upper_commit_none _ _ _ _ c, avg_pure, avg_pure]; exact move (by simp) fun _ _ _ => .inl
    all_goals nofun
  | reveal u S cms sum ctx msg =>
    rw [host, fixed_bind, Hyb.avg_bind', avg_plain, at_some C' hγ hs, avg_map]
    rcases e : (s.links (i, l)).committed u with _ | ⟨v, S', hds⟩
    · rw [upper_reveal_none _ _ _ _ e, upper_reveal_none _ _ _ _ e, avg_pure, avg_pure]
      exact (move (by simp) fun _ _ _ => .inl).trans (Eq.ge (avg_pure ..))
    rw [upper_reveal _ _ _ _ e, upper_reveal _ _ _ _ e, avg_pure, avg_pure]
    have ec : content γ (answers g (kept s.log) i k) S cms sum hds ctx msg = content γ (answers g (fun _ => True) i k) S cms sum hds ctx msg := rfl
    simp only [Function.comp, ec]
    split_ifs
    · simp only [after]
      rw [fixed_map, shown_fixed, avg_map, avg_pure, gated_like (kept s.log) fun _ => True]
      refine move (by simp) fun u' v' c' x => ?_
      by_cases q : u' = u
      · subst q; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at x
        obtain ⟨-, rfl⟩ := x; exact .inr ⟨_, List.mem_singleton_self _⟩
      · exact .inl ((update_of_ne q ..).symm.trans x)
    all_goals exact le_trans (move (ns := []) (fun _ _ => List.not_mem_nil) fun _ _ _ x => .inl x) (avg_pure _ F').ge
  | sign u sd t =>
    have less (u' v' c') (x : update (s.links (i, l)).revealed u none u' = some (v', c')) :
        (s.links (i, l)).revealed u' = some (v', c') := by
      by_cases q : u' = u
      · subst q; simp at x
      · exact (update_of_ne q ..).symm.trans x
    rcases e : (s.links (i, l)).revealed u with _ | ⟨v, c⟩
    · have : guessAt s i l u = none := by simp [guessAt, e]
      simp only [host, this]
      rw [avg_plain, at_some C' hγ hs, avg_map, upper_sign_none _ _ _ _ e, upper_sign_none _ _ _ _ e, avg_pure, avg_pure]
      exact move (by simp) fun _ _ _ => .inl
    rcases b : unbound s.log i c with _ | j
    · have : guessAt s i l u = none := by simp [guessAt, e, b]
      simp only [host, this]
      rw [avg_plain, at_some C' hγ hs, avg_map, upper_sign _ _ _ _ e, upper_sign _ _ _ _ e, avg_pure, avg_pure]
      have same : ∀ j ∈ c.S.1.erase i, tagsAt (answers g (kept s.log) i k) i c.S (number (G := Gs ρ W)) c.ssid j =
          tagsAt (answers g (fun _ => True) i k) i c.S (number (G := Gs ρ W)) c.ssid j := fun j m => by
        rw [tags_at, tags_at, if_pos m, if_pos m]
        by_cases o : j ∉ W.C
        · obtain ⟨y, hy⟩ := tag_honest g i k ⟨(Finset.mem_erase.1 m).1, o⟩ (number (G := Gs ρ W) j) c.ssid
          rw [hy, hy, if_pos trivial, if_pos ⟨j, c.ssid, mark_head .., unbound_none b m o⟩]
        · exact tag_other g _ _ i k (fun e => o e.2) ..
      have iff : (∀ j ∈ c.S.1.erase i, t j = (tagsAt (answers g (kept s.log) i k) i c.S (number (G := Gs ρ W)) c.ssid j).take 32) ↔
          ∀ j ∈ c.S.1.erase i, t j = (tagsAt (answers g (fun _ => True) i k) i c.S (number (G := Gs ρ W)) c.ssid j).take 32 :=
        forall₂_congr fun j m => by rw [same j m]
      simp only [Function.comp, iff, signing_like (kept s.log) fun _ => True]
      split_ifs
      · refine le _ _ _ ⟨rfl, ?_, own_upper own l _ _ fun u' v' c' x => .inl (less u' v' c' x)⟩
        show ¬ Apart _ (List.map _ _ ++ s.log)
        rcases signing_notes (γ := γ) (answers g (fun _ => True) i k) ⟨i, s.ks i, E⟩ v c sd with n | ⟨pts, n⟩ <;> rw [n]
        · exact ap
        · obtain ⟨msg, m⟩ := own i l u v c e
          refine apart_cons ap fun ct pts' q => ?_
          cases q
          refine ⟨c.S, msg, m, fun j hj o => ?_⟩
          by_cases q : j = i
          · subst q; exact ⟨c.S, msg, m⟩
          · exact unbound_none b (Finset.mem_erase.2 ⟨q, hj⟩) o
      · exact move (by simp) fun u' v' c' x => .inl (less u' v' c' x)
    · have : guessAt s i l u = some (c, j) := by simp [guessAt, hγ, hs, e, b]
      simp only [host, this]
      rw [upper_sign _ _ _ _ e, avg_pure]
      refine le_trans ?_ (Eq.ge (avg_pure ..))
      obtain ⟨m, o, -⟩ := unbound_some b
      simp only [Function.comp]
      split_ifs with d
      · refine (one _).trans (won _ ⟨_, List.mem_cons_self, ?_⟩)
        obtain ⟨y, hy⟩ := tag_honest g i k ⟨(Finset.mem_erase.1 m).1, o⟩ (number (G := Gs ρ W) j) c.ssid
        have := d j m
        rw [tags_at, if_pos m, hy, if_pos trivial, take_put] at this
        exact this.symm
      · exact le _ _ _ ⟨rfl, ap, own_upper own l _ _ fun u' v' c' x => .inl (less u' v' c' x)⟩
end Rime.BoundSessions.Agreement.Sessions
