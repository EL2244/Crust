import Rime.OpenForm.Proof.Rel
/-! # The requests of a session keep the relation -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Shared.Games Shared.GamesRime Common Common.Hop Rime.Open
open Function (update update_self update_of_ne update_idem)
open Model (Counts Links)
open Rime.Model.Sess (fixed_via mean_bind mean_pure mean_map avg_dead)
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {O : Type} {Rep : O → Type} {g : Table ℓ W}

abbrev Proc (ℓ : Line) (W : World ℓ.n) := Group (setting ℓ W) × Held (setting ℓ W)
theorem still_answer (a : Held (setting ℓ W)) (x) : NoDraw (a.answer (T := signer ℓ W) x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_pure _
def answers (g : Table ℓ W) (a : Held (setting ℓ W)) : Answers ℓ W := fun x => eval g (a.answer (T := signer ℓ W) x)
abbrev notes (P : Proc ℓ W) (n : List (Note (setting ℓ W))) : Log ℓ W := n.map (P.1.gid, P.2.i, ·)
theorem up_none {s : State ℓ W} {m} (h : s.processes[m]? = none) (y F) : avg (fixed g (answer true (.request m y) s)) F = F (none, s) := by
  simp only [answer, h]; exact avg_pure ..
theorem up_some {s : State ℓ W} {m P} (h : s.processes[m]? = some P) (y F) : avg (fixed g (answer true (.request m y) s)) F =
    avg (fixed (answers g P.2) (step P.1 P.2.toShare full y ((s.kept m).take y).2.1)) fun r =>
      F (r.1, upper s m (((s.kept m).take y).2.2.put ((s.kept m).take y).1 r.2.1) (notes P r.2.2)) := by
  simp only [answer, h]
  rw [fixed_map, avg_map, fixed_via g (still_answer P.2), session, fixed_map, avg_map]; rfl
variable (γ : (o : O) → Rep o)
theorem low_send (y : Send ℓ W) (b : Low ℓ W) : lawWith (low g γ) (send y) b = fixed g (Rime.answer y.call b) := PMF.bind_pure _
theorem low_none {b : Low ℓ W} {m} (h : b.signers[m]? = none) (l y F) :
    avg (lawWith (low g γ) (send (.request m l y)) b) F = F (none, b) := by
  rw [low_send]; simp only [Rime.answer, h]; exact avg_pure ..
theorem low_some {b : Low ℓ W} {m P} (h : b.signers[m]? = some P) (l y F) :
    avg (lawWith (low g γ) (send (.request m l y)) b) F = avg (fixed (answers g P.2)
      (step P.1 P.2.toShare (room (G := setting ℓ W) b.log P.1.gid) y (b.links (m, l))))
      fun r => F (r.1, beneath b m l r.2.1 (notes P r.2.2)) := by
  rw [low_send]; simp only [Rime.answer, h]
  rw [fixed_map, avg_map, fixed_via g (still_answer P.2)]; rfl
theorem link_eq {x : Link ℓ W} {o y} (a : x.offer = o) (b : x.other = y) : x = ⟨o, y⟩ := by subst a b; rfl

/-- The store changes under no handle. -/
theorem Rel.idle {s : State ℓ W} {L b m st} (h : Rel g s L b) (e : ∀ j u, st.link u j = (s.kept m).link u j) :
    Rel g (upper s m st []) L b := by
  refine { h with kept := fun j m' u => ?_ }
  show Shows j ((update s.kept m st m').link u j) _
  by_cases c : m' = m
  · subst c; rw [update_self, e]; exact h.kept ..
  · rw [update_of_ne c]; exact h.kept ..
abbrev noted (L : Links) (m : ℕ) (u : Dig) : Links := { L with next := L.next + 1, offered := update L.offered (m, u) L.next }
theorem rel_fresh {s : State ℓ W} {L b m n n'} (h : Rel g s L b) (logs : Logs (n ++ s.log) (n' ++ b.log)) (o : Seed × Dig) :
    Rel g (upper s m { s.kept m with offered := update (s.kept m).offered o.2 o.1 } n) (noted L m o.2)
      (beneath b m L.next ⟨some o, none⟩ n') := by
  refine h.change (j := .offered) (u := o.2) (j' := .offered) (u' := o.2) (fun y e => (lt_irrefl _ (h.used y _ e)).elim) ?_
    (fun c => (c rfl).elim) (update_self ..) ?_ ⟨fun _ => by simp [Store.link], rfl⟩ ⟨Nat.le_succ _, Nat.lt_succ_self _⟩ logs
  · rintro ⟨_ | _ | _, y⟩ c - <;> first | rfl | exact update_of_ne (fun e => c (by rw [e])) ..
  · rintro (_ | _ | _) v c - <;> first | rfl | simp only [Store.link, update_of_ne fun e : v = o.2 => c (by rw [e])]
theorem mean_fresh {b : Low ℓ W} {L : Links} {m P} (hP : b.signers[m]? = some P) (free : b.links (m, L.next) = ⟨none, none⟩)
    (rm : (room (G := setting ℓ W) b.log P.1.gid).offer) (F) : avg (lawWith (low g γ) (fresh m L) b) F =
      avg (offers P.1 P.2.toShare (answers g P.2)) fun o => F ((some o.2, noted L m o.2), beneath b m L.next ⟨some o, none⟩ (notes P [.offer])) := by
  unfold fresh
  rw [mean_bind, low_some γ hP, free, step_offer _ _ _ rm, avg_map]
  simp only [mean_pure]; rfl
variable {k : Counts} (cover : Covers W k)
include cover
theorem moves_offer (m) : Moves g k (.request m .offer) := by
  intro O Rep γ s L b F F' h hF dead
  simp only [relay]
  cases hP : s.processes[m]? with
  | none =>
    rw [up_none hP, fresh, mean_bind, low_none γ (h.procs ▸ hP), mean_pure]
    exact hF _ _ _ _ { h with
      free := fun m l hl => h.free m l (Nat.le_of_succ_le hl)
      used := fun x l e => Nat.lt_succ_of_lt (h.used x l (by rcases x with ⟨_ | _ | _, _⟩ <;> exact e))
      apart := fun x x' l e e' => h.apart x x' l (by rcases x with ⟨_ | _ | _, _⟩ <;> exact e) (by rcases x' with ⟨_ | _ | _, _⟩ <;> exact e')
      kept := fun j m u => by cases j <;> exact h.kept _ m u }
  | some P =>
  rw [up_some hP]; simp only [Store.take]
  rw [step_offer _ _ _ rfl, avg_map]
  by_cases c : Fits k (notes P [.offer] ++ s.log)
  swap
  · exact avg_dead fun u => dead _ _ (by_contra fun live => c (fits live))
  rw [mean_fresh γ (h.procs ▸ hP) (h.free m _ le_rfl) (has_offer cover h.logs _ _ c)]
  exact avg_le_avg fun o _ => hF _ _ _ _ (rel_fresh h (h.logs.append _) o)

theorem moves_commit (m u salt S) : Moves g k (.request m (.commit u salt S)) := by
  intro O Rep γ s L b F F' h hF dead
  have K := h.kept .offered m u
  have gone (e : (s.kept m).offered u = none) : Rel g (upper s m (Store.put { s.kept m with offered := update (s.kept m).offered u none } u
      ⟨none, none⟩) []) L b := h.idle fun j v => by rw [← e, Function.update_eq_self]; rfl
  cases hP : s.processes[m]? with
  | none =>
    rw [up_none hP]; simp only [relay]
    split
    · rw [mean_bind, low_none γ (h.procs ▸ hP)]; exact (hF _ _ _ _ h).trans_eq (mean_pure ..).symm
    · rw [mean_pure]; exact hF _ _ _ _ h
  | some P =>
  have hb : b.signers[m]? = some P := h.procs ▸ hP
  rw [up_some hP]; simp only [Store.take]
  cases hl : L.offered (m, u) with
  | none =>
    have no : (s.kept m).offered u = none := by
      rw [point, hl] at K; simpa [Store.link] using congrArg Link.offer K
    simp only [relay, hl, mean_pure, no, Option.map_none]
    rw [commit_none, avg_pure]; exact hF _ _ _ _ (gone no)
  | some l =>
  rw [point, hl] at K
  have o : b.links (m, l) = ⟨((s.kept m).offered u).map (·, u), none⟩ := link_eq (K.1 rfl) K.2
  have own (y) (e : point L y = some l) : y = (.offered, m, u) := h.apart _ _ l e hl
  have used : L.next ≤ L.next ∧ l < L.next := ⟨le_rfl, h.used (.offered, m, u) l hl⟩
  simp only [relay, hl]
  rw [mean_bind, low_some γ hb, o]
  have stay {f : Option Seed} {n} : Rel g (upper s m (Store.put { s.kept m with offered := update (s.kept m).offered u none } u
      ⟨f.map (·, u), none⟩) (notes P n)) L (beneath b m l ⟨f.map (·, u), none⟩ (notes P n)) := by
    refine h.change (j' := .offered) (u' := u) own (fun _ _ _ => rfl) (fun c => (c rfl).elim) hl ?_
      ⟨fun _ => by cases f <;> simp [Store.link, Store.put], rfl⟩ used (h.logs.append _)
    rintro (_ | _ | _) v c - <;> first | rfl | (cases f <;> simp [Store.link, Store.put, update_of_ne fun e : v = u => c (by rw [e])])
  cases hf : (s.kept m).offered u with
  | none => rw [Option.map_none, commit_none, commit_none, avg_pure, avg_pure]; exact (hF _ _ _ _ (stay (f := none))).trans_eq (mean_pure ..).symm
  | some f =>
  rw [Option.map_some]
  by_cases hi : P.2.i ∈ S.1
  swap
  · rw [commit_out _ _ _ _ hi, commit_out _ _ _ _ hi, avg_pure, avg_pure]; exact (hF _ _ _ _ (stay (f := some f))).trans_eq (mean_pure ..).symm
  have space (n) (hn : .commit ∈ n) (c : Fits k (notes P n ++ s.log)) := (⟨has_offer cover h.logs P.1.gid _ c,
    has_commit cover h.logs P.1.gid _ P.2.i (List.mem_map.2 ⟨_, hn, rfl⟩) c⟩ : _ ∧ _)
  obtain ⟨y, e⟩ | e := commit_in P.1 P.2.toShare (answers g P.2) (u := u) (salt := salt) (f := f) hi
  swap
  · rw [e full rfl rfl, avg_pure]
    refine (_root_.em (Over k _)).elim (fun out => (dead _ _ out).le.trans zero_le) fun live => ?_
    obtain ⟨r1, r2⟩ := space [.commit] (by simp) (fits live)
    rw [e _ r1 r2, avg_pure]; exact (hF _ _ _ _ (stay (f := none))).trans_eq (mean_pure ..).symm
  rw [e full rfl rfl, avg_map]
  by_cases c : Fits k (notes P [.offer, .commit] ++ s.log)
  swap
  · exact avg_dead fun u => dead _ _ (by_contra fun live => c (fits live))
  obtain ⟨r1, r2⟩ := space _ (by simp) c
  rw [e _ r1 r2, avg_map]
  refine (avg_const _ _).ge.trans (avg_le_avg fun o₁ _ => ?_)
  have mid : Rel g (upper s m ⟨update (s.kept m).offered u none, update (s.kept m).committed u (some ⟨f, u, salt, S⟩), (s.kept m).revealed⟩
      (notes P [.offer, .commit])) { L with offered := update L.offered (m, u) none, committed := update L.committed (m, u) l }
      (beneath b m l ⟨some o₁, some (⟨f, u, salt, S⟩, none)⟩ (notes P [.offer, .commit])) := by
    refine h.change (j' := .committed) (u' := u) own ?_ (fun _ => ⟨update_self .., by simp [Store.link]⟩) (update_self ..) ?_
      ⟨nofun, by simp [Store.link]⟩ used (h.logs.append _)
    · rintro ⟨_ | _ | _, y⟩ c d
      exacts [update_of_ne (fun e => c (by rw [e])) .., update_of_ne (fun e => d (by rw [e])) .., rfl]
    · rintro (_ | _ | _) v c d
      exacts [by simp only [Store.link, update_of_ne fun e : v = u => c (by rw [e])],
        by simp only [Store.link, update_of_ne fun e : v = u => d (by rw [e])], rfl]
  dsimp only [Function.comp]
  rw [mean_bind, mean_fresh γ (mid.procs.symm ▸ hP) (mid.free m _ le_rfl) (has_offer cover mid.logs P.1.gid [] c)]
  refine avg_le_avg fun o _ => ?_
  rw [mean_pure]
  have last := rel_fresh (n := []) (n' := notes P [.offer]) (m := m) mid (h.logs.again _ _ _ (by simp [offered, notes])) o
  simp only [upper, update_self, update_idem] at last
  exact hF _ _ _ _ last

theorem moves_reveal (m u pick cms padded ctx M) : Moves g k (.request m (.reveal u pick cms padded ctx M)) := by
  intro O Rep γ s L b F F' h hF dead
  have K := h.kept .committed m u
  cases hP : s.processes[m]? with
  | none =>
    rw [up_none hP]; simp only [relay]
    split
    · rw [mean_map, low_none γ (h.procs ▸ hP)]; exact hF _ _ _ _ h
    · rw [mean_pure]; exact hF _ _ _ _ h
  | some P =>
  rw [up_some hP]; simp only [Store.take]
  cases hl : L.committed (m, u) with
  | none =>
    have no : (s.kept m).committed u = none := by
      rw [point, hl] at K; simpa [Store.link] using congrArg Link.other K
    simp only [relay, hl, mean_pure, no, Option.map_none]
    refine (avg_pure _ _).trans_le (hF _ _ _ _ (h.idle fun j v => ?_))
    rw [← no, Function.update_eq_self]; rfl
  | some l =>
  rw [point, hl] at K
  have o : b.links (m, l) = ⟨_, ((s.kept m).committed u).map (·, none)⟩ := link_eq rfl K.2
  have own (y) (e : point L y = some l) : y = (.committed, m, u) := h.apart _ _ l e hl
  have used : L.next ≤ L.next ∧ l < L.next := ⟨le_rfl, h.used (.committed, m, u) l hl⟩
  simp only [relay, hl]
  rw [mean_map, low_some γ (h.procs ▸ hP), o]
  obtain ⟨k', e⟩ | ⟨y, k', c, S, ct, msg, e⟩ := reveal_cases P.1 P.2.toShare (answers g P.2) u pick cms padded ctx M ((s.kept m).committed u)
  · rw [e, e, avg_pure, avg_pure]
    refine hF _ _ _ _ (h.change (j' := .committed) (u' := u) own (fun _ _ _ => rfl) (fun c => (c rfl).elim) hl ?_
      ⟨nofun, by cases k' <;> simp [Store.link, Store.put]⟩ used (h.logs.append _))
    rintro (_ | _ | _) v c - <;> cases k' <;> first | rfl | simp [Store.link, Store.put, update_of_ne fun e : v = u => c (by rw [e])]
  rw [e full _ rfl, avg_pure]
  refine (_root_.em (Over k _)).elim (fun out => (dead _ _ out).le.trans zero_le) fun live => ?_
  rw [e _ _ (has_bind cover h.logs _ _ _ _ _ (fits live)), avg_pure]
  refine hF _ _ _ _ (h.change (j' := .revealed) (u' := u) own ?_ (fun _ => ⟨update_self .., by simp [Store.link, Store.put]⟩) (update_self ..) ?_
    ⟨nofun, by simp [Store.link, Store.put]⟩ used (h.logs.append _))
  · rintro ⟨_ | _ | _, y⟩ c d
    exacts [rfl, update_of_ne (fun e => c (by rw [e])) .., update_of_ne (fun e => d (by rw [e])) ..]
  · rintro (_ | _ | _) v c d
    exacts [rfl, by simp only [Store.link, Store.put, update_of_ne fun e : v = u => c (by rw [e])],
      by simp only [Store.link, Store.put, update_of_ne fun e : v = u => d (by rw [e])]]

omit cover in
theorem moves_sign (m u sd sig) : Moves g k (.request m (.sign u sd sig)) := by
  intro O Rep γ s L b F F' h hF _
  have K := h.kept .revealed m u
  cases hP : s.processes[m]? with
  | none =>
    rw [up_none hP]; simp only [relay]
    split
    · rw [mean_map, low_none γ (h.procs ▸ hP)]; exact hF _ _ _ _ h
    · rw [mean_pure]; exact hF _ _ _ _ h
  | some P =>
  rw [up_some hP]; simp only [Store.take]
  cases hl : L.revealed (m, u) with
  | none =>
    have no : (s.kept m).revealed u = none := by
      rw [point, hl] at K; simpa [Store.link] using congrArg Link.other K
    simp only [relay, hl, mean_pure, no, Option.map_none]
    refine (avg_pure _ _).trans_le (hF _ _ _ _ (h.idle fun j v => ?_))
    rw [← no, Function.update_eq_self]; rfl
  | some l =>
  rw [point, hl] at K
  have o : b.links (m, l) = ⟨_, ((s.kept m).revealed u).map fun y => (y.1, some y.2)⟩ := link_eq rfl K.2
  simp only [relay, hl]
  rw [mean_map, low_some γ (h.procs ▸ hP), o]
  obtain ⟨y, k', n, e⟩ := sign_cases P.1 P.2.toShare (answers g P.2) u sd sig ((s.kept m).revealed u)
  rw [e, e, avg_pure, avg_pure]
  refine hF _ _ _ _ (h.change (j := .revealed) (u := u) (j' := .revealed) (u' := u) (fun y e => h.apart _ _ l e hl) (fun _ _ _ => rfl)
    (fun c => (c rfl).elim) hl ?_ ⟨nofun, by cases k' <;> simp [Store.link, Store.put]⟩ ⟨le_rfl, h.used (.revealed, m, u) l hl⟩ (h.logs.append _))
  rintro (_ | _ | _) v c - <;> cases k' <;> first | rfl | simp [Store.link, Store.put, update_of_ne fun e : v = u => c (by rw [e])]

omit cover in
/-- The layer forgets one link, and the store the state for it. -/
theorem Rel.forget {s : State ℓ W} {L L' b m j u st} (h : Rel g s L b) (next : L'.next = L.next) (gone : point L' (j, m, u) = none)
    (rest : ∀ y ≠ (j, m, u), point L' y = point L y) (out : st.link u j = ⟨none, none⟩)
    (same : ∀ i v, (i, v) ≠ (j, u) → st.link v i = (s.kept m).link v i) : Rel g { s with kept := update s.kept m st } L' b := by
  have back (y l) (e : point L' y = some l) : point L y = some l := (rest y fun c => by rw [c, gone] at e; cases e).symm.trans e
  refine { h with
    free := fun m l e => h.free m l (next ▸ e), used := fun y l e => next ▸ h.used y l (back y l e)
    apart := fun y y' l e e' => h.apart y y' l (back _ _ e) (back _ _ e'), kept := fun i m' v => ?_ }
  show Shows i ((update s.kept m st m').link v i) _
  by_cases c : (i, m', v) = (j, m, u)
  · cases c; rw [gone, update_self]; exact out
  rw [rest _ c]
  by_cases hm : m' = m
  · subst hm; rw [update_self, same i v fun e => c (by cases e; rfl)]; exact h.kept ..
  · rw [update_of_ne hm]; exact h.kept ..
omit cover in
theorem moves_drop (m n u) : Moves g k (.drop m n u) := by
  intro O Rep γ s L b F F' h hF _
  simp only [answer, relay, mean_pure]
  refine (avg_pure _ _).trans_le (hF _ _ _ _ ?_)
  rcases n with _ | _ | n
  · refine h.forget (j := .offered) rfl (update_self ..) ?_ (by simp [Store.link, Store.drop]) ?_
    · rintro ⟨_ | _ | _, y⟩ c <;> first | rfl | exact update_of_ne (fun e => c (by rw [e])) ..
    · rintro (_ | _ | _) v c <;> first | rfl | simp only [Store.link, Store.drop, update_of_ne fun e : v = u => c (by rw [e])]
  · refine h.forget (j := .committed) rfl (update_self ..) ?_ (by simp [Store.link, Store.drop]) ?_
    · rintro ⟨_ | _ | _, y⟩ c <;> first | rfl | exact update_of_ne (fun e => c (by rw [e])) ..
    · rintro (_ | _ | _) v c <;> first | rfl | simp only [Store.link, Store.drop, update_of_ne fun e : v = u => c (by rw [e])]
  · refine h.forget (j := .revealed) rfl (update_self ..) ?_ (by simp [Store.link, Store.drop]) ?_
    · rintro ⟨_ | _ | _, y⟩ c <;> first | rfl | exact update_of_ne (fun e => c (by rw [e])) ..
    · rintro (_ | _ | _) v c <;> first | rfl | simp only [Store.link, Store.drop, update_of_ne fun e : v = u => c (by rw [e])]
end Rime.Tie.OpenTie.Outer
