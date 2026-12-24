import MoulinHelped.Proof.LinkFindTotalCore
import MoulinHelped.Proof.LinkPlaceAll
open MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.ByteBlame.Finding.Total
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place
open Common.Hop (avg_le_avg fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup} {β γ : Type} {k : Kit G} {g : Fixed} {f : ℕ → PrepRun G → PrepRun G} {z : GameState G} {I : SessionId G} {T : Table G}
  {x : Vault G} {σ : Place.Half G}

theorem note_remap (m : Mild f) (μ : Watch G) (s : HiddenStore G) (x : Vault G) (y) : μ.note (remapZ f z) s x y = μ.note z s x y := by
  have ex (e : ℕ) (P : PrepRun G → Prop) (hP : ∀ a nm, P (renamed a nm) ↔ P a) :
      (∃ a ∈ (remapZ f z).1.runs[e]?, P a) ↔ ∃ a ∈ z.1.runs[e]?, P a := by
    show (∃ a ∈ (remap f z.1).runs[e]?, P a) ↔ _
    rw [remap_get]; rcases z.1.runs[e]? with _ | a
    · simp
    · obtain ⟨nm, u⟩ := m e a; simp [u, hP]
  have al (e : ℕ) (P : PrepRun G → Prop) (hP : ∀ a nm, P (renamed a nm) ↔ P a) :
      (∀ a ∈ (remapZ f z).1.runs[e]?, P a) ↔ ∀ a ∈ z.1.runs[e]?, P a := by
    have := not_congr (ex e (¬ P ·) fun a nm => not_congr (hP a nm)); simpa using this
  have pl : μ.Places (remapZ f z) s x y = μ.Places z s x y := by
    cases x with
    | audit l b => exact propext (exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun c _ => and_congr_right fun _ => ex e _ fun _ _ => Iff.rfl)
    | sec x => cases x <;> first | rfl | (rename_i b _ _; cases b <;> rfl)
    | _ => rfl
  have st : μ.Steps (remapZ f z) x = μ.Steps z x := by
    cases x with
    | abort l => exact propext (forall₂_congr fun e _ => al e _ fun _ _ => Iff.rfl)
    | step l r p =>
      simp only [Watch.Steps]
      cases l.runBelow with
      | inr e => rfl
      | inl e =>
        have len : (remapZ f z).1.runs.length = z.1.runs.length := List.length_mapIdx
        have inner (a : PrepRun G) (j) : (∀ e', ∀ b ∈ (remapZ f z).1.runs[e']?, b.party = j → b.transcript.sid = a.transcript.sid → ¬ μ.Names e' a.party) =
            ∀ e', ∀ b ∈ z.1.runs[e']?, b.party = j → b.transcript.sid = a.transcript.sid → ¬ μ.Names e' a.party :=
          propext (forall_congr' fun e' => al e' _ fun _ _ => Iff.rfl)
        simp only [Sum.elim_inl, len, inner]
        exact propext (ex e _ fun _ _ => Iff.rfl)
    | _ => rfl
  simp only [Watch.note, pl, st, show nextDg (remapZ f z) = nextDg z from rfl]
def sel (F : Firsts G) (I : SessionId G) (e : ℕ) : Option (Link G) := (F.find? fun y => y.1 = e ∧ y.2.1 = I).map (·.2.2)
def spin (F : Firsts G) (I : SessionId G) (T : Table G) (e : ℕ) (a : PrepRun G) : PrepRun G :=
  (sel F I e).elim a fun l => renamed a (refill l T a.own.1.named)
theorem spin_mild (F : Firsts G) : Mild (spin F I T) := fun e a => by
  unfold spin; cases sel F I e
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
theorem spin_none {F : Firsts G} {e} (h : sel F I e = none) (a) : spin F I T e a = a := by rw [spin, h]; rfl
def putT (I : SessionId G) (T : Table G) (t : Linking.Tabs G) : Linking.Tabs G := t.map fun y => if y.1 = I then (I, T) else y
theorem putT_ne {J : SessionId G} (h : J ≠ I) (t : Linking.Tabs G) : (putT I T t).lookup J = t.lookup J := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    obtain ⟨J', T'⟩ := y
    simp only [putT, List.map_cons] at ih ⊢
    split_ifs with u
    · obtain rfl : J' = I := u; simp only [List.lookup_cons, beq_false_of_ne h, ih]
    · simp only [List.lookup_cons, ih]
theorem putT_eq {t : Linking.Tabs G} (h : (t.lookup I).isSome) : (putT I T t).lookup I = some T := by
  induction t with
  | nil => cases h
  | cons y t ih =>
    obtain ⟨J', T'⟩ := y
    simp only [putT, List.map_cons] at ih ⊢
    split_ifs with u
    · simp
    · rw [List.lookup_cons, beq_false_of_ne (Ne.symm u)] at h ⊢; exact ih h
theorem putT_none {t : Linking.Tabs G} (h : t.lookup I = none) : putT I T t = t :=
  (List.map_congr_left fun y m => if_neg fun e => by simpa [e] using List.lookup_eq_none_iff.1 h y m).trans (List.map_id _)
theorem putT_cons {J : SessionId G} (h : J ≠ I) (a) (t : Linking.Tabs G) : putT I T ((J, a) :: t) = (J, a) :: putT I T t := by
  simp only [putT, List.map_cons, if_neg h]
theorem tab_ne {J : SessionId G} (h : J ≠ I) (t : Linking.Tabs G) : tab (putT I T t) J = tab t J := by
  unfold tab; congr 1; convert putT_ne (T := T) h t
theorem tab_cons (t : Linking.Tabs G) : tab ((I, T) :: t) I = T := by simp [tab]
theorem tab_eq {t : Linking.Tabs G} (h : (t.lookup I).isSome) : tab (putT I T t) I = T := by
  unfold tab; rw [show List.lookup I (putT I T t) = some T by convert putT_eq (T := T) h]; rfl
def reset (I : SessionId G) (T : Table G) (σ : Place.Half G) : Place.Half G := ((remapZ (spin σ.2.firsts I T) σ.1.1, σ.1.2.1, putT I T σ.1.2.2), σ.2)
def onH (k : Kit G) (g : Fixed) (x : Vault G) (σ : Place.Half G) := fixed g (hostH k x σ)
theorem law_eq (Φ) : avg (onH k g x σ) Φ = rr k g x (x.answer true) σ.1 fun r => Φ (r.1, r.2, σ.2.note σ.1.1 σ.1.2.1 x r.1) := by
  simp only [onH, hostH, fixed_map, avg_map]; rfl
theorem local_map {q : MoulinHelped.Low G β} (u : β → γ) (h : Local k g x q) : Local k g x (u <$> q) := h.bind fun _ => .pure _
theorem local_repad (l : Link G) : Local k g x (l.repad true) := by
  have two (y j) : Local k g x (l.signed y j) := Local.bind (local_map _ (.safely _)) fun _ => local_map _ (.safely _)
  refine local_map _ (.mapM (fun j => (two _ j).bind fun _ => local_map _ ?_) _)
  split_ifs; exacts [two _ j, .pure _]
theorem local_seeds (l : Link G) (c d) : Local k g x (l.discloseSeeds true c d) := by
  refine local_map _ (Local.mapM (fun c => ?_) _); exact .safely _
theorem local_shown (l : Link G) (keys d) : Local k g x ((fun x y => some (x ++ y)) <$>
    l.discloseSeeds true (List.range l.seeds.length) d <*> l.discloseKeys true keys) := by
  refine Local.bind (local_map _ (local_seeds _ _ _)) fun _ => local_map _ (local_map _ (Local.mapM (fun c => ?_) _)); exact .safely _
theorem step_half {l : Link G} {r p e} (h : l.runBelow = .inl e) (s : HiddenStore G) : ∃ ν : PMF (List (Party G × PairStreams × PairStreams) × HiddenStore G), ∀ z t H,
    rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s, t) H =
      avg ν fun y => rr k g (.step l r p) (rep e r p (y.1.lookup ·) [] 0) (z, y.2, t) H := by
  obtain ⟨ν, hν⟩ := local_arcs (k := k) (g := g) (x := .step l r p) (l := l) ((others l).filter fun j => l.n = 1 ∧ (¬ true ∨ j ∈ G.corrupt ∨ j ∈ l.apart)) s
  exact ⟨ν, fun z t H => by
    simp only [step_eq h, not_true, and_false, if_false, LawfulMonad.pure_bind, rr_bind] at hν ⊢; simp only [hν]⟩
theorem heed_remap {c} (h : ∀ a, f c a = a) (r p nm d v F) : heed g (remapZ f z) c r p nm d v F =
    heed g z c r p nm d v fun y => F (y.1, remapZ f y.2) := by
  simp only [heed, reply_remap h, fixed_map, avg_map]
def Keyed (J : SessionId G) : Prop := J.2.1 ≠ fun _ => none
theorem keyed_rid {t : Task G} (r : Broadcast G) (h : t.parties.Nonempty) : Keyed (ridOf t r) := fun e => by
  obtain ⟨j, hj⟩ := h
  have := congrFun e j
  simp [ridOf, hj] at this
theorem padKey_ne (hI : Keyed I) (l : Link G) : padKey l ≠ I := fun e => hI (e ▸ rfl)
theorem padTabs_putT {l : Link G} (h : padKey l ≠ I) (t : Linking.Tabs G) :
    padTabs l (putT I T t) = (fun y => (putT I T y.1, y.2)) <$> padTabs l t := by
  unfold padTabs
  by_cases kp : l.party ∉ l.task.signers
  · simp only [if_pos kp, map_pure]
  · rw [if_neg kp, if_neg kp, putT_ne h t]
    by_cases e : t.lookup (padKey l) = none
    · rw [if_pos e, if_pos e]
      simp only [Functor.map_map]
      congr 1; funext a
      simp only [putT_cons h, List.lookup_cons, beq_self_eq_true, cond_true]
    · rw [if_neg e, if_neg e]
      simp only [map_pure, putT_ne h t]
theorem brief_remap (c ts msg v) (z : GameState G) :
    (StepCall.fastSign c ts msg v).answer (remapZ f z) = (fun r => (r.1, remapZ f r.2)) <$> (StepCall.fastSign c ts msg v).answer z := by
  obtain ⟨w, s⟩ := z; simp only [StepCall.answer, remapZ, Functor.map_map]
theorem onward_remap (c r v) (z : GameState G) :
    (StepCall.fastNext c r v).answer (remapZ f z) = (fun y => (y.1, remapZ f y.2)) <$> (StepCall.fastNext c r v).answer z := by
  obtain ⟨w, s⟩ := z; simp only [StepCall.answer, remapZ, Functor.map_map]
theorem rr_short_reset (hI : Keyed I) {y : StepCall G} (sy : y matches .fastSign .. | .fastNext ..) (z s t H) :
    rr k g x (bare y) (remapZ f z, s, putT I T t) H = rr k g x (bare y) (z, s, t) fun r => H (r.1, remapZ f r.2.1, r.2.2.1, putT I T r.2.2.2) := by
  unfold rr bare; rw [serve_one, serve_one]
  rcases y with _ | _ | _ | ⟨c, ts, msg, v⟩ | ⟨c, r, v⟩
  iterate 3 cases sy
  all_goals
    simp only [filled]
    rcases shortOf x with _ | ⟨l, e, q⟩
    · simp only [Option.elim, fixed_pure, avg_pure]
    · simp only [Option.elim, padTabs_putT (padKey_ne hI l), brief_remap, onward_remap, Hop.fixed_bind, fixed_map, fixed_onOra, avg_bind', avg_map]
def Safe (F : Firsts G) (I : SessionId G) : Vault G → Prop
  | .step l r _ => ∀ e, l.runBelow = .inl e → sel F I e = none ∧ ¬ (l.n = 1 ∧ ridOf l.task r = I)
  | .abort l => ∀ e, l.runBelow = .inl e → sel F I e = none
  | _ => True
theorem spin_note {μ : Watch G} (h : Safe μ.firsts I x) (s y) : spin (μ.note z s x y).firsts I T = spin μ.firsts I T := by
  cases x with
  | step l r p =>
    cases e : l.runBelow with
    | inr e' => simp only [Watch.note, e, Sum.elim_inr]
    | inl e' =>
      simp only [Watch.note, e, Sum.elim_inl]; split_ifs with n
      · funext c a; simp only [spin, sel]; rw [List.find?_cons_of_neg (by simpa using fun _ u => (h e' e).2 ⟨n, u⟩)]
      all_goals rfl
  | sec x => cases x <;> rfl
  | _ => rfl
theorem law_put (hI : Keyed I) (h : Safe σ.2.firsts I x) (lt : ∀ y ∈ σ.2.firsts, y.1 < σ.1.1.1.runs.length) (Φ) :
    avg (onH k g x (reset I T σ)) Φ = avg (onH k g x σ) fun r => Φ (r.1, reset I T r.2) := by
  obtain ⟨⟨z, s, t⟩, μ⟩ := σ
  simp only [law_eq, reset, note_remap (spin_mild _), spin_note h]
  generalize (fun y => μ.note z s x y) = nt
  have bare' {y : StepCall G} (n : ¬ y matches .reply .. | .fastSign .. | .fastNext ..) (e : y.answer (remapZ (spin μ.firsts I T) z) =
      (fun r => (r.1, remapZ (spin μ.firsts I T) r.2)) <$> y.answer z) (H) : rr k g x (bare y) (remapZ (spin μ.firsts I T) z, s, putT I T t) H =
      rr k g x (bare y) (z, s, t) fun r => H (r.1, remapZ (spin μ.firsts I T) r.2.1, r.2.2.1, putT I T r.2.2.2) := by
    simp only [rr_bare n, e, fixed_map, avg_map]
  have loc {β : Type} {q : MoulinHelped.Low G β} (u : Local k g x q) (z s t H) : rr k g x q (remapZ (spin μ.firsts I T) z, s, putT I T t) H =
      rr k g x q (z, s, t) fun r => H (r.1, remapZ (spin μ.firsts I T) r.2.1, r.2.2.1, putT I T r.2.2.2) := by
    obtain ⟨ν, e⟩ := u s; simp only [e]
  cases x with
  | ora o => exact bare' (by simp) (after_remap _) _
  | count => simp only [Vault.answer, rr_map]; exact bare' (by simp) look_remap _
  | look => simp only [Vault.answer, rr_map]; exact bare' (by simp) (after_remap _) _
  | start j t =>
    refine bare' (by simp) (start_remap (spin_mild _) (spin_none ?_) j t) _
    simp only [sel, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
    exact fun y m u => (lt y m).ne u.1
  | sign c ts msg => exact bare' (by simp) (after_remap _) _
  | peek c r => exact bare' (by simp) (after_remap _) _
  | fastSign l c ts msg =>
    simp only [Vault.answer, rr_bind]
    rw [loc (by rw [Link.pads_eq]; exact local_map _ (Link.local_pads _))]
    exact congrArg _ (funext fun r => rr_short_reset hI rfl ..)
  | sec y => exact loc (.safely y) ..
  | audit l b => exact loc (local_seeds _ _ _) ..
  | owed l => exact loc (local_repad l) ..
  | abort l =>
    cases e : l.runBelow with
    | inr e' => simp only [Vault.answer, e, rr_pure]
    | inl e' =>
      simp only [Vault.answer, e, rr_bind]
      refine (bare' (by simp) (stop_remap (spin_none (h e' e))) _).trans (congrArg _ (funext fun r => ?_))
      obtain ⟨y, z', s', t'⟩ := r
      cases y <;> first | exact loc (local_shown _ _ _) .. | simp only [rr_pure]
  | step l r p =>
    cases e : l.runBelow with
    | inr e' =>
      simp only [Vault.answer, e, Sum.elim_inr]
      split_ifs with sh
      · simp only [rr_bind]
        rw [loc (by rw [Link.pads_eq]; exact local_map _ (Link.local_pads _))]
        exact congrArg _ (funext fun r => rr_short_reset hI rfl ..)
      · exact bare' (by simp) (next_remap ..) _
    | inl e' =>
      obtain ⟨ν, hν⟩ := step_half (k := k) (g := g) (r := r) (p := p) e s
      erw [hν, hν]
      refine congrArg _ (funext fun y => ?_)
      obtain ⟨h1, h2⟩ := h e' e
      simp only [rr_reply, heed_remap (spin_none h1)]
      by_cases n : l.n = 1
      · have ne : ridOf l.task r ≠ I := fun u => h2 ⟨n, u⟩
        rw [putT_ne ne]
        by_cases u : t.lookup (ridOf l.task r) = none
        · simp only [if_pos (And.intro n u), avg_map (unif _), tab_cons, putT_cons ne]
        · simp only [if_neg fun v : _ ∧ _ => u v.2, avg_pure, tab_ne ne]
      · have fl (T' nm) : filledAt l T' nm = nm := by funext j; simp [filledAt, n]
        simp only [n, false_and, if_false, avg_pure, fl]
end MoulinHelped.ByteBlame.Finding.Total
