import MoulinMajority.Adaptive.Proof.LinkAfter
/-! # The step LinksHeld from its parts -/
open Common Common.Hop Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {h h' : Held G} {n : Notes G} {l : List KeyState} {a : PrepRun G} {κ : PrepResult G}

abbrev leftMode (g : Oracles) : Mode G (Laws (heldOn G g midWide)) := heldMid g fun w => w.idealOn Task.blurred
theorem left_plain : (leftMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem free_plain : (freeMode (G := G) g 0).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem left_first_state (w : World G) (a κ) (h : Held G) : ∀ r ∈ ((leftMode g).firstCommit w a κ h).support,
    r.2 = if w.Sound Task.plan a.transcript then h else { h with lost := true } := by
  intro r hr
  obtain ⟨⟨v, z₁⟩, h1, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨⟨u, z₂⟩, h2, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h2
  obtain rfl : r = (_, z₂) := (PMF.mem_support_pure_iff ..).1 hr
  obtain rfl : z₁ = z₂ := congrArg Prod.snd e
  change (v, z₁) ∈ ((if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (heldOn G g midWide) _) h).support at h1
  by_cases sd : w.Sound Task.plan a.transcript
  · rw [if_neg fun c => c.2 sd] at h1
    rw [if_pos sd]
    split_ifs at h1
    · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h1; exact (congrArg Prod.snd e).symm
    · exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
  · rw [if_pos ⟨rfl, sd⟩] at h1
    rw [if_neg sd]
    exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
theorem left_first (sd : w.Sound Task.plan a.transcript) (ix : ∃ n ∈ w.index a.transcript, n < G.maxRuns) (h : Held G)
    (F : (Party G → OutputShares) → ℝ≥0∞) : avg ((leftMode g).firstCommit w a κ h) (fun r => F r.1) = midMean w a κ F := by
  have e : (mode' Task.plan (heldOn G g midWide) true (fun w => w.idealOn Task.blurred) G.maxRuns).firstCommit w a κ h =
      ((w.idealOn Task.blurred a κ).bind fun aim => (unif (Table G)).bind fun π => PMF.pure (w.added a κ aim π)).map (·, h) := by
    show (if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (heldOn G g midWide) _) h = _
    rw [if_neg fun c => c.2 sd, if_pos ix]; rfl
  refine (Up.mean_bind ..).trans ((congrArg (avg · _) e).trans ((Up.mean_map ..).trans ((Up.mean_bind ..).trans ?_)))
  refine congrArg _ (funext fun aim => (Up.mean_bind ..).trans (congrArg _ (funext fun π => (Up.mean_pure ..).trans ?_)))
  exact (Up.mean_bind ..).trans ((Up.mean_map ..).trans (congrArg _ (funext fun u => Up.mean_pure ..)))
theorem free_first (sd : w.Sound Task.plan a.transcript) (F : (Party G → OutputShares) × Held G × Notes G × List KeyState → ℝ≥0∞) :
    avg (freeFirst g 0 w a κ (h', n, l)) F = freeMean g w n l a κ fun x n l => F (x, h', n, l) := by
  unfold freeFirst freeMean
  rw [if_neg (not_not_intro sd)]
  refine (Up.mean_bind ..).trans (congrArg _ (funext fun r => ?_))
  by_cases c : a.transcript.task.receivers ≠ ∅
  · rw [if_pos c, if_pos ⟨c, by simp⟩]
    refine (Up.mean_bind ..).trans ((Up.mean_bind ..).trans (congrArg _ (funext fun aim => (Up.mean_bind ..).trans ?_)))
    exact congrArg _ (funext fun π => (Up.mean_pure ..).trans (Up.mean_pure ..))
  · rw [if_neg c, if_neg fun x => c x.1]
    exact (Up.mean_bind ..).trans ((Up.mean_pure ..).trans (Up.mean_pure ..))

def Void (z : World G × Held G) : Prop := z.2.lost = true ∨ z.2.s.Split
theorem answer_keeps (x : OnlineMove G) (h : Held G) : ∀ r ∈ (fixed g (Held.answer (plainHooks midWide) pure x h)).support,
    r.2.lost = h.lost ∧ h.s.stored ⊆ r.2.s.stored := by
  have same {β : Type} {y : β} : ∀ r ∈ (fixed g (pure (y, h) : X _)).support, r.2.lost = h.lost ∧ h.s.stored ⊆ r.2.s.stored := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact ⟨rfl, fun _ h => h⟩
  have plain (x : OnlineMove G) : ∀ r ∈ (fixed g ((fun y => (y.1, ({ h with s := y.2 } : Held G))) <$> State.answer (plainHooks midWide) x h.s)).support,
      r.2.lost = h.lost ∧ h.s.stored ⊆ r.2.s.stored := fun r hr => by
    rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr; exact ⟨rfl, recs_answer g _ x _ y hy⟩
  have shadow {p put} : ∀ r ∈ (fixed g (h.shadow p put)).support, r.2.lost = h.lost ∧ h.s.stored ⊆ r.2.s.stored := fun r hr => by
    rw [Held.shadow, fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr; exact ⟨rfl, fun _ h => h⟩
  have elim {α : Type} (o : Option α) {f : α → X (Response G × Held G)}
      (hf : ∀ a, ∀ r ∈ (fixed g (f a)).support, r.2.lost = h.lost ∧ h.s.stored ⊆ r.2.s.stored) :
      ∀ r ∈ (fixed g (o.elim (pure (.quiet, h)) f)).support, r.2.lost = h.lost ∧ h.s.stored ⊆ r.2.s.stored := by
    cases o
    exacts [same, hf _]
  cases x with
  | ora z => exact plain _
  | look => exact plain _
  | next c r o =>
    simp only [Held.answer]
    split_ifs
    · exact plain (.next (c / 4) r o)
    · exact same
    · refine elim _ fun e y hy => ?_
      rw [pure_bind, bind_pure_comp, fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨y, hy, rfl⟩ := hy; exact ⟨rfl, recs_enter g _ _ _ y hy⟩
    · exact elim _ fun e => elim _ fun j => shadow
    · exact elim _ fun a => shadow
  | sign c ts msg =>
    simp only [Held.answer]
    split_ifs
    exacts [plain (.sign (c / 2) ts msg), elim _ fun a => shadow]
theorem void_stays (x : Move G) (z : World G × Held G) (d : Void z) : ∀ r ∈ (step Task.plan (leftMode g) x z).support, Void r.2 := by
  intro r hr
  obtain ⟨w, z⟩ := z
  replace hr := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (leftMode g) x w z left_plain ▸ hr)
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said r w' => exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
  | late y f =>
    obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨e1, e2⟩ := answer_keeps y z r h1
    exact d.imp e1.trans (·.mono e2)
  | pass w' a κ f =>
    simp only [MoveOutcome.rest] at hr
    cases hI : a.transcript.sid with
    | none => rw [hI] at hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    | some I =>
      rw [hI] at hr
      obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      obtain rfl := (PMF.mem_support_pure_iff ..).1 h3
      show Void (w, z₁.2)
      split_ifs at h1
      · exact (PMF.mem_support_pure_iff ..).1 h1 ▸ d
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
        have := left_first_state w' a κ z y hy
        split_ifs at this
        · exact this ▸ d
        · exact .inl (congrArg Held.lost this)

def Linked (g : Oracles) (z : World G × Held G) (z' : World G × Held G × Notes G × List KeyState) : Prop :=
  ∃ ds q, z'.1 = { z.1 with committed := q } ∧ Tied g z.1 ds q z.2 z'.2
theorem Buffered.goes {w' : World G} {ds q tk} (B : Buffered g w ds q h h') (go : w.Goes tk w') : Buffered g w' ds q h h' :=
  ⟨B.waits.imp fun _ _ H => H.goes go, B.used, B.apart, B.came, ⟨B.ghosts.1, crowds_congr go.passed ▸ B.ghosts.2⟩, B.lost⟩
theorem Buffered.first {ds q I v x D} (B : Buffered g w ds q h h') (len : ds.length = w.committed.length) :
    Buffered g (w.with I v) (ds ++ [D]) (q ++ [(I, x)]) h h' :=
  ⟨B.waits.imp fun _ _ H => H.first D, B.used, B.apart, B.came,
    ⟨B.ghosts.1, fun a ha => crowds_with len ▸ (B.ghosts.2 a ha).wider fun _ m => m⟩, B.lost⟩
theorem Buffered.add {ds q e e'} (B : Buffered g w ds q h h') (wt : Waits w ds q e e')
    (new : ∀ x ∈ h.buf, x.party = e.party → x.runNo ≠ e.runNo) :
    Buffered g w ds q { h with buf := h.buf ++ [e] } { h' with buf := h'.buf ++ [e'] } :=
  ⟨List.rel_append B.waits (.cons wt .nil), B.used, List.pairwise_append.2 ⟨B.apart, List.pairwise_singleton .., fun x hx _ hy =>
      List.mem_singleton.1 hy ▸ new x hx⟩, fun b hb => let ⟨i, hi, x, hx, r⟩ := B.came b hb
    ⟨i, hi, x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, r⟩, B.ghosts, B.lost⟩

theorem linksHeld_of (answers : Answers) (releases : Releases) (stays : Stays) (shadows : Shadows) (make : FirstMake) (batch : FirstBatch)
    (hand : FirstHand) : LinksHeld := by
  intro G g A hG
  refine val_le_live (h := step Task.plan (leftMode g)) (h' := step Task.plan (freeMode g 0)) (fin := fun o z => heldPay g o z.2)
    (fin' := fun o z => freePay g o z.2) (Linked g) Void (fun _ _ d => if_pos d) void_stays ?_ ?_ A (.empty, Held.init) (.empty, Held.init, ⟨[], []⟩, [])
    ⟨[], [], rfl, [], 0, (kept_holds G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩, ⟨rfl, rfl, nofun⟩, rfl,
      .nil, rfl, .nil, nofun, ⟨rfl, nofun⟩, rfl⟩
  · rintro o ⟨w, h⟩ ⟨w', h', n, l⟩ ⟨ds, q, -, p, γ, W, J, -, e, B⟩
    refine le_trans (b := lined g o (h.s, false)) ?_ (le_of_le_of_eq (wins G g (w, h.s, false) (_, _, l) o hG ⟨ds, p, γ, rfl, W, J, rfl, e⟩) ?_)
    · show lined g o (h.s, h.lost) ≤ _
      cases h.lost
      exacts [le_rfl, (if_pos (.inl rfl)).trans_le zero_le]
    · exact (if_neg (B.lost ▸ Bool.false_ne_true)).symm
  rintro x ⟨w, h⟩ ⟨w', h', n, l⟩ F F' ⟨ds, q, e0, T⟩ live dead rel
  obtain ⟨p, γ, W, J, N, e, B⟩ := id T
  dsimp only at T W J N B e e0
  subst e0
  obtain ⟨k1, k2, -⟩ := (kept_holds G g hG).2 w h.s ds W
  have enter {w₁ : World G} {ds' p q' γ n l a κ I} (f : Response G → x.Reply) (R : Ready w₁ g h.s (ds ++ ds') a κ I)
      (J : Joined g w₁ h.s (ds ++ ds') p γ l) (N : Noted w₁ h.s (ds ++ ds') p q' γ n) (e : h'.s = h.s.less γ l)
      (B' : Buffered g w₁ (ds ++ ds') q' h h') (fresh : ¬ w.Entered a.transcript a.party) :
      avg (((heldOn G g midWide).enter (w₁.entryAt I a κ) h).map fun r => (f r.1, w₁, r.2)) F ≤
      avg (((freeOn G g).enter (World.entryAt { w₁ with committed := q' } I a κ) (h', n, l)).map
        fun r => (f r.1, { w₁ with committed := q' }, r.2)) F' := by
    rw [Up.mean_map, Up.mean_map]
    refine (Up.mean_pure ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure ..).symm)
    refine rel _ _ _ ⟨_, q', rfl, p, γ, R.well, J, N, e, B'.add (waits_entry hG R.well N.rids R.run) fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    rcases forall₂_get B.waits i with ⟨c, -⟩ | ⟨_, y', c, -, wt⟩ <;> cases hi.symm.trans c
    exact waits_new hG R.well wt R.run fresh
  refine (congrArg (avg · F) ((parts G).1 _ (leftMode g) x w h left_plain)).trans_le (le_of_le_of_eq ?_
    (congrArg (avg · F') ((parts G).1 _ (freeMode g 0) x { w with committed := q } (h', n, l) free_plain)).symm)
  rw [show (fun t j => (freeOn G g).takes t j (h', n, l)) = h.s.takes from (congrArg State.takes e).trans less_takes, (parts G).2 w _ x q]
  refine (Up.mean_bind ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun y hy => ?_) ((Up.mean_bind ..).trans (Up.mean_map ..)).symm)
  have fr := (fronts_holds G w h.s.takes x hG W.sane).2 y hy
  cases y with
  | said r w₁ =>
    exact (Up.mean_pure' ..).trans_le ((rel _ _ _ ⟨ds, q, rfl, p, γ, k1 w₁ fr.1 fr.2.1, J.goes fr.2.1, N.goes fr.2.1, e, B.goes fr.2.1⟩).trans_eq
      (Up.mean_pure' ..).symm)
  | late y f =>
    refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
    exact (carries_answer hG T answers releases stays shadows y _ _ fun r h h' n l T => rel _ _ _ ⟨ds, q, rfl, T⟩).trans_eq (Up.mean_map ..).symm
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have look : (q.lookup I).isSome = (w.committed.lookup I).isSome := lookup_isSome_fst I N.rids
    simp only [MoveOutcome.put, MoveOutcome.rest, ps.run.2.2, Option.elim, look, ps.grows.passed]
    refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (Up.mean_bind ..).symm)
    split_ifs at R ⊢ with c
    · refine (Up.mean_pure' ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure' ..).symm)
      exact enter (ds' := []) f (by rwa [List.append_nil]) (by rw [List.append_nil]; exact J.goes ps.grows)
        (by rw [List.append_nil]; exact N.goes ps.grows) e (by rw [List.append_nil]; exact B.goes ps.grows) ps.fresh.1
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
      by_cases sd : w₁.Sound Task.plan a.transcript
      · have first : FirstOn g fun t => t = a.transcript.task := fun w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 h5 => by
          rcases ht : a'.transcript.task with _ | _ | _
          exacts [make G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            batch G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            hand G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht])]
        have none := Option.not_isSome_iff_eq_none.1 c
        obtain ⟨-, -, ix, -⟩ := Up.first_facts firsts_holds hG W ps none
        refine (Up.mean_congr _ fun r hr => ?_).trans_le (((left_first sd ix h _).trans_le (first w w₁ h.s ds p q γ n l a κ I W J (fun s => live (.inr s)) ps
          none sd rfl (by simpa [ps.grows.passed] using congrArg List.length N.rids) (R sd)
          (fun v => avg (((heldOn G g midWide).enter ((w₁.with I v).entryAt I a κ) h).map fun r => (f r.1, w₁.with I v, r.2)) F) _
          fun v v' y ω l' hk dr => ?_)).trans_eq (free_first (w := { w₁ with committed := q }) sd _).symm)
        · obtain ⟨v, z⟩ := r
          obtain rfl : z = h := (left_first_state w₁ a κ _ _ hr).trans (if_pos sd)
          rfl
        · obtain ⟨p', γ', J', N', e'⟩ := tied_first hG W J N ps.grows ps.run.2.2 hk dr
          obtain ⟨⟨⟨aim, π, u, rfl⟩, -⟩, -⟩ := dr
          exact enter f (R sd aim π u) J' N' (e.trans e'.symm) ((B.goes ps.grows).first (ps.grows.passed ▸ W.owes.length)) ps.fresh.1
      · refine le_of_eq_of_le (le_zero_iff.1 (Up.mean_le _ fun r hr => ?_)) zero_le
        obtain ⟨v, z⟩ := r
        obtain rfl : z = _ := (left_first_state w₁ a κ _ _ hr).trans (if_neg sd)
        exact (Up.mean_map ..).trans_le ((Up.mean_pure ..).trans_le (dead _ _ (.inl rfl)).le)
end MoulinMajority.Adaptive.Link
