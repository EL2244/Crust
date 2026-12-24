import RimeCapped.Proof.Any.Rejection.ToSimAct
/-! # The simulator follows the early game: draws and joins -/
noncomputable section
namespace RimeCapped.Any.Teams.Follow
open Classical Finset Function Common Row
open Any.Core (Record Attempt Team Stage)
open Reject (chal)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {g : Seed → Out} {key : Key G}

section
variable {s : Log G} {n m : Name G} {slot : ℕ} {join : Option (Join G)} {l : G.ρ.Low} {keys : G.ρ.Keys} {v₀ : Seen G.ρ}
theorem mate_drawn {x : Join G} (may : s.MayJoin n x) (e : m ≠ n) (h : m.1 ∈ x.S.honest ∧ m.2 = x.num m.1) :
    ∃ u, s.attempts m = some u ∧ u.stage = .drawn ∧ u.team = none := by
  have : m.1 ≠ n.1 := fun c => e (Prod.ext c (by rw [h.2, c, may.2.1]))
  obtain ⟨u, p, q⟩ := may.2.2 m.1 (mem_erase.2 ⟨this, h.1⟩)
  exact ⟨u, by rw [← h.2] at p; exact p, q⟩
theorem drawn_cases (may : ∀ x ∈ join, s.MayJoin n x) {v : Try G} (h : (s.drawn n slot join l keys v₀ 0).attempts m = some v) :
    ∃ u, (m = n ∧ u = ⟨slot, none, .drawn, none, v₀⟩ ∨ m ≠ n ∧ s.attempts m = some u) ∧
      (v = u ∨ v = { u with team := some n } ∧ u.stage = .drawn ∧ join.isSome) := by
  rw [drawn_attempts] at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  have c : m = n ∧ u = ⟨slot, none, .drawn, none, v₀⟩ ∨ m ≠ n ∧ s.attempts m = some u := by
    by_cases e : m = n
    · subst e; exact .inl ⟨rfl, by simpa [eq_comm] using hu⟩
    · exact .inr ⟨e, by simpa [e] using hu⟩
  refine ⟨u, c, ?_⟩
  split_ifs with k
  · obtain ⟨x, hx, k⟩ := k
    refine .inr ⟨rfl, ?_, by rw [hx]; rfl⟩
    rcases c with ⟨-, rfl⟩ | ⟨e, c⟩
    · rfl
    · obtain ⟨u', p, q, -⟩ := mate_drawn (may x hx) e k
      exact Option.some.inj (c.symm.trans p) ▸ q
  · exact .inl rfl
theorem drawn_keeps (hn : s.attempts n = none) {u : Try G} (h : s.attempts m = some u) :
    ∃ v, (s.drawn n slot join l keys v₀ 0).attempts m = some v ∧ v.stage = u.stage := by
  have e : m ≠ n := by rintro rfl; rw [hn] at h; cases h
  rw [drawn_attempts, update_of_ne e, h, Option.map_some]
  exact ⟨_, rfl, by split_ifs <;> rfl⟩
theorem drawn_teams_ne (e : m ≠ n) : (s.drawn n slot join l keys v₀ 0).teams m = s.teams m := by
  rw [drawn_teams]; cases join <;> simp [e]
theorem drawn_teams_self (hn : s.teams n = none) :
    (s.drawn n slot join l keys v₀ 0).teams n = join.map fun x => ⟨x.S, x.num, l + x.base, keys, none, 0⟩ := by
  rw [drawn_teams]; cases join <;> simp [hn]
variable {a : Name G → Held G.ρ} {b : Name G → Cell G} {τ : Name G → Sim.Toss G} {rs : Name G → Option Pair}
/-- The cell h and the toss x of a new team agree. -/
def Tossed (g : Seed → Out) (join : Option (Join G)) (h : Cell G) (x : Sim.Toss G) : Prop := h.2.2 = none ∧ ∀ j ∈ join,
  h.1 = x.coins ∧ h.2.1 = x.o ∧ (x.o.isSome ↔ ∀ l ∈ j.S.honest, x.coins l) ∧ ∀ o ∈ x.o, x.c = chal g o
theorem Link.drawn (L : Link g key s a b τ rs) (hn : s.attempts n = none) (hT : s.teams n = none)
    (free : ∀ m u, s.attempts m = some u → u.team ≠ some n) (may : ∀ x ∈ join, s.MayJoin n x) {h x} (H : Tossed g join h x) (k : Held G.ρ) :
    Link g key (s.drawn n slot join l keys v₀ 0) (update a n k) (update b n h) (update τ n x) (update rs n none) := by
  have team {m T} (hT' : (s.drawn n slot join l keys v₀ 0).teams m = some T) :
      m = n ∧ T.aim = none ∧ (∃ j ∈ join, T.S = j.S) ∨ m ≠ n ∧ s.teams m = some T := by
    by_cases e : m = n
    · subst e
      rw [drawn_teams_self hT] at hT'
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hT'
      exact .inl ⟨rfl, rfl, j, hj, rfl⟩
    · exact .inr ⟨e, drawn_teams_ne e ▸ hT'⟩
  refine ⟨fun m v hv kp st => ?_, fun m T e => ?_, fun m T e am => ?_, fun m T e am => ?_, fun m v k hv hk st => ?_,
    fun m v k hv hk st => ?_, fun m v hv st => ?_, fun m v T hv st e => ?_⟩
  · obtain ⟨u, ⟨rfl, rfl⟩ | ⟨e, hu⟩, rfl | ⟨rfl, d, -⟩⟩ := drawn_cases may hv
    · simp at st
    · simp at st
    · rw [update_of_ne e]; exact L.point m v hu kp st
    · simp [d] at st
  · rcases team e with ⟨rfl, -, j, hj, eS⟩ | ⟨c, e⟩
    · rw [update_self, eS]; exact (H.2 j hj).2.2.1
    · rw [update_of_ne c]; exact L.all m T e
  · rcases team e with ⟨rfl, -, j, hj, -⟩ | ⟨c, e⟩
    · simp only [update_self]; exact ⟨(H.2 j hj).2.1, (H.2 j hj).2.2.2⟩
    · simp only [update_of_ne c]; exact L.before m T e am
  · rcases team e with ⟨-, z, -⟩ | ⟨c, e⟩
    · exact absurd z am
    · rw [update_of_ne c]; exact L.after m T e am
  · obtain ⟨u, ⟨rfl, rfl⟩ | ⟨e, hu⟩, rfl | ⟨rfl, d, -⟩⟩ := drawn_cases may hv
    · simp at st
    · simp at st
    · rw [update_of_ne fun c : k = n => free m v hu (c ▸ hk)]; exact L.set m v k hu hk st
    · simp [d] at st
  · obtain ⟨u, c, rfl | ⟨rfl, -, j⟩⟩ := drawn_cases may hv
    · rcases c with ⟨-, rfl⟩ | ⟨e, hu⟩
      · cases hk
      · have c : k ≠ n := fun c => free m v hu (c ▸ hk)
        rw [update_of_ne c, update_of_ne c]; exact L.coin m v k hu hk st
    · obtain rfl : n = k := Option.some.inj hk
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 j
      rw [update_self, update_self, (H.2 j hj).1]
  · obtain ⟨u, ⟨rfl, -⟩ | ⟨e, hu⟩, c⟩ := drawn_cases may hv
    · rw [update_self]; exact H.1
    · rw [update_of_ne e]; exact L.waits m u hu (by rcases c with rfl | ⟨rfl, -⟩ <;> exact st)
  · obtain ⟨u, ⟨rfl, rfl⟩ | ⟨c, hu⟩, rfl | ⟨rfl, d, -⟩⟩ := drawn_cases may hv
    · cases st
    · cases st
    · rw [update_of_ne c, update_of_ne c]
      refine (L.drew m v T hu st (drawn_teams_ne c ▸ e)).imp_left fun z p hp => ?_
      obtain ⟨w, p, q⟩ := z p hp
      obtain ⟨w', p', q'⟩ := drawn_keeps hn p
      exact ⟨w', p', q'.trans q⟩
    · exact absurd (d.symm.trans st) (by simp)
end

/-- What the joining holder arms. -/
def armFor (A : Mat) (key : Key G) (i : Party G) (join : Option (Join G)) (x : Sim.Toss G) : Option (Box.Arm G) :=
  (join.filter fun _ => x.o.isSome ∧ G.ρ.passes x.c).map (Sim.arm key.shown (img A key) i · x.c)
theorem mem_armFor {i : Party G} {join : Option (Join G)} {x : Sim.Toss G} {y} :
    y ∈ armFor A key i join x ↔ Armed x ∧ ∃ j ∈ join, y = Sim.arm key.shown (img A key) i j x.c := by
  simp only [armFor, Option.mem_def, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq, Armed]
  exact ⟨fun ⟨j, ⟨p, q⟩, r⟩ => ⟨q, j, p, r.symm⟩, fun ⟨q, j, p, r⟩ => ⟨j, ⟨p, q⟩, r.symm⟩⟩
theorem late_draw {d : Desk G} {i slot arm} (h : d.MayDraw i slot arm) : lateBox A key (.draw i slot arm) (d.on _ ()) =
    (unif G.ρ.Index).map fun k => (some (some k), (d.drawn i slot arm (some (k, 0))).on _ ()) := by
  have no {β γ : Type} (a : Option β) (p : γ) (f : β → γ) : (a.filter fun _ => false).elim p f = p := by cases a <;> rfl
  unfold Desk.MayDraw at h
  simp only [Box.answer, if_pos h, no, Functor.map_map]; rfl
variable {t : Shared G} {a : Name G → Held G.ρ} {τ : Name G → Sim.Toss G} {rs : Name G → Option Pair} {i : Party G} {slot : ℕ} {join : Option (Join G)}
theorem desk_mayDraw (F : Fit G κ ℓ) (w : Wf A key t) (may : t.MayDraw i slot join) (x : Sim.Toss G) :
    (deskOf A key (t, a) τ rs).MayDraw i slot (armFor A key i join x) := by
  refine ⟨may.2.1, fun y hy => ?_⟩
  obtain ⟨ar, j, hj, rfl⟩ := mem_armFor.1 hy
  have mj := may.2.2 j hj
  refine ⟨(F.row.1.passes _ ar.2).2, arm_injective (n := t.next i), ?_, fun l => ?_⟩
  · have := arm_card (shown := key.shown) (t := img A key) (c := x.c) (n := t.next i) mj.1
    have := (mem_Icc.1 (card_honest F j.S)).2
    unfold most at this
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_of_eq (by assumption)) this)
  · obtain ⟨p, q⟩ := arm_mates (shown := key.shown) (t := img A key) (c := x.c) (n := t.next i) (x := j) l
    obtain ⟨u, hu, st, tm⟩ := mate_drawn mj (fun e => ne_of_mem_erase p (congrArg Prod.fst e)) ⟨mem_of_mem_erase p, q⟩
    refine ⟨entry τ (a _) u, (congrArg (Option.map _) hu :), by simp [entry, tm], ?_⟩
    simp [entry, w.unkept _ u hu (by simp [st]), w.untried _ u hu st]
theorem free_next (w : Wf A key t) (m : Name G) (u : Try G) (hu : t.log.attempts m = some u) : u.team ≠ some (t.next i) := fun e => by
  obtain ⟨T, hT, -⟩ := w.team m u _ hu e
  rw [w.next_team] at hT; cases hT
theorem desk_drawn (w : Wf A key t) (may : t.MayDraw i slot join) (x : Sim.Toss G) (k : G.ρ.Index) (keys : G.ρ.Keys) :
    (deskOf A key (t, a) τ rs).drawn i slot (armFor A key i join x) (some (k, 0)) =
      deskOf A key (t.drawn κ i slot join (low k) keys, update a (t.next i) (k, 0)) (update τ (t.next i) x) (update rs (t.next i) none) := by
  have mem (m : Name G) : (∃ y ∈ armFor A key i join x, ∃ l, y.members (t.next i) l = m) ↔
      Armed x ∧ ∃ j ∈ join, m.1 ∈ j.S.honest ∧ m.2 = j.num m.1 := by
    simp only [mem_armFor]
    exact ⟨fun ⟨_, ⟨p, j, hj, e⟩, q⟩ => ⟨p, j, hj, (arm_members (n := t.next i) (may.2.2 j hj).1 (may.2.2 j hj).2.1 m).1 (e ▸ q)⟩,
      fun ⟨p, j, hj, q⟩ => ⟨_, ⟨p, j, hj, rfl⟩, (arm_members (n := t.next i) (may.2.2 j hj).1 (may.2.2 j hj).2.1 m).2 q⟩⟩
  simp only [Desk.drawn, deskOf, Shared.drawn, Desk.mk.injEq, true_and]
  simp only [show (i, (t.books i).att) = t.next i from rfl]
  refine ⟨funext fun m => ?_, funext fun m => ?_⟩
  · simp only [mem, drawn_attempts]
    by_cases e : m = t.next i
    · subst e
      simp only [update_self, Option.map_some]
      by_cases p : Armed x <;> by_cases q : ∃ j ∈ join, (t.next i).1 ∈ j.S.honest ∧ (t.next i).2 = j.num (t.next i).1 <;>
        simp only [p, q, and_self, and_true, and_false, if_true, if_false] <;> simp [entry, p, Option.filter]
    · simp only [update_of_ne e]
      rcases hu : t.log.attempts m with _ | u
      · rfl
      simp only [Option.map_some]
      by_cases q : ∃ j ∈ join, m.1 ∈ j.S.honest ∧ m.2 = j.num m.1
      · obtain ⟨j, hj, q'⟩ := id q
        obtain ⟨u', p, -, tm⟩ := mate_drawn (may.2.2 j hj) e q'
        obtain rfl : u = u' := Option.some.inj (hu.symm.trans p)
        by_cases p : Armed x <;> simp only [p, q, and_true, if_true, if_false] <;> simp [entry, p, tm, Option.filter]
      · rw [if_neg fun c => q c.2, if_neg q]
        have := free_next (i := i) w m u hu
        rcases tm : u.team with _ | m'
        · simp [entry, tm]
        · simp [entry, tm, Option.filter, update_of_ne fun c : m' = t.next i => this (c ▸ tm)]
  · by_cases e : m = t.next i
    · subst e
      simp only [update_self, armedOf, drawn_teams_self (w.next_team i), armFor, Armed]
      rcases join with _ | j
      · rfl
      · simp only [Option.filter, Option.map_some]; split_ifs <;> rfl
    · simp only [update_of_ne e, armedOf, drawn_teams_ne e]

theorem follows_draw (F : Fit G κ ℓ) (i slot join) : Follows A g key κ (.draw i slot join : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T Φ K w L L' _ H
  dsimp only at w L L' ⊢
  have stay := H none ((t, a), b) τ rs W T L L'
  have elimed {γ : Type 1} {δ : Type} {o o' : Option δ} (h : o = o') (p : γ) (f : δ → γ) : o.elim p f = o'.elim p f := h ▸ rfl
  rw [mean_host]
  simp only [plan, Sim.answer]
  obtain hk | ⟨v, hk⟩ : t.key = none ∨ ∃ v, t.key = some v := by cases t.key <;> simp
  · rw [if_neg fun c => by simpa [hk] using c.1, elimed (o' := none) (by simp [simOf, hk])]
    simp only [earlyAct, mean_pure, Option.elim_none, pure_bind]; exact stay
  have iff : t.MayDraw i slot join ↔ (t.books i).MayDraw slot ∧ ∀ x ∈ join, (recast t.log a τ).MayJoin (i, (t.books i).att) x := by
    simp only [Shared.MayDraw, hk, Option.isSome_some, true_and, recast_mayJoin]; rfl
  rw [elimed (o' := some (img A key, v)) (by simp [simOf, hk])]
  simp only [Option.elim_some, bind_assoc, worthAt]
  rw [worth_box]
  simp only [Box.answer, mean_pure']
  simp only [show (deskOf A key (t, a) τ rs).books = t.books from rfl, show (simOf A key (t, a) τ W).lost = false from rfl,
    show (simOf A key (t, a) τ W).log = recast t.log a τ from rfl, Bool.false_eq_true, false_or, ← iff]
  by_cases may : t.MayDraw i slot join
  swap
  · simp only [may, if_false, not_false_eq_true, if_true, earlyAct, mean_pure, pure_bind]; exact stay
  have inner (keys : G.ρ.Keys) (h : Cell G) (x : Sim.Toss G) (hx : Tossed g join h x) :
      mean (unif G.ρ.Index) (fun k => Φ (some (low k, keys), (t.drawn κ i slot join (low k) keys, update a (t.next i) (k, 0)), update b (t.next i) h)) ≤
      worth (lateBox A key) (Sim.box (.draw i slot (armFor A key i join x)) >>= fun k => K (k.join.elim (some (0, keys),
        { simOf A key (t, a) τ W with lost := true }) fun k => (some (low k, keys), { simOf A key (t, a) τ W with
          log := (recast t.log a τ).drawn (t.next i) slot join (low k) keys k x }))) T ((deskOf A key (t, a) τ rs).on _ ()) := by
    rw [worth_box, late_draw (desk_mayDraw F w may x), mean_map]
    refine mean_mono _ fun k _ => (H _ ((t.drawn κ i slot join (low k) keys, update a (t.next i) (k, 0)), update b (t.next i) h)
      (update τ (t.next i) x) (update rs (t.next i) none) W T ⟨L.1, L.2, L.3⟩
      (L'.drawn (w.next_none i) (w.next_team i) (free_next w) may.2.2 hx _)).trans_eq ?_
    simp only [Option.join_some, Option.elim_some,
      recast_drawn t.log a τ _ (w.next_team i) slot join (low k) keys ⟨low k, none, 0, 0, 0⟩ k x]
    rw [worthAt, ← desk_drawn w may]
    rfl
  simp only [may, if_true, not_true_eq_false, if_false, earlyAct, mean_bind, mean_map, bind_assoc, worth_sample]
  refine (mean_comm ..).le.trans (mean_mono _ fun keys _ => (mean_comm ..).le.trans ?_)
  rcases join with _ | j
  · simp only [Option.elim_none, mean_pure, Option.not_mem_none, false_and, exists_false, if_false, pure_bind, bind_assoc]
    exact le_mean _ fun cs _ => inner keys _ ⟨cs, none, 0⟩ ⟨rfl, fun _ h => nomatch h⟩
  · simp only [Option.elim_some, tossed, mean_bind, coins, Option.mem_def, Option.some.injEq, exists_eq_left']
    refine mean_mono _ fun cs _ => ?_
    split_ifs with all
    · simp only [mean_map, bind_assoc, worth_sample, hash_seed L.seeds, pure_bind]
      refine mean_mono _ fun o _ => ?_
      generalize hc : sampleInBall (g fun i => (take 48 o).getD i 0) = c
      refine inner keys (cs, some o, none) ⟨cs, some o, c⟩ ⟨rfl, fun j' e => ?_⟩
      obtain rfl : j = j' := Option.some.inj e
      exact ⟨rfl, rfl, iff_of_true rfl all, fun o' e => by rw [← Option.some.inj e, chal, hc]⟩
    · simp only [mean_pure, pure_bind, bind_assoc]
      refine inner keys (cs, none, none) ⟨cs, none, 0⟩ ⟨rfl, fun j' e => ?_⟩
      obtain rfl : j = j' := Option.some.inj e
      exact ⟨rfl, rfl, iff_of_false (by simp) all, fun _ e => nomatch e⟩
end RimeCapped.Any.Teams.Follow
