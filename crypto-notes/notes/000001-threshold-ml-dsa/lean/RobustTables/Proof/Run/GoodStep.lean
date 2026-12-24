import RobustTables.Proof.Run.GoodActs

/-! # The run for `u`: each step of the inner game keeps the invariant, and a broken run needs a lucky view -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal

section Draws
variable {Q α β σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {l : PMF α} {s : σ} {r : β × σ}
theorem mem_draw_seq {f : α → Prog Q R β} (k : r ∈ (lawWith h (sample l >>= f) s).support) : ∃ a ∈ l.support, r ∈ (lawWith h (f a) s).support :=
  (PMF.mem_support_bind_iff _ _ _).1 k
theorem mem_draw_map {f : α → β} (k : r ∈ (lawWith h (f <$> sample l) s).support) : ∃ a ∈ l.support, r = (f a, s) :=
  (mem_draw_seq k).imp fun _ k => ⟨k.1, mem_lawWith_pure.1 k.2⟩
end Draws

section Seats
variable {H : Type} [Fintype H] {S : Committing H} {s : S.State} {κ : S.Key} {j : H}
/-- The frames, the entries, the fixed sums and the open labels are the same. -/
def SameSeats (s s' : S.State) : Prop :=
  (∀ κ l, (s'.seat κ l).map (fun x => (x.frame, x.m)) = (s.seat κ l).map fun x => (x.frame, x.m)) ∧ s'.tight = s.tight ∧ s'.freed = s.freed
omit [Fintype H] in
theorem sameSeats_put {x x' : S.Seat} (h : s.seat κ j = some x) (e : x'.frame = x.frame) (e' : x'.m = x.m) : SameSeats s (s.put κ j x') := by
  refine ⟨fun k l => ?_, rfl, rfl⟩
  by_cases a : k = κ
  · subst a
    by_cases b : l = j
    · subst b; simp [Committing.State.put, h, e, e']
    · simp [Committing.State.put, b]
  · simp [Committing.State.put, a]
omit [Fintype H] in
theorem sameSeats_reveal (ρ : S.Dg) : SameSeats s (s.reveal κ j ρ).2 := by
  unfold Committing.State.reveal
  split
  · split_ifs
    · exact sameSeats_put (by assumption : s.seat κ j = some _) (by rfl) (by rfl)
    · exact ⟨fun _ _ => rfl, rfl, rfl⟩
  · exact ⟨fun _ _ => rfl, rfl, rfl⟩
theorem mem_test {τ : Type} {h : (z : S.Hash) → τ → PMF (S.Dg × τ)} {E t r} (hr : r ∈ (lawWith h (s.test κ True j E) t).support) :
    SameSeats s r.1.2 ∧ (r.1.1 = some True → ∃ x, s.seat κ j = some x ∧ s.May κ x) := by
  unfold Committing.State.test at hr
  split at hr
  · split at hr
    · split_ifs at hr
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
        exact ⟨sameSeats_put (by assumption : s.seat κ j = some _) (by rfl) (by rfl), fun e => ⟨_, ‹_›, (of_eq_true (Option.some.inj e)).2 trivial⟩⟩
      · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun e => nomatch e⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun e => nomatch e⟩
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun e => nomatch e⟩
end Seats

variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {val : Under → Under} {P P' : Pub Y C} {S : Priv Y C} {b : Name} {j : p.Party} {u : Y.Sight} {G : Y.Ground}

theorem Good.same (g : Good U val P S) (hk : P'.known = P.known) (ho : P'.offers = P.offers) (hr : P'.runs = P.runs) (hc : P'.ch = P.ch)
    (hs : SameSeats P.cs P'.cs) (hp : P'.passes = P.passes) : Good U val P' S :=
  g.grow (fun _ _ e => ⟨ground_congr hk ho ▸ e, rfl⟩) (fun _ e => ho ▸ e) (fun b => by rw [hk, ho]; exact g.offers b) hr (hc ▸ .refl _)
    (fun b x => by rw [hc, ho]; exact g.names b x) hs.1 hs.2.1 hs.2.2 hp rfl rfl
theorem good_start : Good U val ({} : Pub Y C) {} :=
  ⟨fun _ _ h => absurd rfl h, fun _ h => absurd rfl h, (fun _ _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h),
    (fun _ _ _ h => nomatch h), fun _ _ => rfl, ⟨fun _ => rfl, fun _ => id⟩, fun _ h => h.elim, fun _ _ h => h.elim, fun h => h.elim id id⟩

/-- What a step keeps. -/
def Keeps (U : Sets p.Party p.f) (val : Under → Under) (P : Pub Y C) (S : Priv Y C) (P' : Pub Y C) (S' : Priv Y C) : Prop :=
  Extends P.ch P'.ch ∧ (Good U val P S → P'.Clean → Good U val P' S')
theorem keeps_refl : Keeps U val P S P S := ⟨.refl _, fun g _ => g⟩

theorem onward_keeps (fit : Fit Y C U) (tal : Tallied Y C U) {q} (h : q ∈ (lawWith (valued U val) (onward G j b u P) S).support) :
    q.1.2.ch = P.ch ∧ (Good U val P S → P.Clean → P.ground b = some G → j ∈ X.crew b \ C → Reach P b u → Turns P j b u →
      u.said.length ≤ Sight.rounds Y b → Fair u b → Good U val q.1.2 q.2) := by
  unfold onward at h
  split_ifs at h with lt op
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h
    rw [act, lawWith_call] at hy
    exact ⟨rfl, fun g hc hG hj r t _ f => g.say fit hc hG hj r t lt f hy rfl rfl rfl rfl rfl rfl⟩
  · obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
    obtain ⟨salt, -, h⟩ := mem_draw_seq h
    obtain ⟨d, -, h⟩ := mem_draw_seq h
    obtain rfl := mem_lawWith_pure.1 h
    rw [act, lawWith_call] at hy
    exact ⟨rfl, fun g hc hG hj r t len f => g.enter fit tal hc hG hj r t (len.antisymm (not_lt.1 lt)) f hy salt rfl rfl rfl rfl rfl rfl⟩
  · obtain rfl := mem_lawWith_pure.1 h
    exact ⟨rfl, fun g _ hG hj r t len _ => g.stop hG hj r t len⟩

omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
/-- The coin of a new level meets no node if the party goes on. -/
theorem Fair.grown (f : Fair u b) {y a} (tk : u.Takes b y) (go : ¬ ((∃ g, y = .level g) ∧ SeedEngine.Meets Y.node a.2.2)) :
    Fair (Sight.grown u y a) b := by
  intro i hi len
  have len' : i + 1 < u.said.length + 1 := by simpa [Sight.grown] using len
  by_cases lt : i + 1 < u.said.length
  · exact (before_grown u y a).coin lt ▸ f i hi lt
  · have e : u.said.length = i + 1 := by omega
    have c : (Sight.grown u y a).coin i = a.2.2 := by simp [Sight.coin, Sight.grown, ← e]
    rw [c]
    refine fun m => go ⟨?_, m⟩
    unfold levels at hi
    cases y with
    | first => have := tk.1; omega
    | level g => exact ⟨g, rfl⟩
    | opened => have := tk.1; omega

theorem steps_keeps (fit : Fit Y C U) (tal : Tallied Y C U) (F : X.Front) (v : Under) (x : Y.Turn C) {q}
    (h : q ∈ (lawWith (valued U val) (steps F v x P) S).support) : Keeps U val P S q.1.2 q.2 := by
  have same {a} {q : (x.Reply × Passed Y) × Pub Y C} {T} (k : (q, T) ∈ (lawWith (valued U val) (pure (a, P)) S).support) : Keeps U val P S q.2 T := by
    cases mem_lawWith_pure.1 k; exact keeps_refl
  rcases x with (z | z) | k | ⟨b, o⟩ | ⟨j, b, x⟩ | ⟨j, b, y⟩ | ⟨j, b, ρ⟩ | ⟨j, b, E⟩ <;> simp only [steps] at h
  · split_ifs at h with e
    · exact same h
    · obtain ⟨y, hy, rfl⟩ := mem_draw_map h
      exact ⟨chainRo_extends hy, fun g _ => g.chained hy fun b x k n => e ⟨b, x, k, n⟩⟩
  · obtain ⟨y, -, rfl⟩ := mem_draw_map h
    exact ⟨.refl _, fun g _ => g.same rfl rfl rfl rfl ⟨fun _ _ => rfl, rfl, rfl⟩ rfl⟩
  · obtain rfl := mem_lawWith_pure.1 h
    refine ⟨.refl _, fun g _ => g.grow (fun b G e => ⟨?_, rfl⟩) (fun _ e => e) (fun _ _ => Option.some_ne_none _) rfl (.refl _) g.names
      (fun _ _ => rfl) rfl rfl rfl rfl rfl⟩
    obtain ⟨k', e'⟩ := Option.ne_none_iff_exists'.1 (g.offers b (ground_offers e))
    rw [← e]; simp only [Pub.ground, e', Option.getD_some]
  · split_ifs at h with e
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h
      rw [act, lawWith_call] at hy
      obtain ⟨μ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      have more (b') (n : P.offers b' ≠ none) : update P.offers b (some (o, v, fun a => F.at' (some (.attempt a)))) b' ≠ none := by
        by_cases k : b' = b
        · subst k; simp
        · rwa [update_of_ne k]
      refine ⟨.refl _, fun g _ => g.grow (fun b' G k => ?_) more (fun _ _ => e.1) rfl (.refl _) (fun b' x n => more _ (g.names b' x n))
        (fun _ _ => rfl) rfl rfl rfl rfl rfl⟩
      have ne : b' ≠ b := fun c => ground_offers k (c ▸ e.2.1)
      exact ⟨by rw [← k]; simp only [Pub.ground, update_of_ne ne], update_of_ne ne _ _⟩
    · exact same h
  · split at h
    · rename_i G hG
      split_ifs at h with e
      · obtain ⟨a, ha, h⟩ := mem_draw_seq h
        obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
        obtain rfl := mem_lawWith_pure.1 h
        rw [act, lawWith_call] at hy
        refine ⟨chainRo_extends ha, fun g hc => ?_⟩
        have g₁ := g.chained ha fun _ _ k => by cases k; exact ground_offers hG
        exact g₁.say fit hc hG e.1.2 (.start (chainRo_holds ha)) (.inl ⟨e.2.1, rfl⟩)
          (by cases k : Y.blocks b <;> simp [Sight.rounds, k]) (fun _ _ k => by simp at k) hy rfl rfl rfl rfl rfl rfl
      · exact same h
    · exact same h
  · split at h
    · rename_i G u hG hu
      split_ifs at h with e
      · obtain ⟨a, ha, h⟩ := mem_draw_seq h
        have facts (g : Good U val P S) : Good U val { P with ch := a.2 } S ∧ Reach { P with ch := a.2 } b (Sight.grown u y a.1) ∧
            Turns { P with ch := a.2 } j b (Sight.grown u y a.1) ∧ (Sight.grown u y a.1).said.length ≤ Sight.rounds Y b ∧ Fair u b := by
          have g₁ := g.chained ha fun _ _ k => by cases k
          obtain ⟨-, -, r, -, k, -⟩ := g₁.runs j b u _ hu
          exact ⟨g₁, r.grown (chainRo_holds ha), .inr ⟨u, hu, before_grown .., by simp [Sight.grown]⟩,
            by simpa [Sight.grown] using Nat.succ_le_of_lt (k rfl).1, (k rfl).2⟩
        split_ifs at h with m
        · obtain rfl := mem_lawWith_pure.1 h
          refine ⟨chainRo_extends ha, fun g _ => ?_⟩
          obtain ⟨g₁, r, t, len, -⟩ := facts g
          exact g₁.stop hG e.1.2 r t len
        · obtain ⟨c, k⟩ := onward_keeps fit tal h
          refine ⟨c ▸ chainRo_extends ha, fun g hc => ?_⟩
          obtain ⟨g₁, r, t, len, f⟩ := facts g
          exact k g₁ (by unfold Pub.Clean at hc ⊢; rwa [c] at hc) hG e.1.2 r t len (f.grown e.2 m)
      · exact same h
    · exact same h
  · split at h
    · split_ifs at h
      · obtain rfl := mem_lawWith_pure.1 h
        exact ⟨.refl _, fun g _ => g.same rfl rfl rfl rfl (sameSeats_reveal (s := P.cs) ρ) rfl⟩
      · exact same h
    · exact same h
  · split at h
    · rename_i G u hG hu
      split_ifs at h
      · obtain ⟨y, hy, rfl⟩ := mem_draw_map h
        obtain ⟨ss, may⟩ := mem_test hy
        by_cases n : y.1.1 = none
        · simp only [n, if_true, reduceCtorEq, if_false]
          exact ⟨.refl _, fun g _ => g.same rfl rfl rfl rfl ss rfl⟩
        · simp only [if_neg n]
          refine ⟨.refl _, fun g hc => (g.leave hc hG hu (y.1.1 = some True) fun e => ?_).same rfl rfl rfl rfl ss rfl⟩
          obtain ⟨x, hx, -, k⟩ := may e
          obtain ⟨tight, all⟩ := k.resolve_left (g.shut.2 _)
          obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (mt (g.seat_iff u.last j).2 (by simp [hx]))
          have fr : x.frame = tallyFrame C b u := by
            have := g.seats u.last j
            rw [hx, hm] at this
            exact (congrArg Prod.fst (Option.some.inj this)).trans (g.made_on hc hG (g.runs _ _ _ _ hu).2.2.1 hm).2.2.1
          rw [fr] at all
          exact ⟨tight, fun l hl => by obtain ⟨z, hz, -⟩ := all l (by simpa only [mem_sdiff, tallyFrame] using hl); simp [hz]⟩
      · exact same h
    · exact same h

variable (Y C U)
theorem goodStep_of (tal : Tallied Y C U) : GoodStep Y C U := fun fit _ => ⟨good_start, fun c _ _ hr => by
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have k := steps_keeps fit tal c.F c.v c.x hq
  exact ⟨k.1.clean, k.2⟩⟩

theorem brokenFooled : BrokenFooled Y C U := fun fit P S g ⟨b, u, hu, h⟩ => by
  obtain ⟨G, hG, r, len, z, all⟩ := g.passes b u hu
  rcases h with ⟨G', hG', f⟩ | ⟨u', hu', f⟩
  · rw [hG] at hG'; cases hG'
    exact ⟨b, u, G, hG, r, len, f, z⟩
  · obtain ⟨l, hl⟩ := fit.honest b
    obtain ⟨-, -, -, -, -, all'⟩ := g.passes b u' hu'
    obtain ⟨ph, -, e⟩ := all l hl
    obtain ⟨ph', -, e'⟩ := all' l hl
    rw [e] at e'; cases e'
    exact absurd rfl f

end RobustTables.Run
