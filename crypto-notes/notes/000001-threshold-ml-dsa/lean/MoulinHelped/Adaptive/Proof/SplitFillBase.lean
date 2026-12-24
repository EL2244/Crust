import MoulinHelped.Adaptive.Proof.SplitPlan
/-! # Changes of the state that send no step of a test -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift.Fill
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags (Fit Root Hidden dealt errors)
variable {G : Setup} {g : Oracles} {s s' : State G} {t : Task G} {E E' : Party G → OutputShares} {k of no : ℕ} {x : Rec} {sm v : Vals}
  {D F : Finset (Party G)} {a b : OnlineRun G} {j : Party G}

/-- The two runs have one party, session, task and log. -/
def Like (a b : OnlineRun G) : Prop := b.party = a.party ∧ b.own.1 = a.own.1 ∧ b.transcript.task = a.transcript.task ∧ b.log = a.log
theorem Like.sent (h : Like a b) : Sent b k of x sm ↔ Sent a k of x sm := by unfold Sent; rw [h.2.2.2]
theorem Like.testing (h : Like a b) : Testing b ↔ Testing a := by unfold Testing; rw [h.2.2.1]
/-- Runs stay with their logs and points, and new runs have sent no step of a test. -/
structure Quiet (s s' : State G) : Prop where
  fwd : ∀ a ∈ s.runs, ∃ b ∈ s'.runs, Like a b
  back : ∀ b ∈ s'.runs, ∀ k of x sm, Sent b k of x sm → ∃ a ∈ s.runs, Like a b
  points : ∀ no j, Has s no j → points s' no j = points s no j
theorem Quiet.has (h : Quiet s s') (e : Has s no j) : Has s' no j :=
  let ⟨a, ha, e1, e2⟩ := e; let ⟨b, hb, l⟩ := h.fwd a ha; ⟨b, hb, l.1.trans e1, l.2.1.trans e2⟩

section
variable [Bad]
theorem tot_congr (h : ∀ j ∈ t.testers \ G.corrupt, E j = E' j) : (crowd t E).totT = (crowd t E').totT := Later.total_congr h
theorem misses_congr (h : ∀ j ∈ t.testers \ G.corrupt, E j = E' j) : Misses k t E x sm v ↔ Misses k t E' x sm v := by
  have tot := tot_congr h
  have r : (crowd t E).r = (crowd t E').r := by unfold Crowd.r; rw [tot]; rfl
  have d (j) (hj : j ∈ t.testers \ G.corrupt) : dealt (crowd t E) j = dealt (crowd t E') j := by
    show cat _ (E j _) (E j _) = cat _ (E' j _) (E' j _)
    rw [h j hj]
  have fit : Tags.Fitted G.point (t.testers \ G.corrupt) (t.degree true) (dealt (crowd t E)) ↔
      Tags.Fitted G.point (t.testers \ G.corrupt) (t.degree true) (dealt (crowd t E')) :=
    exists_congr fun c => forall₂_congr fun j hj => by rw [d j hj]
  have fit' : Fit (crowd t E) ↔ Fit (crowd t E') := or_congr Iff.rfl fit
  have hid (r) : Hidden G.point (t.testers \ G.corrupt) (t.degree true) (dealt (crowd t E)) r ↔
      Hidden G.point (t.testers \ G.corrupt) (t.degree true) (dealt (crowd t E')) r :=
    and_congr (not_congr fit) (exists_congr fun c => forall₂_congr fun j hj => by rw [d j hj])
  simp only [Misses, flaw, tot, r, fit', hid]
theorem Quiet.all (h : Quiet s s') : All s' no t k of x sm ↔ All s no t k of x sm := by
  refine forall₂_congr fun j _ => ⟨fun ⟨b, hb, e1, e2, e3, e4⟩ => ?_, fun ⟨a, ha, e1, e2, e3, e4⟩ => ?_⟩
  · obtain ⟨a, ha, l⟩ := h.back b hb _ _ _ _ e4
    exact ⟨a, ha, l.1.symm.trans e1, l.2.1.symm.trans e2, l.2.2.1.symm.trans e3, l.sent.1 e4⟩
  · obtain ⟨b, hb, l⟩ := h.fwd a ha
    exact ⟨b, hb, l.1.trans e1, l.2.1.trans e2, l.2.2.1.trans e3, l.sent.2 e4⟩
theorem Quiet.on (h : Quiet s s') (e : All s no t k of x sm) : ∀ j ∈ t.testers \ G.corrupt, Rift.points s' no j = Rift.points s no j :=
  fun j hj => let ⟨b, hb, e1, e2, _⟩ := e j hj; h.points no j ⟨b, hb, e1, e2⟩
theorem Quiet.born (h : Quiet s s') : Born s' of v ↔ Born s of v := by
  refine exists₄_congr fun no ρ x sm => and_congr_right fun _ => ?_
  rw [h.all]
  exact and_congr_right fun e => by rw [tot_congr (h.on e)]
theorem Quiet.unsent (h : Quiet s s') (e : Unsent s no t k) : Unsent s' no t k := fun b hb m n of x sm y =>
  let ⟨a, ha, l⟩ := h.back b hb _ _ _ _ y; e a ha (l.1 ▸ m) (l.2.1 ▸ n) of x sm (l.sent.1 y)
end
theorem Quiet.bornAt (h : Quiet s s') : BornAt D s' of v ↔ BornAt D s of v := @Quiet.born G s s' of v (Bad.of D) h
section
variable [Bad]
theorem Quiet.each (h : Quiet s s') (e : ∀ j ∈ t.testers \ G.corrupt, E j = E' j) : Each s k t E of x sm → Each s' k t E' of x sm := by
  simp only [Each, h.bornAt, misses_congr e, tot_congr e, imp_self]
theorem Quiet.broken (h : Quiet s s') : Broken s' → Broken s := by
  rintro ⟨b, hb, m, tb, k, hk, of, x, sm, y, al, so⟩
  obtain ⟨a, ha, l⟩ := h.back b hb _ _ _ _ y
  rw [l.1, l.2.2.1] at m
  rw [l.2.1, l.2.2.1] at al so
  have al := h.all.1 al
  refine ⟨a, ha, m, l.testing.1 tb, k, hk, of, x, sm, l.sent.1 y, al, ?_⟩
  simpa only [Some, h.bornAt, misses_congr (h.on al), tot_congr (h.on al)] using so
theorem Quiet.nice (h : Quiet s s') (has : ∀ no j, Has s' no j → Has s no j) (n : Nice s') : Nice s := by
  refine ⟨fun a ha b hb h1 h2 h3 h4 k hk of x sm of' x' sm' al y => ?_, fun a ha h1 h2 h3 k of x sm y j hj => ?_,
    fun D h1 h2 of v v' y y' => n.born D h1 h2 of v v' (h.bornAt.2 y) (h.bornAt.2 y')⟩
  · obtain ⟨a', ha', l⟩ := h.fwd a ha
    obtain ⟨b', hb', l'⟩ := h.fwd b hb
    exact n.same a' ha' b' hb' (l.1 ▸ h1) (by rw [l'.1, l.2.2.1]; exact h2) (l.testing.2 h3) (by rw [l'.2.1, l.2.1, h4]) k hk of x sm of' x' sm'
      (by rw [l.2.1, l.2.2.1]; exact h.all.2 al) (l'.sent.2 y)
  · obtain ⟨a', ha', l⟩ := h.fwd a ha
    exact has _ _ (l.2.1 ▸ n.came a' ha' (l.1 ▸ h1) (l.testing.2 h2) (l.2.2.1 ▸ h3) k of x sm (l.sent.2 y) j (l.2.2.1 ▸ hj))
theorem coming_some {m : Shot G} {y : Step} : coming g s m = some (a, y) ↔ s.runs[m.1]? = some a ∧
    ∃ P f q, a.take s.tags (fun _ => False) m.2.1 m.2.2 = some (.inr P) ∧ P.head g = .send f q ∧ f.step = y := by
  unfold coming
  rcases s.runs[m.1]? with _ | b
  · simp
  simp only [Option.bind_some, Option.some.injEq]
  constructor
  · intro h
    split at h
    · rename_i P e
      split at h
      · rename_i f q e'
        cases h
        exact ⟨rfl, P, f, q, e, e', rfl⟩
      · cases h
    · cases h
  · rintro ⟨rfl, P, f, q, e, e', rfl⟩
    simp only [e, e']
end
/-- A reply that passes all tests passes them also when more parties have fallen. -/
theorem take_more {tags r p P} (h : F ⊆ D) (e : @Run.take (Bad.of F) G _ _ _ _ _ a tags (fun _ => False) r p = some (.inr P)) :
    @Run.take (Bad.of D) G _ _ _ _ _ a tags (fun _ => False) r p = some (.inr P) := by
  obtain ⟨k, f, b, e1, e2, ⟨c1, c2⟩, e3⟩ := (@take_inr (Bad.of F) ..).1 e
  refine (@take_inr (Bad.of D) ..).2 ⟨k, f, b, e1, e2, ⟨c1, fun j hj => ⟨(c2 j hj).1, fun n => (c2 j hj).2 ?_⟩⟩, e3⟩
  rw [corrupt_of] at n ⊢
  exact fun m => n (h m)
theorem spoilt_congr [Bad] (h : s'.runs = s.runs) (h' : s'.stored = s.stored) : Spoilt s → Spoilt s' := by
  simp only [Spoilt, State.SplitShares, State.Anchored, State.SharesAgree, State.guessed_runs h h', h, h', imp_self]
/-- One move of a program against the game with a flag. -/
theorem mem_ask {α : Type} {x : Act G} {k : x.Reply → Prog (Act G) Act.Reply α} {z : Stand G} {b y}
    (h : y ∈ (lawWith (flags g) (.ask x k) ((z, ()), b)).support) : ∃ r ∈ (Apart.plays g z x).support,
      y ∈ (lawWith (flags g) (k r.1) ((r.2, ()), b || decide (z.Spoils r.2))).support := by
  obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
  exact ⟨r, Apart.plays_eq x z ▸ hr, h⟩
theorem mem_ret {z : Flagged G} {y} (h : y ∈ (lawWith (flags g) (.ret () : Prog (Act G) Act.Reply Unit) z).support) : y.2 = z :=
  congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h)
end MoulinHelped.Adaptive.Rift.Fill
