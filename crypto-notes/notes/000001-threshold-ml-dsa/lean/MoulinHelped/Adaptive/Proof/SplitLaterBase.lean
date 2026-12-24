import MoulinHelped.Adaptive.Proof.SplitKin
/-! # Moves after the commit point that draw nothing for a test -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {i i₀ : Kin G} {s s' : State G} {Γ : Ghost G} {w : World G} {ds : List (Due G)} {C : Crowd G}
  {F F' : β × Z3 G → ℝ≥0∞} {a b : OnlineRun G} {c : ℕ} {r : Broadcast G} {p : Private G} {but : Option (ℕ × ℕ)}

/-- The family with another state. -/
abbrev Kin.on (i : Kin G) (s' : State G) : Kin G := { i with s := s' }
omit [Bad] in
theorem Follows.trans {i₁ : Kin G} (h : Follows none i₀ i) (h' : Follows none i i₁) : Follows none i₀ i₁ := by
  refine ⟨h'.ds.trans h.ds, by rw [h'.w, h.w], h'.ids.trans h.ids, fun b hb => .inl ?_⟩
  obtain ⟨x, hx, e, e'⟩ := (h'.runs b hb).resolve_right nofun
  obtain ⟨y, hy, f, f'⟩ := (h.runs x hx).resolve_right nofun
  exact ⟨y, hy, f.trans e, f'.trans e'⟩
theorem Lower.later (B : Lower g none i₀ F F') (h : Follows none i₀ i) : Lower g none i F F' :=
  ⟨B.dead, fun r i₁ fine fo => B.fam r i₁ fine (h.trans fo)⟩
omit [Bad] in
theorem follows_on (h : Up.Among i.s s') : Follows none i (i.on s') := ⟨rfl, rfl, rfl, fun b hb => .inl (h b hb)⟩
/-- What a move at the runs keeps. -/
structure Keeps (g : Oracles) (i : Kin G) (s' : State G) : Prop where
  well : Well (virt i.w i.s) g s' i.ds
  logged : Logged s' i.cs
  among : Up.Among i.s s'
theorem keeps_move (logs : Logs) (hG : G.Ok) (even : Even g i) (x : OnlineMove G) {wide pad} (fits : Pad.Fits g pad) :
    ∀ y ∈ (fixed g (State.answer (plainHooks wide pad) x i.s)).support, Keeps g i y.2 := fun y hy =>
  have W := even.good.well
  ⟨((kept_holds G g hG).2 _ _ _ W).2.2.2 x wide pad fits y hy, (logs G g _ _ _ hG W even.logged).1 x wide pad fits y hy,
    (Up.answer_tidy W.tidy W.shorts hG wide fits x y hy).2.2⟩
theorem keeps_next (logs : Logs) (hG : G.Ok) (even : Even g i) : Keeps g i (nextOf g i.s c r p).2 :=
  keeps_move logs hG even (.next c r p) (wide := fun _ => pure 0) (fits_padded g) _ (by
    rw [fixed_next]; exact (PMF.mem_support_pure_iff ..).2 rfl)
/-- The family stays fine when no value is drawn, and the draw that waited for its message has it. -/
theorem fine_on (hG : G.Ok) (even : Even g i) (told : Told i but) (K : Keeps g i s') {no} (calm : Calm i.s i.Γ i.w i.ds s' no)
    (paid : ∀ C ∈ i.cs, ∀ k, some (C.no, k) = but → ∃ τ ∈ s'.tags, AtStep C τ.2.1 k) : Fine g (i.on s') := by
  have cs : crowds s' i.w i.ds = crowds i.s i.w i.ds := crowds_same calm.1 rfl
  have v : virt i.w s' = virt i.w i.s := by unfold virt notes drew; rw [calm.1]
  have dr := drew_same calm.1
  refine ⟨⟨good_same hG even.good K.well.tidy calm (v ▸ K.well) rfl fun _ _ _ => id, ?_, ⟨?_, ?_⟩⟩, ?_⟩
  · show Logged s' (crowds s' i.w i.ds)
    rw [cs]; exact K.logged
  · show ∀ n n' : Noise G, (∀ C ∈ crowds s' i.w i.ds, Tests C → (drew s' C.no 4).isSome → _) → _
    rw [cs, dr]; exact even.weighed.keys
  · have := even.weighed.mass
    rwa [← dr] at this
  · show ∀ C ∈ crowds s' i.w i.ds, Tests C → ∀ k ∈ Icc 3 5, (drew s' C.no k).isSome → _
    rw [cs, dr]
    intro C hC t k hk d
    rcases told C hC t k hk d with e | ⟨τ, hτ, x⟩
    exacts [.inr (paid C hC k e), .inr ⟨τ, calm.sub hτ, x⟩]
theorem calm_le' (hG : G.Ok) (B : Lower g none i F F') (even : Even g i) (told : Told i but) {γ : Type} (μ : PMF (γ × State G))
    (h : ∀ y ∈ μ.support, Keeps g i y.2 ∧ Calm i.s i.Γ i.w i.ds y.2 none ∧
      ∀ C ∈ i.cs, ∀ k, some (C.no, k) = but → ∃ τ ∈ y.2.tags, AtStep C τ.2.1 k) (f : γ → β) :
    avg (unif (Noise G)) (fun n => if i.W n then avg μ fun y => F (f y.1, (i.at n).1, above i.s i.Γ i.w i.ds n y.2, false) else 0) ≤
      avg (unif (Noise G)) fun n => if i.W n then avg μ fun y => F' (f y.1, (i.at n).1, above i.s i.Γ i.w i.ds n y.2, false) else 0 := by
  have out (F : β × Z3 G → ℝ≥0∞) (n) : (if i.W n then avg μ fun y => F (f y.1, (i.at n).1, above i.s i.Γ i.w i.ds n y.2, false) else 0) =
      avg μ fun y => if i.W n then F (f y.1, (i.at n).1, above i.s i.Γ i.w i.ds n y.2, false) else 0 := by
    split_ifs
    exacts [rfl, (Up.mean_const ..).symm]
  simp only [out]
  rw [Up.mean_comm, Up.mean_comm (unif _)]
  refine Up.mean_mono _ fun y hy => ?_
  obtain ⟨K, calm, paid⟩ := h y hy
  have v : virt i.w y.2 = virt i.w i.s := by unfold virt notes drew; rw [calm.1]
  obtain ⟨-, -, e⟩ := (stays G g i.s y.2 i.Γ i.w i.w i.ds hG even.good (v ▸ K.well) rfl fun _ _ _ => id).1 calm
  have := B.fam (f y.1) _ (fine_on hG even told K calm paid) (follows_on K.among)
  simp only [Kin.mean, Kin.at, member, ideal, (e _).1, (e _).2] at this
  exact this

theorem blind_both' (blinds : Blinds') (hG : G.Ok) (good : Good s Γ g w ds) (un : ¬ Rooty s Γ w ds) (n : Noise G)
    (hC : (crowds s w ds)[a.own.1]? = some C) (re : s.Reached C a.party a.transcript) (own : ∃ u, a.own.2 = C.owns g a + Pi.single .wideMask u)
    (h0 : C.at a.transcript = 0 → ¬ Barred C.base w a.party) (dr : ∀ k ∈ Icc 3 5, Tests C → AtStep C a.transcript k → (drew s C.no k).isSome)
    (op : Shut s C Γ → AtStep C a.transcript 2 → a.party ∈ C.t.testers → nth n C.no 5 = 0)
    (last : Tests C → ∀ τ ∈ s.tags, τ.1 = a.party → C.Under τ.2.1 → C.at τ.2.1 < C.at a.transcript) :
    Tags.Blind g (coins s Γ w ds n) a (C.flow g a.party a.transcript) ∧
      Tags.Blind g (realGap s Γ (crowds s w ds) n) ((coins s Γ w ds n).run a) (C.flow g a.party a.transcript) := by
  obtain ⟨h1, h2, -⟩ := blinds G g s Γ w ds C a n hG good un hC re own h0 dr op last
  have no := crowd_no good hC
  have z {b} (e : (C.flow g a.party a.transcript).head g = .done (some b)) := post_batch (Γ := Γ) (no ▸ hC) (done_batch e) n
  exact ⟨⟨fun key share h => (h2 key share h).1.trans (by simp [shift]), fun f k h => (h1 f k h).1, fun b e => no ▸ congrFun (z e).1 _⟩,
    fun key share h => (h2 key share h).2.trans (by rw [(h2 key share h).1]; rfl), fun f k h => (h1 f k h).2.trans (h1 f k h).1.symm,
    fun b e => by show Gap.post _ a.own.1 _ = 0; exact no ▸ congrFun (z e).2 _⟩
theorem next_blind' (blinds : Blinds') (hG : G.Ok) (good : Good s Γ g w ds) (un : ¬ Rooty s Γ w ds) (n : Noise G)
    (h : ∀ b C, s.runs[c]? = some b → (crowds s w ds)[b.own.1]? = some C →
      b.take s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript)) → s.Reached C b.party (b.took r).transcript →
      (∀ k ∈ Icc 3 5, Tests C → AtStep C (b.took r).transcript k → (drew s C.no k).isSome) ∧
        (Shut s C Γ → AtStep C (b.took r).transcript 2 → b.party ∈ C.t.testers → Flies g C b.party (b.took r).transcript → nth n C.no 5 = 0)) :
    ∀ b P, s.runs[c]? = some b → b.take s.tags (fun _ => False) r p = some (.inr P) →
      Tags.Blind g (coins s Γ w ds n) (b.took r) P ∧ Tags.Blind g (realGap s Γ (crowds s w ds) n) ((coins s Γ w ds n).run (b.took r)) P :=
  fun b P hb tk => by
  have mem := List.mem_of_getElem? hb
  obtain ⟨C, hC, fine⟩ := good.well.tidy.runs b mem
  rcases (truth G g s _ hG good.well.tidy b mem C hC).1 r p P tk with rfl | ⟨rfl, re⟩
  · exact ⟨blind_fail .., blind_fail ..⟩
  obtain ⟨h1, h2⟩ := h b C hb hC tk re
  by_cases dead : Tests C ∧ AtStep C (b.took r).transcript 2 ∧ ¬ Flies g C b.party (b.took r).transcript
  · exact ⟨blind_dead dead.1 dead.2.1 dead.2.2, blind_dead dead.1 dead.2.1 dead.2.2⟩
  refine blind_both' (a := b.took r) blinds hG good un n hC re (own_took good hb hC tk) (fun z => ?_) h1
    (fun sh x m => h2 sh x m (not_not.1 fun c => dead ⟨sh.1, x, c⟩)) (tags_before good mem hC fine.under.1 r)
  have := fine.under.1.at_cons r
  exact absurd (this.symm.trans z) (Nat.succ_ne_zero _)
/-- A reply at a member is the reply of the family. -/
theorem next_real (f : Response G → β) (F : β × Z3 G → ℝ≥0∞) (n : Noise G)
    (h : ∀ b P, s.runs[c]? = some b → b.take s.tags (fun _ => False) r p = some (.inr P) →
      Tags.Blind g (coins s Γ w ds n) (b.took r) P ∧ Tags.Blind g (realGap s Γ (crowds s w ds) n) ((coins s Γ w ds n).run (b.took r)) P) :
    onMove g (.next c r p) f F (member s Γ w ds n) =
      F (f (nextOf g s c r p).1, (member s Γ w ds n).1, above s Γ w ds n (nextOf g s c r p).2, false) := by
  have e := next_lift g (coins s Γ w ds n) id s (c := c) (r := r) (p := p) fun b P hb tk => (h b P hb tk).1
  refine (congrArg (avg · _) (fixed_next g _ c r p)).trans ((Up.mean_pure ..).trans ?_)
  rw [show (member s Γ w ds n).2.1 = above s Γ w ds n s from rfl, next_lift g _ _ _ fun b P hb tk => ?_, ← lift_id, e]
  · rfl
  · obtain ⟨b₀, h0, rfl⟩ := Option.map_eq_some_iff.1 ((lift_get _ id s c).symm.trans hb)
    exact (h b₀ P h0 tk).2
theorem next_calm' (blinds : Blinds') (logs : Logs) (hG : G.Ok) (B : Lower g none i F F') (even : Even g i) (told : Told i but) (un : ¬ i.Rooty)
    (f : Response G → β) (h : ∀ b C, i.s.runs[c]? = some b → i.cs[b.own.1]? = some C →
      b.take i.s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript)) → i.s.Reached C b.party (b.took r).transcript → Tests C →
      (AtStep C (b.took r).transcript 2 → b.party ∈ C.t.testers → Flies g C b.party (b.took r).transcript → ¬ Shut i.s C i.Γ) ∧
        ∀ k ∈ Icc 3 5, AtStep C (b.took r).transcript k → (drew i.s C.no k).isSome)
    (paid : ∀ C ∈ i.cs, ∀ k, some (C.no, k) = but → ∃ τ ∈ (nextOf g i.s c r p).2.tags, AtStep C τ.2.1 k) :
    i.mean (onMove g (.next c r p) f F) ≤ i.mean (onMove g (.next c r p) f F') := by
  have e (F n) := next_real f F n (next_blind' blinds hG even.good un n (c := c) (r := r) (p := p) fun b C hb hC tk re =>
    ⟨fun k hk t => (h b C hb hC tk re t).2 k hk, fun sh x m y => absurd sh ((h b C hb hC tk re sh.1).1 x m y)⟩)
  have := calm_le' hG B even told (PMF.pure (nextOf g i.s c r p)) (fun y hy => by
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    exact ⟨keeps_next logs hG even, calm_next truth hG even.good fun b C hb hC tk re t =>
      ⟨fun x m y sh => absurd sh ((h b C hb hC tk re t).1 x m y), (h b C hb hC tk re t).2⟩, paid⟩) f
  simp only [Up.mean_pure] at this
  simp only [Kin.mean, Kin.at, e]
  exact this
end MoulinHelped.Adaptive.Rift
