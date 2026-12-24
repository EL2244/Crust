import ExactSeeds.Specified.Statement.Game
import ExactSeeds.Joined.Witness.SuiteSteps
/-! # Each path of a forger that copies the memory of the parties is a path of the engine -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call Hash Real Run Live Sent put engine)
open Joined.Witness.Keygen (Mirror mirror say apartFrom Tracks Sync after put_same put_other shut_kept shut_length sends_on)
open Joined.Proof.Guess (leaves_any leaves_pure leaves_map leaves_all leaves_seq leaves_mono)

section Moves
variable {E : SeedEngine.Setting} [E.Chosen]
/-- The counts of salts and the runs stand. -/
def Same (s s' : E.Real) : Prop := s'.count = s.count ∧ s'.runs = s.runs
/-- A run sends or stops. -/
def Sends (s : E.Real) (j : E.H) (n : ℕ) (a : E.Sent) (s' : E.Real) : Prop := s'.count = s.count ∧
  ((a = .stop ∧ s'.runs = put s.runs j n .stopped) ∨ (a ≠ .stop ∧ ∃ L, s'.runs = put s.runs j n (.live L)))
/-- What a call does to the counts of salts and to the runs. -/
def Moves (s : E.Real) : (c : E.Call) → c.Ans → E.Real → Prop
  | .draw j, a, s' => (a = none ∧ Same s s') ∨ (a ≠ none ∧ s'.count = update s.count j (s.count j + 1) ∧ s'.runs = s.runs)
  | .start j .., a, s' => (a = none ∧ Same s s') ∨
      (a ≠ none ∧ s'.count = s.count ∧ ∃ L, s'.runs = put s.runs j (s.count j) (.joining L))
  | .join j n .., a, s' => ((∃ L, s.runs j n = .joining L) → Sends s j n a s')
  | .reply j n .., a, s' => ((∃ L, s.runs j n = .live L) → Sends s j n a s')
  | .verdict j n _, _, s' => (∃ L, s.runs j n = .live L) → s'.count = s.count ∧ ∃ run, s'.runs = put s.runs j n run ∧
      (run = .stopped ∨ ∃ rid o, run = .passed rid o)
  | .result j n, a, s' => a = (s.runs j n).result ∧ Same s s'
  | .hash _, _, s' => Same s s'
  | _, _, _ => True
theorem sends_on' (X : E.Profile) (L : E.Live) (t j y) : Leaves (fun o => o.1 ≠ .stop) (L.send X t j y) := by
  unfold Live.send
  dsimp only
  split
  · split <;> exact leaves_any fun _ => leaves_pure nofun
  · exact leaves_pure nofun
theorem engine_moves (X : E.Profile) (c : E.Call) (s : E.Real) : Leaves (fun r => Moves s c r.1 r.2) (engine X c s) := by
  cases c with
  | hash z => exact leaves_map (leaves_all (fun _ => ⟨rfl, rfl⟩) _)
  | result j n => exact leaves_pure ⟨rfl, rfl, rfl⟩
  | draw j =>
    simp only [engine]
    split
    exacts [leaves_map (leaves_all (fun g => .inr ⟨nofun, rfl, rfl⟩) _), leaves_pure (.inl ⟨rfl, rfl, rfl⟩)]
  | start j x u =>
    simp only [engine]
    split
    · exact leaves_pure (.inl ⟨rfl, rfl, rfl⟩)
    · split
      exacts [leaves_any fun _ => leaves_pure (.inr ⟨nofun, rfl, _, rfl⟩), leaves_pure (.inl ⟨rfl, rfl, rfl⟩)]
  | join j n y entry =>
    by_cases h : ∃ L, s.runs j n = .joining L
    · obtain ⟨L, c⟩ := h
      simp only [engine, c]
      split
      exacts [leaves_seq (leaves_mono (sends_on' X ..) fun o k => leaves_pure fun _ => ⟨rfl, .inr ⟨k, _, rfl⟩⟩),
        leaves_pure fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩]
    · exact leaves_all (fun _ k => absurd k h) _
  | reply j n y entry =>
    by_cases h : ∃ L, s.runs j n = .live L
    · obtain ⟨L, c⟩ := h
      simp only [engine, c]
      split
      · refine leaves_any fun o => ?_
        split
        exacts [leaves_pure fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩,
          leaves_seq (leaves_mono (sends_on' X ..) fun o k => leaves_pure fun _ => ⟨rfl, .inr ⟨k, _, rfl⟩⟩)]
      · exact leaves_pure fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · exact leaves_all (fun _ k => absurd k h) _
  | verdict j n y =>
    by_cases h : ∃ L, s.runs j n = .live L
    · obtain ⟨L, c⟩ := h
      simp only [engine, c]
      split
      exacts [leaves_pure fun _ => ⟨rfl, _, rfl, .inr ⟨_, _, rfl⟩⟩, leaves_pure fun _ => ⟨rfl, _, rfl, .inl rfl⟩]
    · exact leaves_all (fun _ k => absurd k h) _
  | _ => exact leaves_all (fun _ => trivial) _
end Moves

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (C : Finset G.H)
/-- The copy and the parties, over calls of the engine. -/
def copied (c : S.E.Call) (u : Mirror S × S.Memory) : Prog S.E.Call (Call.Ans S.E) (c.Ans × Mirror S × S.Memory) :=
  (fun r => (r.1.1, r.1.2, r.2.1)) <$> (mirror c u.1).serve (host call C idle) (u.2, ())
/-- The calls that the copy does not serve. -/
def off : S.E.Call → Bool
  | .fix _ => true
  | c => apartFrom c

variable {C} {σ : Type} {e : (c : S.E.Call) → σ → PMF (Call.Ans S.E c × σ)} {see : σ → S.E.Real} {J : σ → Prop}
/-- A host for calls of the engine that moves as the engine does, and that stands still where no run can move. -/
structure Like (e : (c : S.E.Call) → σ → PMF (Call.Ans S.E c × σ)) (see : σ → S.E.Real) (J : σ → Prop) : Prop where
  keep : ∀ c s, J s → ∀ r ∈ (e c s).support, J r.2
  moves : ∀ c s, J s → ∀ r ∈ (e c s).support, Moves (see s) c r.1 (see r.2)
  join : ∀ j n y v s, J s → (¬ ∃ L, (see s).runs j n = .joining L) → (.stop, s) ∈ (e (.join j n y v) s).support
  reply : ∀ j n y v s, J s → (¬ ∃ L, (see s).runs j n = .live L) → (.stop, s) ∈ (e (.reply j n y v) s).support
  verdict : ∀ j n y s, J s → (¬ ∃ L, (see s).runs j n = .live L) → ((), s) ∈ (e (.verdict j n y) s).support
  result : ∀ j n s, J s → ∀ r ∈ (e (.result j n) s).support, r.2 = s

theorem Sync.same {μ : Mirror S} {m s s'} (h : Sync μ m s) (k : Same s s') : Sync μ m s' :=
  ⟨fun j => k.1 ▸ h.salts j, h.runs, fun j n => k.2 ▸ h.tracks j n⟩

theorem step_back (L : Like e see J) {μ : Mirror S} {m s} (hs : J s) (h : Sync μ m (see s)) (c : S.E.Call) (hc : off c = false) :
    ∀ r ∈ (lawWith e (copied C c (μ, m)) s).support, (r.1.1, r.2) ∈ (e c s).support ∧ Sync r.1.2.1 r.1.2.2 (see r.2) := by
  intro r hr
  have one {f : c.Ans → c.Ans × Mirror S × S.Memory} (k : copied C c (μ, m) = f <$> call c) (back : ∀ a, (f a).1 = a) :
      ∃ y ∈ (e c s).support, r = (f y.1, y.2) ∧ (r.1.1, r.2) ∈ (e c s).support := by
    rw [k] at hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hy
    exact ⟨y, hy, rfl, by simpa only [back] using hy⟩
  have skip {a} (k : mirror c μ = pure (a, μ)) (mem : (a, s) ∈ (e c s).support) :
      (r.1.1, r.2) ∈ (e c s).support ∧ Sync r.1.2.1 r.1.2.2 (see r.2) := by
    simp only [copied, k, serve_pure, map_pure] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨mem, h⟩
  cases c with
  | store | aside | result | peek | fix => cases hc
  | hash z =>
    obtain ⟨y, hy, rfl, k⟩ := one (f := fun a => (a, μ, m)) (by
      simp only [copied, mirror, serve_map, serve_call, host, Functor.map_map]) fun _ => rfl
    exact ⟨k, Sync.same h (L.moves _ s hs y hy)⟩
  | draw j =>
    obtain ⟨y, hy, rfl, k⟩ := one (f := fun a => match a with
      | some g => (some g, { μ with salts := update μ.salts j (μ.salts j + 1) },
          { m with salts := update m.salts (S.holder.symm j) (m.salts (S.holder.symm j) + 1) })
      | none => (none, μ, m)) (by
        simp only [copied, mirror, say, serve_map, serve_call, host, Functor.map_map]
        rw [S.holder.apply_symm_apply]
        exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)) fun a => by cases a <;> rfl
    refine ⟨k, ?_⟩
    obtain ⟨a, s'⟩ := y
    obtain ⟨rfl, same⟩ | ⟨ne, count, runs⟩ := L.moves _ s hs _ hy
    · exact Sync.same h same
    · obtain ⟨g, rfl⟩ := Option.ne_none_iff_exists'.1 ne
      refine ⟨fun l => ?_, h.runs, fun l n => runs ▸ ?_⟩
      · rw [show (see s').count = _ from count]
        by_cases c : l = j
        · subst c; simp [(h.salts l).1, (h.salts l).2]
        · simpa [update_of_ne c, update_of_ne (S.holder.symm.injective.ne c)] using h.salts l
      · have := h.tracks l n
        cases c : (see s).runs l n <;> simpa only [c, Tracks] using this
  | start j x u =>
    obtain ⟨y, hy, rfl, k⟩ := one (f := fun a => match a with
      | some (rid, macs) => (some (rid, macs), ⟨μ.salts, update μ.runs j (μ.runs j + 1), put μ.place j (μ.salts j) (some (μ.runs j, false)),
          put μ.name j (μ.salts j) rid⟩, { m with
            runs := update m.runs (S.holder.symm j) (m.runs (S.holder.symm j) ++ [(m.salts (S.holder.symm j), rid, true)]) })
      | none => (none, μ, m)) (by
        simp only [copied, mirror, say, serve_map, serve_call, host, Functor.map_map]
        rw [S.holder.apply_symm_apply]
        exact congrArg (· <$> _) (funext fun a => by rcases a with _ | ⟨_, _⟩ <;> rfl)) fun a => by rcases a with _ | ⟨_, _⟩ <;> rfl
    refine ⟨k, ?_⟩
    obtain ⟨a, s'⟩ := y
    obtain ⟨rfl, same⟩ | ⟨ne, count, L', runs⟩ := L.moves _ s hs _ hy
    · exact Sync.same h same
    · obtain ⟨⟨rid, macs⟩, rfl⟩ := Option.ne_none_iff_exists'.1 ne
      refine h.step count runs ⟨rfl, rfl⟩ (fun l => ?_) ⟨μ.runs j, ?_, ?_⟩ (fun _ _ c => ?_) (fun l b y k' _ => ?_) fun _ _ => id
      · by_cases c : l = j
        · subst c; simp [h.runs l]
        · simpa [update_of_ne c, update_of_ne (S.holder.symm.injective.ne c)] using h.runs l
      · rw [← (h.salts j).1]; exact put_same ..
      · simp only [update_self, h.runs j, (h.salts j).1, (h.salts j).2, put_same, List.getElem?_concat_length]
      · rw [← (h.salts j).1] at c; exact ⟨put_other _ _ c, put_other _ _ c⟩
      · by_cases c : l = j
        · subst c
          simp only [update_self]
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k').1, k']
        · simpa only [update_of_ne (S.holder.symm.injective.ne c)] using k'
  | join j n y entry =>
    have t := h.tracks j n
    have idle' (k : ¬ ∃ L, (see s).runs j n = .joining L) := L.join j n y entry s hs k
    cases c : (see s).runs j n <;> simp only [c, Tracks] at t idle'
    case joining L' =>
      obtain ⟨b, place, e'⟩ := t
      obtain ⟨z, hz, rfl, k⟩ := one (f := fun a => let u := after m (fun _ => none) (S.holder.symm j) b a
        ((μ.sent j n b u.1).1, (μ.sent j n b u.1).2, u.2.1)) (by
          simp only [copied, mirror, place, say, serve_map, serve_call, host, e', Functor.map_map]
          rw [S.holder.apply_symm_apply]
          exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)) fun a => by cases a <;> rfl
      have mv := L.moves _ s hs z hz ⟨_, c⟩
      exact ⟨k, (h.sent (w := fun _ => none) e' mv.1 mv.2).2.2⟩
    case live L' => obtain ⟨b, place, -⟩ := t; exact skip (by simp only [mirror, place]) (idle' (by simp))
    case passed => exact skip (by simp only [mirror, t.1]) (idle' (by simp))
    all_goals exact skip (by simp only [mirror, t]) (idle' (by simp))
  | reply j n y entry =>
    have t := h.tracks j n
    have idle' (k : ¬ ∃ L, (see s).runs j n = .live L) := L.reply j n y entry s hs k
    cases c : (see s).runs j n <;> simp only [c, Tracks] at t idle'
    case live L' =>
      obtain ⟨b, place, e'⟩ := t
      obtain ⟨z, hz, rfl, k⟩ := one (f := fun a => let u := after m (fun _ => none) (S.holder.symm j) b a
        ((μ.sent j n b u.1).1, (μ.sent j n b u.1).2, u.2.1)) (by
          simp only [copied, mirror, place, say, serve_map, serve_call, host, e', Functor.map_map]
          rw [S.holder.apply_symm_apply]
          exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)) fun a => by cases a <;> rfl
      have mv := L.moves _ s hs z hz ⟨_, c⟩
      exact ⟨k, (h.sent (w := fun _ => none) e' mv.1 mv.2).2.2⟩
    case joining L' => obtain ⟨b, place, -⟩ := t; exact skip (by simp only [mirror, place]) (idle' (by simp))
    case passed => exact skip (by simp only [mirror, t.1]) (idle' (by simp))
    all_goals exact skip (by simp only [mirror, t]) (idle' (by simp))
  | verdict j n y =>
    have t := h.tracks j n
    have idle' (k : ¬ ∃ L, (see s).runs j n = .live L) := L.verdict j n y s hs k
    cases c : (see s).runs j n <;> simp only [c, Tracks] at t idle'
    case live L' =>
      obtain ⟨b, place, e'⟩ := t
      let i := S.holder.symm j
      let shut : S.Memory := { m with runs := update m.runs i ((m.runs i).modify b fun y => (y.1, y.2.1, false)) }
      let kept (o : S.E.Result) : S.Memory := { shut with
        keys := update m.keys i (update (m.keys i) (μ.name j n, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0)
          (some (S.spread fun s x => (o.held s x).elim 0 (·.point)))) }
      have e₁ : copied C (.verdict j n y) (μ, m) = call (Call.verdict j n y) >>= fun _ =>
          (fun a : Option S.E.Result => ((), { μ with place := put μ.place j n none }, a.elim shut kept)) <$> call (Call.result j n) := by
        simp only [copied, mirror, place, say, serve_map, serve_call, host, e', Functor.map_map, map_bind]
        rw [S.holder.apply_symm_apply]
        exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun a => by cases a <;> rfl))
      rw [e₁] at hr
      obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at hz hv
      have jz := L.keep _ s hs z hz
      obtain ⟨count, run, runs, ends⟩ := L.moves _ s hs z hz ⟨_, c⟩
      have still := L.result j n _ jz v hv
      have res : v.1 = run.result := by rw [(L.moves (.result j n) _ jz v hv).1, runs, put_same]
      refine ⟨by rw [still]; exact hz, ?_⟩
      dsimp only
      rw [still, res]
      obtain rfl | ⟨rid, o, rfl⟩ := ends
      · exact h.step count runs ⟨rfl, rfl⟩ (shut_length h _ _) (put_same ..) (fun _ _ c => ⟨put_other _ _ c, rfl⟩)
          (fun _ _ _ k c => shut_kept e' k fun d => c ⟨S.holder.symm.injective d.1, d.2⟩) fun _ _ => id
      · refine h.step (m' := kept o) count runs ⟨rfl, rfl⟩ (shut_length h _ _)
          ⟨put_same .., by simp [kept, i]⟩ (fun _ _ c => ⟨put_other _ _ c, rfl⟩)
          (fun _ _ _ k c => shut_kept e' k fun d => c ⟨S.holder.symm.injective d.1, d.2⟩) fun l kid k => ?_
        by_cases c : l = i
        · subst c
          simp only [kept, update_self, update_apply]
          split_ifs
          exacts [nofun, k]
        · simpa only [kept, update_of_ne c] using k
    case joining L' => obtain ⟨b, place, -⟩ := t; exact skip (by simp only [mirror, place]) (idle' (by simp))
    case passed => exact skip (by simp only [mirror, t.1]) (idle' (by simp))
    all_goals exact skip (by simp only [mirror, t]) (idle' (by simp))

theorem path_back (L : Like e see J) {α : Type} (q : Prog S.E.Call (Call.Ans S.E) α) (hq : q.Calls off 0) {μ : Mirror S} {m s} (hs : J s)
    (h : Sync μ m (see s)) : ∀ r ∈ (lawWith e (q.serve (copied C) (μ, m)) s).support,
      (r.1.1, r.2) ∈ (lawWith e q s).support ∧ J r.2 ∧ Sync r.1.2.1 r.1.2.2 (see r.2) := by
  induction q generalizing μ m s with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨mem_lawWith_pure.2 rfl, hs, h⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨k₁, k₂⟩ := ih b (hq b) hs h r hr
    exact ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, k₁⟩, k₂⟩
  | ask c k ih =>
    intro r hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith e (copied C c (μ, m) >>= fun y => (k y.1).serve (copied C) y.2) s).support from hr)
    obtain ⟨k₁, k₂⟩ := step_back L hs h c (by simpa using hq.1) z hz
    obtain ⟨k₃, k₄⟩ := ih z.1.1 ((hq.2 _).mono (Nat.sub_le ..)) (L.keep c s hs _ k₁) k₂ r hr
    exact ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨_, k₁, k₃⟩, k₄⟩
end ExactSeeds.Joined.Specified.Witness
