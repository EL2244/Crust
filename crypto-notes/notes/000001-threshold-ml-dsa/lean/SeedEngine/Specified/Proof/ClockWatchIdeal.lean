import SeedEngine.Specified.Proof.ClockWatch
import SeedEngine.Specified.Proof.IdealFit
/-! The runs of the simulator can be followed from public values. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open Keyed.Proof (Hp Within hp_leaves Ends.seq Ends.pure Ends.map Ends.map' Ends.bind Ends.mono Ends.and Ends.via)
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {β : Type}

/-- What is public of a run in the simulator. -/
def mirrorTrail : G.Mirror → Option (Trail G)
  | .joining L => some (trailOf false L.req.prog L.view L.got)
  | .live L => some (trailOf true L.req.prog L.view L.got)
  | _ => none

/-- The notes on the simulator, with the numbers `k` of salts. -/
def simWatch (k : G.H → ℕ) (s : G.Sim) : Watch G := ⟨k, fun i n => mirrorTrail (s.runs i n)⟩

/-- Each run that goes on has a track. -/
def Tracked (s : G.Sim) : Prop := ∀ i n L, s.runs i n = .joining L ∨ s.runs i n = .live L → (s.tracks L.view.rid).isSome

theorem Tracked.ended {s s' : G.Sim} (h : Tracked s) {i : G.H} {n : ℕ} (e : s'.runs = put s.runs i n .over) (e' : s'.tracks = s.tracks) :
    Tracked s' := fun j m L a => by
  rw [e, put_apply] at a
  split_ifs at a
  · rcases a with a | a <;> cases a
  · exact e' ▸ h j m L a

theorem Tracked.noted {s s' : G.Sim} (h : Tracked s) {i : G.H} {n : ℕ} {b : G.Mirror} {rid : G.Dg} {T : G.Track}
    (e : s'.runs = put s.runs i n b) (e' : s'.tracks = update s.tracks rid (some T))
    (hb : ∀ L, b = .joining L ∨ b = .live L → L.view.rid = rid) : Tracked s' := fun j m L a => by
  rw [e']
  by_cases c : L.view.rid = rid
  · rw [c, update_self]; rfl
  · rw [e, put_apply] at a
    split_ifs at a
    · exact absurd (hb L a) c
    · rw [update_of_ne c]; exact h j m L a

theorem sim_idle {k : G.H → ℕ} {s : G.Sim} {i : G.H} {n : ℕ} (f : Trail G → Option (Trail G)) :
    ((∀ L, s.runs i n ≠ .live L) → simWatch k s = (simWatch k s).move i n true f) ∧
      ((∀ L, s.runs i n ≠ .joining L) → simWatch k s = (simWatch k s).move i n false f) := by
  constructor <;> refine fun no => (move_idle fun t e => ?_).symm
  all_goals
    dsimp only [simWatch] at e
    cases k : s.runs i n <;> rw [k] at e <;> cases e <;> first | exact absurd k (no _) | exact nofun

/-- A party that sends is live on its view. -/
theorem sends_stays {s : G.Sim} (hs : Tracked s) (N : G.Matching) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    Common.Leaves (fun r => Tracked r.2 ∧ r.1 ≠ .stop ∧ ∃ b, r.2.runs = put s.runs j n b ∧
      mirrorTrail b = some (trailOf true L.req.prog L.view L.got)) (sends X N s j n L T) := by
  have one {L' : G.Copy} (e : L'.view = L.view) : ∀ L₁, Mirror.live L' = .joining L₁ ∨ Mirror.live L' = .live L₁ → L₁.view.rid = L.view.rid := by
    rintro L₁ (a | a) <;> cases a
    rw [e]
  unfold sends
  dsimp only
  split
  · split
    · exact Ends.seq _ fun _ => Ends.pure ⟨hs.noted rfl rfl (one rfl), nofun, _, rfl, rfl⟩
    · exact Ends.pure ⟨hs.noted rfl rfl (one rfl), nofun, _, rfl, rfl⟩
  · exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.pure ⟨hs.noted rfl rfl (one rfl), nofun, _, rfl, rfl⟩

theorem simWatch_put {k : G.H → ℕ} {s s' : G.Sim} {i : G.H} {n : ℕ} {b : G.Mirror} {l : Bool} {f : Trail G → Option (Trail G)}
    {t : Trail G} (e : s'.runs = put s.runs i n b) (h : mirrorTrail (s.runs i n) = some t) (hl : t.live = l) (hb : mirrorTrail b = f t) :
    simWatch k s' = (simWatch k s).move i n l f := by
  rw [simWatch, e]
  exact move_put mirrorTrail k h hl hb

section Steps
variable {s : G.Sim} (hs : Tracked s) (k : G.H → ℕ) (i : G.H) (n : ℕ) (g : G.Dg)
include hs

theorem sim_join (y : G.Mac) (entry : G.Read → G.Entry) : Common.Leaves (fun r => Tracked r.2 ∧
    simWatch k r.2 = watchNext X (.join i n y entry) (simWatch k s) r.1 g) (Setting.simulator X M (.join i n y) s) := by
  rw [Setting.simulator]
  split
  · next L hL =>
    have a : mirrorTrail (s.runs i n) = some (trailOf false L.req.prog L.view L.got) := by rw [hL]; rfl
    split
    · split
      · exact Ends.seq _ fun _ => Ends.mono (sends_stays hs ..) fun r ⟨h₁, h₂, b, h₃, h₄⟩ =>
          ⟨h₁, simWatch_put h₃ a rfl (h₄.trans (if_neg h₂).symm)⟩
      · exact fun _ => ⟨hs.ended rfl rfl, simWatch_put rfl a rfl (if_pos rfl).symm⟩
    · next no => exact absurd (hs i n L (.inl hL)) (by simp [no])
  · next no => exact ⟨hs, (sim_idle _).2 fun L e => no L e⟩

theorem sim_aside (p : G.Place) (y) : Common.Leaves (fun r => Tracked r.2 ∧
    simWatch k r.2 = watchNext X (.aside i n p y) (simWatch k s) r.1 g) (Setting.simulator X M (.aside i n p y) s) := by
  rw [Setting.simulator]
  split
  · next L hL =>
    have a : mirrorTrail (s.runs i n) = some (trailOf true L.req.prog L.view L.got) := by rw [hL]; rfl
    obtain ⟨c, d⟩ := trail_aside i L.req.prog L.view L.got p
    split
    · next e =>
      refine Ends.pure ⟨fun j m L' b => ?_, simWatch_put rfl a rfl ?_⟩
      · dsimp only at b ⊢
        rw [put_apply] at b
        split_ifs at b
        · rcases b with b | b <;> cases b
          exact hs i n L (.inr hL)
        · exact hs j m L' b
      · rw [if_pos (c.1 e), ← d y]; rfl
    · next e => exact fun _ => ⟨hs.ended rfl rfl, simWatch_put rfl a rfl (if_neg (mt c.2 e)).symm⟩
  · next no => exact ⟨hs, (sim_idle _).1 fun L e => no L e⟩

theorem sim_verdict (y : G.Ver) : Common.Leaves (fun r => Tracked r.2 ∧
    simWatch k r.2 = watchNext X (.verdict i n y) (simWatch k s) r.1 g) (Setting.simulator X M (.verdict i n y) s) := by
  rw [Setting.simulator]
  split
  · next L hL =>
    have a : mirrorTrail (s.runs i n) = some (trailOf true L.req.prog L.view L.got) := by rw [hL]; rfl
    split
    · refine Ends.seq _ fun _ => ?_
      split
      · exact Ends.seq _ fun _ => Ends.pure ⟨hs.ended rfl rfl, simWatch_put rfl a rfl rfl⟩
      · exact fun _ => ⟨hs.ended rfl rfl, simWatch_put rfl a rfl rfl⟩
    · next no => exact absurd (hs i n L (.inr hL)) (by simp [no])
  · next no => exact ⟨hs, (sim_idle _).1 fun L e => no L e⟩

theorem sim_started {x : G.Name} {y : G.Request} (hy : X.parse x = some y) (rid : G.Dg) : Common.Leaves (fun r => Tracked r.2 ∧
    simWatch k r.2 = { simWatch k s with runs := put (simWatch k s).runs i n (some ⟨⟨y.prog, rid, rid⟩, 0, false, ∅⟩) })
      (Setting.simulator X M (.started i n x rid) s) := by
  simp only [Setting.simulator, hy]
  refine Ends.seq _ fun _ => Ends.pure ⟨hs.noted rfl rfl fun L a => ?_, ?_⟩
  · rcases a with a | a <;> cases a
    rfl
  · simp only [simWatch, put_through mirrorTrail, ← trail_first]
    rfl
end Steps

/-- The adversary changes no number of salts. -/
theorem adversary_count (c : G.Adv) (f : G.Func) : Common.Leaves (fun r => r.2.count = f.count) (adversary M c f) := by
  cases c with
  | hash z => exact fun _ => rfl
  | enter j m e offset =>
    simp only [adversary]
    repeat' split
    all_goals first | rfl | exact fun _ => rfl
  | go j m | name rid e | judge j m o =>
    refine Ends.pure ?_
    dsimp only
    repeat' split
    all_goals rfl
  | spoil rid =>
    refine Ends.pure ?_
    repeat' split
    all_goals rfl
  | _ => rfl

theorem acts_stays {P : β → Prop} {p : G.Acts β} (hp : Common.Leaves P p) (f : G.Func) :
    Common.Leaves (fun r => P r.1 ∧ r.2.count = f.count) ((acts p).serve (both X M) f) :=
  Ends.and (leaves_serve _ (Ends.via hp _) f) (leaves_serve_on (ok := fun x => x.isRight) (I := fun f' : G.Func => f'.count = f.count)
    (fun x f' a i => by
      rcases x with x | x
      · cases a
      · exact Ends.mono (adversary_count x f') fun _ e => Eq.trans e i)
    (acts_calls ((Prog.Calls.none p 0).of_le fun _ => by simp)) rfl)

/-- A start that the functionality takes bears the number of salts of its party. -/
theorem user_start (i : G.H) (x : G.Name) (priv : G.Priv) (f : G.Func) : Common.Leaves (fun r => r.2.count = f.count ∧
    ∀ a, r.1 = some a → a.2 = f.count i ∧ ∃ y, X.parse x = some y) (user X (.start i x priv) f) := by
  simp only [user]
  split
  · exact ⟨rfl, nofun⟩
  · next y hy =>
    split_ifs
    · refine Ends.seq _ fun _ => Ends.pure ?_
      split_ifs
      · exact ⟨rfl, fun a e => by cases e; exact ⟨rfl, y, hy⟩⟩
      · exact ⟨rfl, nofun⟩
    · exact ⟨rfl, nofun⟩

/-- The notes on simulator and functionality. -/
def idealWatch (s : G.Sim × G.Func) : Watch G := simWatch s.2.count s.1

theorem ideal_plain (c : G.Call) (hc : ∀ i n x y, c ≠ .reply i n x y) {s : G.Sim × G.Func} (hs : Tracked s.1) :
    Common.Leaves (fun r => Tracked r.2.1 ∧ idealWatch r.2 = watchNext X c (idealWatch s) r.1 (Classical.arbitrary _))
      (joint X M c s) := by
  have act {γ : Type} {p : G.Acts (γ × G.Sim)} {W : γ → Watch G} {f : G.Func} (e : f.count = s.2.count)
      (hp : Common.Leaves (fun r => Tracked r.2 ∧ simWatch s.2.count r.2 = W r.1) p) :
      Common.Leaves (fun r => Tracked r.1.2 ∧ idealWatch (r.1.2, r.2) = W r.1.1) ((acts p).serve (both X M) f) :=
    Ends.mono (acts_stays hp f) fun r a => ⟨a.1.1, by rw [idealWatch, a.2, e]; exact a.1.2⟩
  rw [joint_eq]
  refine Ends.map' (P := fun r => Tracked r.1.2 ∧
    idealWatch (r.1.2, r.2) = watchNext X c (idealWatch s) r.1.1 (Classical.arbitrary _)) ?_ fun _ e => e
  cases c with
  | reply i n x y => exact absurd rfl (hc i n x y)
  | hash z => exact fun _ => ⟨hs, rfl⟩
  | fix t => exact ⟨hs, rfl⟩
  | draw i =>
    simp only [front, serve_map, serve_call, user]
    split
    · exact fun _ => ⟨hs, rfl⟩
    · exact ⟨hs, rfl⟩
  | start i x priv =>
    simp only [front, serve_seq, serve_call]
    refine Ends.bind (user_start i x priv s.2) fun ⟨a, f⟩ e => ?_
    rcases a with _ | ⟨rid, k⟩
    · exact ⟨hs, congrArg (simWatch · s.1) e.1⟩
    · obtain ⟨rfl, y, hy⟩ : k = s.2.count i ∧ _ := e.2 _ rfl
      dsimp only
      rw [serve_map]
      refine Ends.map' (act (W := fun _ => _) e.1 (sim_started hs _ i _ hy rid)) fun r a => ⟨a.1, a.2.trans ?_⟩
      simp only [watchNext, hy]
      rfl
  | join i n y entry =>
    simp only [front, serve_seq, serve_call, user, pure_bind]
    exact act (W := fun a => watchNext X (.join i n y entry) (idealWatch s) a _) (by rfl) (sim_join hs _ i n _ y entry)
  | aside i n p y => exact act (W := fun a => watchNext X (.aside i n p y) (idealWatch s) a _) rfl (sim_aside hs _ i n _ p y)
  | verdict i n y => exact act (W := fun a => watchNext X (.verdict i n y) (idealWatch s) a _) rfl (sim_verdict hs _ i n _ y)
  | _ => exact ⟨hs, rfl⟩

theorem ideal_reply (i : G.H) (n : ℕ) (x : G.Str) (y : G.Entry) {s : G.Sim × G.Func} (hs : Tracked s.1) (T : G.oracle.σ) :
    Hp G.oracle.answer (joint X M (.reply i n x y) s) T fun r T' =>
      Tracked r.2.1 ∧ WatchFollows X (.reply i n x y) (idealWatch s) r.1 T' (idealWatch r.2) := by
  rw [joint_eq]
  refine hp_map (P := fun r T' => Tracked r.1.2 ∧ WatchFollows X (.reply i n x y) (idealWatch s) r.1.1 T' (idealWatch (r.1.2, r.2))) ?_
    fun _ _ e => e
  simp only [front, serve_seq, serve_call, user, pure_bind]
  generalize hf : ({ s.2 with entry := put s.2.entry i n (some fun _ => y) } : G.Func) = f
  have hk : f.count = s.2.count := hf ▸ rfl
  cases hL : s.1.runs i n with
  | live L =>
    have a : mirrorTrail (s.1.runs i n) = some (trailOf true L.req.prog L.view L.got) := by rw [hL]; rfl
    have stop (T') : Hp G.oracle.answer ((acts ((Sent.stop, ·) <$> fails s.1 i n)).serve (both X M) f) T' fun r T' =>
        Tracked r.1.2 ∧ WatchFollows X (.reply i n x y) (idealWatch s) r.1.1 T' (idealWatch (r.1.2, r.2)) :=
      (hp_leaves (acts_stays (p := (Sent.stop, ·) <$> fails s.1 i n)
        (P := fun r => r = (.stop, { s.1 with runs := put s.1.runs i n .over })) (fun _ => by rfl) f) T').mono
        fun r _ e => by
          obtain ⟨⟨a₁, a₂⟩, f'⟩ := r
          obtain ⟨⟨e₁, e₂⟩, -⟩ := e
          cases e₁
          refine ⟨hs.ended rfl rfl, follows_plain _ (asks_stop ..) ?_⟩
          rw [idealWatch, show f'.count = s.2.count from e₂.trans hk]
          exact simWatch_put rfl a rfl (if_pos rfl).symm
    obtain ⟨K, hT⟩ := Option.isSome_iff_exists.1 (hs i n L (.inr hL))
    by_cases hl : L.view.len < L.req.prog.last
    · have e₁ : (fun z (f : G.Func) => ((call (Adv.hash z) : G.Acts _).via fun c => call (R := Both.Ans G) (.inr c)).serve (both X M) f) =
          fun z f => (·, f) <$> call z := rfl
      rw [reply_eq hL hT hl, acts, via_bind, serve_seq, advance_via, via_via, serve_via, e₁, serve_still, via_self, bind_map_left]
      refine hp_bind (hp_chain ..) fun o T' b => ?_
      cases o with
      | none => exact stop _
      | some v =>
        obtain ⟨b₁, b₂, h, b₃, b₄⟩ := b v rfl
        have sent : Common.Leaves (fun r => Tracked r.2 ∧ r.1 ≠ .stop ∧ ∃ b, r.2.runs = put s.1.runs i n b ∧
            mirrorTrail b = some (trailOf true L.req.prog v L.got)) (afterView X M s.1 i n L K (some v)) := by
          simp only [afterView]
          split <;> exact Ends.seq _ fun _ => sends_stays (L := { L with view := v }) hs ..
        refine (hp_leaves (acts_stays sent f) T').mono fun r T'' ⟨⟨⟨c₁, c₂, b, c₃, c₄⟩, c₅⟩, c₆⟩ =>
          ⟨c₁, follows_reply (h := h) a rfl c₂ (c₆ _ _ b₃) ?_⟩
        rw [idealWatch, show r.2.count = s.2.count from c₅.trans hk]
        refine simWatch_put c₃ a rfl ?_
        rw [if_neg c₂, c₄]
        simp only [trailOf, b₁, b₂, b₄]
    · simp only [Setting.simulator, hL, hT, if_neg hl]
      exact stop _
  | _ =>
    simp only [Setting.simulator, hL]
    refine ⟨hs, follows_plain _ (asks_stop ..) ?_⟩
    rw [idealWatch, hk]
    exact (sim_idle _).1 fun L e => by rw [hL] at e; cases e

theorem idealWatchFit : WatchFit X (joint X M) idealStage idealWatch fun s => Tracked s.1 where
  hash _ _ := rfl
  look s i n := by
    unfold idealStage simStage idealWatch simWatch
    dsimp only
    cases s.1.runs i n <;> rfl
  step c s T hs := by
    by_cases hc : ∃ i n x y, c = .reply i n x y
    · obtain ⟨i, n, x, y, rfl⟩ := hc
      exact ideal_reply i n x y hs T
    · refine (hp_leaves (ideal_plain c (fun i n x y e => hc ⟨i, n, x, y, e⟩) hs) T).mono fun r T' e => ⟨e.1.1, follows_plain _ ?_ e.1.2⟩
      cases c <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ hc

theorem watchIdeal : WatchIdeal := fun _ _ _ _ _ _ B =>
  watch_law idealWatchFit (fun _ _ _ h => by rcases h with h | h <;> cases h) rfl B

end SeedEngine.Specified.Proof
