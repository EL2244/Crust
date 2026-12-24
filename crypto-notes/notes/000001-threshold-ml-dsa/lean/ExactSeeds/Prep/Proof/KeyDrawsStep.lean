import ExactSeeds.Prep.Proof.KeyDrawsWalk
import Common.Tools.OracleTable
/-! # What the calls of the adversary change at the ideal step -/
noncomputable section
namespace ExactSeeds.Prep.Key.Draws
open Classical Finset Function Common
open SeedEngine (Setting)
open SeedEngine.Setting (put User Adv Both Hash user adversary)
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {L : Reading G} {A : Rho → Mat}

theorem put_eq {β : Type} (s : G.H → ℕ → β) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  by_cases a : j = i
  · subst a
    by_cases c : m = n <;> simp [put, c]
  · simp [put, a]
/-- The party stands on the name. -/
def On (st : G.Stand) (rid : G.Dg) : Prop := st = .joined rid ∨ ∃ r, st = .going rid r
/-- Salts stay, no party comes to a new name, and records keep their inputs, requests, private values and spoils. -/
structure Frame (s s' : G.Func) : Prop where
  count : s'.count = s.count
  salt : s'.salt = s.salt
  stand : ∀ i n rid, On (s'.stand i n) rid → On (s.stand i n) rid
  back : ∀ rid R', s'.records rid = some R' → ∃ R, s.records rid = some R ∧ R'.x = R.x ∧ R'.req = R.req
  forth : ∀ rid R, s.records rid = some R → ∃ R', s'.records rid = some R' ∧ (R.spoiled → R'.spoiled) ∧ R'.priv = R.priv
namespace Frame
variable {s s' : G.Func}
theorem same (a : s'.count = s.count) (b : s'.salt = s.salt) (c : ∀ i n rid, On (s'.stand i n) rid → On (s.stand i n) rid)
    (d : s'.records = s.records) : Frame s s' :=
  ⟨a, b, c, fun _ R e => ⟨R, d ▸ e, rfl, rfl⟩, fun _ R e => ⟨R, d.symm ▸ e, id, rfl⟩⟩
theorem refl (s : G.Func) : Frame s s := same rfl rfl (fun _ _ _ => id) rfl
theorem noted (a : s'.count = s.count) (b : s'.salt = s.salt) (c : ∀ i n rid, On (s'.stand i n) rid → On (s.stand i n) rid)
    {rid R R'} (d : s'.records = update s.records rid (some R')) (e : s.records rid = some R) (x : R'.x = R.x) (req : R'.req = R.req)
    (sp : R.spoiled → R'.spoiled) (pr : R'.priv = R.priv) : Frame s s' := by
  refine ⟨a, b, c, fun n S h => ?_, fun n S h => ?_⟩ <;> rw [d] at * <;> by_cases u : n = rid
  · subst u
    rw [update_self] at h
    cases h
    exact ⟨R, e, x, req⟩
  · exact ⟨S, update_of_ne u _ s.records ▸ h, rfl, rfl⟩
  · subst u
    cases e.symm.trans h
    exact ⟨R', update_self .., sp, pr⟩
  · exact ⟨S, (update_of_ne u ..).trans h, id, rfl⟩
end Frame
theorem on_put {s : G.H → ℕ → G.Stand} {i n st} (h : ∀ rid, On st rid → On (s i n) rid) (j m rid) :
    On (put s i n st j m) rid → On (s j m) rid := by
  rw [put_eq]
  split_ifs with a
  exacts [a.1 ▸ a.2 ▸ h rid, id]
theorem on_over (rid : G.Dg) (p : Prop) : On .over rid → p := by rintro (h | ⟨_, h⟩) <;> cases h
theorem on_passed (o) (rid : G.Dg) (p : Prop) : On (.passed o) rid → p := by rintro (h | ⟨_, h⟩) <;> cases h
theorem on_going {st : G.Stand} {rid r} (e : On st rid) (n) : On (.going rid r) n → On st n := by
  rintro (h | ⟨_, h⟩) <;> cases h
  exact e

theorem adversary_frame (x : G.Adv) (s : G.Func) : Walk (fun _ => True) (adversary M x s) fun r => Frame s r.2 := by
  have fail (i n) : Frame s { s with stand := put s.stand i n .over } := .same rfl rfl (on_put fun _ => on_over _ _) rfl
  cases x with
  | hash z => exact ((Walk.call trivial).mono fun _ _ => .refl s).map
  | fix k => exact Frame.same rfl rfl (fun _ _ _ => id) rfl
  | points => exact Frame.refl s
  | «show» => exact Frame.refl s
  | go i n =>
    refine Walk.pure ?_
    dsimp only
    split
    next rid e =>
      split
      · split_ifs
        exacts [.same rfl rfl (on_put (on_going (.inl e))) rfl, .refl s]
      · exact .refl s
    · exact .refl s
  | name rid e =>
    refine Walk.pure ?_
    dsimp only
    split
    next R h =>
      split_ifs
      exacts [.noted rfl rfl (fun _ _ _ => id) rfl h rfl rfl id rfl, .refl s]
    · exact .refl s
  | spoil rid =>
    refine Walk.pure ?_
    split
    next R h =>
      split_ifs
      exacts [.noted rfl rfl (fun _ _ _ => id) rfl h rfl rfl (fun _ => trivial) rfl, .refl s]
    · exact .refl s
  | enter i n e off =>
    simp only [adversary]
    split
    next rid r y a _ =>
      split
      next R h =>
        split
        · refine .ite (fun _ => ((Walk.sample _).mono fun u _ => ?_).map) fun _ => Frame.refl s
          exact .noted rfl rfl (on_put (on_going (.inr ⟨_, a⟩))) rfl h rfl rfl id rfl
        · exact Frame.refl s
      · exact Frame.refl s
    · exact Frame.refl s
  | judge i n o =>
    refine Walk.pure ?_
    dsimp only
    split
    · split
      next R h =>
        split
        · split_ifs
          exacts [.noted rfl rfl (on_put fun _ => on_passed _ _ _) rfl h rfl rfl id rfl, fail ..]
        · exact fail ..
      · exact fail ..
    exacts [fail .., fail .., .refl s]

/-- The call neither draws nor spoils. -/
def Quiet : Ask G → Prop | .draw _ | .spoil _ => False | _ => True
theorem generating_quiet {a : Ask G} (q : Quiet a) (s : G.Func) (v) :
    Walk (fun _ => True) (generating M L A a (s, v)) fun r => Frame s r.2.1 ∧ r.2.2 = v := by
  have fail (i n) : Frame s { s with stand := put s.stand i n .over } := .same rfl rfl (on_put fun _ => on_over _ _) rfl
  cases a with
  | hash z => exact ((Walk.call trivial).mono fun _ _ => ⟨.refl s, rfl⟩).map
  | fix k => exact ((adversary_frame _ s).mono fun _ h => ⟨h, rfl⟩).map
  | points => exact ((adversary_frame _ s).mono fun _ h => ⟨h, rfl⟩).map
  | go i n => exact ((adversary_frame _ s).mono fun _ h => ⟨h, rfl⟩).map
  | look => exact ⟨.refl s, rfl⟩
  | draw => exact q.elim
  | spoil => exact q.elim
  | take i n =>
    refine ⟨?_, rfl⟩
    dsimp only
    split
    next a => exact .same rfl rfl (on_put (on_going (.inr ⟨_, a⟩))) rfl
    · exact .refl s
  | judge i n o =>
    refine ⟨?_, rfl⟩
    dsimp only
    split
    · split
      next R k h _ =>
        split_ifs
        exacts [.noted rfl rfl (on_put fun _ => on_passed _ _ _) rfl h rfl rfl id rfl, fail ..]
      · exact fail ..
    exacts [fail .., fail .., .refl s]

/-! ## The step with its note -/

abbrev Tb (G : Setting) := Tab (Hash.Ans G)
abbrev Low (G : Setting) := List G.Dg × State G × Tb G
variable (X M L A) in
def bottom : (c : G.User ⊕ Ask G) → State G × Tb G → PMF (Two (User.Ans G) Ask.Ans c × State G × Tb G) := (step X M L A).answer
variable (X M L A) in
/-- The ideal step with the list of names in calls of draw. -/
def low : (c : G.User ⊕ Ask G) → Low G → PMF (Two (User.Ans G) Ask.Ans c × Low G) := under (bottom X M L A) (noting asked)
/-- The table of the oracle keeps its values. -/
def Grows (T T' : Tb G) : Prop := ∀ z a, T z = some a → T' z = some a
theorem grows_call {z} {T : Tb G} {r} (m : r ∈ (ro (Hash.law G) z T).support) : Grows T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨a, b⟩ := mem_ro _ m
  refine ⟨fun y c e => ?_, a ▸ update_self ..⟩
  rw [a]
  by_cases u : y = z
  · subst u
    rw [update_self, b c e]
  · rwa [update_of_ne u]
theorem grows {α : Type} (p : Prog G.Hash (Hash.Ans G) α) (T : Tb G) : ∀ r ∈ (lawWith (ro (Hash.law G)) p T).support, Grows T r.2 :=
  lawWith_inv (h := ro (Hash.law G)) (Inv := Grows T) (fun _ _ h _ m z a e => (grows_call m).1 z a (h z a e)) p fun _ _ => id
theorem low_ask (a : Ask G) (l s T) : low X M L A (.inr a) (l, s, T) =
    (lawWith (ro (Hash.law G)) (generating M L A a s) T).map fun r => (r.1.1, asked (.inr a) r.1.1 l, r.1.2, r.2) := by
  rw [low, under_noting]
  exact PMF.map_comp ..
theorem low_user (c : G.User) (l s v T) : low X M L A (.inl c) (l, (s, v), T) =
    (lawWith (ro (Hash.law G)) (user X c s) T).map fun r => (r.1.1, l, (r.1.2, v), r.2) := by
  rw [low, under_noting]
  refine (PMF.map_comp ..).trans ?_
  refine (congrArg _ (lawWith_map ..)).trans ((PMF.map_comp ..).trans ?_)
  rfl
theorem low_quiet {a : Ask G} (q : Quiet a) {l s v T r} (m : r ∈ (low X M L A (.inr a) (l, (s, v), T)).support) :
    r.2.1 = l ∧ Frame s r.2.2.1.1 ∧ r.2.2.1.2 = v ∧ Grows T r.2.2.2 := by
  rw [low_ask, PMF.mem_support_map_iff] at m
  obtain ⟨y, m, rfl⟩ := m
  have := (generating_quiet q s v).mem T y m
  refine ⟨?_, this.1, this.2, grows _ _ y m⟩
  cases a <;> first | rfl | exact q.elim
theorem low_look (l s v T) : low X M L A (.inr .look) (l, (s, v), T) = .pure (bare s, l, (s, v), T) :=
  (low_ask ..).trans (PMF.pure_map ..)
/-- One draw of a seed and a key. -/
def one : PMF (Rho × Pair) := do pure (← unif Rho, ← Stock.key)
theorem low_draw {rid l s v T} (j : ∃ R ∈ s.records rid, R.Joined) (new : v rid = none) :
    low X M L A (.inr (.draw rid)) (l, (s, v), T) =
      one.map fun k : Rho × Pair => (some (k.1, Common.image (A k.1) k.2), rid :: l, (s, update v rid (some k)), T) := by
  rw [low_ask, generating, if_pos j, new]
  refine ext_mean fun φ => ?_
  simp only [Option.elim, one, mean_map, bind_assoc, pure_bind, mean_lawWith_sample_seq, mean_lawWith_pure, mean_bind', mean_pure']
  rfl
theorem low_draw' {rid l s v T} (j : ¬ ∃ R ∈ s.records rid, R.Joined) :
    low X M L A (.inr (.draw rid)) (l, (s, v), T) = .pure (none, rid :: l, (s, v), T) := by
  rw [low_ask, generating, if_neg j]
  exact PMF.pure_map ..
theorem low_spoil {rid l s v T r} (m : r ∈ (low X M L A (.inr (.spoil rid)) (l, (s, v), T)).support) :
    r = (none, l, (s, v), T) ∨ ∃ R k, s.records rid = some R ∧ (∀ k' ∈ v rid, k = k') ∧
      r = (some (k.1, k.2, R.priv), l, (s.note rid { R with spoiled := True }, update v rid (some k)), T) := by
  rw [low_ask, PMF.mem_support_map_iff] at m
  obtain ⟨y, m, rfl⟩ := m
  simp only [generating] at m
  split at m
  next R h =>
    split_ifs at m
    · obtain ⟨k, hk, m⟩ := mem_lawWith_seq.1 m
      rw [mem_lawWith_pure.1 m]
      refine .inr ⟨R, k.1, h, ?_⟩
      rcases e : v rid with _ | k'
      · simp only [e, Option.elim] at hk
        obtain ⟨a, ha, hk⟩ := mem_lawWith_seq.1 hk
        obtain ⟨b, hb, hk⟩ := mem_lawWith_seq.1 hk
        rw [mem_lawWith_pure.1 hk, (mem_lawWith_sample.1 hb).2, (mem_lawWith_sample.1 ha).2]
        exact ⟨nofun, rfl⟩
      · simp only [e, Option.elim] at hk
        rw [mem_lawWith_pure.1 hk]
        exact ⟨fun _ a => Option.some.inj a, rfl⟩
    · rw [mem_lawWith_pure.1 m]
      exact .inl rfl
  · rw [mem_lawWith_pure.1 m]
    exact .inl rfl
end ExactSeeds.Prep.Key.Draws
