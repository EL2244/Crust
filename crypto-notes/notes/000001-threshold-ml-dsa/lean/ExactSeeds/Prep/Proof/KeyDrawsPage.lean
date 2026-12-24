import ExactSeeds.Prep.Proof.KeyDrawsStep
import ExactSeeds.Prep.Proof.KeyRealTop
/-! # The simulator of key generation asks once for a name, and only for a key that is not drawn -/
noncomputable section
namespace ExactSeeds.Prep.Key.Draws
open Classical Finset Function Common KeyBatch
open SeedEngine (Setting)
open SeedEngine.Setting (put User Adv Both Hash user adversary)
open Key.Sim (plays_eq hand simulator_eq body paged tail)
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {L : Reading G} {A : Rho → Mat} {c g : ℕ}
  {K : Link G c g} {when : G.Place → ℕ} {Good : G.Dg → Prop} {Side : G.Func → Tb G → Prop}
  {book : Book G c g} {l : List G.Dg} {s : G.Func} {v : G.Dg → Option (Rho × Pair)} {T : Tb G} {rid : G.Dg} {y : Page G c g}

theorem note_at (s : G.Func) (rid R) : (s.note rid R).records rid = some R := by simp [Setting.Func.note]
theorem set_at (v : G.Dg → Option (Rho × Pair)) (rid k) : update v rid (some k) rid ≠ none := by simp
variable (when Good Side) in
/-- What pages, list and keys have in common. -/
structure Inv (book : Book G c g) (u : Low G) : Prop where
  nodup : u.1.Nodup
  good : ∀ rid ∈ u.1, Good rid
  seen : ∀ rid ∈ u.1, u.2.1.2 rid ≠ none ∧ ∃ y, book rid = some y ∧ y.seen ≠ none
  keyed : ∀ rid, u.2.1.2 rid ≠ none → ∃ R, u.2.1.1.records rid = some R ∧
    (rid ∈ u.1 ∨ R.spoiled ∧ ∃ y, book rid = some y ∧ y.a ≠ none)
  page : ∀ rid y, book rid = some y → y.R.req.prog.round = when
  record : ∀ rid R, u.2.1.1.records rid = some R → R.req.prog.round = when
  side : Side u.2.1.1 u.2.2
/-- The further facts on salts, names and the oracle stay under calls of the adversary. -/
def Stays (Side : G.Func → Tb G → Prop) : Prop := ∀ s T s' T', Frame s s' → Grows T T' → Side s T → Side s' T'
/-- A draw meets a name with no key, and the names of the list have keys. -/
def Fresh (x : G.User ⊕ Ask G) (u : Low G) : Prop :=
  (∀ rid ∈ u.1, u.2.1.2 rid ≠ none) ∧ ∀ rid, x = .inr (.draw rid) → u.2.1.2 rid = none
theorem Inv.frame (hS : Stays Side) (h : Inv when Good Side book (l, (s, v), T)) {s' T'} (f : Frame s s') (t : Grows T T') :
    Inv when Good Side book (l, (s', v), T') where
  nodup := h.nodup
  good := h.good
  seen := h.seen
  keyed rid e := by
    obtain ⟨R, a, b⟩ := h.keyed rid e
    obtain ⟨R', a', b', -⟩ := f.forth rid R a
    exact ⟨R', a', b.imp_right (And.imp_left b')⟩
  page := h.page
  record rid R' e := by
    obtain ⟨R, a, -, b⟩ := f.back rid R' e
    exact b ▸ h.record rid R a
  side := hS _ _ _ _ f t h.side
/-- A page may change if it keeps what it has seen and its stream. -/
theorem Inv.set {u} (h : Inv when Good Side book u) (y' : Page G c g) (a : ∀ y, book rid = some y → y.seen ≠ none → y'.seen ≠ none)
    (b : ∀ y, book rid = some y → y.a ≠ none → y'.a ≠ none) (r : y'.R.req.prog.round = when) :
    Inv when Good Side (update book rid (some y')) u := by
  have move {P : Page G c g → Prop} (p : ∀ y, book rid = some y → P y → P y') (n) :
      (∃ y, book n = some y ∧ P y) → ∃ y, update book rid (some y') n = some y ∧ P y := by
    rintro ⟨z, e, hz⟩
    by_cases i : n = rid
    · subst i
      exact ⟨y', update_self .., p z e hz⟩
    · exact ⟨z, (update_of_ne i ..).trans e, hz⟩
  refine ⟨h.nodup, h.good, fun n m => (h.seen n m).imp_right (move a n), fun n m => ?_, fun n z e => ?_, h.record, h.side⟩
  · obtain ⟨R, e, o⟩ := h.keyed n m
    exact ⟨R, e, o.imp_right (And.imp_right (move b n))⟩
  · by_cases i : n = rid
    · subst i
      rw [update_self] at e
      cases e
      exact r
    · exact h.page n z (update_of_ne i _ book ▸ e)
theorem Inv.reset {u} (h : Inv when Good Side (update book rid (some y)) u) (y' : Page G c g) (a : y.seen ≠ none → y'.seen ≠ none)
    (b : y.a ≠ none → y'.a ≠ none) (r : y'.R.req = y.R.req) : Inv when Good Side (update book rid (some y')) u := by
  have := h.set (rid := rid) y' (fun z e => by rw [update_self] at e; cases e; exact a)
    (fun z e => by rw [update_self] at e; cases e; exact b) (r ▸ h.page rid y (update_self ..))
  rwa [update_idem] at this

variable (X M L A) in
/-- Runs on the side of the adversary. -/
abbrev Acting {α : Type} := Runs (R := Ask.Ans) (α := α) (fun a => low X M L A (.inr a)) fun a => Fresh (G := G) (.inr a)
theorem quiet_runs (hS : Stays Side) {α : Type} {p : Acts G α} {P} (w : Walk Quiet p P) {u} (h : Inv when Good Side book u) :
    Acting X M L A p u fun a u' => P a ∧ Inv when Good Side book u' := by
  refine w.runs (fun a ⟨l, ⟨s, v⟩, T⟩ q i => ⟨⟨fun n m => (i.seen n m).1, fun n e => ?_⟩, fun r m => ?_⟩) h
  · cases e
    exact q.elim
  · obtain ⟨a, b, c, d⟩ := low_quiet q m
    obtain ⟨_, l', ⟨s', v'⟩, T'⟩ := r
    cases a; cases c
    exact i.frame hS b d
theorem plays_quiet (b x s') : Walk Quiet (plays (G := G) M b x s') fun r => Frame s' r.2 := by
  rw [plays_eq]
  refine ((adversary_frame x s').via (ok' := Quiet) fun _ _ => .call trivial).bind fun r f =>
    Walk.bind (P := fun _ => True) ?_ fun _ _ => Walk.pure f
  unfold hand
  split
  exacts [.ite (fun _ => trivial) fun _ => .call trivial, .call trivial, trivial]
theorem onPage_quiet (b x) : Walk Quiet (onPage (G := G) M b rid x y) fun r => r.2.seen = y.seen ∧ r.2.a = y.a ∧ r.2.R.req = y.R.req := by
  refine ((plays_quiet ..).mono fun r f => ⟨rfl, rfl, ?_⟩).map
  rcases e : r.2.records rid with _ | R'
  · rfl
  · obtain ⟨R, a, -, d⟩ := f.back rid R' e
    cases (note_at b rid y.R).symm.trans a
    exact d

variable (when Good Side) in
/-- The page in hand, on a name that all have joined. -/
def Hold (book : Book G c g) (rid : G.Dg) (y : Page G c g) (u : Low G) : Prop :=
  Inv when Good Side (update book rid (some y)) u ∧ ∃ R ∈ u.2.1.1.records rid, R.Joined
theorem mends_runs (hS : Stays Side) (b) {u} (h : Inv when Good Side (update book rid (some y)) u) :
    Acting X M L A (mends K b rid y) u fun y' u' => Inv when Good Side (update book rid (some y')) u' ∧
      ((∃ R ∈ u.2.1.1.records rid, R.Joined) → ∃ R ∈ u'.2.1.1.records rid, R.Joined) := by
  obtain ⟨l, ⟨s, v⟩, T⟩ := u
  refine ⟨⟨fun n m => (h.seen n m).1, nofun⟩, fun r m => ?_⟩
  rcases low_spoil m with rfl | ⟨R, k, hR, old, rfl⟩
  · exact ⟨h, id⟩
  intro ξ κ
  have f : Frame s (s.note rid { R with spoiled := True }) := .noted rfl rfl (fun _ _ _ => id) rfl hR rfl rfl (fun _ => trivial) rfl
  have i := (h.frame hS f fun _ _ => id).reset { y with
    a := some (K.build y.R.req.prog (Setting.known (b.streams y.R.req.prog rid)) ξ κ), R := { y.R with priv := R.priv } } id
    (fun _ => nofun) rfl
  refine ⟨⟨i.nodup, i.good, fun n m => ⟨?_, (i.seen n m).2⟩, fun n m => ?_, i.page, i.record, i.side⟩, fun ⟨R', hR', j⟩ => ?_⟩
  · by_cases e : n = rid
    · subst e
      exact set_at v n k
    · exact (update_of_ne e ..).trans_ne (i.seen n m).1
  · by_cases e : n = rid
    · subst e
      exact ⟨_, note_at s n _, .inr ⟨trivial, _, update_self .., nofun⟩⟩
    · exact i.keyed n ((update_of_ne e ..).symm.trans_ne m)
  · cases hR.symm.trans hR'
    exact ⟨_, note_at s rid _, j⟩
theorem asks_runs (ha : y.a = none) (good : Good rid) {u} (h : Hold when Good Side book rid y u) :
    Acting X M L A (asks rid y) u (Hold when Good Side book rid) := by
  obtain ⟨l, ⟨s, v⟩, T⟩ := u
  refine .ite (fun un => ?_) fun _ => h
  have out : rid ∉ l := fun m => by
    obtain ⟨-, z, e, hz⟩ := h.1.seen rid m
    rw [update_self] at e
    cases e
    exact hz un
  have new : v rid = none := by
    by_contra e
    obtain ⟨R, -, m | ⟨-, z, e, hz⟩⟩ := h.1.keyed rid e
    · exact out m
    · rw [update_self] at e
      cases e
      exact hz ha
  refine ⟨⟨fun n m => (h.1.seen n m).1, fun n e => by cases e; exact new⟩, fun r m => ?_⟩
  beta_reduce at m
  rw [low_draw (s := s) h.2 new, PMF.mem_support_map_iff] at m
  obtain ⟨k, -, rfl⟩ := m
  have i := h.1.reset { y with seen := some (k.1, Common.image (A k.1) k.2) } (fun _ => nofun) id rfl
  refine ⟨⟨List.nodup_cons.2 ⟨out, i.nodup⟩, List.forall_mem_cons.2 ⟨good, i.good⟩, List.forall_mem_cons.2
    ⟨⟨set_at v rid k, _, update_self .., nofun⟩, fun n m => ⟨?_, (i.seen n m).2⟩⟩, fun n m => ?_, i.page, i.record,
    i.side⟩, h.2⟩
  · exact (update_of_ne (fun e : n = rid => out (e ▸ m)) ..).trans_ne (i.seen n m).1
  · by_cases e : n = rid
    · subst e
      obtain ⟨R, hR, -⟩ := h.2
      exact ⟨R, hR, .inl List.mem_cons_self⟩
    · obtain ⟨R, hR, o⟩ := i.keyed n ((update_of_ne e ..).symm.trans_ne m)
      exact ⟨R, hR, o.imp_left (List.mem_cons_of_mem _)⟩

variable (when Good) in
/-- A call that may bring a draw is on a good name. -/
def Due (seed : ℕ) (stand : G.H → ℕ → G.Stand) : G.Adv → Prop
  | .show rid places => (∃ p ∈ places, seed ≤ when p) → Good rid
  | .judge i n (some _) => ∀ rid, On (stand i n) rid → Good rid
  | _ => True
variable {seed : ℕ}
theorem Due.bare (s : G.Func) {x} (h : Due when Good seed s.stand x) : Due when Good seed (bare s).stand x := by
  unfold Due at *
  split at h
  exacts [h, fun rid o => h rid (by
    simp only [Prep.bare] at o
    split at o
    exacts [on_over _ _ o, o]), trivial]
theorem unspoiled_runs (hS : Stays Side) (hK : ∀ P, K.seed P = seed) (b : G.Func) (x) (ab : about b x = some rid)
    (due : Due when Good seed b.stand x) (ha : y.a = none) {u} (h : Hold when Good Side book rid y u) :
    Acting X M L A (unspoiled K M b rid x y) u fun r => Inv when Good Side (update book rid (some r.2)) := by
  have say {z : Page G c g} {u} (h : Inv when Good Side (update book rid (some z)) u) (i n o) :=
    quiet_runs (X := X) (M := M) (L := L) (A := A) hS (Walk.call (R := Ask.Ans) (x := .judge i n o) trivial) h
  unfold unspoiled
  split
  · cases ab
    dsimp only
    split_ifs with e
    · obtain ⟨p, -, d, -, late⟩ := e
      rw [hK, h.1.page _ y (update_self ..)] at late
      exact (asks_runs ha (due ⟨p, d.1, late⟩) h).bind fun _ _ i => i.1
    · exact h.1
  next i n d e _ z =>
    refine .ite (fun _ => (asks_runs ha (due rid ?_) h).bind fun y' u' j => .ite (fun _ => (say j.1 ..).bind fun _ _ i =>
      i.2.reset _ id id rfl) fun _ => ((say j.1 ..).mono fun _ _ i => i.2).map) fun _ => ((say h.1 ..).mono fun _ _ i => i.2).map
    simp only [about] at ab
    split at ab
    next r e => cases ab; exact .inr ⟨_, e⟩
    cases ab
  · exact (quiet_runs hS (onPage_quiet ..) h.1).mono fun r _ i => i.2.reset _ (i.1.1 ▸ id) (i.1.2.1 ▸ id) i.1.2.2
theorem simulator_runs (hS : Stays Side) (hK : ∀ P, K.seed P = seed) (x) {u} (due : Due when Good seed u.2.1.1.stand x)
    (h : Inv when Good Side book u) : Acting X M L A (simulator K M x book) u fun r => Inv when Good Side r.2 := by
  by_cases hx : Prep.Proof.Sim.Plays x
  swap
  · cases x
    all_goals first | exact (hx trivial).elim | exact ((quiet_runs hS (Walk.call (R := Ask.Ans) (by trivial)) h).mono fun _ _ i => i.2).map
  obtain ⟨l, ⟨s, v⟩, T⟩ := u
  rw [simulator_eq hx]
  refine ⟨⟨fun n m => (h.seen n m).1, nofun⟩, fun r m => ?_⟩
  beta_reduce at m
  rw [low_look, PMF.mem_support_pure_iff] at m
  subst m
  change Acting X M L A (body K M (bare s) x book) _ _
  unfold body
  split
  · exact Runs.map ((quiet_runs hS (plays_quiet (bare s) x _) h).mono fun _ _ i => i.2)
  next rid R e =>
  obtain ⟨n, ab, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨R', hR, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e with j
  cases e
  obtain ⟨R₀, hR₀, rfl⟩ := Option.map_eq_some_iff.1 hR
  have j₀ : ∃ R ∈ s.records rid, R.Joined := ⟨R₀, hR₀, fun i a b => by simpa [blank] using j i a b⟩
  refine Runs.bind (P := Hold when Good Side book rid) ?_ fun y u hy => ?_
  · rcases e : book rid with _ | y
    · exact fun o => ⟨h.set _ (fun _ a => by simp [e] at a) (fun _ a => by simp [e] at a) (h.record _ R₀ hR₀), j₀⟩
    · exact ⟨by rwa [← e, update_eq_self], j₀⟩
  refine Runs.bind (P := Hold when Good Side book rid) (.ite (fun _ => (mends_runs hS _ hy.1).mono fun _ _ i => ⟨i.1, i.2 hy.2⟩)
    fun _ => hy) fun y u hy => Runs.bind
    (P := fun r => Inv when Good Side (update book rid (some r.2))) (.ite (fun ha => unspoiled_runs hS hK _ x ab (due.bare s) ha hy) fun _ =>
      (quiet_runs hS (onPage_quiet ..) hy.1).mono fun r _ i => i.2.reset _ (i.1.1 ▸ id) (i.1.2.1 ▸ id) i.1.2.2) fun r u i => ?_
  exact Runs.bind (P := fun y => Inv when Good Side (update book rid (some y)))
    (.ite (fun _ => (mends_runs hS _ i).mono fun _ _ i => i.1) fun _ => i) fun _ _ i => i
end ExactSeeds.Prep.Key.Draws
