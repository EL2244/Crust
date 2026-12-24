import RobustTools.Statement.Batches
/-! What each act of the parties of batches changes. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc.Eng
open Classical Finset Function Common
open SeedEngine (Setting)
open SeedEngine.Setting RobustTools RobustTools.Extra

section Tools
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop}
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem all (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem seq (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) := bind (all p) fun a _ => hf a
theorem map {p : Prog Q R α} {f : α → β} (hp : Leaves P p) (hf : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) := by
  rw [← bind_pure_comp]; exact bind hp hf
theorem any (p : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> p) := map (all p) fun a _ => hf a
theorem via {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact seq (g x) fun b => ih b (h b)
theorem when {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : c → Leaves P p) (hq : ¬ c → Leaves P q) : Leaves P (if c then p else q) := by
  split_ifs with h
  exacts [hp h, hq h]
end Tools

variable {G : Setting} [G.Chosen] {E : Extra G} {Q : Type} {R : Q → Type} {X : G.Profile}
  {hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)} {hash' : E.Hash → Prog Q R G.Dg} {l : G.H} {n : ℕ} {m m' : E.Mem} {x x' : E.Held}
theorem put_self {β : Type} (s : G.H → ℕ → β) (b : β) : Setting.put s l n b l n = b := by simp [Setting.put]
theorem put_ne {β : Type} (s : G.H → ℕ → β) (b : β) {l' n'} (h : ¬ (l' = l ∧ n' = n)) : Setting.put s l n b l' n' = s l' n' := by
  by_cases e : l' = l
  · subst e; simp [Setting.put, update_of_ne fun a => h ⟨rfl, a⟩]
  · simp [Setting.put, e]

/-- The run has taken its outputs. -/
def Ready (m : E.Mem) (l : G.H) (n : ℕ) : Prop := ∃ u, m.runs l n = some u ∧ u.phase = .ready
/-- The act touches one run only. -/
structure Frame (l : G.H) (n : ℕ) (m : E.Mem) (x : E.Held) (m' : E.Mem) (x' : E.Held) : Prop where
  (hid : x'.hid = x.hid) (known : x'.known = x.known) (count : x'.count = x.count)
  others : ∀ l' n', ¬ (l' = l ∧ n' = n) → x'.runs l' n' = x.runs l' n' ∧ m'.runs l' n' = m.runs l' n'
/-- It also keeps salts, request and view, and leaves a ready run as it is. -/
structure Calm (l : G.H) (n : ℕ) (m : E.Mem) (x : E.Held) (m' : E.Mem) (x' : E.Held) : Prop extends Frame l n m x m' x' where
  salt : x'.salt = x.salt
  run : ∀ L, x.runs l n = some L → ∃ L', x'.runs l n = some L' ∧ L'.req = L.req ∧ L'.view = L.view
  ready : Ready m l n → Ready m' l n ∧ x'.runs l n = x.runs l n
theorem Calm.same (e : m'.runs = m.runs) : Calm l n m x m' x :=
  ⟨⟨rfl, rfl, rfl, fun _ _ _ => ⟨rfl, by rw [e]⟩⟩, rfl, fun L h => ⟨L, h, rfl, rfl⟩, fun ⟨u, a, b⟩ => ⟨⟨u, e ▸ a, b⟩, rfl⟩⟩
theorem not_ready {u} (e : m.runs l n = some u) (h : u.phase ≠ .ready) : ¬ Ready m l n := fun ⟨_, a, b⟩ => h (Option.some.inj (e.symm.trans a) ▸ b)
theorem Calm.put {u'} (h : ¬ Ready m l n) (e : m'.runs = Setting.put m.runs l n u') : Calm l n m x m' x :=
  ⟨⟨rfl, rfl, rfl, fun _ _ k => ⟨rfl, by rw [e, put_ne _ _ k]⟩⟩, rfl, fun L h => ⟨L, h, rfl, rfl⟩, fun k => (h k).elim⟩

theorem send_keeps (L : G.Live) (t j y) : Leaves (fun o => o.2.req = L.req ∧ o.2.view = L.view) (L.send X t j y) :=
  by
  unfold Live.send
  dsimp only
  repeat' first | exact ⟨rfl, rfl⟩ | split | refine seq _ fun _ => ?_
theorem speaks_keeps (L : G.Live) (t j) : Leaves (fun o => o.2.req = L.req ∧ o.2.view = L.view) (speaks (E := E) X L t j) :=
  when (fun _ => map (send_keeps L t j _) fun _ h => h) fun _ => ⟨rfl, rfl⟩
/-- The view after the reply. -/
def Took (X : G.Profile) (P : G.Program) (e : G.Str) (v v' : G.View) : Prop := v'.rid = v.rid ∧
  ∃ μ, X.read P (v.len + 1) e = some μ ∧ v'.steps.map (·.1.e) = v.steps.map (·.1.e) ++ [P.keep (v.len + 1) μ]
theorem advance_took (P j v sent e) : Leaves (fun o => ∀ v' ∈ o, Took X P e v v') (advance call X P j v sent e) := by
  unfold advance
  dsimp only
  split
  · exact nofun
  · rename_i μ q
    have last {p : Prop} [Decidable p] (c o z g) : Leaves (V := Setting.Hash.Ans G) (fun o : Option G.View => ∀ v' ∈ o, Took X P e v v')
        (pure (if p then none else some ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) μ, c, o, z⟩, g)]⟩)) := by
      split_ifs
      exacts [nofun, fun _ k => Option.some.inj k ▸ ⟨rfl, μ, q, by simp⟩]
    refine when (fun _ => nofun) fun _ => seq _ fun a => ?_
    repeat' first | exact last _ _ _ _ | split | refine seq _ fun _ => ?_
theorem latches_runs (a : E.locks.Act) : Leaves (fun r => r.2.runs = m.runs) (latches hash' False m a) := any _ fun _ => rfl
theorem commits_put (b u) (hu : u.phase ≠ .ready) : Leaves (fun r => r.2.2 = x ∧ ∃ u' : Course G, u'.phase ≠ .ready ∧
    r.2.1.runs = Setting.put m.runs l n (some u')) (commits' X hash' (parties X hash) m l n b u x) :=
  by
  simp only [commits', parties, pure_bind]
  exact when (fun _ => seq _ fun _ => ⟨rfl, u, hu, rfl⟩) fun _ => ⟨rfl, { u with phase := .over }, nofun, rfl⟩

variable (X hash hash') in
abbrev act := Extra.front X hash hash' (parties (E := E) X hash) False

theorem go_calm : Leaves (fun r => Calm l n m x m r.2 ∨ Ready m l n) ((parties X hash).go l n x) := by
  simp only [parties]
  rcases e : x.runs l n with _ | L
  · exact .inl (.same rfl)
  · by_cases k : Ready m l n
    · exact any _ fun _ => .inr k
    exact map (via (speaks_keeps L _ _) _) fun o h => .inl ⟨⟨rfl, rfl, rfl, fun _ _ q => ⟨put_ne _ _ q, rfl⟩⟩, rfl,
      fun L' h' => ⟨o.2, put_self .., by rw [e] at h'; cases h'; exact h⟩, fun r => (k r).elim⟩

/-- The calls on the run that take no reply. -/
inductive On (l : G.H) (n : ℕ) : E.Ask → Prop
  | root g : On l n (.root l n g) | list y : On l n (.list l n y) | «open» : On l n (.open l n) | pads r : On l n (.pads l n r)
  | entry : On l n (.entry l n) | result : On l n (.result l n)
theorem calm {c} (h : On l n c) : Leaves (fun r => Calm l n m x r.2.1 r.2.2) (act X hash hash' (.inr c) (m, x)) := by
  cases h <;> simp only [act, Extra.front]
  case result => exact .same rfl
  all_goals
    rcases e : m.runs l n with _ | u
    · exact Calm.same rfl
    refine when (fun ph => ?_) fun _ => Calm.same rfl
  case root.some => exact Calm.same rfl
  case pads.some => exact Calm.same rfl
  case entry.some => exact Calm.same rfl
  case open.some => exact Calm.put (not_ready e (by rintro q; simp [q] at ph)) rfl
  case list.some =>
    have k := not_ready e (by rintro q; simp [q] at ph)
    refine seq _ fun r => when (fun _ => Calm.same rfl) fun _ => when (fun _ => Calm.put k rfl) fun _ => when
      (fun _ => map (latches_runs _) fun y q => Calm.put k (congrArg (Setting.put · l n _) q)) fun _ =>
      bind (latches_runs _) fun y q => bind (go_calm (m := m)) fun o c => ?_
    have c := c.resolve_right k
    exact ⟨⟨c.hid, c.known, c.count, fun l' n' d => ⟨(c.others l' n' d).1, (put_ne _ _ d).trans (congrFun (congrFun q l') n')⟩⟩, c.salt, c.run,
      fun r => (k r).elim⟩

theorem ready (pre) : Leaves (fun r => Calm l n m x r.2.1 r.2.2 ∧ (r.1 = .done → ¬ Ready m l n ∧ Ready r.2.1 l n ∧
    ∀ L, x.runs l n = some L → r.2.2.runs l n = some L ∧ r.2.2.out l n = some (L.result (x.table L.req.prog) l)))
    (act X hash hash' (.inr (.ready l n pre)) (m, x)) := by
  simp only [act, Extra.front]
  rcases e : m.runs l n with _ | u
  · exact ⟨.same rfl, nofun⟩
  refine when (fun ph => bind (latches_runs _) fun y q => when (fun _ => ?_) fun _ => ⟨.same q, nofun⟩) fun _ => ⟨.same rfl, nofun⟩
  have k := not_ready e (by rw [ph]; nofun)
  have c : Calm l n m x (y.2.put l n { u with phase := .ready }) x := .put k (congrArg (Setting.put · l n _) q)
  simp only [parties]
  rcases d : x.runs l n with _ | L
  · exact ⟨c, fun _ => ⟨k, ⟨_, put_self .., rfl⟩, nofun⟩⟩
  · exact ⟨⟨⟨rfl, rfl, rfl, c.others⟩, rfl, c.run, fun r => (k r).elim⟩, fun _ => ⟨k, ⟨_, put_self .., rfl⟩, fun L' h => by
      cases h; exact ⟨d, put_self ..⟩⟩⟩

/-- The party has taken the reply. -/
def Heard : E.Answer → Prop | .round .. | .commit _ => True | _ => False
theorem reply (e) : Leaves (fun r => (¬ Heard r.1 ∧ Calm l n m x r.2.1 r.2.2) ∨ Heard r.1 ∧ ¬ Ready m l n ∧ Frame l n m x r.2.1 r.2.2 ∧
    r.2.2.salt = x.salt ∧ ∀ L, x.runs l n = some L → ∃ L', r.2.2.runs l n = some L' ∧ L'.req = L.req ∧ Took X L.req.prog e L.view L'.view)
    (act X hash hash' (.inr (.reply l n e)) (m, x)) := by
  simp only [act, Extra.front]
  rcases d : m.runs l n with _ | u
  · exact .inl ⟨id, .same rfl⟩
  refine when (fun ph => ?_) fun _ => .inl ⟨id, .same rfl⟩
  have k := not_ready d (by rw [ph]; nofun)
  refine when (fun _ => .inl ⟨id, .put k rfl⟩) fun _ => ?_
  simp only [parties]
  rcases q : x.runs l n with _ | L
  · exact .inl ⟨id, .put k rfl⟩
  have fr {m' : E.Mem} {u' L'} (h : m'.runs = Setting.put m.runs l n u') : Frame l n m x m' { x with runs := Setting.put x.runs l n L' } :=
    ⟨rfl, rfl, rfl, fun _ _ c => ⟨put_ne _ _ c, by rw [h, put_ne _ _ c]⟩⟩
  refine bind (P := fun r => ∃ L', r.2 = { x with runs := Setting.put x.runs l n (some L') } ∧ L'.req = L.req ∧
    (r.1 = none → L'.view = L.view) ∧ (r.1 ≠ none → Took X L.req.prog e L.view L'.view)) (map (P := fun o => o.2.req = L.req ∧
    (o.1 = none → o.2.view = L.view) ∧ (o.1 ≠ none → Took X L.req.prog e L.view o.2.view)) (via (bind (advance_took _ _ _ _ _) ?_) _)
    fun o h => ⟨o.2, rfl, h⟩) ?_
  · rintro (_ | v) t
    · exact ⟨rfl, fun _ => rfl, fun c => (c rfl).elim⟩
    · exact map (speaks_keeps _ _ _) fun o h => ⟨h.1, nofun, fun _ => h.2 ▸ t v rfl⟩
  rintro ⟨_ | ⟨v, _ | y⟩, _⟩ ⟨L', rfl, a, b, c⟩
  · exact .inl ⟨id, fr rfl, rfl, fun L₀ h => by cases q.symm.trans h; exact ⟨L', put_self .., a, b rfl⟩, fun r => (k r).elim⟩
  · refine map (commits_put _ _ nofun) ?_
    rintro ⟨_, m', _⟩ ⟨rfl, u', -, h⟩
    exact .inr ⟨trivial, k, fr h, rfl, fun L₀ h => by cases h; exact ⟨L', put_self .., a, c nofun⟩⟩
  · exact .inr ⟨trivial, k, fr rfl, rfl, fun L₀ h => by cases h; exact ⟨L', put_self .., a, c nofun⟩⟩

theorem start (name priv) : Leaves (fun r => (r.1 = .refused ∧ r.2 = (m, x)) ∨ ∃ rid h L, r.1 = .started rid h ∧ x.salt l ≠ none ∧
    Frame l (x.count l) m x r.2.1 r.2.2 ∧ r.2.2.salt = update x.salt l none ∧ r.2.2.runs l (x.count l) = some L ∧ X.parse name = some L.req ∧
    L.view = ⟨rid, []⟩) (act X hash hash' (.inr (.start l name priv)) (m, x)) := by
  simp only [act, Extra.front, parties]
  rcases q : X.parse name with _ | y
  · exact .inl ⟨rfl, rfl⟩
  dsimp only
  split_ifs with fits
  swap
  · exact .inl ⟨rfl, rfl⟩
  rw [bind_assoc]
  refine seq _ fun rid => ?_
  rw [pure_bind]
  refine map (commits_put _ _ nofun) ?_
  rintro ⟨h, m', _⟩ ⟨rfl, u', -, e⟩
  exact .inr ⟨rid, h, _, rfl, by rw [fits.2.1]; nofun, ⟨rfl, rfl, rfl, fun _ _ c => ⟨put_ne _ _ c, by rw [e, put_ne _ _ c]⟩⟩, rfl,
    put_self .., rfl, rfl⟩
theorem draw : Leaves (fun r => (r.1 = .salt none ∧ r.2 = (m, x)) ∨ ∃ g, r.1 = .salt (some g) ∧ x.known ≠ none ∧
    r.2 = (m, { x with count := update x.count l (x.count l + 1), salt := update x.salt l (some g) })) (act X hash hash' (.inr (.draw l)) (m, x)) := by
  simp only [act, Extra.front, parties]
  split_ifs with c
  · rw [Functor.map_map]
    exact any _ fun g => .inr ⟨g, rfl, Option.isSome_iff_ne_none.1 c.2, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
theorem hashes (z) : Leaves (fun r => r.2 = (m, x)) (act X hash hash' (.inl z) (m, x)) := by
  cases z <;> exact any _ fun _ => rfl
end ExactSeeds.Robust.Join.Proof.Acc.Eng
