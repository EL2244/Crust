import MoulinTables.Proof.Two.Engine.Touch.Keeps

/-! # The two sides agree on reads and starts -/
noncomputable section
namespace MoulinTables.Two.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Over
namespace Touch
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {g : (z : Z F C C') → ZV F C C' z}
variable {f f' : (F.setting C C').Func} {rid : F.Dg} {ρ : F.Dg → Option F.Rounds} {s : Pair} {j : p.Party} {o : F.Order}

/-- The salt is used up. -/
def drop (f : (F.setting C C').Func) (j : p.Party) : (F.setting C C').Func := { f with salt := update f.salt j none }
variable (X) in
def request (o : F.Order) : (F.setting C C').Request := ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩
variable (X) in
/-- The record that a start finds or makes. -/
def found (f : (F.setting C C').Func) (o : F.Order) (rid : F.Dg) : (F.setting C C').Record := (f.records rid).getD
  ⟨.inl o, request X o, fun _ c => c.elim, f.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
variable (X) in
/-- The party joins the name. -/
def joins (j : p.Party) (o : F.Order) (rid : F.Dg) (f : (F.setting C C').Func) : (F.setting C C').Func :=
  { (drop f j).note rid { found X f o rid with priv := update (found X f o rid).priv j (some ()) } with stand := put f.stand j (f.count j) (.joined rid) }
variable (X) in
def Takes (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) : Prop := o.Fits ∧ j ∈ p.preparers ∧ f.salt j = some (o.salt j) ∧
  ∀ k l, (o.program (X.layout o)).needs k l → (f.stood j k l).isSome
variable (X) in
def Free (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) (rid : F.Dg) : Prop := (found X f o rid).x = .inl o ∧ (found X f o rid).priv j = none
theorem start_law (G : (z : (F.setting C C').Hash) → Setting.Hash.Ans _ z) (f : (F.setting C C').Func) (j o) :
    fixed G (user X.profile (.start j (.inl o) ()) f) = .pure (if Takes X f j o then
      if Free X f j o (G (.name (.inl o))) then (some (G (.name (.inl o)), f.count j), joins X j o (G (.name (.inl o))) f) else (none, drop f j)
    else (none, f)) := by
  by_cases h : o.Fits
  · have e : X.profile.parse (.inl o) = some (request X o) := if_pos h
    simp only [user, e]
    by_cases t : Takes X f j o
    · rw [if_pos t, if_pos ⟨t.2.1, t.2.2.1, trivial, t.2.2.2, fun _ c => c.elim, fun _ c => c.elim⟩, fixed_bind, fixed_call, PMF.pure_bind, fixed_pure]
      have c (a : (F.setting C C').Cars) : a = fun _ c => c.elim := funext fun _ => funext fun c => c.elim
      rw [c fun _ _ => _]
      by_cases fr : Free X f j o (G (.name (.inl o)))
      · rw [if_pos fr]; exact congrArg PMF.pure (if_pos fr)
      · rw [if_neg fr]; exact congrArg PMF.pure (if_neg fr)
    · rw [if_neg t, if_neg fun u => t ⟨h, u.1, u.2.1, u.2.2.2.1⟩]; rfl
  · have e : X.profile.parse (.inl o) = none := if_neg h
    simp only [user, e]
    rw [if_neg fun t => h t.1]; rfl

theorem sound_drop (S : Sound X s f ρ) : Sound X s (drop f j) ρ :=
  { S with salt := fun l a => S.salt l (by
      by_cases e : l = j
      · simp [drop, e] at a
      · simpa only [drop, update_of_ne e] using a) }
theorem twin_drop (T : Twin s f f' ρ) : Twin s (drop f j) (drop f' j) ρ := { T with salt := by simp only [drop, T.salt] }
theorem runs_drop {m : F.Home} (R : Runs m f) : Runs m (drop f j) :=
  { R with key := ⟨fun e => ⟨(R.key.1 e).1, fun l => by
      by_cases e' : l = j
      · simp [drop, e']
      · simpa only [drop, update_of_ne e'] using (R.key.1 e).2 l⟩, R.key.2⟩ }
theorem put_off {β : Type} (a : p.Party → ℕ → β) {j l : p.Party} {m n : ℕ} (b : β) (e : ¬ (l = j ∧ n = m)) :
    Setting.put (G := F.setting C C') a j m b l n = a l n := by
  by_cases e' : l = j
  · subst e'; simp only [Setting.put, update_self]; exact update_of_ne (fun e'' => e ⟨rfl, e''⟩) _ _
  · simp only [Setting.put, update_of_ne e']
theorem put_at {β : Type} (a : p.Party → ℕ → β) (j : p.Party) (m : ℕ) (b : β) : Setting.put (G := F.setting C C') a j m b j m = b := by simp [Setting.put]
theorem result_priv (B : (F.setting C C').Record) (q) (t r i d got y) : ({ B with priv := q } : (F.setting C C').Record).result t () r i d got y =
    B.result t () r i d got y := by
  have : ({ B with priv := q } : (F.setting C C').Record).privs () = B.privs () := funext fun _ => rfl
  simp only [Record.result, Record.run, Record.hand, this]
/-- A record after the start. -/
theorem joins_records {r B} (e : f.records r = some B) : ∃ q, (joins X j o rid f).records r = some { B with priv := q } ∧
    ∀ l, (B.priv l).isSome → (q l).isSome := by
  by_cases h : r = rid
  · subst h
    refine ⟨update B.priv j (some ()), by simp [joins, Func.note, found, e], fun l a => ?_⟩
    by_cases e : l = j
    · simp [e]
    · rwa [update_of_ne e]
  · exact ⟨B.priv, by simpa only [joins, Func.note, drop, update_of_ne h] using e, fun _ a => a⟩
theorem joins_at : (joins X j o rid f).records rid = some { found X f o rid with priv := update (found X f o rid).priv j (some ()) } := by
  simp [joins, Func.note]
theorem joins_off {r} (h : r ≠ rid) : (joins X j o rid f).records r = f.records r := by simp only [joins, Func.note, drop, update_of_ne h]
theorem sound_joins (S : Sound X s f ρ) (t : (ρ rid).isSome) (h : Takes X f j o) (fr : Free X f j o rid) : Sound X s (joins X j o rid f) ρ := by
  obtain ⟨jc, -, idle, ring, gram, st⟩ := S.salt j (by simp [h.2.2.1])
  refine { S with salt := fun l a => ?_, later := fun l m a => ?_, request := fun r B e => ?_, first := fun r B d y e a => ?_, passed := fun l m out e => ?_ }
  · have e : l ≠ j := fun e => by simp [joins, Func.note, drop, e] at a
    obtain ⟨a, b, c, d⟩ := S.salt l (by simpa only [joins, Func.note, drop, update_of_ne e] using a)
    exact ⟨a, b, (put_off _ _ fun u => e u.1).trans c, d⟩
  · exact (put_off _ _ fun u => by obtain ⟨rfl, rfl⟩ := u; exact lt_irrefl _ a).trans (S.later l m a)
  · by_cases e' : r = rid
    · subst e'
      obtain rfl := Option.some.inj (joins_at.symm.trans e)
      have pr (q : p.Party → Option Unit) (hq : ∀ l, (q l).isSome → l ∉ C ∧ l ∈ p.preparers) (l) (a : (update q j (some ()) l).isSome) :
          l ∉ C ∧ l ∈ p.preparers := by
        by_cases e : l = j
        · exact e ▸ ⟨jc, h.2.1⟩
        · exact hq l (by rwa [update_of_ne e] at a)
      rcases hB : f.records r with _ | B
      · simp only [found, hB, Option.getD_none]
        exact ⟨t, o, rfl, h.1, by first | trivial | rfl, id, fun _ => ⟨fun l => by simp only [Record.hand, Store.at, st, storeOf]; rfl,
          fun i => by simp only [Record.hand, Store.at, st, storeOf]; rfl⟩, fun _ => by first | trivial | rfl, pr _ fun _ a => by simp at a⟩
      · obtain ⟨-, o', a, b, c, d, e, k, l⟩ := S.request r B hB
        simp only [found, hB, Option.getD_some]
        exact ⟨t, o', a, b, c, d, e, k, pr _ l⟩
    · exact S.request r B ((joins_off e').symm.trans e)
  · by_cases e' : r = rid
    · subst e'
      obtain rfl := Option.some.inj (joins_at.symm.trans e)
      rcases hB : f.records r with _ | B
      · simp [found, hB] at a
      · simp only [found, hB, Option.getD_some] at a ⊢
        exact S.first r B d y hB a
    · exact S.first r B d y ((joins_off e').symm.trans e) a
  · have u : ¬ (l = j ∧ m = f.count j) := fun u => by obtain ⟨rfl, rfl⟩ := u; cases (put_at ..).symm.trans e
    obtain ⟨r, B, y, got, a, b, c, d⟩ := S.passed l m out ((put_off _ _ u).symm.trans e)
    obtain ⟨q, a', k⟩ := joins_records (X := X) (j := j) (o := o) (rid := rid) a
    exact ⟨r, _, y, got, a', b, k l c, d.trans (result_priv ..).symm⟩
theorem found_twin (T : Twin s f f' ρ) : found X f' o rid = { found X f o rid with las := (found X f' o rid).las } := by
  have := T.records rid
  rcases a : f.records rid with _ | B <;> rcases b : f'.records rid with _ | B' <;> rw [a, b] at this <;> cases this
  · simp only [found, a, b, Option.getD_none]
  · simpa only [found, a, b, Option.getD_some]
theorem takes_twin (T : Twin s f f' ρ) : Takes X f' j o ↔ Takes X f j o := by simp only [Takes, T.salt, T.stood]
theorem free_twin (T : Twin s f f' ρ) : Free X f' j o rid ↔ Free X f j o rid := by rw [Free, found_twin T]; rfl
theorem twin_joins (T : Twin s f f' ρ) : Twin s (joins X j o rid f) (joins X j o rid f') ρ :=
  { twin_drop (j := j) T with
    stand := fun l m => by
      by_cases u : l = j ∧ m = f.count j
      · obtain ⟨rfl, rfl⟩ := u
        have a : (joins X l o rid f).stand l (f.count l) = .joined rid := put_at ..
        have b : (joins X l o rid f').stand l (f.count l) = .joined rid := T.count ▸ put_at ..
        rw [a, b]; exact rfl
      · have a : (joins X j o rid f).stand l m = f.stand l m := put_off _ _ u
        have b : (joins X j o rid f').stand l m = f'.stand l m := put_off _ _ (T.count ▸ u)
        rw [a, b]; exact T.stand l m
    records := fun r => by
      by_cases e : r = rid
      · subst e; rw [joins_at, joins_at, found_twin T]; exact .some rfl
      · rw [joins_off e, joins_off e]; exact T.records r }
theorem runs_joins {m : F.Home} (S : Sound X s f ρ) (R : Runs m f) (h : Takes X f j o) (fr : Free X f j o rid) (kk : m.desk.book.key ≠ none) :
    Runs { m with runs := update m.runs j (update (m.runs j) (m.salts j) (some (rid, o))) } (joins X j o rid f) :=
  { runs_drop (j := j) R with
    keyed := fun _ _ _ => kk
    runs := fun l n r o' e => by
      by_cases u : l = j ∧ n = f.count j
      · obtain ⟨rfl, rfl⟩ := u
        simp only [R.salts, update_self, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have a : (joins X l o rid f).stand l (f.count l) = .joined rid := put_at ..
        exact ⟨le_rfl, by simp [a], _, joins_at, fr.1, .inl a⟩
      · have a : (joins X j o rid f).stand l n = f.stand l n := put_off _ _ u
        obtain ⟨b, c, B, d, k, w⟩ := R.runs l n r o' ((put_off (F := F) (C := C) (C' := C') m.runs _ (R.salts ▸ u)).symm.trans e)
        obtain ⟨q, d', -⟩ := joins_records (X := X) (j := j) (o := o) (rid := rid) d
        rw [a]
        exact ⟨b, c, _, d', k, by simp only [result_priv]; exact w⟩ }
variable {key : Key}
theorem desks_joins {m : F.Home} {c : F.Copy C C'} {W V} (D : Desks g key m f c W V) (ru ru') :
    Desks g key { m with runs := ru } (joins X j o rid f) { c with func := joins X j o rid c.func, runs := ru' } W V :=
  { D with
    named := fun y x e => by
      obtain ⟨r, a, B, d, z, σ, u, b, q⟩ := D.named y x e
      obtain ⟨_, b', -⟩ := joins_records (X := X) (j := j) (o := o) (rid := rid) b
      exact ⟨r, a, _, d, z, σ, u, b', q⟩ }

variable (N : ℕ)
theorem fixed_port {α : Type} (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) :
    fixed g (port (F := F) x) = fixed (fun z => g (.inl (.inl z))) x := fixed_via _ _ _ (fun _ => rfl) x
/-- The runs after a start. -/
def noted (m : F.Home) (j : p.Party) : Option (F.Dg × ℕ) → F.Order ⊕ Bytes → F.Home
  | some b, .inl o => { m with runs := update m.runs j (update (m.runs j) (m.salts j) (some (b.1, o))) }
  | _, _ => m
theorem left_start (m : F.Home) (f : (F.setting C C').Func) (j x) (h : m.fixed ∧ m.desk.book.key ≠ none) :
    fixed g (left N X key 0 (.start j x) (m, f)) = (fixed (fun z => g (.inl (.inl z))) (user X.profile (.start j x ()) f)).map fun r =>
      (r.1, noted m j r.1 x, r.2) := by
  simp only [Over.left, serveRuns, turnBy, if_pos h, port, runPorts, via_call, serve_map, serve_call, fixed_map, PMF.map_comp]
  rw [← fixed_port]
  refine congrArg₂ PMF.map (funext fun r => ?_) rfl
  obtain ⟨_ | b, f⟩ := r <;> rcases x with o | z <;> rfl
theorem serve_inner {α : Type} (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) (w) :
    fixed g ((inner x).serve (wireCode N key) w) = (fixed (fun z => g (.inl (.inl z))) x).map (·, w) := by
  induction x with
  | ret a => show PMF.pure _ = (PMF.pure _).map _; rw [PMF.pure_map]
  | draw d k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
end Touch
open Touch

theorem simTouch (law : LawTouch) : SimTouch := by
  intro p F C C' X N g key ε x G hx l r R
  have guard : (r.1.func.known.isSome ∧ r.1.key ≠ none) ↔ l.1.fixed ∧ l.1.desk.book.key ≠ none := by
    rw [R.noted.fixed, R.twin.known, R.desks.copy.2]
  cases x <;> try exact hx.elim
  case read rid =>
    simp only [lateLeft, Over.right, Copy.move, guard]
    split_ifs with h
    · rw [serveWire_eq, serve_map, fixed_map, fixed_map, fixed_map, PMF.map_comp]
      refine Coupled.map ((touch_agree N law G.frame R (R.noted.fixed.1 h.1) h.2 rid l.1 id id r.1.runs (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        fun _ _ => rfl).mono (fun a b ⟨l', r', R', _, e, _, _, ea, eb⟩ => ?_) le_rfl le_rfl)
      have : r.1.runs = r'.1.runs := by rw [R.runs, R'.runs, e]
      rw [ea, eb, this, ← e]
      exact ⟨congrFun R'.rounds.symm rid, R'⟩
    · exact Coupled.pure ⟨rfl, R⟩
  case start j x =>
    obtain ⟨m, f, ρ⟩ := l
    obtain ⟨c, W, V⟩ := r
    by_cases h : m.fixed ∧ m.desk.book.key ≠ none
    · simp only [lateLeft, Over.right, Copy.move, if_pos (guard.2 h), fixed_bind, left_start N m f j x h, serveWire_eq, serve_seq, fixed_map, serve_inner,
        PMF.bind_map]
      rcases x with o | z
      · rw [start_law, start_law, PMF.pure_bind, PMF.pure_bind, takes_twin R.twin, free_twin R.twin]
        split_ifs with t fr
        · simp only [comp, serve_map, fixed_map, PMF.map_comp]
          refine Coupled.map ((touch_agree N law G.frame R (R.noted.fixed.1 h.1) h.2 _ _ (joins X j o _) (joins X j o _) _ (fun _ => rfl) (fun _ => rfl)
            (fun _ _ => rfl) fun _ _ => rfl).mono (fun a b ⟨l', r', R', tr, e, e₁, e₂, ea, eb⟩ => ?_) le_rfl le_rfl)
          have t' : Takes X l'.2.1 j o := by rw [e₁]; exact t
          have fr' : Free X l'.2.1 j o (g (.inl (.inl (.name (.inl o))))) := by rw [e₁]; exact fr
          rw [ea, eb]
          obtain ⟨m', f', ρ'⟩ := l'
          obtain rfl : m' = m := e
          have c₁ : f.count = c.func.count := R.twin.count
          have c₂ : c.runs = m'.runs := R.runs
          have c₃ : c.salts = m'.salts := R.salts
          exact ⟨by simp only [comp, c₁], R'.rounds, R'.salts, by simp only [comp, Touch.noted, c₂, c₃], sound_joins R'.sound tr t' fr',
            sound_joins R'.copy tr ((takes_twin R'.twin).2 t') ((free_twin R'.twin).2 fr'), twin_joins R'.twin, runs_joins R'.sound R'.noted t' fr' h.2,
            { R'.secrets with }, desks_joins R'.desks _ _⟩
        · simp only [comp, serve_pure, fixed_pure, PMF.pure_map, Touch.noted]; refine Coupled.pure ?_
          exact ⟨rfl, R.rounds, R.salts, R.runs, sound_drop R.sound, sound_drop R.copy, twin_drop R.twin, runs_drop R.noted,
            { R.secrets with }, { R.desks with }⟩
        · simp only [comp, serve_pure, fixed_pure, PMF.pure_map, Touch.noted]; refine Coupled.pure ?_
          exact ⟨rfl, R⟩
      · have e (f) : fixed (fun z => g (.inl (.inl z))) (user X.profile (.start j (.inr z) ()) f) = .pure (none, f) := rfl
        rw [e, e, PMF.pure_bind, PMF.pure_bind]
        simp only [comp, serve_pure, fixed_pure, PMF.pure_map, Touch.noted]; refine Coupled.pure ?_
        exact ⟨rfl, R⟩
    · simp only [lateLeft, Over.right, Copy.move, if_neg (mt guard.1 h), Over.left, turnBy, if_neg h]
      exact Coupled.pure ⟨rfl, R⟩

end MoulinTables.Two.Run
