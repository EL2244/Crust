import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # The log of the adaptive game gives each party's request and bodies -/
noncomputable section
namespace Graupel.Adaptive.Strong.Mirroring
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.LastMessage (Stays)
open Graupel.Mirror (Made lists stays_then stays_over stays_hash stays_digest stays_grown step_made step_did put_run store_ready
  input_start input_bodies)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type}

/-! ## One step of a party -/
variable (F) in
/-- The digests of a view and of the bodies under it were hashed. -/
structure Hashed (s : State E) (x : Input) (y : Output × State E) (l : List (HashInput E)) : Prop where
  ready : ∀ rid t v b kept, y.2.batch rid = some (.ready t v b kept) → (∃ kept', s.batch rid = some (.ready t v b kept')) ∨
    v = F.hash (.bodies rid b) ∧ .bodies rid b ∈ l
  signed : ∀ d u w, y.1 = .openers d u w → ∃ S rid I msg t v b kept μ, x = .sign S rid I msg ∧
    s.batch rid = some (.ready t v b kept) ∧ d = F.hash (.request v I μ) ∧ .request v I μ ∈ l
theorem step_hashed (ora : (z : Oracle) → z.Ans) (s : State E) (r : ℕ) (x : Input) (l : List (HashInput E)) :
    Stays (Graupel.Mirror.answers F ora) lists (Hashed F s x) (step s r x) l := by
  have put {o u l} (c : ∀ d a b, o ≠ .openers d a b) : Hashed F s x (o, s.put r u) l :=
    ⟨fun _ _ _ _ _ e => .inl ⟨_, e⟩, fun _ _ _ e => (c _ _ _ e).elim⟩
  have store {o u rid w l} (c : ∀ d a b, o ≠ .openers d a b) (n : ∀ t v b k, w ≠ .ready t v b k) :
      Hashed F s x (o, (s.put r u).store rid w) l :=
    ⟨fun _ _ _ _ _ e => .inl ⟨_, (store_ready (s := s.put r u) e).resolve_right fun z => n _ _ _ _ z.2⟩, fun _ _ _ e => (c _ _ _ e).elim⟩
  have refuse {l} : Hashed F s x (.refused, s) l := ⟨fun _ _ _ _ _ e => .inl ⟨_, e⟩, nofun⟩
  unfold step
  dsimp only
  split
  case h_1 =>
    split_ifs
    exacts [stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => put nofun, refuse]
  case h_2 => split_ifs <;> exact put nofun
  case h_3 =>
    split_ifs
    swap; · exact put nofun
    refine stays_then fun y _ _ => ?_
    cases y
    · exact put nofun
    refine stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => ?_
    split_ifs
    exacts [stays_then fun _ _ _ => store nofun nofun, put nofun]
  case h_4 =>
    split
    · split_ifs
      swap; · exact store nofun nofun
      refine stays_hash ⟨fun _ _ _ _ _ z => ?_, nofun⟩
      obtain q | ⟨rfl, q⟩ := store_ready (s := s.put r _) z
      · exact .inl ⟨_, q⟩
      · cases q; exact .inr ⟨rfl, List.mem_cons_self⟩
    · exact refuse
  case h_5 =>
    split
    · next e' =>
      split_ifs
      swap; · exact refuse
      refine stays_digest (stays_hash (stays_then fun y l' sub => ⟨fun _ _ _ _ _ z => .inl ?_, fun _ _ _ z => ?_⟩))
      · obtain q | ⟨rfl, q⟩ := store_ready (s := s.put r _) z
        · exact ⟨_, q⟩
        · cases q; exact ⟨_, e'⟩
      · cases z; exact ⟨_, _, _, _, _, _, _, _, _, rfl, e', rfl, sub List.mem_cons_self⟩
    · exact refuse
  case h_6 =>
    split_ifs
    rotate_left
    · exact store nofun nofun
    · exact refuse
    refine stays_then fun _ _ _ => ?_
    split_ifs
    exacts [store nofun nofun, stays_then fun _ _ _ => stays_over fun _ _ _ => put nofun]
  case h_7 =>
    split_ifs
    exacts [stays_then fun _ _ _ => stays_over fun _ _ _ => put nofun, store nofun nofun, refuse]
  case h_8 => exact refuse
theorem stays_listing (g : (z : Query) → z.Ans) (keys) {P : α → List (HashInput E) → Prop} {p : Code E α} : ∀ {l},
    Stays (Graupel.Mirror.answers F fun z => g (.inl z)) lists P p l → ∀ r ∈ (fixed g (p.serve (Falls.listing F keys) l)).support, P r.1 r.2 := by
  induction p with
  | ret a => intro l h r m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro l h r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) r m
  | ask x k ih => intro l h r m; cases x; exacts [ih _ (h _ rfl) r m, ih _ (h _ rfl) r m, ih _ (h _ trivial) r m]

/-! ## The log -/
abbrev Ev (F : Primitives E) (T N : ℕ) := Event (scheme F T N)
def commitAt (c : Party) (rid : Digest) : Ev F T N → Option ℕ
  | .step c' run _ (.commitments rid' _) _ => if c' = c ∧ rid' = rid then some run else none
  | _ => none
def doneAt (c : Party) (run : ℕ) : Ev F T N → Option Bodies
  | .step c' run' (.inr (.bodies x)) .done _ => if c' = c ∧ run' = run then some x else none
  | _ => none
def runOf (w : Log (scheme F T N)) (c : Party) (rid : Digest) : Option ℕ := w.events.findSome? (commitAt c rid)
theorem bodiesOf_eq (w : Log (scheme F T N)) (c rid) :
    bodiesOf F T N w c rid = (runOf w c rid).bind fun run => w.events.findSome? (doneAt c run) := rfl
theorem commitAt_some {c rid ρ} {e : Ev F T N} (h : commitAt c rid e = some ρ) :
    ∃ x y n, e = .step c ρ x (Output.commitments rid y) n := by
  unfold commitAt at h; split at h
  · split_ifs at h with u; cases h; obtain ⟨rfl, rfl⟩ := u; exact ⟨_, _, _, rfl⟩
  · cases h
theorem doneAt_some {c ρ b} {e : Ev F T N} (h : doneAt c ρ e = some b) : ∃ x n, e = .step c ρ x Output.done n := by
  unfold doneAt at h; split at h
  · split_ifs at h with u; obtain ⟨rfl, rfl⟩ := u; exact ⟨_, _, rfl⟩
  · cases h
theorem requestOf_eq {w : Log (scheme F T N)} (once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t') {c run r rid I o n}
    (ev : Event.step (S := scheme F T N) c run (.inl (.sign r)) o n ∈ w.events) (aux : r.aux = .inr (rid, I)) :
    requestOf F T N w c run = some (r, rid) := by
  cases h : requestOf F T N w c run with
  | none =>
    have := List.findSome?_eq_none_iff.1 h _ ev
    simp [aux] at this
  | some q =>
    obtain ⟨e, m, u⟩ := List.exists_of_findSome?_eq_some h
    split at u
    swap; · cases u
    split_ifs at u with v
    obtain ⟨rfl, rfl⟩ := v
    cases once _ _ _ _ ⟨_, _, m⟩ ⟨_, _, ev⟩
    rw [aux] at u; exact u.symm
theorem input_aux {p} {x : Command types ⊕ Input} {S rid I msg} (e : input p x = some (.sign S rid I msg)) :
    ∃ q : Request types, x = .inl (.sign q) ∧ q.aux = .inr (rid, I) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.sign.inr => simp only [input] at e; split_ifs at e; cases e; exact ⟨_, rfl, rfl⟩
  case inr => cases x <;> cases e
  all_goals cases e
/-- What the log w and the list l of hashed inputs show of the states st. -/
structure Shows (w : Log (scheme F T N)) (st : Party → State E) (l : List (HashInput E)) : Prop where
  started : ∀ i r, (st i).run r ≠ .idle → ∃ t, w.Started i r t
  commit : ∀ i r x rid y n, Event.step (S := scheme F T N) i r x (Output.commitments rid y) n ∈ w.events →
    ((st i).run r = .bound rid ∨ (st i).run r = .idle) ∧ (∃ t, w.Started i r t) ∧ (st i).batch rid ≠ none
  done : ∀ i r x n, Event.step (S := scheme F T N) i r x Output.done n ∈ w.events → (st i).run r = .idle ∧ ∃ t, w.Started i r t
  bound : ∀ i r rid, (st i).run r = .bound rid → runOf w i rid = some r
  ready : ∀ i rid t v b kept, (st i).batch rid = some (.ready t v b kept) → bodiesOf F T N w i rid = some b ∧
    v = F.hash (.bodies rid b) ∧ .bodies rid b ∈ l
  signed : ∀ i r x d u v n, Event.step (S := scheme F T N) i r x (Output.openers d u v) n ∈ w.events → ∃ (q : Request types), ∃ rid I b μ,
    x = .inl (.sign q) ∧ q.aux = .inr (rid, I) ∧ bodiesOf F T N w i rid = some b ∧ d = F.hash (.request (F.hash (.bodies rid b)) I μ) ∧
    .bodies rid b ∈ l ∧ .request (F.hash (.bodies rid b)) I μ ∈ l
variable {w : Log (scheme F T N)} {st : Party → State E} {l : List (HashInput E)}
theorem Shows.after (h : Shows w st l) {ora} {i : Party} {r x x' l'} {y : Output × State E} {st' : Party → State E} (me : st' i = y.2)
    (off : ∀ j, j ≠ i → st' j = st j) (sub : l ⊆ l') (ok : x.isLeft → ∀ t, ¬ w.Started i r t)
    (e : input (st i).secrets x = some x' ∨ y = (.refused, st i)) (keep : ∀ r', r' ≠ r → y.2.run r' = (st i).run r')
    (d : Made F ora (st i) r x' y l') (d' : Hashed F (st i) x' y l') : Shows (w.add (.step i r x y.1 (notes y.1))) st' l' := by
  let w' := w.add (.step i r x y.1 (notes y.1))
  have run (j r') : (st' j).run r' = (st j).run r' ∨ j = i ∧ r' = r ∧ (st' j).run r' = y.2.run r := by
    by_cases z : j = i
    · subst z; rw [me]
      by_cases z' : r' = r
      exacts [.inr ⟨rfl, z', by rw [z']⟩, .inl (keep _ z')]
    · exact .inl (by rw [off j z])
  have grow {j r'} (u : ∃ t, w.Started j r' t) : ∃ t, w'.Started j r' t :=
    let ⟨t, o, n, m⟩ := u; ⟨t, o, n, List.mem_cons_of_mem _ m⟩
  have rest (u : (st i).run r = .idle) (v : ∃ t, w.Started i r t) : y = (.refused, st i) := by
    obtain z | z := d.idle u
    · exact z
    obtain e | e := e
    · obtain ⟨t, rfl⟩ := input_start e z
      obtain ⟨t', v⟩ := v
      exact (ok rfl t' v).elim
    · exact e
  have batch (j rid) (u : (st j).batch rid ≠ none) : (st' j).batch rid ≠ none := by
    by_cases z : j = i
    · subst z; rw [me]; exact d.batch _ u
    · rwa [off j z]
  have runs (j rid ρ) (u : runOf w j rid = some ρ) : runOf w' j rid = some ρ := by
    obtain ⟨q, m, v⟩ := List.exists_of_findSome?_eq_some u
    obtain ⟨_, _, _, rfl⟩ := commitAt_some v
    cases k : commitAt (F := F) (T := T) (N := N) j rid (.step i r x y.1 (notes y.1)) with
    | none => exact (List.findSome?_cons ..).trans (by rw [k]; exact u)
    | some ρ' =>
      obtain ⟨_, _, _, z⟩ := commitAt_some k
      obtain ⟨rfl, -, -, out, -⟩ := Event.step.inj z
      exact ((h.commit _ _ _ _ _ _ m).2.2 (d.commit _ _ out).1).elim
  have stable (j rid b) (u : bodiesOf F T N w j rid = some b) : bodiesOf F T N w' j rid = some b := by
    rw [bodiesOf_eq] at u ⊢
    obtain ⟨ρ, a, u⟩ := Option.bind_eq_some_iff.1 u
    rw [runs j rid ρ a]
    obtain ⟨q, m, v⟩ := List.exists_of_findSome?_eq_some u
    obtain ⟨_, _, rfl⟩ := doneAt_some v
    cases k : doneAt (F := F) (T := T) (N := N) j ρ (.step i r x y.1 (notes y.1)) with
    | none => exact (List.findSome?_cons ..).trans (by rw [k]; exact u)
    | some b' =>
      obtain ⟨_, _, z⟩ := doneAt_some k
      obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj z
      obtain ⟨_, w, -⟩ := d.done out
      cases (h.done _ _ _ _ m).1.symm.trans w
  have begun (u : (st i).run r ≠ .idle) : ∃ t, w'.Started i r t := grow (h.started _ _ u)
  have old {j rid t v b kept} (q : (st j).batch rid = some (.ready t v b kept)) : bodiesOf F T N w' j rid = some b ∧
      v = F.hash (.bodies rid b) ∧ .bodies rid b ∈ l' := let ⟨a, c, k⟩ := h.ready _ _ _ _ _ _ q; ⟨stable _ _ _ a, c, sub k⟩
  refine ⟨fun j r' u => ?_, fun j r' x₀ rid z n m => ?_, fun j r' x₀ n m => ?_, fun j r' rid u => ?_, fun j rid t v b kept u => ?_,
    fun j r' x₀ d₀ u v n m => ?_⟩
  · obtain z | ⟨rfl, rfl, z⟩ := run j r'
    · exact grow (h.started _ _ (z ▸ u))
    by_cases c : (st j).run r' = .idle
    swap; · exact begun c
    obtain q | q := d.idle c
    · rw [q] at z; exact (u (z.trans c)).elim
    obtain e | e := e
    · obtain ⟨t, rfl⟩ := input_start e q
      exact ⟨t, _, _, List.mem_cons_self⟩
    · rw [e] at z; exact (u (z.trans c)).elim
  · rcases List.mem_cons.1 m with q | q
    · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj q
      obtain ⟨-, early, a, b⟩ := d.commit _ _ out.symm
      exact ⟨.inl (me ▸ a), begun fun c => by rw [c] at early; exact early, me ▸ b⟩
    · obtain ⟨a, b, k⟩ := h.commit _ _ _ _ _ _ q
      refine ⟨?_, grow b, batch _ _ k⟩
      obtain c | ⟨rfl, rfl, c⟩ := run j r'
      · exact c ▸ a
      rw [c]
      rcases a with a | a
      exacts [d.stay _ a, .inr (by rw [rest a b]; exact a)]
  · rcases List.mem_cons.1 m with q | q
    · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj q
      obtain ⟨_, a, b⟩ := d.done out.symm
      exact ⟨me ▸ b, begun (a.trans_ne nofun)⟩
    · obtain ⟨a, b⟩ := h.done _ _ _ _ q
      refine ⟨?_, grow b⟩
      obtain c | ⟨rfl, rfl, c⟩ := run j r'
      · exact c.trans a
      · exact c.trans (by rw [rest a b]; exact a)
  · obtain c | ⟨rfl, rfl, c⟩ := run j r'
    · exact runs _ _ _ (h.bound _ _ _ (c.symm.trans u))
    obtain q | ⟨z, q⟩ := d.bound _ (c.symm.trans u)
    · exact runs _ _ _ (h.bound _ _ _ q)
    · exact (List.findSome?_cons ..).trans (by rw [q]; simp [commitAt])
  · by_cases z : j = i
    swap; · exact old (off j z ▸ u)
    subst z
    obtain ⟨_, q⟩ | q' := d'.ready _ _ _ _ _ (me ▸ u)
    · exact old q
    obtain ⟨_, q⟩ | ⟨out, q, rfl⟩ := d.ready _ _ _ _ _ (me ▸ u)
    · exact old q
    refine ⟨?_, q'⟩
    rw [bodiesOf_eq, runs _ _ _ (h.bound _ _ _ q)]
    exact (List.findSome?_cons ..).trans (by
      rw [out, input_bodies (e.resolve_right fun z => by rw [z] at out; cases out)]; simp [doneAt])
  · rcases List.mem_cons.1 m with q | q
    · obtain ⟨rfl, rfl, rfl, out, -⟩ := Event.step.inj q
      obtain ⟨_, rid, I, _, _, _, b, _, μ, rfl, k, rfl, c⟩ := d'.signed _ _ _ out.symm
      obtain ⟨p, a1, a2⟩ := input_aux (e.resolve_right fun z => by rw [z] at out; cases out)
      obtain ⟨a3, rfl, a4⟩ := old k
      exact ⟨p, rid, I, b, μ, a1, a2, a3, rfl, a4, c⟩
    · obtain ⟨p, rid, I, b, μ, a1, a2, a3, a4, a5, a6⟩ := h.signed _ _ _ _ _ _ _ q
      exact ⟨p, rid, I, b, μ, a1, a2, stable _ _ _ a3, a4, sub a5, sub a6⟩
theorem Shows.fall (h : Shows w st l) (i : Party) : Shows (w.add (.corrupt i)) st l := by
  have back {j r x o n} (m : Event.step (S := scheme F T N) j r x o n ∈ (w.add (.corrupt i)).events) : .step j r x o n ∈ w.events :=
    (List.mem_cons.1 m).resolve_left nofun
  have grow {j r} (u : ∃ t, w.Started j r t) : ∃ t, (w.add (.corrupt i)).Started j r t :=
    let ⟨t, o, n, m⟩ := u; ⟨t, o, n, List.mem_cons_of_mem _ m⟩
  exact ⟨fun j r u => grow (h.started j r u), fun _ _ _ _ _ _ m => (h.commit _ _ _ _ _ _ (back m)).imp_right (.imp_left grow),
    fun _ _ _ _ m => (h.done _ _ _ _ (back m)).imp_right grow, h.bound, h.ready, fun _ _ _ _ _ _ _ m => h.signed _ _ _ _ _ _ _ (back m)⟩
/-- The invariant on the state of the real game. -/
def Kept (s : Mirror.Real F T N) : Prop := Shows s.g.log (fun i => (s.g.state i).1) s.hashed
theorem Kept.move {s : Mirror.Real F T N} (h : Kept s) (g : (z : Query) → z.Ans) (x : Move (scheme F T N)) :
    ∀ r ∈ (fixed g (Mirror.host F T N x s)).support, Kept r.2 := by
  intro r m₀
  obtain ⟨y, m, e₀⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (fixed_map ..)).mp m₀)
  clear m₀; subst e₀
  show Shows y.2.1.log (fun i => (y.2.1.state i).1) y.2.2
  cases x with
  | oracle z => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | corrupt i =>
    simp only [Falls.hosting, Model.answer] at m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    dsimp only; split_ifs
    exacts [h.fall i, h]
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [Falls.hosting] at m
    split_ifs at m with ok
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
    obtain ⟨y, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (y ∈ PMF.support ·) (fixed_map ..)).mp m)
    have self (v) : (update s.g.state i v i).1 = v.1 := by rw [update_self]
    have off (v) (j) (z : j ≠ i) : (update s.g.state i v j).1 = (s.g.state j).1 := by rw [update_of_ne z]
    cases e : input (s.g.state i).1.secrets x with
    | none =>
      rw [e] at u
      obtain rfl := (PMF.mem_support_pure_iff ..).1 u
      exact Shows.after h (ora := fun z => g (.inl z)) (x' := .values fun _ => none) (y := (.refused, (s.g.state i).1)) (self _) (off _)
        (List.Subset.refl _) ok.2.2 (.inr rfl) (fun _ _ => rfl) .refuse ⟨fun _ _ _ _ _ e => .inl ⟨_, e⟩, nofun⟩
    | some x' =>
      rw [e] at u
      obtain ⟨z, u', rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (y ∈ PMF.support ·) (fixed_map ..)).mp u)
      exact Shows.after h (y := z.1) (self _) (off _) (stays_listing g _ (stays_grown _ _ _ (List.Subset.refl _)) z u') ok.2.2 (.inl e)
        (stays_listing g _ (step_did ..) z u').others (stays_listing g _ (step_made ..) z u') (stays_listing g _ (step_hashed ..) z u')
end Graupel.Adaptive.Strong.Mirroring
