import Graupel.Moves.Quantum.Proof.WalkPointRel
/-! # Changes of state that keep the relation, and the calls that read no capsule -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Common Common.Hop Adaptive.Tables
open Function hiding eval
open Adaptive.Tables.Box (Distinct)
open Graupel.Reshare.Moves.Rare (Sealed Paired more marks aim)
variable {E : Evaluator} {L : Line} {kem : Kem} {n : L.Place → ℕ} (F : Prims E L kem.CT) {σ : Seeded kem} {z : (box L σ n).Coins}
  {back : Bool} {ρ ρ' : Room L} {s s' : St kem n} {b : Seat L} {ek : Seat L → kem.EK}

/-- The state with more events. -/
def grow (s : St kem n) (g : List (Event L kem.CT)) : St kem n := ({ s.1 with v := more s.1.v g }, g.map .event ++ s.2)
theorem grow_grow (g g') : grow (grow s g) g' = grow s (g' ++ g) := by simp only [grow, Rare.more_more, List.map_append, List.append_assoc]
theorem toward_more {v : Vault L kem} {g} (w : ∀ c k a d u, .wrapped c k a d u ∉ g) (d) : (more v g).toward d = v.toward d := by
  simp only [Vault.toward, more, List.countP_append]
  rw [List.countP_eq_zero.2 fun e m => ?_, zero_add]
  cases e <;> first | exact Bool.false_ne_true | exact absurd m (w _ _ _ _ _)
namespace Tied
variable (a : Tied σ z back ρ s s')
include a
theorem extend {g g' N} (e : g'.filterMap dim = g.filterMap dim) (f : Formed (g.map .event)) (f' : Formed (g'.map .event))
    (w : ∀ c k a d u, .wrapped c k a d u ∉ g)
    (cl : ∀ h k (x : Twin kem), .used h k x.input true ∈ g → back → ∃ y ∈ s.1.used, h = nameOf σ z y ∧ k = (start z).key y.1 ∧ (y.1, x) ∈ N)
    (sub : s'.1.noted ⊆ N) (nt : ∀ e x, (e, x) ∈ N → (e, x) ∈ s'.1.noted ∨ back ∧ sentIn x.input = some ((shown σ z).2 e) ∧
      ∃ y ∈ s.1.used, y.1 = e ∧ .used (nameOf σ z y) ((start z).key e) x.input true ∈ g)
    (bl : ∀ h k (x : Twin kem), .used h k x.input true ∉ g') : Tied σ z back ρ (grow s g) (grow ({ s'.1 with noted := N }, s'.2) g') :=
  { a with
    like := a.like.more e
    view := by simp only [grow, view_append, view_events, e, a.view]
    formed := f.append a.formed
    formed' := f'.append a.formed'
    log := fun y m => List.mem_append.2 ((List.mem_append.1 m).imp (List.mem_map_of_mem ·) (a.log y))
    cap := fun d => (toward_more w d).symm ▸ a.cap d
    slots := fun y m => let ⟨p, q, r, t⟩ := a.slots y m; ⟨(toward_more w _).symm ▸ p, q, r, List.mem_append_right _ t⟩
    wraps := fun c k i j m => a.wraps c k i j ((List.mem_append.1 m).resolve_left (w _ _ _ _ _))
    claims := fun h k x m o => (List.mem_append.1 m).elim (cl h k x · o) fun m =>
      let ⟨y, p, q, r, t⟩ := a.claims h k x m o; ⟨y, p, q, r, sub t⟩
    noted := fun e x m => (nt e x m).elim (fun m => let ⟨p, q, y, r, t, u⟩ := a.noted e x m; ⟨p, q, y, r, t, List.mem_append_right _ u⟩)
      fun ⟨p, q, y, r, t, u⟩ => ⟨p, q, y, r, t, List.mem_append_left _ u⟩
    blind := fun h k x m => (List.mem_append.1 m).elim (bl h k x) (a.blind h k x)
    aimed := fun i r me tid d m => List.mem_append_right _ (a.aimed i r me tid d (by simpa [grow] using m)) }
/-- The same events on both sides, with no claim on capsules. -/
theorem same {g} (f : Formed (g.map .event)) (w : ∀ c k a d u, .wrapped c k a d u ∉ g) (bl : ∀ h k (x : Twin kem), .used h k x.input true ∉ g) :
    Tied σ z back ρ (grow s g) (grow s' g) := a.extend rfl f f w (fun h k x m => absurd m (bl h k x)) (List.Subset.refl _) (fun _ _ => .inl) bl
theorem mark {m} (f : Formed m) (o : ∀ i r me tid d, .aimed i r me me tid d ∈ m → .odd ∈ m) : Tied σ z back ρ (s.1, m ++ s.2) (s'.1, m ++ s'.2) :=
  { a with
    view := by simp only [view_append, a.view]
    formed := f.append a.formed
    formed' := f.append a.formed'
    log := fun y i => List.mem_append_right _ (a.log y i)
    aimed := fun i r me tid d j => List.mem_append.2 ((List.mem_append.1 j).imp (o i r me tid d) (a.aimed i r me tid d)) }
theorem swap {w w' : Vault L kem} (like : Like w w') (e : w.log = s.1.v.log ∧ w.fallen = s.1.v.fallen ∧ w.keys = s.1.v.keys) (e' : w'.log = s'.1.v.log)
    (dk : ∀ a, (w.ring a).dk = (σ.gen (z.1 a)).2 ∧ (w.start a).dk = (σ.gen (z.1 a)).2 ∧ (w.start a).sent = fun _ _ => none)
    (links : ∀ a r k h, w.link a r k = some h → ¬ Sealed h)
    (sent : ∀ a r k c key key', (w.ring a).sent r k = some (c, key) → (w'.ring a).sent r k = some (c, key') →
      w.dest a r k = none ∧ key' = key ∨ ∃ y ∈ s.1.used, w.dest a r k = some y.1.1 ∧ nameOf σ z y = .capsule c a y.1.1 ∧ key = (start z).key y.1) :
    Tied σ z back ρ ({ s.1 with v := w }, s.2) ({ s'.1 with v := w' }, s'.2) :=
  have t (d) : w.toward d = s.1.v.toward d := by simp only [Vault.toward, e.1]
  { a with
    like, dk, links, sent
    keys := e.2.2.trans a.keys
    log := e.1 ▸ a.log
    fallen := e.2.1 ▸ a.fallen
    cap := fun d => (t d).symm ▸ a.cap d
    slots := fun y m => by simpa only [t, Vault.Hidden, e.1, e.2.1, Shell.sender] using a.slots y m
    wraps := e.1 ▸ a.wraps
    claims := e.1 ▸ a.claims
    noted := e.1 ▸ a.noted
    blind := e' ▸ a.blind }
theorem room (c : ρ.C ⊆ ρ'.C) (k : ∀ d, ρ'.cap d ≤ ρ.cap d) : Tied σ z back ρ' s s' :=
  { a with fallen := fun i m => c (a.fallen i m), cap := fun d => (Nat.add_le_add_left (k d) _).trans (a.cap d) }
theorem warn (x : Door L kem) : Tied σ z back ρ (s.1, warned s.2 s.1.v x ++ s.2) (s'.1, warned s'.2 s'.1.v x ++ s'.2) := by
  rw [a.like.warned a.view]
  refine a.mark (fun e m h k y u => ?_) fun i r me tid d m => ?_
  · obtain ⟨_, _, _, -, rfl | ⟨_, _, _, _, _, _, -, rfl⟩⟩ := Rare.mem_warned m <;> exact (u.elim id nofun).elim
  · obtain ⟨_, _, _, rfl, u | ⟨_, _, _, _, _, _, rfl, u⟩⟩ := Rare.mem_warned m <;> cases u
    simp [warned, Odd]
theorem note {v w v' w' : Vault L kem} (l : Like v v') (l' : Like w w') (x : Door L kem) (y) :
    Tied σ z back ρ (s.1, Moves.noted F v w x y ++ s.2) (s'.1, Moves.noted F v' w' x y ++ s'.2) := by
  rw [l.noted l']
  refine a.mark (fun e m h k y u => ?_) fun i r me tid d m => ?_
  · rcases Rare.mem_noted F m with ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, _, _, _, -, _, rfl⟩ | ⟨p, -, q⟩
    · exact (u.elim id nofun).elim
    · obtain ⟨rfl, -, rfl⟩ := u.resolve_right nofun; exact .rfl
    · cases e <;> first | exact absurd rfl (q _) | exact p.elim | exact (u.elim id nofun).elim
  · rcases Rare.mem_noted F m with ⟨_, _, -, u⟩ | ⟨_, _, _, _, _, _, _, -, _, u⟩ | ⟨p, -⟩ <;> first | exact p.elim | cases u
variable {u : Under kem.CT} {k : Key} {x : PrfIn kem.CT}
theorem label_plain (o : Kept u) {h} (e : s.1.v.label b u = some h) : ¬ Sealed h := by
  rcases u with _ | _ | _ | _ | _ <;> first | exact o.elim | exact a.links _ _ _ _ e | (cases e; try split) <;> exact id
theorem aim_plain (o : Kept u) (p : ¬ Paired x) : ∀ h ∈ aim s.1.v b u k x, ¬ Sealed h := fun h e => by
  rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
  · exact a.label_plain o (Option.filter_eq_some_iff.1 e).1
  · obtain ⟨-, y, t, j⟩ := Rare.shown_spec e; exact fun q => paired_tag t p ((a.plain_name j).1 q)
theorem read (o : Kept u) (p : ¬ Paired x) : Tied σ z back ρ (grow s (marks s.1.v b u k x)) (grow s' (marks s.1.v b u k x)) := by
  refine a.same (fun e m h k' y i => ?_) (fun _ _ _ _ _ m => Rare.quiet_marks _ m) fun h k' w m => ?_
  · obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
    rcases Rare.mem_marks m' with ⟨rfl, -⟩ | ⟨h', j, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact (i.elim id nofun).elim
    all_goals obtain ⟨rfl, -, rfl⟩ := Rare.uses_used i; exact iff_of_false (a.label_plain o j) p
  · rcases Rare.mem_marks m with ⟨m, -⟩ | ⟨h', j, ⟨m, -⟩ | ⟨m, -⟩⟩ <;> cases m
    exact p trivial
end Tied
variable (G : (w : Spot L kem.CT ⊕ Pt kem) → Both L kem w) {u : Under kem.CT} {k : Key} {x : PrfIn kem.CT}
theorem needs_kept {pub} (o : Kept u) (t : Shell kem n) (last) : needs (σ := σ) pub back b ek (.prf u k x) (t, last) =
    (fun r => (r.1, { t with v := r.2 }, x)) <$> supply (shelled pub t) b ek (.prf u k x) t.v := by
  cases u <;> first | exact o.elim | rfl
variable (a : Tied σ z back ρ s s')
include a
/-- The value of a read at a place that holds no secret of a capsule. -/
theorem Tied.need (o : Kept u) (p : ¬ Paired x) (last) : ∃ r,
    eval (pull G) (supply (left z back s.1) b ek (.prf u k x) s.1.v) = (r, (grow s (marks s.1.v b u k x)).1.v) ∧
    eval (ans σ G z) (needs (shown σ z) back b ek (.prf u k x) (s'.1, last)) = (r, (grow s' (marks s.1.v b u k x)).1, x) := by
  refine ⟨_, by rw [supply_eq _ _ _ _ _ _ (unlogged_coined _ _ _ _ _), eval_map]; rfl, ?_⟩
  rw [needs_kept o, supply_eq _ _ _ _ _ _ (unlogged_shelled _ _), eval_map, eval_map, a.like.aim o p, a.like.marks o,
    a.named_value G p (a.aim_plain o p)]; rfl
theorem Tied.only {α} {p : Prog (Need L kem.CT) Need.Ans α} (o : Only p) (last) : ∃ r g last',
    eval (pull G) (p.serve (supply (left z back s.1) b ek) s.1.v) = (r, (grow s g).1.v) ∧
    eval (ans σ G z) (p.serve (needs (shown σ z) back b ek) (s'.1, last)) = (r, (grow s' g).1, last') ∧ Tied σ z back ρ (grow s g) (grow s' g) := by
  induction p generalizing s s' last with
  | ret r => exact ⟨r, [], last, rfl, rfl, a⟩
  | draw => exact o.elim
  | ask y f ih =>
    obtain ⟨u, k, x, rfl, i, j⟩ : ∃ u k x, y = .prf u k x ∧ Kept u ∧ ¬ Paired x := by
      rcases y with ⟨u, k, x⟩ | _ | _ <;> try exact o.1.elim
      exact ⟨_, _, _, rfl, by cases u <;> first | trivial | exact o.1, fun q => by cases x <;> first | exact q | (cases u <;> exact o.1)⟩
    obtain ⟨r, e, e'⟩ := a.need G (b := b) (ek := ek) (k := k) i j last
    obtain ⟨r', g, last', c, c', t⟩ := ih r (a.read i j) (o.2 r) x
    rw [grow_grow] at c c' t; rw [grow_grow] at t
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, eval_bind, eval_bind, e, e']
    exact ⟨r', _, last', c, c', t⟩
end Graupel.Reshare.Moves.Steady.Walk
