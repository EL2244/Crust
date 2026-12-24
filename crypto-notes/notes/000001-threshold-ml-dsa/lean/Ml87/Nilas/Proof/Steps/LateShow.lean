import Ml87.Nilas.Proof.Steps.LateRel
-- A copy of `Nilas.Proof.Steps.LateShow` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Showing the commitments of runs other than the guessed one -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u ℓ : ℕ} {X X' : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {r r' : Run I.PK P.b} {ρ : Type}

/-- The keys, the corrupt parties, the count of runs and each run's party are the same. -/
def Parties (G G' : State P I) : Prop := G'.keys = G.keys ∧ G'.corrupt = G.corrupt ∧ G'.next = G.next ∧
  ∀ m, (G'.runs m).map (·.p) = (G.runs m).map (·.p)
theorem Parties.refl (G : State P I) : Parties G G := ⟨rfl, rfl, rfl, fun _ => rfl⟩
theorem Parties.trans {G G' G'' : State P I} (h : Parties G G') (h' : Parties G' G'') : Parties G G'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun m => (h'.2.2.2 m).trans (h.2.2.2 m)⟩
theorem Parties.put {G : State P I} (hr : G.runs ℓ = some r) {q : Run I.PK P.b} (e : q.p = r.p) (log) :
    Parties G { G with runs := update G.runs ℓ (some q), log := log } := ⟨rfl, rfl, rfl, fun m => by
  dsimp only
  by_cases c : m = ℓ
  · subst c; rw [update_self, hr, Option.map_some, Option.map_some, e]
  · rw [update_of_ne c]⟩
theorem Parties.run {G G' : State P I} (h : Parties G G') {m q} (e : G'.runs m = some q) : ∃ r, G.runs m = some r ∧ r.p = q.p := by
  have := h.2.2.2 m
  rw [e] at this
  obtain ⟨r, e', p⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨r, e', p⟩
theorem Parties.symm {G G' : State P I} (h : Parties G G') : Parties G' G :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun m => (h.2.2.2 m).symm⟩
theorem Parties.exposed {G G' : State P I} (h : Parties G G') : Exposed G' = Exposed G := by
  have one {G G' : State P I} (h : Parties G G') (m k) (e : Exposed G' m k) : Exposed G m k :=
    let ⟨_, e, p⟩ := e; let ⟨r, e', p'⟩ := h.run e; ⟨r, e', p' ▸ h.2.1 ▸ p⟩
  funext m k; exact propext ⟨one h m k, one h.symm m k⟩
/-- Equal replies, and matching states in which the parties are those of `G`. -/
def Along (g : Table P I) (X : ℕ → ℕ → Prop) (u : ℕ) (a : Rho × Mat) (G : State P I) (y : (ρ × Held P I) × VBox P U)
    (y' : (ρ × Desk P I) × CoreState P) : Prop :=
  y.1.1 = y'.1.1 ∧ y.1.2.1.1 = a ∧ y'.2.1 = a ∧ Match g X u y.1.2 y.2 y'.1.2 y'.2.2 ∧ Parties G y.1.2.2
/-- More digests may be noted, and the flag may change. -/
theorem Match.note (h : Match g X u s c d st) {N} (n : ∀ p ∈ c.noted, p ∈ N) (L : Prop) :
    Match g X u s { c with noted := N, lost := L } d st := by
  have k (m) : Grows m c { c with noted := N, lost := L } d d :=
    ⟨fun _ _ => rfl, fun _ h => h, n, fun _ _ => rfl, fun _ h => h, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  exact ⟨h.keys, h.same, h.good, h.runs, h.below, h.cells, h.used, h.written, h.kept, h.known,
    fun m r r' ne e e' => (h.others m r r' ne e e').grows (k (m + 1)) (by omega), h.fresh, fun r e =>
      let ⟨D, msgs, lv⟩ := h.live r e; ⟨D, msgs, lv.grows (k (u + 1)) (by omega) rfl fun _ => le_rfl⟩⟩
theorem Match.flag (h : Match g X u s c d st) (L : Prop) : Match g X u s { c with lost := L } d st := h.note (fun _ m => m) L

theorem cells_share (d : Desk P I) (q h i op v) : ({ d.put ℓ q with shareCells := update d.shareCells (h, i, op) (some v) } :
    Desk P I).cells = update d.cells (.share h i, op) (some v) := by
  funext ⟨x, n⟩
  by_cases e : (x, n) = (Label.share h i, op)
  · cases e; rw [update_self]; exact update_self ..
  · rw [update_of_ne e]
    cases x with
    | share h' i' => exact update_of_ne (fun c => e (by cases c; rfl)) ..
    | nonce h' i' => rfl
theorem cells_nonce (d : Desk P I) (q h i op v) : ({ d.put ℓ q with nonceCells := update d.nonceCells (h, i, op) (some v) } :
    Desk P I).cells = update d.cells (.nonce h i, op) (some v) := by
  funext ⟨x, n⟩
  by_cases e : (x, n) = (Label.nonce h i, op)
  · cases e; rw [update_self]; exact update_self ..
  · rw [update_of_ne e]
    cases x with
    | nonce h' i' => exact update_of_ne (fun c => e (by cases c; rfl)) ..
    | share h' i' => rfl
/-- What a showing keeps, and what it writes. -/
theorem grows_show {h : Handle P U} (e : h.1.val = ℓ) (v cells) {d' : Desk P I} (p : d'.pads = d.pads)
    (b : d'.body = d.body ∧ d'.bodies = d.bodies) :
    Grows ℓ c ⟨c.used, update c.made h none, v :: c.known, c.noted, cells, c.lost⟩ d d' :=
  ⟨fun _ ne => update_of_ne (fun k => ne (by rw [k]; exact e)) .., fun _ m => .tail _ m, fun _ m => m, fun _ _ => by rw [p],
    fun _ m => by rw [p]; exact m, fun _ _ => ⟨by rw [b.1], fun _ => by rw [b.2]⟩⟩
theorem written_show {x : Label} {n dg pd} (y : Label) (n' dg' pd')
    (e : update c.cells (x, n) (some (dg, pd)) (y, n') = some (dg', pd')) :
    c.cells (y, n') = some (dg', pd') ∨ (⟨y, dg', pd'⟩ : (x : Label) × Dig × x.Pd P.b) ∈ ⟨x, dg, pd⟩ :: c.known := by
  by_cases k : (y, n') = (x, n)
  · cases k; rw [update_self] at e; cases e; exact .inr (.head _)
  · exact .inl ((update_of_ne k ..).symm.trans e)
theorem Holds.skip {m k v} (H : Holds c m k v) {h : Handle P U} (ne : ¬ (h.1.val = m ∧ h.2.val = k)) (w used known noted cells lost) :
    Holds ⟨used, update c.made h w, known, noted, cells, lost⟩ m k v :=
  let ⟨x, e, e'⟩ := H; ⟨x, e, (update_of_ne (fun k => ne (by rw [← k]; exact handle_eq.1 e)) ..).trans e'⟩

theorem other_showShare (h : Match g X u s c d st) (ne : ℓ ≠ u) (hr : s.2.runs ℓ = some r) (hr' : d.g.runs ℓ = some r')
    (ho : r'.opened = none) (hx : ¬ X ℓ 0) (k : Option Opened) (G : Run.Good P { r with opened := k })
    (x : ∀ m, m ≠ ℓ → X' m = X m) (x' : k ≠ none ∨ X' ℓ 0) :
    Tracks (Along g X' u s.1.1 s.2) (fun y => y.2.lost) (left g u (showShareBox P I U ℓ { r with opened := k } s) c)
      (right' g (showShare P I ℓ { r' with opened := k } (image s.1.1.2 r'.s) d) (s.1.1, st)) := by
  have ot := h.others ℓ r r' ne hr hr'
  obtain ⟨⟨hd, e, m⟩, pd⟩ := ot.held ho hx
  obtain ⟨_, hw, w⟩ := h.pair hr
  obtain rfl := Option.some.inj (hr'.symm.trans hw)
  have none' (n e) (c : r'.nonces n = some e) : False := by
    obtain ⟨-, o, c', -⟩ := ot.held' n e c
    rw [ho] at c'; cases c'
  simp only [showShareBox, showShare, left_bind, left_show g u e m, Plan.right_bind, right_sample, PMF.pure_bind,
    PMF.bind_map, comp_def, left_pure, Plan.right_pure, Option.getD_some]
  refine .bind _ fun n _ => .pure ⟨rfl, rfl, rfl, h.put (q := { r with opened := k, op := n, s := r'.s })
    (q' := { r' with opened := k, op := n }) (log := s.2.log) (next := s.2.next)
    (fun _ c => by cases hr.symm.trans c; exact ⟨rfl, le_rfl⟩) ⟨(h.good ℓ r hr).1, le_rfl, G⟩ (h.below ℓ r hr)
    (congrArg (fun z : Run I.PK P.b => { z with opened := k }) w) (by rw [← h.same.2.2.1, ← h.same.2.2.2]; rfl)
    (by rw [cells_share, h.cells]) (grows_show (handle_eq.1 e).1 _ _ rfl ⟨rfl, rfl⟩) (fun _ m => .inl m) written_show
    (fun _ _ _ e => .inl e) (fun y dg pd' m => ?_) (fun _ => le_rfl) x (fun _ => ⟨rfl, rfl, ot.spent, fun _ => ⟨rfl, rfl⟩,
      fun a b => (x'.elim (· a) b).elim, fun n e c => (none' n e c).elim, fun n e c => (none' n e c).elim⟩)
    (fun c => absurd c ne), .put hr (by rfl) _⟩
  rcases List.mem_cons.1 m with m | m
  · cases m; exact .inr (.inl pd)
  · exact .inl m

theorem other_showNonce (h : Match g X u s c d st) (ne : ℓ ≠ u) (hr : s.2.runs ℓ = some r) (hr' : d.g.runs ℓ = some r')
    {k e o} (ho : r'.opened = some o) (he : r'.nonces k = some e) (free : e.bound = none) (hx : ¬ X ℓ (k + 1))
    (y op op' β cnt log) (l : ∀ e, s.2.log.count e ≤ List.count e log) (x : ∀ m, m ≠ ℓ → X' m = X m)
    (x' : β ≠ none ∨ X' ℓ (k + 1)) (x'' : ∀ j, j ≠ k + 1 → (X' ℓ j ↔ X ℓ j)) :
    Tracks (fun y y' => Along g X' u s.1.1 s.2 y y' ∧ ∃ q, y.1.2.2.runs ℓ = some q ∧ q.opened = r.opened ∧ q.made = r.made)
      (fun y => y.2.lost) (left g u (showNonceBox P I U ℓ { r with nonces := update r.nonces k (some ⟨y, op, e.cm, β⟩), count := cnt } k
        ⟨y, op, e.cm, β⟩ (s.1, { s.2 with log := log })) c)
      (right' g (showNonce P I ℓ { r' with nonces := update r'.nonces k (some ⟨e.y, op', e.cm, β⟩), count := cnt } o.kid k
        ⟨e.y, op', e.cm, β⟩ (enc P.b (image s.1.1.2 e.y)) { d with g := { d.g with log := log } }) (s.1.1, st)) := by
  have ot := h.others ℓ r r' ne hr hr'
  obtain ⟨lt, o', ho', f⟩ := ot.held' k e he
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨⟨hd, eh, m⟩, pd⟩ := f free hx
  obtain ⟨_, hw, w⟩ := h.pair hr
  obtain rfl := Option.some.inj (hr'.symm.trans hw)
  have old {j e' z} (c : update r'.nonces k (some z) j = some e') (ne : j ≠ k) : r'.nonces j = some e' :=
    (update_of_ne ne ..).symm.trans c
  simp only [showNonceBox, showNonce, left_bind, left_show g u eh m, Plan.right_bind, right_sample, PMF.pure_bind,
    PMF.bind_map, comp_def, left_pure, Plan.right_pure, Option.getD_some, update_idem]
  refine .bind _ fun n _ => .pure ⟨⟨rfl, rfl, rfl, h.put
    (q := { r with nonces := update r.nonces k (some ⟨e.y, n, e.cm, β⟩), count := cnt })
    (q' := { r' with nonces := update r'.nonces k (some ⟨e.y, n, e.cm, β⟩), count := cnt }) (log := log) (next := s.2.next)
    (fun _ c => by cases hr.symm.trans c; exact ⟨rfl, le_rfl⟩) ⟨(h.good ℓ r hr).1, le_rfl, (h.good ℓ r hr).2⟩ (h.below ℓ r hr)
    ?_ (by rw [← h.same.2.2.1]; rfl) (by rw [cells_nonce]; exact congrArg (update · _ _) h.cells)
    (grows_show (handle_eq.1 eh).1 _ _ rfl ⟨rfl, rfl⟩) (fun _ m => .inl m) written_show
    (fun _ _ _ e => .inl e) (fun y dg pd' m => ?_) l x (fun _ => ⟨rfl, rfl, ot.spent,
      fun a => ot.shown (.inl (by rw [ho]; exact Option.some_ne_none _)), fun a => (by cases ho.symm.trans a),
      fun j e' c b => ?_, fun j e' c => ?_⟩) (fun c => absurd c ne), .put hr (by rfl) _⟩, _, update_self .., rfl, rfl⟩
  · simp only [wipe, wipe_update]
    exact congrArg (fun z : Run I.PK P.b => { z with nonces := update z.nonces k (some ⟨0, 0, e.cm, β⟩), count := cnt }) w
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact .inr (.inl pd)
    · exact .inl m
  · by_cases nj : j = k
    · subst nj; obtain rfl := put_some c; exact update_self ..
    · exact (update_of_ne nj ..).trans (ot.shown' j e' (old c nj) (b.imp_right (x'' _ (by omega)).1))
  · by_cases nj : j = k
    · subst nj; obtain rfl := put_some c
      exact ⟨lt, o, ho, fun a b => (x'.elim (· a) b).elim⟩
    · obtain ⟨lt', o', ho', f'⟩ := ot.held' j e' (old c nj)
      exact ⟨lt', o', ho', fun a b => let z := f' a fun v => b ((x'' _ (by omega)).2 v)
        ⟨z.1.skip (fun v => nj (by have := (handle_eq.1 eh).2; omega)) .., z.2⟩⟩
end Nilas.Steps
