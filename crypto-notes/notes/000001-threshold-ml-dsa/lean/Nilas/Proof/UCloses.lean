import Nilas.Proof.UFrame
import Nilas.Proof.Steps.LateBase
import ShortLived.Proof.ManyEmbed
/-! # Step F: with all runs of the group ideal, the layer's verdict is a win in `ShortLived.Many` or a clash -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {α β : Type}

/-! ## The layer's code at a fixed table -/
/-- The points that the layer's code sees at the table `γ`: `H` through the points set so far. -/
def tab (γ : (z : All P I) → All.Ans P I z) (t : Signers P) : Table P I
  | .inl (.h y) => (t.2.table y).getD (γ (.inr y))
  | .inl (.list L) => γ (.inl (.inl (.list L)))
  | .inl (.share h i op) => γ (.inl (.inl (.share h i op)))
  | .inl (.key h S ds salt terms) => γ (.inl (.inl (.key h S ds salt terms)))
  | .inl (.turn k) => γ (.inl (.inl (.turn k)))
  | .inl (.nonce k i op) => γ (.inl (.inl (.nonce k i op)))
  | .inl (.spin k mu salt ds) => γ (.inl (.inl (.spin k mu salt ds)))
  | .inr c => γ (.inl (.inr c))
variable (γ : (z : All P I) → All.Ans P I z) (s : ℕ)
theorem fixed_look (t : Signers P) (y : Bytes) :
    fixed (fun z => γ (.inr z)) (look t.2.table y) = .pure ((t.2.table y).getD (γ (.inr y))) := by
  unfold look; cases t.2.table y <;> rfl
theorem ran_point (x : Point I.PK P.b) (t : Signers P) : ran U W γ s (point P I x) t = .pure (tab γ t (.inl x), t) := by
  cases x with
  | h y =>
    rw [point, ran_many]
    simp only [manyHost, Many.simHost, fixed_map, Functor.map_map, fixed_look, PMF.pure_map]
    rfl
  | _ => rfl
theorem ran_cells {q : Prog (Label × Seed ⊕ Label × Dig) (Veiled.Cell Seed Dig (Label.Pd P.b)) α} (t : Signers P) :
    ran U W γ s (q.via fun z => side P I (.inr z)) t = (fixed (fun z => γ (.inl (.inr z))) q).map (·, t) := by
  induction q with
  | ret a => show PMF.pure (a, t) = PMF.map _ (PMF.pure a); exact (PMF.pure_map (fun x => (x, t)) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
/-- The box's code runs at `tab`, and the signers stay. -/
theorem ran_boxed (J : Set (Handle P U)) (p : Steps.Boxed P I U α) (b : Box P U) (t : Signers P) :
    ran U W γ s (boxed P I U J p b) t = (fixed (tab γ t) (p.serve (under Point.Ans (Veiled.lateHost J)) b)).map (·, t) := by
  induction p generalizing b with
  | ret a => show PMF.pure ((a, b), t) = PMF.map _ (PMF.pure (a, b)); exact (PMF.pure_map (fun x => (x, t)) (a, b)).symm
  | draw q k ih =>
    show (q.bind fun x => ran U W γ s (boxed P I U J (k x) b) t) = _
    simp only [ih]; exact (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with c | x
    · show ran U W γ s ((Veiled.lateHost J c b).via (fun z => side P I (.inr z)) >>= fun r => boxed P I U J (k r.1) r.2) t = _
      rw [ran_bind, ran_cells]
      show _ = (fixed (tab γ t) (second (Veiled.lateHost J c b) >>= fun r => (k r.1).serve _ r.2)).map _
      rw [fixed_bind, fixed_second, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    · show ran U W γ s ((·, b) <$> point P I x >>= fun r => boxed P I U J (k r.1) r.2) t = _
      rw [ran_bind, ran_map, ran_point, PMF.pure_map, PMF.pure_bind]
      exact ih _ b

/-! ## What each step of a run leaves of its opening, key, party and place -/
/-- The run's opening and key, party and place. -/
def core (r : Run I.PK P.b) : Option Opened × Option (Vec 6 Fq) × ℕ × ℕ := (r.opened, r.key, r.p, r.i)
/-- A step changes at most the opening, from none, if `o`, and the key, from none, if `k`. -/
def Moves (o k : Prop) (r r' : Run I.PK P.b) : Prop :=
  r'.p = r.p ∧ rank r'.L r'.i = rank r.L r.i ∧ (r'.opened ≠ r.opened → o ∧ r.opened = none) ∧ (r'.key ≠ r.key → k ∧ r.key = none)
theorem Moves.refl (o k : Prop) (r : Run I.PK P.b) : Moves o k r r := ⟨rfl, rfl, fun h => (h rfl).elim, fun h => (h rfl).elim⟩
variable (a : Rho × Mat)
theorem moves_open (S ds salt sum terms) (r : Run I.PK P.b) :
    Leaves (fun x => Moves True False r x.2) («open» P S ds salt sum terms r) := by
  unfold «open»
  refine leaves_ite (fun _ => Moves.refl ..) fun h1 => leaves_ite (fun _ => Moves.refl ..) fun _ =>
    leaves_ite (fun _ => Moves.refl ..) fun _ => leaves_ite (fun _ => Moves.refl ..) fun _ =>
      leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, rfl, fun _ => ⟨trivial, by simpa using h1⟩, fun h => (h rfl).elim⟩
theorem moves_commit (y op) (r : Run I.PK P.b) : Leaves (fun x => Moves False False r x.2) (commit P a y op r) := by
  unfold commit
  split
  · split_ifs
    · exact leaves_seq _ fun _ => Moves.refl ..
    · exact Moves.refl ..
  · exact Moves.refl ..
theorem moves_reveal (n salt ds sum ctx M) (r : Run I.PK P.b) :
    Leaves (fun x => Moves False False r x.2) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · exact leaves_ite (fun _ => Moves.refl ..) fun _ => leaves_ite (fun _ => Moves.refl ..) fun _ =>
      leaves_ite (fun _ => Moves.refl ..) fun _ => leaves_ite (fun _ => Moves.refl ..) fun _ =>
      leaves_seq _ fun _ => leaves_seq _ fun _ => Moves.refl ..
  · exact Moves.refl ..
theorem moves_answer (n ops) (r : Run I.PK P.b) : Leaves (fun x => Moves False False r x.2) (answer P a n ops r) := by
  unfold answer
  split
  · exact leaves_ite (fun _ => Moves.refl ..) fun _ => leaves_ite (fun _ => Moves.refl ..) fun _ =>
      leaves_seq _ fun _ => leaves_ite (fun _ => Moves.refl ..) fun _ =>
      leaves_seq _ fun _ => leaves_ite (fun _ => Moves.refl ..) fun _ => Moves.refl ..
  · exact Moves.refl ..
theorem moves_finish (ops) (r : Run I.PK P.b) : Leaves (fun x => Moves False True r x.2) (finish P a ops r) := by
  unfold finish
  split
  next o ho hk =>
    split_ifs
    · exact Moves.refl ..
    refine leaves_seq _ fun got => ?_
    split_ifs
    · exact Moves.refl ..
    · exact ⟨rfl, rfl, fun h => (h rfl).elim, fun _ => ⟨trivial, hk⟩⟩
  · exact Moves.refl ..

theorem Moves.trans {o k : Prop} {r r' r'' : Run I.PK P.b} (h : Moves o k r r') (h' : Moves o k r' r'') : Moves o k r r'' := by
  refine ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun n => ?_, fun n => ?_⟩
  · by_cases e : r'.opened = r.opened
    · obtain ⟨oo, z⟩ := h'.2.2.1 (e ▸ n); exact ⟨oo, e ▸ z⟩
    · exact h.2.2.1 e
  · by_cases e : r'.key = r.key
    · obtain ⟨kk, z⟩ := h'.2.2.2 (e ▸ n); exact ⟨kk, e ▸ z⟩
    · exact h.2.2.2 e
theorem Moves.weaken {o k o' k' : Prop} {r r' : Run I.PK P.b} (h : Moves o k r r') (ho : o → o') (hk : k → k') :
    Moves o' k' r r' := ⟨h.1, h.2.1, fun n => (h.2.2.1 n).imp_left ho, fun n => (h.2.2.2 n).imp_left hk⟩

/-- Move `x` opens run `ℓ`, or finishes it. -/
def opens (x : Move P I) (ℓ : ℕ) : Prop := ∃ S ds salt sum terms, x = .open ℓ S ds salt sum terms
def finishes (x : Move P I) (ℓ : ℕ) : Prop := ∃ ops, x = .finish ℓ ops
variable (U) in
/-- What a move leaves of the runs: each run stays, and changes its opening only if opened and its key only if finished; a
new run is fresh and numbered below `U`. -/
structure Keep (x : Move P I) (g g' : State P I) : Prop where
  old : ∀ ℓ r, g.runs ℓ = some r → ∃ r', g'.runs ℓ = some r' ∧ Moves (opens x ℓ) (finishes x ℓ) r r'
  new : ∀ ℓ r', g'.runs ℓ = some r' → g.runs ℓ = none → ℓ = g.next ∧ ℓ < U ∧ r'.opened = none ∧ r'.key = none
theorem Keep.refl (x : Move P I) (g : State P I) : Keep U x g g := ⟨fun _ r e => ⟨r, e, .refl ..⟩, fun _ _ e n => by simp [e] at n⟩
/-- A step that makes no run, then another. -/
theorem Keep.trans {x : Move P I} {g g' g'' : State P I} (h : Keep U x g g') (hn : ∀ ℓ, g.runs ℓ = none → g'.runs ℓ = none)
    (hx : g'.next = g.next) (h' : Keep U x g' g'') : Keep U x g g'' := by
  refine ⟨fun ℓ r e => ?_, fun ℓ r'' e n => hx ▸ h'.new ℓ r'' e (hn ℓ n)⟩
  obtain ⟨r', e', m⟩ := h.old ℓ r e
  obtain ⟨r'', e'', m'⟩ := h'.old ℓ r' e'
  exact ⟨r'', e'', m.trans m'⟩
theorem Keep.put {x : Move P I} {g : State P I} {ℓ r r'} (e : g.runs ℓ = some r) (m : Moves (opens x ℓ) (finishes x ℓ) r r')
    (log) : Keep U x g { g with runs := update g.runs ℓ (some r'), log := log } := by
  refine ⟨fun m' q e' => ?_, fun m' q e' n => ?_⟩
  · by_cases c : m' = ℓ
    · subst c; rw [e] at e'; obtain rfl := Option.some.inj e'; exact ⟨r', update_self .., m⟩
    · exact ⟨q, (update_of_ne c ..).trans e', .refl ..⟩
  · by_cases c : m' = ℓ
    · subst c; rw [e] at n; cases n
    · change update g.runs ℓ (some r') m' = some q at e'
      rw [update_of_ne c] at e'; rw [e'] at n; cases n

theorem keep_onRun {α : Type} (x : Move P I) (ℓ : ℕ) (g : State P I) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (h : ∀ r, Leaves (fun y => Moves (opens x ℓ) (finishes x ℓ) r y.2) (f r)) :
    Leaves (fun y => Keep U x g y.2 ∧ ∀ m, g.runs m = none → y.2.runs m = none) (onRun P I ℓ g f) :=
  (leaves_onRun ℓ g h).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
    · exact ⟨.refl .., fun _ h => h⟩
    · rw [e']
      refine ⟨by simpa using Keep.put (U := U) e k g.log, fun m n => ?_⟩
      show update g.runs ℓ (some r') m = none
      rw [update_of_ne fun c => by subst c; rw [e] at n; cases n]; exact n
theorem Keep.held {x : Move P I} {s : Held P I} {ℓ r r'} (e : s.2.runs ℓ = some r)
    (m : Moves (opens x ℓ) (finishes x ℓ) r r') (log) : Keep U x s.2 (Held.put (s.1, { s.2 with log := log }) ℓ r').2 :=
  Keep.put e m log
theorem commitAt_lt (ℓ k : ℕ) (x : Label) (p : PMF Pair) (f : Pair → x.Pd P.b) :
    Leaves (fun o => o.isSome → ℓ < U) (commitAt P I U ℓ k x p f) := by
  unfold commitAt
  split
  next hh =>
    unfold handle at hh
    split_ifs at hh with lt
    exact Leaves.of_forall (fun _ _ => lt.1) _
  · exact fun h => by simp at h
/-- Showing what a run has not yet shown keeps its opening and key. -/
theorem keep_showRun (x : Move P I) (s : Held P I) (ℓ : ℕ) :
    Leaves (fun y => Keep U x s.2 y.2 ∧ (∀ m, s.2.runs m = none → y.2.runs m = none) ∧ y.2.next = s.2.next)
      (showRunBox P I U s ℓ) := by
  have put {s : Held P I} {r : Run I.PK P.b} (e : s.2.runs ℓ = some r) {r' : Run I.PK P.b} (p : r'.p = r.p)
      (i : rank r'.L r'.i = rank r.L r.i)
      (o : r'.opened = r.opened) (k : r'.key = r.key) :
      Keep U x s.2 (s.put ℓ r').2 ∧ (∀ m, s.2.runs m = none → (s.put ℓ r').2.runs m = none) ∧ (s.put ℓ r').2.next = s.2.next := by
    refine ⟨Keep.put e ⟨p, i, fun n => (n o).elim, fun n => (n k).elim⟩ s.2.log, fun m n => ?_, rfl⟩
    show update s.2.runs ℓ (some r') m = none
    rw [update_of_ne fun c => by subst c; rw [e] at n; cases n]; exact n
  unfold showRunBox
  split
  · exact ⟨.refl .., fun _ h => h, rfl⟩
  next r e =>
  split
  · exact Leaves.map _ (leaves_seq _ fun _ => put e rfl rfl rfl rfl)
  · have fold : ∀ (l : List ℕ) (s' : Held P I), Keep U x s.2 s'.2 → (∀ m, s.2.runs m = none → s'.2.runs m = none) →
        s'.2.next = s.2.next →
        Leaves (fun y => Keep U x s.2 y.2 ∧ (∀ m, s.2.runs m = none → y.2.runs m = none) ∧ y.2.next = s.2.next)
          (l.foldlM (fun s k => match s.2.runs ℓ with
          | some r => match r.nonces k with
            | some e => if e.bound.isSome then pure s else (·.2) <$> showNonceBox P I U ℓ r k e s
            | none => pure s
          | none => pure s) s') := by
      intro l
      induction l with
      | nil => exact fun s' h n x => ⟨h, n, x⟩
      | cons k l ih =>
        intro s' h n nx
        simp only [List.foldlM_cons]
        refine Leaves.bind (P := fun y => Keep U x s.2 y.2 ∧ (∀ m, s.2.runs m = none → y.2.runs m = none) ∧
          y.2.next = s.2.next) ?_ fun y hy => ih y hy.1 hy.2.1 hy.2.2
        split
        next r' e' =>
          split
          · split_ifs
            · exact ⟨h, n, nx⟩
            · refine Leaves.map _ (leaves_seq _ fun _ => ?_)
              exact ⟨h.trans n nx (put e' (by rfl) (by rfl) (by rfl) (by rfl)).1,
                fun m z => (put e' (by rfl) (by rfl) (by rfl) (by rfl)).2.1 m (n m z), nx⟩
          · exact ⟨h, n, nx⟩
        · exact ⟨h, n, nx⟩
    exact fold _ s (.refl ..) (fun _ h => h) rfl
/-- Every move of the box's game keeps the runs so. -/
theorem keep_boxHost (x : Move P I) (s : Held P I) (hs : ∀ ℓ, s.2.next ≤ ℓ → s.2.runs ℓ = none) :
    Leaves (fun y => Keep U x s.2 y.2.2) (boxHost P I U x s) := by
  have put {ℓ r r'} (e : s.2.runs ℓ = some r) (m : Moves (opens x ℓ) (finishes x ℓ) r r') (log) :
      Keep U x s.2 { s.2 with runs := update s.2.runs ℓ (some r'), log := log } := Keep.put e m log
  have own {y : Move P I} (hy : y = x) (k : Leaves (fun z => Keep U x s.2 z.2) (Nilas.host P I s.1.1 y s.2)) :
      Leaves (fun z => Keep U x s.2 z.2.2) (Steps.plain P I U y s) :=
    leaves_via (p := Plan.step P I y s) (Leaves.map _ (leaves_via k _)) _
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => .refl ..) _)
  | offer p L i =>
    simp only [boxHost]
    split
    · refine leaves_ite (fun c => leaves_seq _ fun h => Leaves.bind (commitAt_lt ..) fun v hv => ?_) fun _ => .refl ..
      split
      next v' =>
        refine ⟨fun ℓ r e => ⟨r, ?_, .refl ..⟩, fun ℓ r' e n => ?_⟩
        · show update s.2.runs s.2.next _ ℓ = some r
          rw [update_of_ne fun c => by subst c; rw [hs _ le_rfl] at e; cases e]; exact e
        · change update s.2.runs s.2.next _ ℓ = some r' at e
          by_cases c : ℓ = s.2.next
          · subst c
            rw [update_self] at e; obtain rfl := Option.some.inj e
            exact ⟨rfl, hv rfl, rfl, rfl⟩
          · rw [update_of_ne c, n] at e; cases e
      · exact ⟨fun ℓ r e => ⟨r, e, .refl ..⟩, fun ℓ r' e n => (Option.some_ne_none r' (e.symm.trans n)).elim⟩
    · exact .refl ..
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    next r e =>
      split_ifs
      · exact .refl ..
      · refine Leaves.bind (leaves_via (moves_open S ds salt sum terms r) _) fun y k => ?_
        have k' := fun (z : r.opened = r.opened) => (⟨k.1, k.2.1, fun n => ⟨⟨S, ds, salt, sum, terms, rfl⟩, (k.2.2.1 n).2⟩,
          fun n => (k.2.2.2 n).1.elim⟩ : Moves (opens (Nilas.Move.open (P := P) (I := I) ℓ S ds salt sum terms) ℓ)
            (finishes (Nilas.Move.open (P := P) (I := I) ℓ S ds salt sum terms) ℓ) r y.2)
        split
        · refine leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => ?_)
          refine Keep.held (log := s.2.log) e ?_
          exact ⟨(k' rfl).1, (k' rfl).2.1, (k' rfl).2.2.1, (k' rfl).2.2.2⟩
        · exact put e (k' rfl) _
    · exact .refl ..
  | commit ℓ =>
    simp only [boxHost]
    split
    next r e =>
      refine leaves_ite (fun _ => .refl ..) fun _ => ?_
      split
      · refine leaves_ite (fun _ => leaves_seq _ fun c => ?_) fun _ => .refl ..
        split
        · refine Keep.held (log := s.2.log) e ?_
          exact ⟨rfl, rfl, fun h => (h rfl).elim, fun h => (h rfl).elim⟩
        · exact .refl ..
      · exact .refl ..
    · exact .refl ..
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    next r e =>
      split_ifs
      · exact .refl ..
      · refine Leaves.bind (leaves_via (moves_reveal _ n salt ds sum ctx M r) _) fun y k => ?_
        have k' := fun (z : r.opened = r.opened) => (⟨k.1, k.2.1, fun n => (k.2.2.1 n).1.elim, fun n => (k.2.2.2 n).1.elim⟩ :
          Moves (opens (Nilas.Move.reveal (P := P) (I := I) ℓ n salt ds sum ctx M) ℓ)
            (finishes (Nilas.Move.reveal (P := P) (I := I) ℓ n salt ds sum ctx M) ℓ) r y.2)
        split
        · refine leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => ?_)
          refine Keep.held e ?_ _
          exact ⟨(k' rfl).1, (k' rfl).2.1, (k' rfl).2.2.1, (k' rfl).2.2.2⟩
        · exact put e (k' rfl) _
    · exact .refl ..
  | finish ℓ ops =>
    refine own rfl (Leaves.bind ((keep_onRun (U := U) (Move.finish ℓ ops) ℓ s.2 fun r => (moves_finish _ ops r).mono fun _ m =>
      ⟨m.1, m.2.1, fun n => (m.2.2.1 n).1.elim, fun n => ⟨⟨ops, rfl⟩, (m.2.2.2 n).2⟩⟩)) fun y hy => ?_)
    split
    · exact leaves_seq _ fun _ => hy.1
    · exact hy.1
  | answer ℓ n ops =>
    exact own rfl ((keep_onRun (U := U) (Move.answer ℓ n ops) ℓ s.2 fun r => (moves_answer _ n ops r).mono fun _ m =>
      ⟨m.1, m.2.1, fun n => (m.2.2.1 n).1.elim, fun n => (m.2.2.2 n).1.elim⟩).mono fun _ h => h.1)
  | other p ctx M =>
    refine own rfl ?_
    simp only [Nilas.host]; split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => .refl ..) _)) fun _ => .refl ..
    · exact .refl ..
  | corrupt p =>
    simp only [boxHost]
    have fold : ∀ (l : List ℕ) (s' : Held P I), Keep U (Move.corrupt p) s.2 s'.2 →
        (∀ m, s.2.runs m = none → s'.2.runs m = none) → s'.2.next = s.2.next →
        Leaves (fun y => Keep U (Move.corrupt p) s.2 y.2 ∧ (∀ m, s.2.runs m = none → y.2.runs m = none) ∧
          y.2.next = s.2.next) (l.foldlM (showRunBox P I U) s') := by
      intro l
      induction l with
      | nil => exact fun s' h n x => ⟨h, n, x⟩
      | cons k l ih =>
        intro s' h n nx
        simp only [List.foldlM_cons]
        exact Leaves.bind (keep_showRun _ s' k) fun y hy => ih y (h.trans n nx hy.1) (fun m z => hy.2.1 m (n m z))
          (hy.2.2.trans nx)
    refine Leaves.bind (fold _ s (.refl ..) (fun _ h => h) rfl) fun t ht => ?_
    have k : Leaves (fun z => Keep U (Move.corrupt p) t.2 z.2) (Nilas.host P I t.1.1 (.corrupt p) t.2) := by
      simp only [Nilas.host]; split
      · exact ⟨fun ℓ r e => ⟨r, e, .refl ..⟩, fun ℓ r e n => (Option.some_ne_none r (e.symm.trans n)).elim⟩
      · exact .refl ..
    exact (leaves_via (p := Plan.step P I (.corrupt p) t) (Leaves.map _ (leaves_via k _)) _).mono fun z hz =>
      ht.1.trans ht.2.1 ht.2.2 hz

/-! ## The end game as one game -/
theorem endGame_on (𝒜 : Many.Judged (signer P)) : Pr (Many.Plan.endGame (signer P) W U 𝒜.out) =
    (Game.on (fun _ => unif Out) (manyFirst P) (manyHost P U W 0) fun o t =>
      (fun b => decide b) <$> ((· ∨ Many.Plan.Clash t.2) <$> Many.winsOn (signer P) t.1 (o.2, t.2))).chance 𝒜 := by
  rw [chance_on, Pr, Ladder.law_eq_lazy, ← lazy_decide]
  refine congrArg (fun p => (lazy (fun _ => unif Out) p (fun _ => none) true).toReal) ?_
  unfold Many.Plan.endGame Many.played Many.Judged.out play manyFirst
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg (sample (unif (Rho × Mat)) >>= ·) (funext fun a => ?_)
  have e := serve_const (fun (c : Rho × Mat) x st => Many.simHost (signer P) U c (Many.Plan.makeAt (signer P) W 0) x st) a (𝒜 a)
    .empty
  rw [serve_map]
  refine Eq.trans ?_ (congrArg (· >>= fun r => (fun b => decide b) <$> ((· ∨ Many.Plan.Clash r.2.2) <$>
    Many.winsOn (signer P) r.2.1 (r.1.2, r.2.2))) e).symm
  simp only [Functor.map_map, bind_map_left]

/-- The matrix and the identity keys that the game holds stay. -/
theorem fst_showRun (s : Held P I) (ℓ : ℕ) : Leaves (fun y => y.1 = s.1) (showRunBox P I U s ℓ) := by
  unfold showRunBox
  split
  · rfl
  next r e =>
  split
  · exact Leaves.map _ (leaves_seq _ fun _ => rfl)
  · have fold : ∀ (l : List ℕ) (s' : Held P I), s'.1 = s.1 → Leaves (fun y => y.1 = s.1) (l.foldlM (fun s k =>
        match s.2.runs ℓ with
        | some r => match r.nonces k with
          | some e => if e.bound.isSome then pure s else (·.2) <$> showNonceBox P I U ℓ r k e s
          | none => pure s
        | none => pure s) s') := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons k l ih =>
        intro s' h
        simp only [List.foldlM_cons]
        refine Leaves.bind (P := fun y => y.1 = s.1) ?_ fun y hy => ih y hy
        split
        · split
          · split_ifs
            · exact h
            · exact Leaves.map _ (leaves_seq _ fun _ => h)
          · exact h
        · exact h
    exact fold _ s rfl
theorem fst_boxHost (x : Move P I) (s : Held P I) : Leaves (fun y => y.2.1 = s.1) (boxHost P I U x s) := by
  have own {y : Move P I} : Leaves (fun z => z.2.1 = s.1) (Steps.plain P I U y s) :=
    leaves_via (p := Plan.step P I y s) (Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)) _
  have fold : ∀ (l : List ℕ) (s' : Held P I), s'.1 = s.1 → Leaves (fun y => y.1 = s.1) (l.foldlM (showRunBox P I U) s') := by
    intro l
    induction l with
    | nil => exact fun s' h => h
    | cons k l ih =>
      intro s' h
      simp only [List.foldlM_cons]
      exact Leaves.bind (fst_showRun s' k) fun y hy => ih y (hy.trans h)
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)
  | offer p L i =>
    simp only [boxHost]; split
    · refine leaves_ite (fun _ => leaves_seq _ fun _ => leaves_seq _ fun v => ?_) fun _ => rfl
      split <;> rfl
    · rfl
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]; split
    · split_ifs
      · rfl
      · refine leaves_seq _ fun y => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => rfl)
        · rfl
    · rfl
  | commit ℓ =>
    simp only [boxHost]; split
    · split_ifs <;> first | rfl | (split <;> first | rfl | (refine leaves_seq _ fun c => ?_; split <;> rfl))
    · rfl
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]; split
    · split_ifs
      · rfl
      · refine leaves_seq _ fun y => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => rfl)
        · rfl
    · rfl
  | finish ℓ ops => exact own
  | answer ℓ n ops => exact own
  | other p ctx M => exact own
  | corrupt p =>
    simp only [boxHost]
    refine Leaves.bind (fold _ s rfl) fun t ht => ?_
    exact (leaves_via (p := Plan.step P I (.corrupt p) t) (Leaves.map _ (Leaves.of_forall (fun _ => ht) _)) _)

/-! ## Step F: what holds while no event is raised -/
variable (U) in
/-- While the flag is fair: runs stand below the count and below `U`; a number with no run has a fresh signer, no key and
no digest; a run of the group has its signer's key once opened, its own key once finished, and the digests of its signer's
sessions. -/
structure Fair (g0 : ℕ × ℕ) (e : Desk P I U × Signers P) : Prop where
  above : ∀ ℓ, e.1.s.2.next ≤ ℓ → e.1.s.2.runs ℓ = none
  mat : e.1.s.1.1 = e.2.1
  lt : ∀ ℓ r, e.1.s.2.runs ℓ = some r → ℓ < U
  fresh : ∀ ℓ, ℓ < U → e.1.s.2.runs ℓ = none → (∃ p, e.2.2.slots ℓ = some (.sim p none fun _ => none)) ∧
    e.1.keys ℓ = none ∧ ∀ k, e.1.mus ℓ k = none
  grp : ∀ ℓ r, e.1.s.2.runs ℓ = some r → (r.p, rank r.L r.i) = g0 → ∃ p kk ss, e.2.2.slots ℓ = some (.sim p kk ss) ∧
    e.1.keys ℓ = kk.map (·.1) ∧ (r.opened = none → kk = none) ∧ (∀ tt, r.key = some tt → e.1.keys ℓ = some tt) ∧
    ∀ k μ, e.1.mus ℓ k = some μ ↔ ∃ es, ss k = some es ∧ es.mu = μ
variable (U) in
/-- The invariant of step F. -/
def Inv (g0 : ℕ × ℕ) (e : Desk P I U × Signers P) : Prop :=
  e.1.grp = some g0 ∧ (e.1.flag = .clash → Many.Plan.Clash e.2.2) ∧ (e.1.flag = .fair → Fair U g0 e)
/-- The sessions of the signers only grow. -/
def Grows (t t' : Signers P) : Prop :=
  ∀ j k es, (t.2.slots j).bind (·.sessions k) = some es → (t'.2.slots j).bind (·.sessions k) = some es
theorem clash_grows {t t' : Signers P} (g : Grows t t') (c : Many.Plan.Clash t.2) : Many.Plan.Clash t'.2 := by
  obtain ⟨i, j, k, l, e, f, ne, he, hf, m⟩ := c
  exact ⟨i, j, k, l, e, f, ne, g i k e he, g j l f hf, m⟩
/-- A step that changes the game's state and nothing of the signers, keys or digests of the group. -/
theorem inv_same {g0 : ℕ × ℕ} {x : Move P I} {d d' : Desk P I U} {t : Signers P} (h : Inv U g0 (d, t))
    (kma : d.flag = .fair → Keep U x d.s.2 d'.s.2 ∧ d'.s.1 = d.s.1 ∧ ∀ ℓ, d'.s.2.next ≤ ℓ → d'.s.2.runs ℓ = none)
    (eg : d'.grp = d.grp) (ek : d'.keys = d.keys)
    (em : ∀ ℓ, d'.mus ℓ ≠ d.mus ℓ → ∃ r, d'.s.2.runs ℓ = some r ∧ (r.p, rank r.L r.i) ≠ g0)
    (ef : d'.flag = .fair → d.flag = .fair) (ec : d'.flag = .clash → d.flag = .clash)
    (hkey : d'.flag = .fair → ∀ ℓ r', d'.s.2.runs ℓ = some r' → (r'.p, rank r'.L r'.i) = g0 → ∀ tt, r'.key = some tt →
      d.keys ℓ = some tt) : Inv U g0 (d', t) := by
  obtain ⟨hg, hc, hf⟩ := h
  refine ⟨eg.trans hg, fun c => hc (ec c), fun fa => ?_⟩
  have F := hf (ef fa)
  obtain ⟨k, mat, ab⟩ := kma (ef fa)
  refine ⟨ab, mat ▸ F.mat, fun ℓ r e => ?_, fun ℓ lt n => ?_, fun ℓ r' e g => ?_⟩
  · by_cases o : d.s.2.runs ℓ = none
    · exact (k.new ℓ r e o).2.1
    · obtain ⟨r0, e0⟩ := Option.ne_none_iff_exists'.1 o
      exact F.lt ℓ r0 e0
  · have n0 : d.s.2.runs ℓ = none := by
      cases c : d.s.2.runs ℓ with
      | none => rfl
      | some r => obtain ⟨r', e', -⟩ := k.old ℓ r c; rw [n] at e'; cases e'
    obtain ⟨sl, kn, mn⟩ := F.fresh ℓ lt n0
    refine ⟨sl, ek ▸ kn, fun j => ?_⟩
    by_cases c : d'.mus ℓ = d.mus ℓ
    · rw [c]; exact mn j
    · obtain ⟨r, e, -⟩ := em ℓ c; rw [n] at e; cases e
  · have km : d'.mus ℓ = d.mus ℓ := not_not.1 fun c => by
      obtain ⟨r, e2, ne⟩ := em ℓ c; rw [e] at e2; obtain rfl := Option.some.inj e2; exact ne g
    cases c : d.s.2.runs ℓ with
    | none =>
      obtain ⟨-, -, o, kk⟩ := k.new ℓ r' e c
      obtain ⟨⟨p, sl⟩, kn, mn⟩ := F.fresh ℓ (k.new ℓ r' e c).2.1 c
      refine ⟨p, none, fun _ => none, sl, by rw [ek, kn]; rfl, fun _ => rfl,
        fun tt (h : r'.key = some tt) => (by rw [kk] at h; cases h), fun j μ => ?_⟩
      rw [km, mn]; simp
    | some r =>
      obtain ⟨r2, e2, m⟩ := k.old ℓ r c
      rw [e] at e2; obtain rfl := Option.some.inj e2
      obtain ⟨p, kk, ss, sl, kq, ko, -, mu⟩ := F.grp ℓ r c (by rw [← m.1, ← m.2.1]; exact g)
      refine ⟨p, kk, ss, sl, ek ▸ kq, fun o => ko ?_, fun tt h => ek ▸ hkey fa ℓ _ e g tt h, fun j μ => km ▸ mu j μ⟩
      by_contra z
      exact z (by
        by_cases oo : r'.opened = r.opened
        · rw [← oo]; exact o
        · exact (m.2.2.1 oo).2)

/-! ## Step F: each move -/
theorem support_leaves {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {X : α → Prop} {p : Prog Z V α} (h : Leaves X p) :
    ∀ y ∈ (fixed g p).support, X y := by
  induction p with
  | ret b => intro y hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact h
  | draw q k ih =>
    intro y hy
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih b (h b) y hb
  | ask z k ih => exact ih (g z) (h _)
/-- The runs stand below the count. -/
theorem above_boxHost (x : Move P I) (s : Held P I) (hs : ∀ ℓ, s.2.next ≤ ℓ → s.2.runs ℓ = none) :
    Leaves (fun y => ∀ ℓ, y.2.2.next ≤ ℓ → y.2.2.runs ℓ = none) (boxHost P I U x s) := by
  have none_of {g g' : State P I} (w : ∀ ℓ, who g' ℓ = who g ℓ) (ℓ) (h : g.runs ℓ = none) : g'.runs ℓ = none := by
    have := w ℓ; simp only [Nilas.U.who, h, Option.map_none] at this; exact Option.map_eq_none_iff.1 this
  by_cases hx : Move.isOffer' x
  · cases x with
    | offer p L i =>
      refine (made_boxHost p L i s).mono fun y hy ℓ le => ?_
      split_ifs at hy with ok
      · have w := hy.who ℓ
        rw [if_neg (by rw [hy.next] at le; omega), Nilas.U.who, Nilas.U.who, hs ℓ (by rw [hy.next] at le; omega)] at w
        exact Option.map_eq_none_iff.1 w
      · exact none_of hy.1.who ℓ (hs ℓ (le_trans hy.1.next le))
    | _ => exact hx.elim
  · exact (calm_boxHost x hx s).mono fun y hy ℓ le => none_of hy.1.1.who ℓ (hs ℓ (by rw [← hy.1.2]; exact le))
/-- What a plain step may give at a fixed table. -/
theorem mem_plain {J : Set (Handle P U)} {x : Move P I} {d : Desk P I U} {t : Signers P} {r}
    (hr : r ∈ (ran U W γ s (plain P I J x d) t).support) :
    ∃ y : (x.Reply × Held P I) × Box P U, ((∀ ℓ, d.s.2.next ≤ ℓ → d.s.2.runs ℓ = none) → Keep U x d.s.2 y.1.2.2 ∧
      y.1.2.1 = d.s.1 ∧ ∀ ℓ, y.1.2.2.next ≤ ℓ → y.1.2.2.runs ℓ = none) ∧ r = ((y.1.1, d.after y.1.2 y.2), t) ∧
      y ∈ (fixed (tab γ t) ((boxHost P I U x d.s).serve (under Point.Ans (Veiled.lateHost J)) d.b)).support := by
  rw [plain, ran_map, ran_boxed, PMF.map_comp] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine ⟨y, fun hs => ?_, rfl, hy⟩
  have L := leaves_out (((keep_boxHost (U := U) x d.s hs).and (fst_boxHost x d.s)).and (above_boxHost x d.s hs))
    (under Point.Ans (Veiled.lateHost J)) d.b
  obtain ⟨⟨k, f⟩, a⟩ := support_leaves _ L y hy
  exact ⟨k, f, a⟩

theorem flag_raise (d : Desk P I U) (c : Prop) (f : Flag) :
    (d.raise c f).flag = if d.flag = .fair ∧ c then f else d.flag := by
  unfold Desk.raise; split_ifs <;> rfl
theorem fair_raise {d : Desk P I U} {c : Prop} {f : Flag} (hf : f ≠ .fair) (h : (d.raise c f).flag = .fair) :
    d.flag = .fair ∧ ¬ c := by
  rw [flag_raise] at h; split_ifs at h with e
  · exact (hf h).elim
  · exact ⟨h, fun hc => e ⟨h, hc⟩⟩
theorem clash_raise {d : Desk P I U} {c : Prop} (h : (d.raise c .lost).flag = .clash) : d.flag = .clash := by
  rw [flag_raise] at h; split_ifs at h; exact h
theorem keys_raise (d : Desk P I U) (c f) : (d.raise c f).keys = d.keys := by unfold Desk.raise; split_ifs <;> rfl
theorem mus_raise (d : Desk P I U) (c f) : (d.raise c f).mus = d.mus := by unfold Desk.raise; split_ifs <;> rfl
/-- A plain step, then a raise of the lost flag. -/
theorem inv_plain {g0 : ℕ × ℕ} {J : Set (Handle P U)} {x : Move P I} {d : Desk P I U} {t : Signers P} {r}
    (h : Inv U g0 (d, t)) (hr : r ∈ (ran U W γ s (plain P I J x d) t).support) (c : Desk P I U → Prop)
    (hk : d.flag = .fair → ∀ (y : Held P I), Keep U x d.s.2 y.2 → ∀ ℓ r', y.2.runs ℓ = some r' → (r'.p, rank r'.L r'.i) = g0 →
      ∀ tt, r'.key = some tt → d.keys ℓ ≠ some tt → ∀ b, c (d.after y b)) :
    Inv U g0 ((r.1.2).raise (c r.1.2) .lost, r.2) := by
  obtain ⟨y, hy, rfl, -⟩ := mem_plain γ s hr
  by_cases fa : d.flag = .fair
  · obtain ⟨k, f, a⟩ := hy (h.2.2 fa).above
    refine inv_same h (fun _ => ⟨by rw [raise_s, (holds_after ..).2]; exact k, by rw [raise_s, (holds_after ..).2]; exact f,
      by rw [raise_s, (holds_after ..).2]; exact a⟩) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [raise_grp, (holds_after ..).1.1]
    · rw [keys_raise]; unfold Desk.after; rw [keys_raise]
    · intro ℓ ne; exfalso; apply ne; rw [mus_raise]; unfold Desk.after; rw [mus_raise]
    · exact fun _ => fa
    · intro cl; exact absurd (clash_raise (clash_raise cl)) (by rw [show ({ d with s := y.1.2, b := y.2 } : Desk P I U).flag = d.flag from rfl, fa]; exact nofun)
    · intro fa' ℓ r' e g tt kt
      obtain ⟨-, nc⟩ := fair_raise (by exact nofun) fa'
      by_contra z
      rw [raise_s, (holds_after ..).2] at e
      exact nc (hk fa y.1.2 k ℓ r' e g tt kt z y.2)
  · refine ⟨?_, fun cl => ?_, fun fa' => ?_⟩
    · show ((d.after y.1.2 y.2).raise _ _).grp = some g0
      rw [raise_grp, (holds_after ..).1.1]; exact h.1
    · have := clash_raise (clash_raise cl); exact h.2.1 this
    · exact (fa (fair_raise (by exact nofun) (fair_raise (by exact nofun) fa').1).1).elim

/-! ## Code that calls no signer -/
/-- The layer's code calls `ShortLived.Many` only for `H`. -/
def Quiet : Low P I α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Quiet (k b)
  | .ask (.inl m) k => (∃ y, m = .hash y) ∧ ∀ r, Quiet (k r)
  | .ask (.inr _) k => ∀ r, Quiet (k r)
theorem Quiet.bind {p : Low P I α} {f : α → Low P I β} (h : Quiet p) (hf : ∀ a, Quiet (f a)) : Quiet (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with m | z
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact fun r => ih r (h r)
theorem Quiet.map {p : Low P I α} (f : α → β) (h : Quiet p) : Quiet (f <$> p) := Quiet.bind h fun _ => trivial
theorem quiet_pure (a : α) : Quiet (pure a : Low P I α) := trivial
theorem quiet_sample (q : PMF α) : Quiet (sample q : Low P I α) := fun _ => trivial
theorem quiet_side (z : Local P I) : Quiet (side P I z) := fun _ => trivial
theorem quiet_point (x : Point I.PK P.b) : Quiet (point P I x) := by
  cases x with
  | h y => exact ⟨⟨y, rfl⟩, fun _ => trivial⟩
  | _ => exact fun _ => trivial
theorem quiet_boxed (J : Set (Handle P U)) (p : Steps.Boxed P I U α) (b : Box P U) : Quiet (boxed P I U J p b) := by
  induction p generalizing b with
  | ret a => trivial
  | draw q k ih => exact fun x => ih x b
  | ask x k ih =>
    rcases x with c | x
    · show Quiet ((Veiled.lateHost J c b).via (fun z => side P I (.inr z)) >>= fun r => boxed P I U J (k r.1) r.2)
      refine Quiet.bind ?_ fun r => ih r.1 r.2
      generalize Veiled.lateHost J c b = q
      induction q with
      | ret a => trivial
      | draw q k ih => exact fun x => ih x
      | ask z k ih => exact fun r => ih r
    · show Quiet ((·, b) <$> point P I x >>= fun r => boxed P I U J (k r.1) r.2)
      exact Quiet.bind (Quiet.map _ (quiet_point x)) fun r => ih r.1 r.2
theorem quiet_padOf (b : Box P U) (x : Label) (d : Dig) : Quiet (padOf P I b x d) := by
  unfold padOf; split
  · trivial
  · exact quiet_side _
theorem quiet_mapM {γ : Type} (l : List γ) {f : γ → Low P I α} (h : ∀ x, Quiet (f x)) : Quiet (l.mapM f) := by
  induction l with
  | nil => exact trivial
  | cons x l ih =>
    simp only [List.mapM_cons]
    exact Quiet.bind (h x) fun a => Quiet.bind ih fun _ => trivial
theorem quiet_othersShare (b : Box P U) (h S ds g place) : Quiet (othersShare P I b h S ds g place) :=
  Quiet.bind (quiet_mapM _ fun x => by split_ifs; exact trivial; exact Quiet.map _ (quiet_padOf ..)) fun _ => trivial
theorem quiet_othersNonce (b : Box P U) (h S ds g place) : Quiet (othersNonce P I b h S ds g place) :=
  Quiet.bind (quiet_mapM _ fun x => by split_ifs; exact trivial; exact Quiet.map _ (quiet_padOf ..)) fun _ => trivial
theorem quiet_showAs (b : Box P U) (ℓ k x d pad) : Quiet (showAs P I b ℓ k x d pad) := fun _ => trivial
/-- Quiet code leaves the signers as they were. -/
theorem below_quiet {p : Low P I α} (h : Quiet p) (t : Signers P) : Leaves (fun r => r.2 = t) (below P I U W s p t) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with m | z
    · obtain ⟨⟨y, rfl⟩, hk⟩ := h
      show Leaves _ (second (manyHost P U W s (.hash y) t) >>= fun r => (k r.1).serve _ r.2)
      refine Leaves.bind (P := fun r => r.2 = t) ?_ fun r hr => hr ▸ ih r.1 (hk r.1)
      show Leaves _ (second ((fun r => (r.1, t.1, r.2)) <$> ((·, t.2) <$> look t.2.table y)))
      unfold look second
      cases t.2.table y with
      | none => exact fun _ => rfl
      | some v => rfl
    · exact fun r => ih r (h r)

/-! ## A target's Open -/
theorem open_ok (S ds salt sum terms) (r : Run I.PK P.b) :
    Leaves (fun x => x.1.isOk → r.opened = none) («open» P S ds salt sum terms r) := by
  unfold «open»
  refine leaves_ite (fun _ h => absurd h (by exact Bool.false_ne_true)) fun h1 => leaves_ite (fun _ h => absurd h (by exact Bool.false_ne_true)) fun _ =>
    leaves_ite (fun _ h => absurd h (by exact Bool.false_ne_true)) fun _ => leaves_ite (fun _ h => absurd h (by exact Bool.false_ne_true)) fun _ =>
      leaves_seq _ fun _ => leaves_seq _ fun _ => fun _ => by simpa using h1
/-- The signers after a key's request to a fresh simulated signer. -/
theorem many_key {t : Signers P} {ℓ : ℕ} {p : Fixed} {ss} (sl : t.2.slots ℓ = some (.sim p none ss)) (g off) :
    manyHost P U W s (.signer ℓ (.key g off)) t = pure (some (p.key off).1,
      t.1, { t.2 with slots := update t.2.slots ℓ (some (.sim p (some (p.key off)) ss)) }) := by
  simp only [manyHost, Many.simHost, sl, simStep]
  rfl
variable {γ s} in
theorem leaves_below {p : Low P I α} {X : α → Prop} (h : Leaves X p) (t : Signers P) :
    Leaves (fun r => X r.1) (below P I U W s p t) := leaves_out h _ _
theorem below_many (x : Many.Move (Pad P.b) (Mat × Pad P.b)) (t : Signers P) :
    below P I U W s (many P I x) t = second (manyHost P U W s x t) :=
  bind_pure (m := Prog (All P I) (All.Ans P I)) (second (manyHost P U W s x t))
theorem below_bind (p : Low P I α) (f : α → Low P I β) (t : Signers P) :
    below P I U W s (p >>= f) t = below P I U W s p t >>= fun y => below P I U W s (f y.1) y.2 := Law.serve_bind p f t

/-- The invariant after a target's Open that passed. -/
theorem inv_opened {g0 : ℕ × ℕ} {d : Desk P I U} {t : Signers P} {ℓ : ℕ} {r r' : Run I.PK P.b} (h : Inv U g0 (d, t))
    (e : d.s.2.runs ℓ = some r) (g : (r.p, rank r.L r.i) = g0) (mv : Moves True False r r')
    (op : r'.opened ≠ none) {p : Fixed} {ss} (sl : t.2.slots ℓ = some (.sim p none ss)) (off) (b : Box P U) :
    Inv U g0 (Desk.after { d with keys := update d.keys ℓ (some (p.key off).1) } (d.s.put ℓ r') b,
      t.1, { t.2 with slots := update t.2.slots ℓ (some (.sim p (some (p.key off)) ss)) }) := by
  obtain ⟨hg, hc, hf⟩ := h
  have grows : Grows t (t.1, { t.2 with slots := update t.2.slots ℓ (some (.sim p (some (p.key off)) ss)) }) := by
    intro j k es he
    by_cases c : j = ℓ
    · subst c; rw [sl] at he; show (update t.2.slots j _ j).bind _ = _; rw [update_self]; exact he
    · show (update t.2.slots ℓ _ j).bind _ = _; rw [update_of_ne c]; exact he
  refine ⟨by rw [(holds_after ..).1.1]; exact hg, fun cl => clash_grows grows (hc (by unfold Desk.after at cl; have := clash_raise cl; exact this)),
    fun fa => ?_⟩
  have F := hf (by unfold Desk.after at fa; have := (fair_raise (by exact nofun) fa).1; exact this)
  have sd : (Desk.after { d with keys := update d.keys ℓ (some (p.key off).1) } (d.s.put ℓ r') b).s = d.s.put ℓ r' :=
    (holds_after ..).2
  have runs_eq (m : ℕ) : (d.s.put ℓ r').2.runs m = if m = ℓ then some r' else d.s.2.runs m := by
    show update d.s.2.runs ℓ (some r') m = _
    by_cases c : m = ℓ
    · subst c; rw [update_self, if_pos rfl]
    · rw [update_of_ne c, if_neg c]
  have keysOf : (Desk.after { d with keys := update d.keys ℓ (some (p.key off).1) } (d.s.put ℓ r') b).keys =
      update d.keys ℓ (some (p.key off).1) := by unfold Desk.after; rw [keys_raise]
  have musOf : (Desk.after { d with keys := update d.keys ℓ (some (p.key off).1) } (d.s.put ℓ r') b).mus = d.mus := by
    unfold Desk.after; rw [mus_raise]
  refine ⟨fun m le => ?_, ?_, fun m q hq => ?_, fun m lt n => ?_, fun m q hq gq => ?_⟩
  · rw [sd, runs_eq]; rw [sd] at le
    have : m ≠ ℓ := fun c => by subst c; rw [F.above m le] at e; cases e
    rw [if_neg this]; exact F.above m le
  · rw [sd]; exact F.mat
  · rw [sd, runs_eq] at hq; split_ifs at hq with c
    · subst c; exact F.lt m r e
    · exact F.lt m q hq
  · rw [sd, runs_eq] at n; split_ifs at n with c
    obtain ⟨sl', kn, mn⟩ := F.fresh m lt n
    refine ⟨?_, by rw [keysOf, update_of_ne c]; exact kn, fun k => by rw [musOf]; exact mn k⟩
    obtain ⟨p', e'⟩ := sl'
    exact ⟨p', by show update t.2.slots ℓ _ m = _; rw [update_of_ne c]; exact e'⟩
  · rw [sd, runs_eq] at hq
    split_ifs at hq with c
    · subst c; obtain rfl := Option.some.inj hq
      obtain ⟨p0, kk, ss0, sl0, kq, ko, kt, mu⟩ := F.grp m r e g
      rw [sl] at sl0; obtain ⟨rfl, rfl, rfl⟩ : p = p0 ∧ none = kk ∧ ss = ss0 := by
        injection sl0 with h1; injection h1 with a b c; exact ⟨a, b, c⟩
      refine ⟨p, some (p.key off), ss, by show update t.2.slots m _ m = _; rw [update_self], by rw [keysOf, update_self]; rfl,
        fun n => (op n).elim, fun tt kt' => ?_, fun k μ => by rw [musOf]; exact mu k μ⟩
      have hk : r'.key = r.key := not_not.1 fun z => (mv.2.2.2 z).1
      have := kt tt (hk ▸ kt'); rw [kq] at this; cases this
    · obtain ⟨p0, kk, ss0, sl0, kq, ko, kt, mu⟩ := F.grp m q hq gq
      exact ⟨p0, kk, ss0, by show update t.2.slots ℓ _ m = _; rw [update_of_ne c]; exact sl0,
        by rw [keysOf, update_of_ne c]; exact kq, ko, fun tt k => by rw [keysOf, update_of_ne c]; exact kt tt k,
        fun k μ => by rw [musOf]; exact mu k μ⟩

/-- A key's request leaves each session of the signers. -/
theorem grows_many_key (t : Signers P) (j : ℕ) (g : ZMod 512) (off : Vec 6 Fq) :
    Leaves (fun r => Grows t r.2) (manyHost P U W s (.signer j (.key g off)) t) := by
  have self : Grows t t := fun _ _ _ h => h
  simp only [manyHost, Many.simHost]
  split
  next st e =>
    refine Leaves.map _ (Leaves.map _ ?_)
    simp only [Many.stepWith]
    split <;> (intro j' k es he; by_cases c : j' = j <;> simp_all [update_of_ne, Many.Slot.sessions])
  next p kk ss e =>
    refine Leaves.map _ (Leaves.map _ ?_)
    simp only [simStep]
    split <;> (intro j' k es he; by_cases c : j' = j <;> simp_all [update_of_ne, Many.Slot.sessions])
  · refine Leaves.map _ (Leaves.map _ ?_)
    exact Leaves.of_forall (fun _ => self) _
/-- Outside the fair flag, only the group and a clash count. -/
theorem inv_unfair {g0 : ℕ × ℕ} {d d' : Desk P I U} {t t' : Signers P} (h : Inv U g0 (d, t)) (fa : d.flag ≠ .fair)
    (eg : d'.grp = d.grp) (ef : d'.flag = d.flag) (gr : Grows t t') : Inv U g0 (d', t') :=
  ⟨eg.trans h.1, fun c => clash_grows gr (h.2.1 (ef ▸ c)), fun f => (fa (ef ▸ f)).elim⟩
/-- A target's Open keeps the invariant. -/
theorem inv_openTarget {g0 : ℕ × ℕ} {d : Desk P I U} {t : Signers P} {ℓ : ℕ} {r : Run I.PK P.b} (h : Inv U g0 (d, t))
    (e : d.s.2.runs ℓ = some r) (g : (r.p, rank r.L r.i) = g0) (S ds salt sum terms) :
    Leaves (fun q => Inv U g0 (q.1.2, q.2)) (below P I U W s (openTarget P I ℓ S ds salt sum terms r d) t) := by
  unfold openTarget
  rw [below_bind]
  refine Leaves.bind ((below_quiet s (quiet_boxed ..) t).and
    (leaves_below (leaves_boxed (leaves_via ((moves_open S ds salt sum terms r).and (open_ok S ds salt sum terms r)) _) _ _) t))
    fun y hy => ?_
  obtain ⟨ht, mv, ok⟩ := hy
  split
  next a o hy1 hy2 =>
    have ro : r.opened = none := ok (by rw [hy1]; rfl)
    simp only [below_bind]
    refine Leaves.bind (below_quiet s (Quiet.map _ (quiet_boxed ..)) _) fun y2 h2 => ?_
    refine Leaves.bind (below_quiet s (quiet_othersShare ..) _) fun y3 h3 => ?_
    by_cases fa : d.flag = .fair
    · obtain ⟨p, kk, ss, sl, -, ko, -, -⟩ := (h.2.2 fa).grp ℓ r e g
      obtain rfl := ko ro
      have sl' : y3.2.2.slots ℓ = some (.sim p none ss) := by rw [h3, h2, ht]; exact sl
      rw [below_many, many_key s sl']
      show Leaves _ (second (pure _) >>= _)
      rw [show second (pure _ : Prg _) = (pure _ : Prog (All P I) (All.Ans P I) _) from rfl, LawfulMonad.pure_bind]
      refine Leaves.bind (below_quiet s (quiet_showAs (U := U) y2.1 ℓ 0 (.share r.h r.i) r.cm _) _) fun y4 h4 => ?_
      show Inv U g0 (_, y4.2)
      have t3 : y3.2 = t := h3.trans (h2.trans ht)
      rw [h4, t3]
      exact inv_opened (r' := { y.1.1.2 with op := y4.1.1 }) h e g ⟨mv.1, mv.2.1, mv.2.2.1, mv.2.2.2⟩
        (show y.1.1.2.opened ≠ none by rw [hy2]; exact nofun) sl _ y4.1.2
    · rw [below_many]
      refine Leaves.bind (leaves_via (grows_many_key s _ _ _ _) _) fun y4 h4 => ?_
      refine Leaves.bind (below_quiet s (quiet_showAs (U := U) y2.1 ℓ 0 (.share r.h r.i) r.cm _) _) fun y5 h5 => ?_
      have t3 : y3.2 = t := h3.trans (h2.trans ht)
      show Inv U g0 (_, y5.2)
      refine inv_unfair h fa ?_ ?_ (fun j k es he => h5 ▸ h4 j k es (t3 ▸ he))
      · exact (holds_after ..).1.1
      · unfold Desk.after; rw [flag_raise, if_neg fun c => fa c.1]
  · show Inv U g0 (d.after (d.s.put ℓ y.1.1.2) y.1.2, y.2)
    rw [ht]
    have mv' : Moves (opens (Nilas.Move.open (P := P) (I := I) ℓ S ds salt sum terms) ℓ)
        (finishes (Nilas.Move.open (P := P) (I := I) ℓ S ds salt sum terms) ℓ) r y.1.1.2 :=
      ⟨mv.1, mv.2.1, fun n => ⟨⟨S, ds, salt, sum, terms, rfl⟩, (mv.2.2.1 n).2⟩, fun n => (mv.2.2.2 n).1.elim⟩
    have sd : (d.after (d.s.put ℓ y.1.1.2) y.1.2).s = d.s.put ℓ y.1.1.2 := (holds_after ..).2
    refine inv_same h (fun fa => ⟨by rw [sd]; exact Keep.put e mv' d.s.2.log, by rw [sd]; rfl, fun m le => ?_⟩) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sd] at le ⊢
      show update d.s.2.runs ℓ _ m = none
      rw [update_of_ne fun c => by subst c; rw [(h.2.2 fa).above m le] at e; cases e]
      exact (h.2.2 fa).above m le
    · exact (holds_after ..).1.1
    · unfold Desk.after; rw [keys_raise]
    · intro m ne; exfalso; apply ne; unfold Desk.after; rw [mus_raise]
    · intro f; unfold Desk.after at f; exact (fair_raise (by exact nofun) f).1
    · intro c; unfold Desk.after at c; have := clash_raise c; exact this
    · intro fa' m q hq gq tt kt
      have fa : d.flag = .fair := by unfold Desk.after at fa'; have := (fair_raise (by exact nofun) fa').1; exact this
      rw [sd] at hq
      change update d.s.2.runs ℓ (some y.1.1.2) m = some q at hq
      by_cases c : m = ℓ
      · subst c; rw [update_self] at hq; obtain rfl := Option.some.inj hq
        have hk : y.1.1.2.key = r.key := not_not.1 fun z => (mv.2.2.2 z).1
        obtain ⟨-, -, -, -, -, -, kt', -⟩ := (h.2.2 fa).grp m r e g
        exact kt' tt (hk ▸ kt)
      · rw [update_of_ne c] at hq
        obtain ⟨-, -, -, -, -, -, kt', -⟩ := (h.2.2 fa).grp m q hq gq
        exact kt' tt kt

/-! ## A target's Reveal, at a fixed table -/
theorem serve_route (J J' : Set (Handle P U)) (p : Code I.PK P.b α) (b : Box P U) :
    (p.via (routeOwn P I U)).serve (under Point.Ans (Veiled.lateHost J)) b =
      (p.via (routeOwn P I U)).serve (under Point.Ans (Veiled.lateHost J')) b := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun x => ih x b)
  | ask x k ih =>
    show ((routeOwn P I U x).bind fun r => (k r).via (routeOwn P I U)).serve _ b =
      ((routeOwn P I U x).bind fun r => (k r).via (routeOwn P I U)).serve _ b
    rw [Law.serve_bind, Law.serve_bind]
    have e : (routeOwn P I U x).serve (under Point.Ans (Veiled.lateHost J)) b =
        (routeOwn P I U x).serve (under Point.Ans (Veiled.lateHost J')) b := by
      cases x <;> rfl
    rw [e]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- Code with no draw gives its value at `tab`. -/
theorem ran_code {p : Code I.PK P.b α} (nd : NoDraw p) (J : Set (Handle P U)) (b : Box P U) (t : Signers P) :
    ∃ L, ran U W γ s (boxed P I U J (p.via (routeOwn P I U)) b) t =
      .pure ((eval (seen (tab γ t) b.cells) p, { b with lost := L }), t) := by
  obtain ⟨L, e, -⟩ := left_eval (tab γ t) U nd b
  refine ⟨L, ?_⟩
  rw [ran_boxed, serve_route J (mine P U U)]
  unfold left at e
  rw [e, PMF.pure_map]
theorem fixed_digest (t : Signers P) (pk : PK) (m : Bytes) :
    fixed (fun z => γ (.inr z)) (digest (look t.2.table) pk m) = .pure (muAt (fun x => tab γ t (.inl x)) pk m) := by
  unfold digest
  simp only [fixed_bind, fixed_look, PMF.pure_bind]
  rfl

/-- A session's request to a simulated signer with a key and a free slot, at a fixed table. -/
theorem many_open {t : Signers P} {ℓ : ℕ} {p : Fixed} {kk ss} (sl : t.2.slots ℓ = some (.sim p (some kk) ss)) {k : ℕ}
    (free : ss k = none) (lt : k < P.cap) (msg g o) :
    fixed (fun z => γ (.inr z)) (manyHost P U W s (.signer ℓ (ShortLived.Move.«open» k msg g o)) t) =
      let x := (signer P).form (image t.1.2 (p.h k) - scale (p.cs' k) kk.2)
      let mu := muAt (fun x => tab γ t (.inl x)) (PK.of t.1 kk.1) msg
      let tbl := update t.2.table (mu ++ w1Encode ((signer P).point o x)) (some (p.outs k))
      let sl' : Many.Slot (signer P) := .sim p (some kk) (update ss k (some ⟨mu, p.cs k, (p.h k).1, g⟩))
      .pure (some x, t.1, ⟨tbl, update t.2.slots ℓ (some sl'), t.2.shifts, t.2.next⟩) := by
  simp only [manyHost, Many.simHost, sl, simStep, free]
  rw [if_pos lt]
  simp only [fixed_map, fixed_bind, fixed_digest, PMF.pure_bind]
  rw [show ∀ v, fixed (fun z => γ (Sum.inr z)) (pure v : Prg _) = PMF.pure v from fun _ => rfl, PMF.pure_map, PMF.pure_map]
/-- A slot whose sessions extend the old ones. -/
theorem grows_slot {t : Signers P} {j : ℕ} {sl sl' : Many.Slot (signer P)} (e : t.2.slots j = some sl)
    (ext : ∀ k es, sl.sessions k = some es → sl'.sessions k = some es) (tbl) :
    Grows t (t.1, ⟨tbl, update t.2.slots j (some sl'), t.2.shifts, t.2.next⟩) := by
  intro j' k es he
  by_cases c : j' = j
  · subst c; rw [e] at he
    show (update t.2.slots j' (some sl') j').bind (·.sessions k) = some es
    rw [update_self]; exact ext k es he
  · show (update t.2.slots j (some sl') j').bind (·.sessions k) = some es
    rw [update_of_ne c]; exact he
theorem grows_refl (t : Signers P) : Grows t t := fun _ _ _ h => h
theorem stepWith_grows (hash : Bytes → Prg Out) (a : Rho × Mat) (m : ShortLived.Move (Pad P.b) (Mat × Pad P.b))
    (st : ShortLived.State (signer P)) :
    Leaves (fun r => ∀ k es, st.sessions k = some es → r.2.sessions k = some es) (Many.stepWith (signer P) hash a m st) := by
  cases m with
  | hash x => exact Leaves.map _ (Leaves.of_forall (fun _ _ _ h => h) _)
  | key r o => simp only [Many.stepWith]; split <;> exact fun _ _ h => h
  | «open» k msg g o =>
    simp only [Many.stepWith]
    split
    next t e =>
      split_ifs
      · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => fun k' es h => ?_
        show update st.sessions k _ k' = some es
        rw [update_of_ne fun c => by subst c; rw [e] at h; cases h]; exact h
      · exact fun _ _ h => h
    · exact fun _ _ h => h
  | answer k => simp only [Many.stepWith]; split <;> (try split_ifs) <;> exact fun _ _ h => h
theorem simStep_grows (a : Rho × Mat) (p : Fixed) (m : ShortLived.Move (Pad P.b) (Mat × Pad P.b)) (st : Sim) :
    Leaves (fun r => ∀ k es, st.sessions k = some es → r.2.sessions k = some es) (simStep (signer P) a p m st) := by
  cases m with
  | hash x => exact Leaves.map _ (Leaves.of_forall (fun _ _ _ h => h) _)
  | key r o => simp only [simStep]; split <;> exact fun _ _ h => h
  | «open» k msg g o =>
    simp only [simStep]
    split
    next t e =>
      split_ifs
      · refine leaves_seq _ fun _ => fun k' es h => ?_
        show update st.sessions k _ k' = some es
        rw [update_of_ne fun c => by subst c; rw [e] at h; cases h]; exact h
      · exact fun _ _ h => h
    · exact fun _ _ h => h
  | answer k => simp only [simStep]; split <;> (try split_ifs) <;> exact fun _ _ h => h
/-- The signers' sessions only grow under a signer's move. -/
theorem grows_signer (j : ℕ) (m : ShortLived.Move (Pad P.b) (Mat × Pad P.b)) (t : Signers P) :
    Leaves (fun r => Grows t r.2) (manyHost P U W s (.signer j m) t) := by
  simp only [manyHost, Many.simHost]
  split
  next st e => exact Leaves.map _ (Leaves.map _ ((stepWith_grows _ _ m st).mono fun r h =>
    grows_slot (sl' := .real r.2) e (fun k es h0 => h k es h0) _))
  next p kk ss e => exact Leaves.map _ (Leaves.map _ ((simStep_grows _ p m _).mono fun r h =>
    grows_slot (sl' := .sim p r.2.t r.2.sessions) e (fun k es h0 => h k es h0) _))
  · exact Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => grows_refl t) _))

theorem record_s (d : Desk P I U) (c ℓ n k) : (d.record c ℓ n k).s = d.s := by unfold Desk.record; rw [raise_s]
theorem record_grp (d : Desk P I U) (c ℓ n k) : (d.record c ℓ n k).grp = d.grp := by unfold Desk.record; rw [raise_grp]
theorem record_keys (d : Desk P I U) (c ℓ n k) : (d.record c ℓ n k).keys = d.keys := by unfold Desk.record; rw [keys_raise]
theorem record_mus (d : Desk P I U) (c ℓ n k) : (d.record c ℓ n k).mus =
    update d.mus ℓ (update (d.mus ℓ) k ((((d.s.2.runs ℓ).bind (·.nonces n)).bind (·.bound)).map (·.mu))) := by
  unfold Desk.record; rw [mus_raise]
theorem record_flag (d : Desk P I U) (c : Prop) (ℓ n k) : (d.record c ℓ n k).flag = d.flag ∨
    (d.flag = .fair ∧ (c ∧ ∃ ℓ' k', ℓ' ≠ ℓ ∧ d.InGroup ℓ' ∧ ((((d.s.2.runs ℓ).bind (·.nonces n)).bind (·.bound)).map (·.mu)).isSome ∧
      d.mus ℓ' k' = (((d.s.2.runs ℓ).bind (·.nonces n)).bind (·.bound)).map (·.mu)) ∧ (d.record c ℓ n k).flag = .clash) := by
  unfold Desk.record; rw [flag_raise]
  split_ifs with z
  · exact .inr ⟨z.1, z.2, rfl⟩
  · exact .inl rfl
/-- A target's Reveal that its signer took: the run and its signer have one more session, on one digest. -/
theorem inv_recorded {g0 : ℕ × ℕ} {d : Desk P I U} {t : Signers P} {ℓ : ℕ} {r r' : Run I.PK P.b} {tt u : Vec 6 Fq}
    {p : Fixed} {ss : ℕ → Option Session} {n : ℕ} {β : Binding P.b} {w op cm} {log} {b : Box P U} {tbl} {es : Session}
    (h : Inv U g0 (d, t)) (fa : d.flag = .fair) (e : d.s.2.runs ℓ = some r) (g : (r.p, rank r.L r.i) = g0)
    (sl : t.2.slots ℓ = some (.sim p (some (tt, u)) ss)) (ho : r'.opened = r.opened) (hk : r'.key = r.key)
    (hn : r'.nonces n = some ⟨w, op, cm, some β⟩) (hes : es.mu = β.mu) (c : Prop) (nc : ¬ c) :
    Inv U g0 (((d.after (Held.put (d.s.1, { d.s.2 with log := log }) ℓ r') b).raise c .lost).record True ℓ n r.count,
      t.1, ⟨tbl, update t.2.slots ℓ (some (.sim p (some (tt, u)) (update ss r.count (some es)))), t.2.shifts, t.2.next⟩) := by
  set D1 := (d.after (Held.put (d.s.1, { d.s.2 with log := log }) ℓ r') b).raise c .lost with hD1
  have F := h.2.2 fa
  have s1 : D1.s = Held.put (d.s.1, { d.s.2 with log := log }) ℓ r' := by rw [hD1, raise_s, (holds_after ..).2]
  have runs1 (m : ℕ) : D1.s.2.runs m = if m = ℓ then some r' else d.s.2.runs m := by
    rw [s1]; show update d.s.2.runs ℓ (some r') m = _
    by_cases cm : m = ℓ
    · subst cm; rw [update_self, if_pos rfl]
    · rw [update_of_ne cm, if_neg cm]
  have g1 : D1.grp = d.grp := by rw [hD1, raise_grp, (holds_after ..).1.1]
  have k1 : D1.keys = d.keys := by rw [hD1, keys_raise]; unfold Desk.after; rw [keys_raise]
  have m1 : D1.mus = d.mus := by rw [hD1, mus_raise]; unfold Desk.after; rw [mus_raise]
  have f1 : D1.flag = .fair ∨ D1.flag = .lost := by
    rw [hD1, flag_raise, if_neg fun z => nc z.2]; unfold Desk.after; rw [flag_raise]
    split_ifs
    · exact .inr rfl
    · exact .inl fa
  have mu1 : (((D1.s.2.runs ℓ).bind (·.nonces n)).bind (·.bound)).map (·.mu) = some β.mu := by
    rw [runs1, if_pos rfl]; simp [hn]
  set t' : Signers P := (t.1, ⟨tbl, update t.2.slots ℓ (some (.sim p (some (tt, u)) (update ss r.count (some es)))), t.2.shifts,
    t.2.next⟩)
  have slots' (m : ℕ) : t'.2.slots m = if m = ℓ then some (.sim p (some (tt, u)) (update ss r.count (some es))) else t.2.slots m := by
    show update t.2.slots ℓ _ m = _
    by_cases cm : m = ℓ
    · subst cm; rw [update_self, if_pos rfl]
    · rw [update_of_ne cm, if_neg cm]
  have sess' : ∀ m k es', (t'.2.slots m).bind (·.sessions k) = some es' ↔
      if m = ℓ then (update ss r.count (some es)) k = some es' else (t.2.slots m).bind (·.sessions k) = some es' := by
    intro m k es'; rw [slots']; split_ifs <;> rfl
  refine ⟨by rw [record_grp, g1]; exact h.1, fun cl => ?_, fun fa' => ?_⟩
  · -- a clash raised now: the other run's session and this one's
    rcases record_flag D1 True ℓ n r.count with z | z
    · rw [z] at cl; rcases f1 with f | f <;> rw [f] at cl <;> cases cl
    · obtain ⟨-, ⟨-, ℓ', k', ne, ⟨r2, e2, g2⟩, -, mk⟩, -⟩ := z
      rw [mu1, m1] at mk
      rw [runs1, if_neg ne] at e2
      rw [g1, h.1] at g2
      obtain ⟨p2, kk2, ss2, sl2, -, -, -, mu2⟩ := F.grp ℓ' r2 e2 (Option.some.inj g2).symm
      obtain ⟨es2, he2, me2⟩ := (mu2 k' β.mu).1 mk
      refine ⟨ℓ, ℓ', r.count, k', es, es2, ne.symm, ?_, ?_, hes.trans me2.symm⟩
      · rw [(sess' ℓ r.count es).2]; rw [if_pos rfl, update_self]
      · rw [(sess' ℓ' k' es2).2]; rw [if_neg ne, sl2]; exact he2
  · have fD1 : D1.flag = .fair := by
      rcases record_flag D1 True ℓ n r.count with z | z
      · exact z ▸ fa'
      · rw [z.2.2] at fa'; cases fa'
    have sD : (D1.record True ℓ n r.count).s = D1.s := record_s ..
    have kD : (D1.record True ℓ n r.count).keys = d.keys := (record_keys ..).trans k1
    have mD : (D1.record True ℓ n r.count).mus = update d.mus ℓ (update (d.mus ℓ) r.count (some β.mu)) := by
      rw [record_mus, mu1, m1]
    obtain ⟨p0, kk0, ss0, sl0, kq, ko, kt0, mu0⟩ := F.grp ℓ r e g
    rw [sl] at sl0
    obtain ⟨rfl, rfl, rfl⟩ : p = p0 ∧ some (tt, u) = kk0 ∧ ss = ss0 := by
      injection sl0 with h1; injection h1 with a b c; exact ⟨a, b, c⟩
    refine ⟨fun m le => ?_, ?_, fun m q hq => ?_, fun m lt nq => ?_, fun m q hq gq => ?_⟩
    · rw [sD, runs1]; rw [sD, s1] at le
      have : m ≠ ℓ := fun c => by subst c; rw [F.above m le] at e; cases e
      rw [if_neg this]; exact F.above m le
    · rw [sD, s1]; exact F.mat
    · rw [sD, runs1] at hq; split_ifs at hq with c
      · subst c; exact F.lt m r e
      · exact F.lt m q hq
    · rw [sD, runs1] at nq; split_ifs at nq with c
      obtain ⟨⟨p', e'⟩, kn, mn⟩ := F.fresh m lt nq
      refine ⟨⟨p', by rw [slots', if_neg c]; exact e'⟩, by rw [kD]; exact kn, fun k => ?_⟩
      rw [mD, update_of_ne c]; exact mn k
    · rw [sD, runs1] at hq
      split_ifs at hq with c
      · subst c; obtain rfl := Option.some.inj hq
        refine ⟨p, some (tt, u), update ss r.count (some es), by rw [slots', if_pos rfl], by rw [kD]; exact kq,
          fun o => ko (ho ▸ o), fun t2 k2 => by rw [kD]; exact kt0 t2 (hk ▸ k2), fun k μ => ?_⟩
        rw [mD, update_self]
        by_cases ck : k = r.count
        · subst ck; rw [update_self, update_self]
          exact ⟨fun z => ⟨es, rfl, hes.trans (Option.some.inj z)⟩, fun ⟨es', he', me'⟩ => by
            rw [← Option.some.inj he', hes] at me'; rw [me']⟩
        · rw [update_of_ne ck, update_of_ne ck]; exact mu0 k μ
      · obtain ⟨p2, kk2, ss2, sl2, kq2, ko2, kt2, mu2⟩ := F.grp m q hq gq
        refine ⟨p2, kk2, ss2, by rw [slots', if_neg c]; exact sl2, by rw [kD]; exact kq2, ko2,
          fun t2 k2 => by rw [kD]; exact kt2 t2 k2, fun k μ => ?_⟩
        rw [mD, update_of_ne c]; exact mu2 k μ

/-- A step that changed nothing of the run but the box. -/
theorem inv_after_same {g0 : ℕ × ℕ} {d : Desk P I U} {t : Signers P} {ℓ : ℕ} {r : Run I.PK P.b} (h : Inv U g0 (d, t))
    (e : d.s.2.runs ℓ = some r) (b : Box P U) : Inv U g0 (d.after (d.s.put ℓ r) b, t) := by
  have pe : d.s.put ℓ r = d.s := by
    show (d.s.1, { d.s.2 with runs := update d.s.2.runs ℓ (some r) }) = d.s
    rw [← e, update_eq_self]
  rw [pe]
  refine inv_same (x := Nilas.Move.corrupt (P := P) (I := I) 0) h (fun fa => ⟨by rw [(holds_after ..).2]; exact .refl .., by rw [(holds_after ..).2],
    by rw [(holds_after ..).2]; exact (h.2.2 fa).above⟩) (holds_after ..).1.1 ?_ ?_ ?_ ?_ ?_
  · unfold Desk.after; rw [keys_raise]
  · intro m ne; exfalso; apply ne; unfold Desk.after; rw [mus_raise]
  · intro f; unfold Desk.after at f; exact (fair_raise (by exact nofun) f).1
  · intro c; unfold Desk.after at c; have := clash_raise c; exact this
  · intro fa' m q hq gq tt kt
    have fa : d.flag = .fair := by unfold Desk.after at fa'; have := (fair_raise (by exact nofun) fa').1; exact this
    rw [(holds_after ..).2] at hq
    obtain ⟨-, -, -, -, -, -, kt', -⟩ := (h.2.2 fa).grp m q hq gq
    exact kt' tt kt

set_option maxRecDepth 8000 in
/-- A target's Reveal keeps the invariant, at each fixed table. -/
theorem inv_revealT {g0 : ℕ × ℕ} {d : Desk P I U} {t : Signers P} {ℓ : ℕ} {r : Run I.PK P.b} (h : Inv U g0 (d, t))
    (e : d.s.2.runs ℓ = some r) (g : (r.p, rank r.L r.i) = g0) (n salt ds sum ctx M) {q}
    (hq : q ∈ (ran U W γ s ((fun y => (y.1, if y.1.isOk then y.2.record (0 ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count else y.2)) <$>
      revealTarget P I ℓ n salt ds sum ctx M r d) t).support) : Inv U g0 (q.1.2, q.2) := by
  rw [ran_map] at hq
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
  unfold revealTarget at hy
  rw [ran_bind] at hy
  obtain ⟨y1, hy1, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨L, hL⟩ := ran_code γ s (noDraw_reveal (a := d.s.1.1) n salt ds sum ctx M r) ∅ d.b t
  rw [hL] at hy1
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy1
  rcases eval_reveal (a := d.s.1.1) (seen (tab γ t) d.b.cells) n salt ds sum ctx M r with ⟨err, he⟩ | ⟨k, tt, en, hk, ht, hn, hlen, hb, hds, hcount, he⟩
  · simp only [he] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact inv_after_same h e _
  · simp only [he, hk, update_self] at hy
    rw [ran_bind] at hy
    obtain ⟨y2, hy2, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    have t2 : y2.2 = t := support_leaves γ (below_quiet s (Quiet.map _ (quiet_boxed ..)) t) y2 hy2
    rw [ran_bind] at hy
    obtain ⟨y3, hy3, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    have t3 : y3.2 = t := (support_leaves γ (below_quiet s (quiet_othersNonce ..) _) y3 hy3).trans t2
    rw [ran_bind, t3] at hy
    obtain ⟨y4, hy4, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [ran_bind] at hy
    obtain ⟨y5, hy5, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    have t5 : y5.2 = y4.2 := support_leaves γ (below_quiet s (quiet_showAs (U := U) y2.1 ℓ (n + 1) (.nonce k.kid r.i) en.cm _) _) y5 hy5
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    rw [ran_many] at hy4
    simp only [Except.isOk, Except.toBool, if_true]
    have grpOf : ∀ (D : Desk P I U) c, (((d.after D.s D.b).raise c .lost).record (0 ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count).grp = some g0 :=
      fun D c => by rw [record_grp, raise_grp, (holds_after ..).1.1]; exact h.1
    by_cases fa : d.flag = .fair
    · have F := h.2.2 fa
      obtain ⟨p, kk, ss, sl, kq, ko, kt, mu⟩ := F.grp ℓ r e g
      have kk' : kk.map (·.1) = some tt := kq ▸ kt tt ht
      obtain ⟨⟨tt', u⟩, rfl⟩ := Option.isSome_iff_exists.1 (by simpa using congrArg Option.isSome kk')
      obtain rfl : tt' = tt := Option.some.inj kk'
      have inG : (0 ≤ ℓ ∧ d.InGroup ℓ) = True := eq_true ⟨Nat.zero_le _, r, e, by rw [h.1, g]⟩
      by_cases free : ss r.count = none
      · rw [many_open γ s sl free hcount] at hy4
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hy4
        rw [t5, inG]
        refine inv_recorded (r := r) h fa e g sl ?_ ?_ (update_self ..) ?_ _ (Option.some_ne_none _)
        · exact hk.symm
        · rfl
        · show muAt (fun x => tab γ t (Sum.inl x)) (PK.of t.1 tt') (formatted ctx M) =
            muAt (seen (tab γ t) d.b.cells) (PK.of d.s.1.1 tt') (formatted ctx M)
          rw [F.mat]; unfold muAt; rfl
      · obtain ⟨es0, hes0⟩ := Option.ne_none_iff_exists'.1 free
        have sl2 : t.2.slots ℓ = some (.sim p (some (tt', u)) ss) := sl
        simp only [manyHost, Many.simHost, sl2, simStep, hes0, fixed_map] at hy4
        obtain ⟨z4, hz4, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy4
        obtain ⟨z3, hz3, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz4
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hz3
        have fl : ∀ (D : Desk P I U) (c : Prop), c → D.flag = .fair ∨ D.flag = .lost →
            ((D.raise c .lost).record (0 ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count).flag = .lost := by
          intro D c hc hD
          have : (D.raise c .lost).flag = .lost := by
            rw [flag_raise]; split_ifs with z
            · rfl
            · rcases hD with f | f
              · exact (z ⟨f, hc⟩).elim
              · exact f
          rcases record_flag (D.raise c .lost) (0 ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count with z | z
          · rw [z, this]
          · rw [this] at z; cases z.1
        have hD : ∀ s' b', (d.after s' b').flag = .fair ∨ (d.after s' b').flag = .lost := by
          intro s' b'; unfold Desk.after; rw [flag_raise]; split_ifs
          · exact .inr rfl
          · exact .inl fa
        refine ⟨by rw [record_grp, raise_grp, (holds_after ..).1.1]; exact h.1, fun c => ?_, fun f => ?_⟩
        · rw [fl _ _ rfl (hD _ _)] at c; cases c
        · rw [fl _ _ rfl (hD _ _)] at f; cases f
    · have gr : Grows t y4.2 := support_leaves _ (grows_signer s ℓ _ t) y4 hy4
      refine inv_unfair h fa (by rw [record_grp, raise_grp, (holds_after ..).1.1]) ?_ (t5 ▸ gr)
      have af : ∀ s' b', (d.after s' b').flag = d.flag := by
        intro s' b'; unfold Desk.after; rw [flag_raise, if_neg fun z => fa z.1]
      have rf : ∀ s' b' (c : Prop), ((d.after s' b').raise c .lost).flag = d.flag := by
        intro s' b' c; rw [flag_raise, if_neg fun z => fa ((af _ _) ▸ z.1), af]
      have recF : ∀ s' b' (c : Prop), (((d.after s' b').raise c .lost).record (0 ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count).flag = d.flag := by
        intro s' b' c
        rcases record_flag ((d.after s' b').raise c .lost) (0 ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count with z | z
        · rw [z, rf]
        · exact (fa ((rf _ _ _) ▸ z.1)).elim
      exact recF _ _ _

theorem raise_false (d : Desk P I U) (f : Flag) : d.raise False f = d := by unfold Desk.raise; rw [if_neg fun z => z.2]
/-- A move that finishes no run changes no key: a group run with a key has it in the desk. -/
theorem keys_kept {g0 : ℕ × ℕ} {x : Move P I} {d : Desk P I U} {t : Signers P} (h : Inv U g0 (d, t)) (fa : d.flag = .fair)
    {y : Held P I} (k : Keep U x d.s.2 y.2) {ℓ r'} (e : y.2.runs ℓ = some r') (g : (r'.p, rank r'.L r'.i) = g0) {tt}
    (kt : r'.key = some tt) (nf : ¬ finishes x ℓ) : d.keys ℓ = some tt := by
  cases c : d.s.2.runs ℓ with
  | none => rw [(k.new ℓ r' e c).2.2.2] at kt; cases kt
  | some r =>
    obtain ⟨r2, e2, m⟩ := k.old ℓ r c
    rw [e] at e2; obtain rfl := Option.some.inj e2
    have hk : r'.key = r.key := not_not.1 fun z => nf (m.2.2.2 z).1
    obtain ⟨-, -, -, -, -, -, kt', -⟩ := (h.2.2 fa).grp ℓ r c (by rw [← m.1, ← m.2.1]; exact g)
    exact kt' tt (hk ▸ kt)
/-- A plain step with nothing after it. -/
theorem inv_plain0 {g0 : ℕ × ℕ} {J : Set (Handle P U)} {x : Move P I} {d : Desk P I U} {t : Signers P} {r}
    (h : Inv U g0 (d, t)) (hr : r ∈ (ran U W γ s (plain P I J x d) t).support) (nf : ∀ ℓ, ¬ finishes x ℓ) :
    Inv U g0 (r.1.2, r.2) := by
  have := inv_plain γ s h hr (fun _ => False) fun fa y k ℓ r' e g tt kt ne b => ne (keys_kept h fa k e g kt (nf ℓ))
  rwa [raise_false] at this

/-- A Reveal's digest kept for a run outside the group. -/
theorem inv_record_other {g0 : ℕ × ℕ} {D : Desk P I U} {t : Signers P} {ℓ n k : ℕ} {c : Prop} (h : Inv U g0 (D, t)) (nc : ¬ c)
    (hℓ : ∀ r, D.s.2.runs ℓ = some r → (r.p, rank r.L r.i) ≠ g0) (hex : D.s.2.runs ℓ ≠ none) : Inv U g0 (D.record c ℓ n k, t) := by
  have fl : (D.record c ℓ n k).flag = D.flag := by
    rcases record_flag D c ℓ n k with z | z
    · exact z
    · exact (nc z.2.1.1).elim
  refine inv_same (x := Nilas.Move.corrupt (P := P) (I := I) 0) h (fun fa => ⟨by rw [record_s]; exact .refl .., by rw [record_s],
    by rw [record_s]; exact (h.2.2 fa).above⟩) (record_grp ..) (record_keys ..) ?_ (fun f => fl ▸ f) (fun f => fl ▸ f) ?_
  · intro m ne
    rw [record_mus] at ne
    by_cases cm : m = ℓ
    · subst cm
      obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 hex
      exact ⟨r, by rw [record_s]; exact e, hℓ r e⟩
    · exact (ne (update_of_ne cm ..)).elim
  · intro fa' m q hq gq tt kt
    rw [record_s] at hq
    obtain ⟨-, -, -, -, -, -, kt', -⟩ := (h.2.2 (fl ▸ fa')).grp m q hq gq
    exact kt' tt kt
/-- A Reveal of a corrupt party's run passes nothing. -/
theorem reveal_corrupt {s' : Held P I} {ℓ : ℕ} {r : Run I.PK P.b} (e : s'.2.runs ℓ = some r) (c : r.p ∈ s'.2.corrupt)
    (n salt ds sum ctx M) : Leaves (fun y => y.1.isOk = false) (boxHost P I U (.reveal ℓ n salt ds sum ctx M) s') := by
  simp only [boxHost, e, if_pos c]; rfl
/-- A simulated signer's answer leaves the signers. -/
theorem many_answer {t : Signers P} {ℓ : ℕ} {p : Fixed} {kk ss} (sl : t.2.slots ℓ = some (.sim p kk ss)) (k : ℕ) :
    Leaves (fun r => r.2 = t) (manyHost P U W s (.signer ℓ (.answer k)) t) := by
  have key : ((t.1, ⟨t.2.table, update t.2.slots ℓ (some (.sim p kk ss)), t.2.shifts, t.2.next⟩) : Signers P) = t := by
    rw [← sl, update_eq_self]
  simp only [manyHost, Many.simHost, sl, simStep]
  refine Leaves.map _ (Leaves.map _ ?_)
  split <;> (try split_ifs) <;> exact key

/-! ## Step F: every move keeps the invariant -/
theorem inGroup_of {g0 : ℕ × ℕ} {d : Desk P I U} (hg : d.grp = some g0) {ℓ r} (e : d.s.2.runs ℓ = some r)
    (h : d.InGroup ℓ) : (r.p, rank r.L r.i) = g0 := by
  obtain ⟨r', e', g'⟩ := h; rw [e] at e'; obtain rfl := Option.some.inj e'; rw [hg] at g'; exact (Option.some.inj g').symm
theorem step_inv {g0 : ℕ × ℕ} (x : Move P I) {d : Desk P I U} {t : Signers P} (h : Inv U g0 (d, t)) {q}
    (hq : q ∈ (ran U W γ s (host P I ∅ 0 0 x d) t).support) : Inv U g0 (q.1.2, q.2) := by
  have nf (y : Move P I) (hy : ∀ ℓ ops, y ≠ .finish ℓ ops) : ∀ ℓ, ¬ finishes y ℓ := fun ℓ ⟨ops, e⟩ => hy ℓ ops e
  cases x with
  | point x =>
    simp only [host] at hq
    rw [ran_map, ran_boxed, PMF.map_comp] at hq
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    exact h
  | offer p L i =>
    simp only [host] at hq
    rw [ran_map] at hq
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    have I1 := inv_plain0 γ s h hy (nf _ fun _ _ => nofun)
    have gn : ¬ (d.grp = none ∧ d.s.2.next = 0) := fun z => by rw [h.1] at z; cases z.1
    have gr : y.1.2.grp = d.grp := by
      obtain ⟨y', -, rfl, -⟩ := mem_plain γ s hy
      exact (holds_after ..).1.1
    simp only [if_neg gn]
    split_ifs
    · rw [← gr]; exact I1
    · exact I1
  | «open» ℓ S ds salt sum terms =>
    simp only [host] at hq
    split at hq
    next r e =>
      split_ifs at hq with c
      · exact support_leaves γ (inv_openTarget s h e (inGroup_of h.1 e c.2.1) S ds salt sum terms) q hq
      · exact inv_plain0 γ s h hq (nf _ fun _ _ => nofun)
    · exact inv_plain0 γ s h hq (nf _ fun _ _ => nofun)
  | commit ℓ => exact inv_plain0 γ s h hq (nf _ fun _ _ => nofun)
  | finish ℓ ops =>
    simp only [host] at hq
    rw [ran_map] at hq
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    refine inv_plain γ s h hy (fun D => 0 ≤ ℓ ∧ d.InGroup ℓ ∧ ∃ t, (D.s.2.runs ℓ).bind (·.key) = some t ∧ d.keys ℓ ≠ some t)
      fun fa y' k m r' e g tt kt ne b => ?_
    by_cases cm : m = ℓ
    · subst cm
      cases c0 : d.s.2.runs m with
      | none => rw [(k.new m r' e c0).2.2.2] at kt; cases kt
      | some r0 =>
        obtain ⟨r2, e2, mv⟩ := k.old m r0 c0
        rw [e] at e2; obtain rfl := Option.some.inj e2
        refine ⟨Nat.zero_le _, ⟨r0, c0, by rw [h.1, ← mv.1, ← mv.2.1, g]⟩, tt, ?_, ne⟩
        rw [(holds_after ..).2, e]; exact kt
    · exact (ne (keys_kept h fa k e g kt fun ⟨o, z⟩ => cm (by cases z; rfl))).elim
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host] at hq
    split at hq
    next r e =>
      split_ifs at hq with c
      · exact inv_revealT γ s h e (inGroup_of h.1 e c.2.1) n salt ds sum ctx M hq
      · rw [ran_map] at hq
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
        have I1 := inv_plain0 γ s h hy (nf _ fun _ _ => nofun)
        dsimp only
        split_ifs with ok
        · by_cases gq : d.InGroup ℓ
          · -- a corrupt party's Reveal passes nothing
            exfalso
            have cr : r.p ∈ d.s.2.corrupt := not_not.1 fun z => c ⟨Nat.zero_le _, gq, z⟩
            obtain ⟨y', -, rfl, hy'⟩ := mem_plain γ s hy
            have := support_leaves _ (leaves_out (reveal_corrupt (U := U) e cr n salt ds sum ctx M) _ _) y' hy'
            rw [this] at ok; cases ok
          · obtain ⟨y', -, rfl, hy'⟩ := mem_plain γ s hy
            have cl := (support_leaves _ (leaves_out (calm_boxHost (U := U) (.reveal ℓ n salt ds sum ctx M) nofun d.s) _ _)
              y' hy').1
            have w := cl.1.who ℓ
            simp only [Nilas.U.who, e, Option.map_some] at w
            have sd : (d.after y'.1.2 y'.2).s = y'.1.2 := (holds_after ..).2
            refine inv_record_other I1 (fun z => gq z.2) (fun r' e' g' => gq ⟨r, e, ?_⟩) ?_
            · rw [sd] at e'; rw [e', Option.map_some] at w
              rw [h.1, ← Option.some.inj w, g']
            · rw [sd]; intro n0; rw [n0, Option.map_none] at w; cases w
        · exact I1
    · exact inv_plain0 γ s h hq (nf _ fun _ _ => nofun)
  | answer ℓ n ops =>
    simp only [host] at hq
    rw [ran_bind] at hq
    obtain ⟨y, hy, hq⟩ := (PMF.mem_support_bind_iff ..).1 hq
    have I1 := inv_plain0 γ s h hy (nf _ fun _ _ => nofun)
    split_ifs at hq with c
    · rw [ran_bind, ran_many] at hq
      obtain ⟨z, hz, hq⟩ := (PMF.mem_support_bind_iff ..).1 hq
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hq
      by_cases fa : y.1.2.flag = .fair
      · obtain ⟨r, e, g⟩ := c.2.1
        obtain ⟨y', -, ey, hy'⟩ := mem_plain γ s hy
        have cl := (support_leaves _ (leaves_out (calm_boxHost (U := U) (.answer ℓ n ops) nofun d.s) _ _) y' hy').1
        have w := cl.1.who ℓ
        simp only [Nilas.U.who, e, Option.map_some] at w
        obtain ⟨r', e'⟩ : ∃ r', y'.1.2.2.runs ℓ = some r' := by
          cases c0 : y'.1.2.2.runs ℓ with
          | none => rw [c0, Option.map_none] at w; cases w
          | some r' => exact ⟨r', rfl⟩
        rw [e', Option.map_some] at w
        have sy : y.1.2.s = y'.1.2 := by rw [ey]; exact (holds_after ..).2
        obtain ⟨p0, kk, ss, sl, -⟩ := (I1.2.2 fa).grp ℓ r' (by rw [sy]; exact e')
          (by rw [Option.some.inj w]; rw [h.1] at g; exact (Option.some.inj g).symm)
        have := support_leaves _ (many_answer s sl (d.slots ℓ n)) z hz
        show Inv U g0 (y.1.2, z.2)
        rw [this]; exact I1
      · exact inv_unfair I1 fa rfl rfl (support_leaves _ (grows_signer s ℓ _ y.2) z hz)
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hq; exact I1
  | corrupt p =>
    simp only [host] at hq
    rw [ran_map] at hq
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    exact inv_plain γ s h hy (fun _ => d.grp.map (·.1) = some p)
      fun fa y' k m r' e g tt kt ne b => (ne (keys_kept h fa k e g kt fun ⟨o, z⟩ => by cases z)).elim
  | other p ctx M => exact inv_plain0 γ s h hq (nf _ fun _ _ => nofun)

/-! ## Step F: the verdict at a fixed table -/
theorem fixed_via_look (tbl : Bytes → Option Out) (p : Prg α) :
    fixed (fun y => γ (.inr y)) (p.via (look tbl)) = fixed (fun y => (tbl y).getD (γ (.inr y))) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih =>
    show fixed _ (look tbl y >>= fun r => (k r).via (look tbl)) = _
    have fl : fixed (fun z => γ (.inr z)) (look tbl y) = .pure ((tbl y).getD (γ (.inr y))) := by
      unfold look; cases tbl y <;> rfl
    rw [fixed_bind, fl, PMF.pure_bind]
    exact ih _
theorem ran_via_hash (p : Prg α) (t : Signers P) :
    ran U W γ s (p.via fun y => many P I (.hash y)) t = (fixed (fun y => (t.2.table y).getD (γ (.inr y))) p).map (·, t) := by
  induction p with
  | ret a => show PMF.pure (a, t) = PMF.map _ (PMF.pure a); exact (PMF.pure_map (fun x => (x, t)) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    show ran U W γ s (many P I (.hash y) >>= fun r => (k r).via _) t = _
    rw [ran_bind, ran_many]
    simp only [manyHost, Many.simHost, fixed_map, Functor.map_map, fixed_look, PMF.pure_map, PMF.pure_bind]
    exact ih _
theorem winsWith_sessions (S : Signer) (hash : Bytes → Prg Out) (a : Rho × Mat) (out : Bytes × List Sig) (t) {s1 s2 : ℕ → Option Session}
    (h : ∀ k μ, (∃ e ∈ s1 k, e.mu = μ) ↔ (∃ e ∈ s2 k, e.mu = μ)) :
    winsWith S hash a out t s1 = winsWith S hash a out t s2 := by
  unfold winsWith
  cases t with
  | none => rfl
  | some t => simp only [h]

theorem pure_decide_le {V R : Prop} [Decidable V] [Decidable R] (k : V → R) :
    (PMF.pure (decide V) : PMF Bool) true ≤ (PMF.pure (decide R) : PMF Bool) true := by
  by_cases hv : V
  · rw [decide_eq_true (k hv)]; exact (PMF.coe_le_one _ _).trans (by simp)
  · rw [decide_eq_false hv]; simp
theorem noDraw_winsWith (a : Rho × Mat) (out : Bytes × List Sig) (t) (ss : ℕ → Option Session) :
    NoDraw (winsWith (signer P) call a out t ss) := by
  have hh (y : Bytes) : NoDraw (call y : Prg Out) := noDraw_call _
  unfold winsWith
  cases t with
  | none => trivial
  | some t =>
    exact noDraw_bind (noDraw_mapM fun sg => (noDraw_accepts hh ..).2) fun _ => noDraw_bind (noDraw_mapM fun sg =>
      noDraw_map _ (noDraw_accepts hh ..).1) fun _ => noDraw_bind (noDraw_bind (hh _) fun _ => noDraw_bind (hh _) fun _ => trivial)
        fun _ => trivial
/-- With the fair flag, the verdict's win is the win of `ShortLived.Many`; a clash is a clash of its signers. -/
theorem last_le {g0 : ℕ × ℕ} {n : ℕ} (o : Output I) (e : Desk P I U × Signers P) (h : Inv U g0 e) :
    fixed γ (below P I U W s (last P I n o e.1) e.2 >>= fun r => second (pure (decide r.1.1))) true ≤
      fixed γ (below P I U W s (last P I n o e.1) e.2 >>= fun r =>
        second ((fun b => decide b) <$> ((· ∨ Many.Plan.Clash r.2.2) <$> Many.winsOn (signer P) r.2.1 (r.1.2, r.2.2)))) true := by
  obtain ⟨d, t⟩ := e
  rw [fixed_bind, fixed_bind]
  show ((ran U W γ s (last P I n o d) t).bind _) true ≤ ((ran U W γ s (last P I n o d) t).bind _) true
  unfold last
  simp only [ran_bind]
  rw [ran_side, PMF.pure_bind, ran_via_hash, fixed_eval (h := noDraw_winsWith ..), PMF.pure_map, PMF.pure_bind, ran_pure,
    PMF.pure_bind, PMF.pure_bind]
  simp only [fixed_second, Many.winsOn, Many.wins, ← Many.Plan.winsWith_via (signer P) (look _), fixed_map]
  rw [fixed_via_look, fixed_eval (h := noDraw_winsWith ..), PMF.pure_map, PMF.pure_map]
  generalize hN : List.find? _ (List.range U) = N
  show PMF.pure _ true ≤ PMF.pure _ true
  have key : ((∃ g ∈ groups n, d.grp = some g) ∧ (d.flag = .clash ∨ d.flag = .fair ∧ Hop.eval (fun y => (t.2.table y).getD
      (γ (Sum.inr y))) (winsWith (signer P) call d.s.1.1 (formatted o.ctx o.M, shown o d.grp) (N.bind fun a => (d.s.2.runs a).bind
        fun x => x.key) fun k => Option.map (fun x => ({ mu := x, c := 0, y := 0, g := 0 } : Session)) (d.mus (N.getD 0) k)))) →
      (Hop.eval (fun y => (t.2.table y).getD (γ (Sum.inr y))) (winsWith (signer P) call t.1 (formatted o.ctx o.M, shown o d.grp)
        ((t.2.slots (N.getD 0)).bind fun a => a.key) fun k => (t.2.slots (N.getD 0)).bind fun a => a.sessions k) ∨
        Many.Plan.Clash t.2) := by
    rintro ⟨-, cl | ⟨fa, w⟩⟩
    · exact .inr (h.2.1 cl)
    · left
      have F := h.2.2 fa
      cases N with
      | none => exact (w : False).elim
      | some ℓ =>
        have pℓ := List.find?_some hN
        obtain ⟨⟨r, e, g⟩, -⟩ := of_decide_eq_true pℓ
        rw [h.1] at g
        obtain ⟨p, kk, ss, sl, kq, ko, kt, mu⟩ := F.grp ℓ r e (Option.some.inj g).symm
        have sl2 : t.2.slots ℓ = some (.sim p kk ss) := sl
        cases hk : r.key with
        | none =>
          have w' : Hop.eval (fun y => (t.2.table y).getD (γ (Sum.inr y))) (winsWith (signer P) call d.s.1.1
              (formatted o.ctx o.M, shown o d.grp) none fun k => Option.map (fun x => ({ mu := x, c := 0, y := 0, g := 0 } : Session))
                (d.mus ℓ k)) := by simpa [e, hk] using w
          exact (w' : False).elim
        | some tt =>
          have kt' := kt tt hk
          rw [kq] at kt'
          obtain ⟨⟨tt', u⟩, rfl⟩ := Option.isSome_iff_exists.1 (by simpa using congrArg Option.isSome kt')
          obtain rfl : tt' = tt := Option.some.inj kt'
          have w' : Hop.eval (fun y => (t.2.table y).getD (γ (Sum.inr y))) (winsWith (signer P) call d.s.1.1
              (formatted o.ctx o.M, shown o d.grp) (some tt') fun k => Option.map (fun x => ({ mu := x, c := 0, y := 0, g := 0 } : Session))
                (d.mus ℓ k)) := by simpa [e, hk] using w
          rw [F.mat, winsWith_sessions (signer P) call t.1 _ _ (s2 := ss) fun k μ => ?_] at w'
          · simp only [Option.getD_some, sl2, Option.bind_some, Many.Slot.key, Option.map_some]
            exact w'
          · simp only [Option.mem_def, Option.map_eq_some_iff]
            rw [← (mu k μ)]
            constructor
            · rintro ⟨e, ⟨x, hx, rfl⟩, rfl⟩; exact hx
            · intro hm; exact ⟨_, ⟨μ, hm, rfl⟩, rfl⟩
  exact @pure_decide_le _ _ (Classical.propDecidable _) (Classical.propDecidable _) key

/-! ## Step F: the start -/
theorem leaves_idealSlot (key : Vec 6 Fq → Vec 6 Fq × Vec 6 Fq) (shift : Vec 5 ℤ) :
    Leaves (fun m => ∃ p, m.1 = (.sim p none fun _ => none : Many.Slot (signer P))) (Many.idealSlot (signer P) W key shift) := by
  unfold Many.idealSlot
  refine leaves_seq _ fun x => ?_
  obtain ⟨outs, cs⟩ := x
  exact leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨_, rfl⟩
/-- The signers that the first step makes are fresh. -/
theorem leaves_news (k : ℕ) (t : Signers P) (hk : t.2.next + k ≤ U)
    (ht : ∀ ℓ < t.2.next, ∃ p, t.2.slots ℓ = some (.sim p none fun _ => none)) :
    Leaves (fun r => r.2.1 = t.1 ∧ r.2.2.next = t.2.next + k ∧ ∀ ℓ < r.2.2.next, ∃ p, r.2.2.slots ℓ = some (.sim p none fun _ => none))
      (below P I U W 0 (each k fun _ => many P I .new) t) := by
  induction k generalizing t with
  | zero => exact ⟨rfl, rfl, ht⟩
  | succ k ih =>
    simp only [each]
    rw [below_bind, below_many]
    refine Leaves.bind (P := fun r => r.2.1 = t.1 ∧ r.2.2.next = t.2.next + 1 ∧
      ∀ ℓ < r.2.2.next, ∃ p, r.2.2.slots ℓ = some (.sim p none fun _ => none)) ?_ fun y hy => ?_
    · refine leaves_via ?_ _
      simp only [manyHost, Many.simHost, if_pos (show t.2.next < U by omega)]
      refine Leaves.map _ (Leaves.bind (P := fun m => ∃ p, m.1 = (.sim p none fun _ => none : Many.Slot (signer P))) ?_
        fun m hm => ?_)
      · simp only [Many.Plan.makeAt, if_neg (Nat.not_lt_zero _)]
        exact leaves_seq _ fun _ => leaves_idealSlot (W := W) _ _
      · refine ⟨rfl, rfl, fun ℓ lt => ?_⟩
        show ∃ p, update t.2.slots t.2.next (some m.1) ℓ = _
        by_cases c : ℓ = t.2.next
        · subst c; rw [update_self]; obtain ⟨p, hp⟩ := hm; exact ⟨p, by rw [hp]⟩
        · rw [update_of_ne c]; exact ht ℓ (by have : ℓ < t.2.next + 1 := lt; omega)
    · rw [below_bind]
      refine Leaves.bind (ih y.2 (by rw [hy.2.1]; omega) hy.2.2) fun z hz => ?_
      exact ⟨hz.1.trans hy.1, by rw [hz.2.1, hy.2.1]; omega, hz.2.2⟩

theorem quiet_via_hash (p : Prg α) : Quiet (p.via fun y => many P I (.hash y)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask y k ih => exact ⟨⟨y, rfl⟩, fun r => ih r⟩
theorem quiet_each (n : ℕ) {f : Fin n → Low P I α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Quiet.bind (h 0) fun _ => Quiet.bind (ih fun i => h i.succ) fun _ => trivial
/-- The invariant holds from the start. -/
theorem start_inv {g0 : ℕ × ℕ} (n : ℕ) : Leaves (fun y => Inv U g0 y.2) (startAt P I U W n (some g0) 0) := by
  refine Leaves.bind (P := fun y => y.2.1 = y.1 ∧ y.2.2 = .empty) ?_ fun y hy => ?_
  · exact leaves_via (leaves_seq _ fun _ => leaves_pure ⟨rfl, rfl⟩) _
  · refine Leaves.map _ ?_
    unfold first
    rw [below_bind]
    refine Leaves.bind (leaves_news (U := U) (W := W) (I := I) U y.2 (by rw [hy.2]; exact le_of_eq (Nat.zero_add U))
      (by rw [hy.2]; intro ℓ h; exact absurd h (Nat.not_lt_zero _))) fun z hz => ?_
    rw [below_bind]
    refine Leaves.bind (below_quiet 0 (quiet_each _ fun _ => quiet_via_hash _) _) fun w hw => ?_
    show Inv U g0 (_, w.2)
    rw [hw]
    have nz : z.2.2.next = U := by rw [hz.2.1, hy.2]; exact Nat.zero_add U
    refine ⟨rfl, fun c => (by cases c), fun _ => ⟨fun _ _ => rfl, ?_, fun _ _ e => (by cases e), fun ℓ lt _ => ?_,
      fun _ _ e => (by cases e)⟩⟩
    · show y.1 = z.2.1; rw [hz.1, hy.1]
    · obtain ⟨p, hp⟩ := hz.2.2 ℓ (by rw [nz]; exact lt)
      exact ⟨⟨p, hp⟩, rfl, fun _ => rfl⟩

/-! ## Step F -/
theorem closes : Closes := by
  intro P I U W n 𝒜 g
  rw [worth_on, toCoreU, endGame_on, comp_on]
  refine on_le_until _ (fun _ => False) (fun γ s t => s = t ∧ Inv U g s) (fun γ F F' H => ?_) (fun _ _ _ b => b.elim)
    (fun _ _ _ b => b.elim) (fun γ x s t F F' R _ _ H => ?_) (fun γ o s t R _ => ?_) 𝒜
  · refine avg_le_avg fun y hy => H _ _ _ ⟨rfl, ?_⟩
    exact support_leaves γ (start_inv (U := U) (W := W) (I := I) n) y hy
  · obtain ⟨rfl, inv⟩ := R
    refine avg_le_avg fun y hy => H _ _ _ ⟨rfl, ?_⟩
    have hy' : y ∈ (PMF.map (fun r => (r.1.1, r.1.2, r.2)) (ran U W γ 0 (host P I ∅ 0 0 x s.1) s.2)).support := by
      have e : fixed γ (stepAt P I U W ∅ 0 0 0 x s) = PMF.map (fun r => (r.1.1, r.1.2, r.2)) (ran U W γ 0 (host P I ∅ 0 0 x s.1) s.2) :=
        fixed_map ..
      exact e ▸ hy
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
    exact step_inv γ 0 x inv hr
  · obtain ⟨rfl, inv⟩ := R
    exact last_le γ 0 o s inv
end Nilas.U
