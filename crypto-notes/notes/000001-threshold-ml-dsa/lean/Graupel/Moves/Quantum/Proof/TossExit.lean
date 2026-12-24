import Graupel.Moves.Quantum.Proof.TossKept
/-! # Across resharing with calls in superposition: from the games on coins to fresh coins, request by request -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady.Coins
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge Proof.Up
open Graupel.Falls.Wide.Steady (Tossed Ahead sim_pure sim_spent)
open Graupel.Falls.Wide.Steady.Exit (Box boxAt bad_plain bad_claim bad_opens bad_close rated)
variable {Q Q' σ σ' α β π τ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} {L : Line}

theorem goes_fold {j : Judge R R'} {Rel : ℕ → View L → σ → σ' → j.W → Prop} {v} {f : β → σ → Prog Q R σ} {f' : β → σ' → Prog Q' R' σ'}
    (h : ∀ y, Goes j Rel v 0 (f y) (f' y)) : ∀ l : List β,
    Goes j Rel v 0 (fun s => l.foldlM (fun s y => f y s) s) fun s => l.foldlM (fun s y => f' y s) s
  | [], _, _, _, _, r => j.ret r
  | y :: l, k, s, s', w, r => j.bind (h y k s s' w r) fun a b w' r' => goes_fold h l k a b w' r'
theorem ripe_mem {P : Setting E} {m : Memory E L} {s y} (h : Ripe P m s y) : y ∈ m.listed := List.mem_of_find?_eq_some h.1
theorem still_pieces {j : Judge R R'} {T : ℕ → j.W → Prop} (less : ∀ k k' w, k ≤ k' → T k' w → T k w) (P : Setting E) (s)
    (y : Job L × ByParty Digest) {stream : Stem × Digest → Prog Q R (Digest × Rounded)} {stream'}
    (h : ∀ z, j.Still T 0 (stream z) (stream' z)) : j.Still T 0 (pieces P s y stream) (pieces P s y stream') :=
  .map _ (Still.each0 less fun _ => .ite (.behind less h _ _ _) (.pure less _))

/-! ## The exit -/
variable (P : Setting E) (m : Memory E L)
/-- Each claimed point holds a coin that was kept for a list of the memory. -/
def Held (K : Kept L) (C : List Toss) : Prop :=
  ∀ p ∈ C, ∃ y c, y ∈ m.listed ∧ P.tid y.1 = p.1 ∧ y.2 = p.2.1 ∧ K y = some (p.2.2, c)
variable {P m}
theorem Held.mono {m' K K' C} (h : Held P m K C) (l : m.listed ⊆ m'.listed) (k : ∀ y r, K y = some r → K' y = some r) : Held P m' K' C :=
  fun p u => let ⟨y, c, a, b, d, e⟩ := h p u; ⟨y, c, l a, b, d, k _ _ e⟩
theorem Held.found {K C p} (h : Held P m K C) (G : Named P m) (b : ¬ m.bad) (e : keptAt P m K p = none) : p ∉ C := fun u => by
  obtain ⟨y, c, a, e1, e2, e3⟩ := h p u
  rw [keptAt, ← e1, ← e2, G.find b a] at e
  simp [e3] at e
variable (g g' : (z : Table' L) → z.Ans) (b : coins.X ⊕ coins.K × Digest → Digest)
abbrev judge := simJudge (beside g (boxAt b).host) (beside g' bottom.host)
variable {g g' b} (same : ∀ z, (∀ p, z ≠ .coin p) → (∀ p, z ≠ .fresh p) → g' z = g z) (base : ∀ p, g' (.coin p) = b (.inl p))
  (new : ∀ z, g' (.fresh z) = b (.inr z))
include same in
theorem cells {T} (z : Table' L) (a : ∀ p, z ≠ .coin p := by nofun) (c : ∀ p, z ≠ .fresh p := by nofun) :
    (judge g g' b).Still (fun _ => T) 0 (table z) (table z) :=
  still_pure (g z) (fun _ => lawWith_call ..) fun t => (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, t)) (same z a c))
include base new in
theorem tossed (x c) (t : Box) : (judge g g' b).J (t, ()) (boxed x c) (fresh x ()) fun a a' (w : Box × Unit) => a.1 = a'.1 ∧ match x with
    | .ask p false => w.1 = t.plain p | .ask p true => w.1 = t.claim p | .draw => ∃ u, w.1 = t.opens c u := by
  rcases x with ⟨p, _ | _⟩ | _
  · exact sim_pure ((b (.inl p), c), t.plain p) ((g' (.coin p), ()), ()) (PMF.pure_bind ..) (PMF.pure_bind ..) ⟨(base p).symm, rfl⟩
  · refine sim_of (unif Digest) (fun u => ((b (.inr (coins.key p, u)), c), t.claim p)) (fun u => ((g' (.fresh (coins.key p, u)), ()), ()))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun u => PMF.pure_bind ..))) (congrArg (PMF.bind _) (funext fun u => PMF.pure_bind ..))
      fun _ => ⟨(new _).symm, rfl⟩
  · exact sim_of (unif Digest) (fun u => ((u, c), t.opens c u)) (fun u => ((u, ()), ()))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun u => PMF.pure_bind ..))) rfl fun u => ⟨rfl, u, rfl⟩
/-- The state of the real routines on pads, and the states of the two codes. -/
abbrev Books (E : Evaluator) (L : Line) := (L.Place → Book (Input E L)) × Given L
abbrev Left (E : Evaluator) (L : Line) := Waiting L (Books E L) Ahead
abbrev Right (E : Evaluator) (L : Line) := Waiting L (Books E L) Unit
variable (P) (κ : Dealt L)
abbrev padAt : (x : Pads.Call (pads L P) L.Place) → Books E L → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (x.Reply × Books E L) :=
  Pads.realHost (pads L P) fun c z => table (.pad c z)
include same in
/-- The codes follow each other along a condition X on the state of the game on coins. -/
theorem along (X : Box → Prop) {toss toss'}
    (h : ∀ x c t, X t → (judge g g' b).J (t, ()) (toss x c) (toss' x ()) fun a a' (w : Box × Unit) => a.1 = a'.1 ∧ X w.1) :
    Follows (judge g g' b) (waiting P κ (padAt P) toss) (waiting P κ (padAt P) toss')
      (fun _ _ (s : Left E L) (s' : Right E L) (w : Box × Unit) => s.Same s' ∧ s.pads = s'.pads ∧ X w.1) .zero := by
  refine waiting_follows κ (j := judge g g' b) (Low := fun _ a a' w => a.1 = a'.1 ∧ X w.1) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z u => cells same z (by rintro _ rfl; cases u) (by rintro _ rfl; cases u)) ?_ ?_
  · rintro x k p c _ c' w ⟨rfl, r⟩
    exact Judge.mono _ (still_padReal (j := judge g g' b) (T := fun _ w => X w.1) (fun _ _ _ _ r => r) (fun a z => cells same (.pad a z)) x p k w r)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  · rintro x k p c _ c' ⟨t, u⟩ ⟨rfl, r⟩
    exact Judge.mono _ (h x c t r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
variable {P κ}
/-- The relation between requests, and while the coins are claimed. -/
def Calm (P : Setting E) (m : Memory E L) (s : Left E L) (s' : Right E L) (t : Box) : Prop :=
  s.Same s' ∧ s.pads = s'.pads ∧ (t.bad ∨ t.pending = [] ∧ Held P m s.kept t.claimed)
def Busy (P : Setting E) (m : Memory E L) (s : Left E L) (s' : Right E L) (t : Box) : Prop :=
  s.Same s' ∧ s.pads = s'.pads ∧ (t.bad ∨ Held P m s.kept t.claimed)
include same base new
theorem claims (y) :
    Goes (judge g g' b) (fun _ _ s s' (w : Box × Unit) => Busy P m s s' w.1) m.listed 0 (claim P boxed m y) (claim P fresh m y) := by
  rintro k ⟨s1, s2, s3, s4, s5, p, c⟩ ⟨_, _, _, _, _, _, c'⟩ ⟨t, u⟩ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, r⟩
  unfold claim; dsimp only
  split_ifs with e
  swap; · exact Judge.ret _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, r⟩
  refine Judge.bind _ (still_pieces (j := judge g g' b) (T := fun _ w => w = (t, u)) (fun _ _ _ _ r => r) P _ y
    (fun z => cells same (.own (.inr z))) 0 _ rfl) ?_
  rintro l _ _ ⟨rfl, rfl⟩
  refine Judge.bind _ (tossed base new (.ask _ true) c t) ?_
  rintro ⟨v, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
  refine Judge.ret _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, r.imp (fun d => bad_claim _ (.inl d)) fun h => ?_⟩
  exact List.forall_mem_cons.2 ⟨⟨y, v, ripe_mem e.1, rfl, rfl, update_self ..⟩, h.mono (List.Subset.refl _) (kept_keep e.2 fun _ _ => id)⟩
theorem served (x : Call E L) (hx : ¬ quiet x) (G : Named P m) {s s'} {t : Box} (r : Calm P m s s' t) :
    (judge g g' b).J (t, ()) ((waiting P κ (padAt P) boxed).serve P x (m, s)) ((waiting P κ (padAt P) fresh).serve P x (m, s'))
      fun a a' (w : Box × Unit) => a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ Named P a.2.1 ∧ Busy P a.2.1 a.2.2 a'.2.2 w.1 ∧
        (¬ opening x → w.1.bad ∨ w.1.pending = []) := by
  have frame := (owes_follows boxed P κ (padAt P) (w := fun _ => 0) (fun _ => rfl) (fun _ _ => costs_zero _)
    (fun _ _ => Falls.Wide.Steady.costs_zero ..) s.kept).serve (P := P) x m 0 s s _ ⟨le_rfl, fun _ _ => id⟩
  have one : (judge g g' b).J (t, ()) ((waiting P κ (padAt P) boxed).serve P x (m, s)) ((waiting P κ (padAt P) fresh).serve P x (m, s'))
      (Alike (fun _ _ (s : Left E L) (s' : Right E L) (w : Box × Unit) => s.Same s' ∧ s.pads = s'.pads ∧
        (w.1.bad ∨ ¬ t.bad ∧ w.1.claimed = t.claimed ∧ (¬ opening x → w.1.pending = []))) 0) := by
    let X (t' : Box) : Prop := t'.bad ∨ ¬ t.bad ∧ t'.claimed = t.claimed ∧ (¬ opening x → t'.pending = [])
    have first : t.bad ∨ ¬ t.bad ∧ t.claimed = t.claimed ∧ (¬ opening x → t.pending = []) :=
      (Classical.em _).imp_right fun d => ⟨d, rfl, fun _ => (r.2.2.resolve_left d).1⟩
    by_cases o : opening x
    · rw [serve_drawing boxed _ _ _ o, serve_drawing fresh _ _ _ o]
      refine (along P same κ X fun y c t' h => ?_).serve x m 0 s s' (t, ()) ⟨r.1, r.2.1, first⟩
      cases y
      · exact Judge.ret _ ⟨rfl, h⟩
      · refine Judge.mono _ (tossed base new .draw c t') ?_
        rintro _ _ ⟨_, _⟩ ⟨e, u, rfl⟩
        exact ⟨e, h.imp (bad_opens _ _) fun h => ⟨h.1, h.2.1, fun n => absurd o n⟩⟩
    · rw [serve_asking boxed _ _ _ hx o, serve_asking fresh _ _ _ hx o]
      refine (along P same κ X fun y c t' h => ?_).serve x m 0 s s' (t, ()) ⟨r.1, r.2.1, first⟩
      rcases y with ⟨p, _ | _⟩ | _
      · refine Judge.mono _ (tossed base new (.ask p false) c t') ?_
        rintro _ _ ⟨_, _⟩ ⟨e, rfl⟩
        exact ⟨e, h.imp (bad_plain _) id⟩
      · refine Judge.mono _ (tossed base new (.ask p true) c t') ?_
        rintro _ _ ⟨_, _⟩ ⟨e, rfl⟩
        exact ⟨e, .inl (bad_claim _ (h.imp_right fun h => h.2.2 o))⟩
      · exact Judge.ret _ ⟨rfl, h⟩
  refine Judge.mono _ (sim_spent (leaves_post one (serve_step P _ x m s)) frame) ?_
  rintro a a' w ⟨⟨_, _, -, -, -, kept⟩, st, e1, e2, e3, e4, e5⟩
  refine ⟨e1, e2, G.step st, ⟨e3, e4, e5.imp_right fun h => ?_⟩, fun n => e5.imp_right fun h => h.2.2 n⟩
  exact h.2.1 ▸ (r.2.2.resolve_left h.1).2.mono (step_keeps st).1 kept
variable (P) in
/-- The additions to the two codes. -/
abbrev extraL : Extra (Two Tossed (Table'.Ans (L := L))) E L (Left E L) :=
  waitingExtra P boxed (fun p _ => call (Sum.inl (Toss.Steady.Call.look p))) (ahead P)
    fun _ s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close)
variable (P) in
abbrev extraR : Extra (Two Nothing (Table'.Ans (L := L))) E L (Right E L) :=
  waitingExtra P fresh (fun p _ => table (.coin p)) (fun _ _ => pure) fun _ => pure
omit same base new in
theorem before (x : Call E L) {s s'} {t : Box} (r : Calm P m s s' t) :
    (judge g g' b).J (t, ()) ((extraL P).before x m s) ((extraR P).before x m s') fun a a' (w : Box × Unit) => Calm P m a a' w.1 := by
  have read (f : (Stem × Digest → Falls.Wide.Stream) → Ahead) :
      (judge g g' b).J (t, ()) ((fun gs => { s with coins := f gs }) <$> coinStreams) (pure s')
      fun a a' (w : Box × Unit) => Calm P m a a' w.1 := by
    have one (z : Table' L) : Gives (beside g (boxAt b).host) (table z) (g z) :=
      fun t => (lawWith_call ..).trans (PMF.pure_map (·, t) _).symm
    have all := (((Draws.each fun k => one (.own (.inr (Up.Stem.coin ((Finite.equivFin (Digest × Party × Digest)).symm k).1
      ((Finite.equivFin (Digest × Party × Digest)).symm k).2.1, ((Finite.equivFin (Digest × Party × Digest)).symm k).2.2)))).map
      fun v i => v (Finite.equivFin _ i)).map
      fun a => (fun | (.coin tid j, c) => a (tid, j, c) | _ => 0 : Stem × Digest → Falls.Wide.Stream)).giveMap
      (fun gs => ({ s with coins := f gs } : Left E L)) t
    exact sim_pure _ (s', ()) all rfl r
  cases x
  case reveal | bare => exact read _
  all_goals exact Judge.ret _ r
theorem after (x : Call E L) {s s'} {t : Box} (r : Busy P m s s' t) (h : ¬ opening x → t.bad ∨ t.pending = []) :
    (judge g g' b).J (t, ()) ((extraL P).after x m s) ((extraR P).after x m s') fun a a' (w : Box × Unit) => Calm P m a a' w.1 := by
  have loop : (judge g g' b).J (t, ()) (m.listed.foldlM (fun s y => claim P boxed m y s) s >>= fun s =>
      (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close)) (m.listed.foldlM (fun s y => claim P fresh m y s) s' >>= pure)
      fun a a' (w : Box × Unit) => Calm P m a a' w.1 := by
    refine Judge.bind _ (goes_fold (claims same base new) _ 0 s s' _ r) ?_
    rintro a a' ⟨t', u⟩ r
    exact sim_pure (a, Toss.Steady.State.close t') (a', u) (PMF.pure_bind ..) rfl ⟨r.1, r.2.1, r.2.2.imp bad_close fun h => ⟨rfl, h⟩⟩
  cases x <;> first
    | exact loop
    | exact Judge.ret _ ⟨r.1, r.2.1, r.2.2.elim .inl fun c => (h nofun).imp_right fun e => ⟨e, c⟩⟩
omit new in
/-- The routines that answer calls in superposition agree, if no point without a kept coin is due or claimed. -/
theorem agree {s : Left E L} {s' : Right E L} {t : Box} (e : s.Same s') (e' : s.pads = s'.pads)
    (r : ∀ p, keptAt P m s.kept p = none → ¬ (p ∈ t.pending ∨ p ∈ t.claimed)) :
    Agree (judge g g' b) (fun _ (w : Box × Unit) => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = t) 0 P m (waiting P κ (padAt P) boxed)
      ((extraL P).coin m s) s (waiting P κ (padAt P) fresh) ((extraR P).coin m s') s' := by
  have f := along (b := b) P same κ (· = t) (toss := fun _ c => pure (0, c)) (toss' := fun _ c => pure (0, c)) fun _ _ _ h => Judge.ret _ ⟨rfl, h⟩
  refine ⟨f.up [] s s', f.commit [] s s', ?_, f.gate [] s s', fun z _ _ _ => f.look [] s s' z⟩
  rintro p k ⟨_, u⟩ ⟨-, -, rfl⟩
  show (judge g g' b).J _ ((keptAt P m s.kept _).elim _ _) ((keptAt P m s'.kept _).elim _ _) _
  rw [← e.2.2.2.2]
  cases k : keptAt P m s.kept p with
  | some _ => exact Judge.ret _ ⟨rfl, e, e', rfl⟩
  | none =>
    refine sim_pure (b (.inl p), _) (g' (.coin p), u) ((lawWith_call ..).trans ?_) (lawWith_call ..) ⟨(base _).symm, e, e', rfl⟩
    show fixed b (Toss.Steady.host _ _ _ (.look _) _) = _
    rw [Toss.Steady.host, if_neg (r _ k)]; rfl
theorem step (x : Call E L) (G : Named P m) (live : ¬ m.bad) {s s'} {t : Box} (r : Calm P m s s' t) (d : ¬ t.bad) :
    (judge g g' b).J (t, ()) (serve P (waiting P κ (padAt P) boxed) (extraL P) x (m, s))
      (serve P (waiting P κ (padAt P) fresh) (extraR P) x (m, s'))
      fun a a' (w : Box × Unit) => a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ Named P a.2.1 ∧ Calm P a.2.1 a.2.2 a'.2.2 w.1 := by
  by_cases hx : quiet x
  · have u := r.2.2.resolve_left d
    refine Judge.mono _ ((agree same base r.1 r.2.1 fun p e => by rw [u.1]; simpa using u.2.found G live e).serve (fun _ _ _ _ r => r)
      hx 0 (t, ()) ⟨r.1, r.2.1, rfl⟩) ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨e, rfl, rfl, -, -, rfl⟩
    exact ⟨e, rfl, G, r⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  refine Judge.bind _ (before x r) ?_
  rintro s s' ⟨t, _⟩ r
  refine Judge.bind _ (served same base new x hx G r) ?_
  rintro ⟨y, m', s⟩ ⟨_, _, s'⟩ ⟨t, _⟩ ⟨rfl, rfl, G, r, h⟩
  exact Judge.map _ (after same base new x r h) fun _ _ _ r => ⟨rfl, rfl, G, r⟩
omit same base new

/-! ## The counts -/
open Graupel.Falls.Wide.Steady (weigh_elim weigh_ite weigh_cell) in
theorem light (P : Setting E) (κ : Dealt L) : Light Toss.Steady.Call.isLook (max · 2) (waiting P κ (padAt P) boxed) (extraL P) := by
  have one (k : ℕ) : 1 ≤ max k 2 := le_max_of_le_right one_le_two
  refine ⟨fun _ k => weigh_cell (one k), fun st o s k => ?_,
    fun _ _ _ k => weigh_elim (weigh_below rfl (le_max_left ..)) fun _ => by exact trivial,
    fun _ _ _ _ _ k => weigh_map _ (weigh_map _ ?_), fun _ k => weigh_cell (one k)⟩
  · show Weigh _ k (s.seals.read _ st o) _
    unfold Commit.State.read
    cases s.seals.place st o
    exacts [trivial, ⟨one k, fun _ => ⟨Nat.le_sub_of_add_le (le_max_right ..), fun _ => trivial⟩⟩]
  · unfold Gate.State.ask
    exact weigh_ite (weigh_elim (weigh_cell (one k)) fun _ => by exact trivial) (weigh_cell (one k))
/-- A look, a plain call and a claim weigh 1. -/
abbrev price : Toss.Steady.Call coins ⊕ Table' L → ℕ := Whole.sided rated 0
theorem marks {c : Toss.Steady.Call coins → Bool} (l : ∀ x, c x → x.isLook ∨ x.reads) : ∀ y, (onBelow c y).toNat ≤ price (L := L) y := by
  rintro (x | z); swap; · exact le_rfl
  exact Falls.Wide.Steady.Exit.marks l (.inl x)
theorem owed (P : Setting E) (κ : Dealt L) : Follows (countJudge price) (waiting P κ (padAt P) boxed) (waiting P κ (padAt P) boxed)
    (Owes fun _ => none) ⟨0, 1, 1, 0, 0, 0, 1⟩ :=
  owes_follows boxed P κ (padAt P) (fun _ => rfl) (fun x p => (still_padReal (j := countJudge price) (T := (· ≤ ·)) (fun _ _ _ => le_trans)
    (fun a z => free_cell (R := Tossed) (fun _ => rfl) (.pad a z)) x p 0 (0 : ℕ) le_rfl).costs)
    (by rintro (⟨_, _ | _⟩ | _) c <;> exact ⟨le_rfl, fun _ => trivial⟩) _
theorem owed_before (P : Setting E) (x) (m : Memory E L) :
    Goes (countJudge price) (Owes fun _ => none) m.listed 0 ((extraL P).before x m) ((extraL P).before x m) := by
  have streams : Whole.Costs price (coinStreams (R := Tossed) (L := L)) 0 :=
    Whole.costs_map (Whole.costs_map (Whole.costs_each (n := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩))
  refine owes_goes _ (fun s => ?_) fun s => ?_ <;> cases x
  all_goals first | exact Whole.costs_map streams | exact leaves_map _ fun _ => rfl | exact trivial | exact rfl
theorem owed_after (P : Setting E) (x) (m : Memory E L) :
    Goes (countJudge price) (Owes fun _ => none) m.listed 0 ((extraL P).after x m) ((extraL P).after x m) := by
  have claims (y) : Goes (countJudge price) (Owes (π := Books E L) fun _ => none) m.listed 0 (claim P boxed m y) (claim P boxed m y) := by
    intro k s s' u r
    unfold claim
    by_cases e : Ripe P m s.seals y ∧ s.kept y = none
    swap; · rw [if_neg e]; exact ⟨s, r⟩
    rw [if_pos e]
    refine Spent.bind (still_pieces (j := countJudge price) (T := (· ≤ ·)) (fun _ _ _ => le_trans) P s.seals y
      (fun z => free_cell (R := Tossed) (fun _ => rfl) (.own (.inr z))) u u le_rfl) ?_
    rintro p u' ⟨_, -, l⟩
    have a (v) := unkept_keep (r := v) (ripe_mem e.1) e.2
    have b : unkept m.listed s.kept + k ≤ u := r.1
    have := a (p, 0)
    refine ⟨show 1 ≤ u' by omega, fun v => ⟨s, ?_, nofun⟩⟩
    have := a (p, v)
    show unkept m.listed (update s.kept y (some (p, v))) + k ≤ u' - 1
    omega
  have loop : Goes (countJudge price) (Owes (π := Books E L) fun _ => none) m.listed 0
      (fun s => m.listed.foldlM (fun s y => claim P boxed m y s) s >>= fun s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close))
      fun s => m.listed.foldlM (fun s y => claim P boxed m y s) s >>= fun s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close) :=
    fun k s s' u r => Spent.bind (goes_fold claims _ k s s' u r) fun a _ ⟨_, e⟩ => ⟨Nat.zero_le _, fun _ => ⟨a, e⟩⟩
  cases x <;> first | exact loop | exact fun _ s _ _ r => ⟨s, r⟩
end Graupel.Reshare.Moves.Wide.Steady.Coins
