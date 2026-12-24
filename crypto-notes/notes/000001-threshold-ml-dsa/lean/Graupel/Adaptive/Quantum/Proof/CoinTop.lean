import Graupel.Adaptive.Quantum.Proof.CoinBox
import Graupel.Adaptive.Quantum.Proof.CoinTools
/-! # From the games on coins to the game with fresh coins, and the counts of the layer over these games -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge Proof.Up
open scoped ENNReal
variable {Q Q' σ σ' α β π τ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

theorem goes_fold {j : Judge R R'} {Rel : ℕ → View → σ → σ' → j.W → Prop} {v} {f : β → σ → Prog Q R σ} {f' : β → σ' → Prog Q' R' σ'}
    (h : ∀ y, Goes j Rel v 0 (f y) (f' y)) : ∀ l : List β,
    Goes j Rel v 0 (fun s => l.foldlM (fun s y => f y s) s) fun s => l.foldlM (fun s y => f' y s) s
  | [], _, _, _, _, r => j.ret r
  | y :: l, k, s, s', w, r => j.bind (h y k s s' w r) fun a b w' r' => goes_fold h l k a b w' r'
theorem costs_zero (p : Prog Q R α) (n : ℕ) : Whole.Costs (fun _ => 0) p n := by
  induction p with
  | ret a => trivial
  | draw d f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨Nat.zero_le _, ih⟩
theorem Ripe.mem {P : Setting E} {m : Memory E} {s y} (h : Ripe P m s y) : y ∈ m.listed := List.mem_of_find?_eq_some h.1
theorem still_pieces {j : Judge R R'} {T : ℕ → j.W → Prop} (less : ∀ k k' w, k ≤ k' → T k' w → T k w) (P : Setting E) (s y)
    {stream : Stem × Digest → Prog Q R (Digest × Rounded)} {stream'} (h : ∀ z, j.Still T 0 (stream z) (stream' z)) :
    j.Still T 0 (pieces P s y stream) (pieces P s y stream') :=
  .map _ (Still.each0 less fun _ => .ite (.behind less h _ _ _) (.pure less _))

theorem sim_pure {τ' : Type} {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {w : τ × τ'} {p : Prog Q R α}
    {p' : Prog Q' R' β} {post} (a : α × τ) (b : β × τ') (e : lawWith H p w.1 = .pure a) (e' : lawWith H' p' w.2 = .pure b)
    (h : post a.1 b.1 (a.2, b.2)) : (simJudge H H').J w p p' post := fun F F' l => by
  rw [e, e', avg_pure, avg_pure]; exact l _ _ h

/-! ## The exit -/
namespace Exit
open Toss.Steady (idealHost)
/-- The state of the games on coins. -/
abbrev Box := Toss.Steady.State coins
variable (P : Setting E) (m : Memory E)
/-- Each claimed point holds a coin that was kept for a list of the memory. -/
def Held (K : Wide.Coins) (C : List Toss) : Prop :=
  ∀ p ∈ C, ∃ y c, y ∈ m.listed ∧ P.tid y.1 = p.1 ∧ y.2 = p.2.1 ∧ K y = some (p.2.2, c)
variable {P m}
theorem Held.mono {m' K K' C} (h : Held P m K C) (l : m.listed ⊆ m'.listed) (k : ∀ y r, K y = some r → K' y = some r) : Held P m' K' C :=
  fun p u => let ⟨y, c, a, b, d, e⟩ := h p u; ⟨y, c, l a, b, d, k _ _ e⟩
theorem Held.found {K C p} (h : Held P m K C) (G : Good P m) (b : ¬ m.bad) (e : keptAt P m K p = none) : p ∉ C := fun u => by
  obtain ⟨y, c, a, e1, e2, e3⟩ := h p u
  rw [keptAt, ← e1, ← e2, G.find b a] at e
  simp [e3] at e
variable (g g' : (z : Table') → z.Ans) (b : coins.X ⊕ coins.K × Digest → Digest)
/-- The game on coins at a fixed table. -/
abbrev boxAt : Fix Unit Tossed Bool := ⟨Box, .pure ((), ⟨0, [], [], false⟩), fun x t => fixed b (idealHost coins x t),
  fun v t => indB (v && @decide (¬ t.bad) (propDecidable _))⟩
abbrev judge := simJudge (beside g (boxAt b).host) (beside g' bottom.host)
variable {g g' b} (same : ∀ z, (∀ p, z ≠ .coin p) → (∀ p, z ≠ .fresh p) → g' z = g z) (base : ∀ p, g' (.coin p) = b (.inl p))
  (new : ∀ z, g' (.fresh z) = b (.inr z))
include same in
theorem cells {T} (z : Table') (a : ∀ p, z ≠ .coin p := by nofun) (c : ∀ p, z ≠ .fresh p := by nofun) :
    (judge g g' b).Still (fun _ => T) 0 (table z) (table z) :=
  still_pure (g z) (fun _ => lawWith_call ..) fun t => (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, t)) (same z a c))
include base new in
theorem tosses (x c) (t : Box) : (judge g g' b).J (t, ()) (boxed x c) (fresh x ()) fun a a' (w : Box × Unit) => a.1 = a'.1 ∧ match x with
    | .ask p false => w.1 = t.plain p | .ask p true => w.1 = t.claim p | .draw => ∃ u, w.1 = t.opens c u := by
  rcases x with ⟨p, _ | _⟩ | _
  · exact sim_pure ((b (.inl p), c), t.plain p) ((g' (.coin p), ()), ()) (PMF.pure_bind ..) (PMF.pure_bind ..) ⟨(base p).symm, rfl⟩
  · refine sim_of (unif Digest) (fun u => ((b (.inr (coins.key p, u)), c), t.claim p)) (fun u => ((g' (.fresh (coins.key p, u)), ()), ()))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun u => PMF.pure_bind ..))) (congrArg (PMF.bind _) (funext fun u => PMF.pure_bind ..))
      fun _ => ⟨(new _).symm, rfl⟩
  · exact sim_of (unif Digest) (fun u => ((u, c), t.opens c u)) (fun u => ((u, ()), ()))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun u => PMF.pure_bind ..))) rfl fun u => ⟨rfl, u, rfl⟩
theorem bad_plain {t : Box} (p) (d : t.bad) : (t.plain p).bad := by simp [Toss.Steady.State.plain, d]
theorem bad_claim {t : Box} (p) (d : t.bad ∨ t.pending = []) : (t.claim p).bad := by
  rcases d with d | d <;> simp [Toss.Steady.State.claim, d]
theorem bad_opens {t : Box} (f u) (d : t.bad) : (t.opens f u).bad := by simp [Toss.Steady.State.opens, d]
theorem bad_close {t : Box} (d : t.bad) : t.close.bad := by simp [Toss.Steady.State.close, d]
abbrev Left (E : Evaluator) := Waiting (Book (Input E)) Ahead
abbrev Right (E : Evaluator) := Waiting (Book (Input E)) Unit
variable (P) (κ : Dealt)
abbrev padAt : (x : Pad.Call (pads P)) → Book (Input E) → Prog (Q ⊕ Table') (Two R Table'.Ans) (x.Reply × Book (Input E)) :=
  Pad.realHost (pads P) fun z => table (.pad z)
include same in
/-- The codes follow each other along a condition X on the state of the game on coins. -/
theorem along (X : Box → Prop) {toss toss'} (h : ∀ x c t, X t → (judge g g' b).J (t, ()) (toss x c) (toss' x ()) fun a a' (w : Box × Unit) => a.1 = a'.1 ∧ X w.1) :
    Follows (judge g g' b) (waiting P κ (padAt P) toss) (waiting P κ (padAt P) toss')
      (fun _ _ (s : Left E) (s' : Right E) (w : Box × Unit) => s.Same s' ∧ s.pads = s'.pads ∧ X w.1) .zero := by
  refine waiting_follows κ (j := judge g g' b) (Low := fun _ a a' w => a.1 = a'.1 ∧ X w.1) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z u => cells same z (by rintro _ rfl; cases u) (by rintro _ rfl; cases u)) ?_ ?_
  · rintro x k p c _ c' w ⟨rfl, r⟩
    exact Judge.mono _ (Still.padReal (j := judge g g' b) (T := fun _ w => X w.1) (fun _ _ _ _ r => r) (fun z => cells same (.pad z)) x p k w r)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  · rintro x k p c _ c' ⟨t, u⟩ ⟨rfl, r⟩
    exact Judge.mono _ (h x c t r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
variable {P κ}
/-- The relation between requests, and while the coins are claimed. -/
def Calm (P : Setting E) (m : Memory E) (s : Left E) (s' : Right E) (t : Box) : Prop :=
  s.Same s' ∧ s.pads = s'.pads ∧ (t.bad ∨ t.pending = [] ∧ Held P m s.kept t.claimed)
def Busy (P : Setting E) (m : Memory E) (s : Left E) (s' : Right E) (t : Box) : Prop :=
  s.Same s' ∧ s.pads = s'.pads ∧ (t.bad ∨ Held P m s.kept t.claimed)
include same base new
theorem claims (y) : Goes (judge g g' b) (fun _ _ s s' (w : Box × Unit) => Busy P m s s' w.1) m.view 0 (claim P boxed m y) (claim P fresh m y) := by
  rintro k ⟨s1, s2, s3, s4, s5, p, c⟩ ⟨_, _, _, _, _, _, c'⟩ ⟨t, u⟩ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, r⟩
  unfold claim; dsimp only
  split_ifs with e
  swap; · exact Judge.ret _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, r⟩
  refine Judge.bind _ (still_pieces (j := judge g g' b) (T := fun _ w => w = (t, u)) (fun _ _ _ _ r => r) P _ y (fun z => cells same (.own (.inr z))) 0 _ rfl) ?_
  rintro l _ _ ⟨rfl, rfl⟩
  refine Judge.bind _ (tosses base new (.ask _ true) c t) ?_
  rintro ⟨v, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
  refine Judge.ret _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, r.imp (fun d => bad_claim _ (.inl d)) fun h => ?_⟩
  exact List.forall_mem_cons.2 ⟨⟨y, v, e.1.mem, rfl, rfl, update_self ..⟩, h.mono (List.Subset.refl _) (kept_keep e.2 fun _ _ => id)⟩
theorem served (x : Call E) (hx : ¬ x.isOra) (G : Good P m) {s s'} {t : Box} (r : Calm P m s s' t) :
    (judge g g' b).J (t, ()) ((waiting P κ (padAt P) boxed).serve P x (m, s)) ((waiting P κ (padAt P) fresh).serve P x (m, s'))
      fun a a' (w : Box × Unit) => a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ Good P a.2.1 ∧ Busy P a.2.1 a.2.2 a'.2.2 w.1 ∧ (¬ opening x → w.1.bad ∨ w.1.pending = []) := by
  have frame := (owes_follows boxed P κ (padAt P) (w := fun _ => 0) (fun _ => rfl) (fun _ _ => costs_zero ..) (fun _ _ => costs_zero ..)
    s.kept).serve (P := P) x m 0 s s _ ⟨le_rfl, fun _ _ => id⟩
  have one : (judge g g' b).J (t, ()) ((waiting P κ (padAt P) boxed).serve P x (m, s)) ((waiting P κ (padAt P) fresh).serve P x (m, s'))
      (After (fun _ _ (s : Left E) (s' : Right E) (w : Box × Unit) => s.Same s' ∧ s.pads = s'.pads ∧ (w.1.bad ∨ ¬ t.bad ∧ w.1.claimed = t.claimed ∧
        (¬ opening x → w.1.pending = []))) 0) := by
    let X (t' : Box) : Prop := t'.bad ∨ ¬ t.bad ∧ t'.claimed = t.claimed ∧ (¬ opening x → t'.pending = [])
    have first : t.bad ∨ ¬ t.bad ∧ t.claimed = t.claimed ∧ (¬ opening x → t.pending = []) :=
      (Classical.em _).imp_right fun d => ⟨d, rfl, fun _ => (r.2.2.resolve_left d).1⟩
    by_cases o : opening x
    · rw [serve_drawing boxed _ _ _ o, serve_drawing fresh _ _ _ o]
      refine (along P same κ X fun y c t' h => ?_).serve x m 0 s s' (t, ()) ⟨r.1, r.2.1, first⟩
      cases y
      · exact Judge.ret _ ⟨rfl, h⟩
      · refine Judge.mono _ (tosses base new .draw c t') ?_
        rintro _ _ ⟨_, _⟩ ⟨e, u, rfl⟩
        exact ⟨e, h.imp (bad_opens _ _) fun h => ⟨h.1, h.2.1, fun n => absurd o n⟩⟩
    · rw [serve_asking boxed _ _ _ hx o, serve_asking fresh _ _ _ hx o]
      refine (along P same κ X fun y c t' h => ?_).serve x m 0 s s' (t, ()) ⟨r.1, r.2.1, first⟩
      rcases y with ⟨p, _ | _⟩ | _
      · refine Judge.mono _ (tosses base new (.ask p false) c t') ?_
        rintro _ _ ⟨_, _⟩ ⟨e, rfl⟩
        exact ⟨e, h.imp (bad_plain _) id⟩
      · refine Judge.mono _ (tosses base new (.ask p true) c t') ?_
        rintro _ _ ⟨_, _⟩ ⟨e, rfl⟩
        exact ⟨e, .inl (bad_claim _ (h.imp_right fun h => h.2.2 o))⟩
      · exact Judge.ret _ ⟨rfl, h⟩
  refine Judge.mono _ (sim_spent (leaves_post one (serve_step P _ x m s)) frame) ?_
  rintro a a' w ⟨⟨_, _, -, -, -, kept⟩, st, e1, e2, e3, e4, e5⟩
  refine ⟨e1, e2, G.step st, ⟨e3, e4, e5.imp_right fun h => ?_⟩, fun n => e5.imp_right fun h => h.2.2 n⟩
  exact h.2.1 ▸ (r.2.2.resolve_left h.1).2.mono (G.grows st).listed kept
variable (P) in
abbrev extraL : Extra (Two Tossed Table'.Ans) E (Left E) := waitingExtra P boxed (fun p _ => call (Sum.inl (Toss.Steady.Call.look p)))
  (fun z b => if Readable P b z then table (.pad z) else pure 0) (ahead P) fun _ s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close)
variable (P) in
abbrev extraR : Extra (Two Nothing Table'.Ans) E (Right E) := waitingExtra P fresh (fun p _ => table (.coin p))
  (fun z b => if Readable P b z then table (.pad z) else pure 0) (fun _ _ => pure) fun _ => pure
omit same base new in
theorem before (x : Call E) {s s'} {t : Box} (r : Calm P m s s' t) :
    (judge g g' b).J (t, ()) ((extraL P).before x m s) ((extraR P).before x m s') fun a a' (w : Box × Unit) => Calm P m a a' w.1 := by
  have read (f : (Stem × Digest → Stream) → Ahead) : (judge g g' b).J (t, ()) ((fun gs => { s with coins := f gs }) <$> coinStreams) (pure s')
      fun a a' (w : Box × Unit) => Calm P m a a' w.1 := by
    have one (z : Table') : Gives (beside g (boxAt b).host) (table z) (g z) := fun t => (lawWith_call ..).trans (PMF.pure_map (·, t) _).symm
    have all := (((Draws.each fun k => one (.own (.inr (Up.Stem.coin ((Finite.equivFin (Digest × Party × Digest)).symm k).1
      ((Finite.equivFin (Digest × Party × Digest)).symm k).2.1, ((Finite.equivFin (Digest × Party × Digest)).symm k).2.2)))).map
      fun v i => v (Finite.equivFin _ i)).map fun a => (fun | (.coin tid j, c) => a (tid, j, c) | _ => 0 : Stem × Digest → Stream)).giveMap
      (fun gs => ({ s with coins := f gs } : Left E)) t
    exact sim_pure _ (s', ()) all rfl r
  cases x <;> first | exact read _ | exact Judge.ret _ r
theorem after (x : Call E) {s s'} {t : Box} (r : Busy P m s s' t) (h : ¬ opening x → t.bad ∨ t.pending = []) :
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
theorem reads {s : Left E} {s' : Right E} {t : Box} (e : s.Same s') (e' : s.pads = s'.pads)
    (r : ∀ p, keptAt P m s.kept p = none → ¬ (p ∈ t.pending ∨ p ∈ t.claimed)) (v) :
    Agree (judge g g' b) (fun _ w => w.1 = t) 0 ((extraL P).reads m s v) ((extraR P).reads m s' v) m.keys := by
  obtain ⟨s1, s2, s3, s4, s5, p, c⟩ := s
  obtain ⟨_, _, _, _, _, _, c'⟩ := s'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  obtain rfl : p = _ := e'
  have le : ∀ (k k' : ℕ) (w : (judge g g' b).W), k ≤ k' → w.1 = t → w.1 = t := fun _ _ _ _ r => r
  refine ⟨fun z => cells same (.top z), fun st o => Still.read le s1 (fun z => Still.via le (fun z => cells same (.own z)) _) st o, fun q => ?_,
    fun _ _ _ _ => Still.ask le (fun z => cells same (.gate z)) s4 _ _ _ _, fun k x _ => cells same (.prf k x), fun k x _ => ?_⟩
  · show (judge g g' b).Still _ 0 ((keptAt P m s5 q).elim _ _) ((keptAt P m s5 q).elim _ _)
    cases e : keptAt P m s5 q with
    | some _ => exact .pure le _
    | none =>
      rintro k ⟨t', u⟩ (rfl : t' = t)
      refine sim_pure (b (.inl q), t') (g' (.coin q), u) ((lawWith_call ..).trans ?_) (lawWith_call ..) ⟨(base q).symm, rfl⟩
      show fixed b (Toss.Steady.host _ _ _ (.look q) t') = _
      rw [Toss.Steady.host, if_neg (r q e)]; rfl
  · rcases x with _ | _ | ⟨i, z, u, x⟩
    exacts [.map _ (.ite (cells same (.pad _)) (.pure le _)), .pure le _, cells same (.place ⟨i, z, u, x⟩)]
theorem step (x : Call E) (G : Good P m) (live : ¬ m.bad) {s s'} {t : Box} (r : Calm P m s s' t) (d : ¬ t.bad) (v) :
    (judge g g' b).J (t, ()) (serve P (waiting P κ (padAt P) boxed) (extraL P) x (m, s, v))
      (serve P (waiting P κ (padAt P) fresh) (extraR P) x (m, s', v))
      fun a a' (w : Box × Unit) => a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ a.2.2.2 = a'.2.2.2 ∧ Good P a.2.1 ∧ Calm P a.2.1 a.2.2.1 a'.2.2.1 w.1 := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    have u := r.2.2.resolve_left d
    exact Judge.map _ ((reads same base r.1 r.2.1 (fun p e => by rw [u.1]; simpa using u.2.found G live e) v).oracle P m
      (fun _ _ _ _ r => r) _ 0 (t, ()) rfl)
      fun _ _ _ e => ⟨e.1, rfl, rfl, G, e.2 ▸ r⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  refine Judge.bind _ (before x r) ?_
  rintro s s' ⟨t, _⟩ r
  refine Judge.bind _ (served same base new x hx G r) ?_
  rintro ⟨y, m', s⟩ ⟨_, _, s'⟩ ⟨t, _⟩ ⟨rfl, rfl, G, r, h⟩
  refine Judge.bind _ (after same base new x r h) ?_
  rintro s s' w r
  refine Judge.map _ (mid := fun a a' (w' : Box × Unit) => a.2 = a'.2 ∧ Calm P m' a.1 a'.1 w'.1) ?_ fun _ _ _ e => ⟨rfl, rfl, e.1, G, e.2⟩
  split_ifs
  swap; · exact Judge.ret _ ⟨rfl, r⟩
  refine gather_follows (j := judge g g' b) (Rel := fun _ _ s s' w => Calm P m' s s' w.1) (fun _ e => ?_) m' 0 _ s s' v w r
  rintro k ⟨s1, s2, s3, s4, s5, p, c⟩ ⟨_, _, _, _, _, _, c'⟩ w ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, r⟩
  exact Judge.map _ (Still.late (T := fun _ w' => w' = w) (fun _ _ _ _ r => r) (fun z => cells same (.gate z)) (.edge e) s4 0 w rfl)
    fun _ _ _ u => ⟨u.1 ▸ rfl, u.1 ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, u.2 ▸ r⟩
omit same base new in
theorem bad_stays (x) (t : Box) (d : t.bad) : ∀ r ∈ ((boxAt b).host x t).support, r.2.bad := by
  refine Wait.fixed_leaves b (P := fun r : Digest × Box => r.2.bad = true) ?_
  cases x
  exacts [leaves_map _ fun _ => d, leaves_map _ fun _ => bad_plain _ d, leaves_map _ fun _ => bad_claim _ (.inl d),
    leaves_map _ fun _ => bad_opens _ _ d, bad_close d]
end Exit
variable (F : Primitives E) (n N : ℕ) (rel : Bool)
/-- The tables of the game with fresh coins, among those of the layer and the box. -/
def claimPart : Up.Part (realPads F n N rel) ((tossing F n N rel).comp (Toss.Steady.ideal coins)).ν where
  e | .coin z => .inr (.inl z) | .fresh z => .inr (.inr z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
theorem claimed : Claimed := fun E F n N rel B one _ _ => by
  have : ∀ z, Countable (((tossing F n N rel).comp (Toss.Steady.ideal coins)).V z) := fun
    | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  beta_reduce
  rw [← chance_comp]
  refine Up.compare' (.self _) (claimPart F n N rel) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  have same (z : Table') (a : ∀ p, z ≠ .coin p) (c : ∀ p, z ≠ .fresh p) : (claimPart F n N rel).pull g z = g (.inl z) := by
    cases z <;> first | rfl | exact absurd rfl (a _) | exact absurd rfl (c _)
  refine vault_lost F n N rel (Exit.boxAt fun z => g (.inr z)) bottom (fun z => g (.inl z)) ((claimPart F n N rel).pull g)
    (fun κ m s s' w => s.2 = s'.2 ∧ Good (setting F n N κ) m ∧ Exit.Calm (setting F n N κ) m s.1 s'.1 w.1) (·.bad)
    Exit.bad_stays (fun v t d => ?_) (fun _ z => Exit.cells same (.top z)) (fun κ m s s' t _ v r => indB_le ?_) ?_ rfl rfl
    (fun _ => ⟨rfl, good_start one, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr ⟨rfl, nofun⟩⟩) B
  · rcases d with d | rfl <;> simp [indB, *]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.2.2.1.1, ← r.2.2.2.1]; tauto
  · rintro κ x m ⟨s, v⟩ ⟨s', _⟩ ⟨t, _⟩ ⟨rfl, G, r⟩ live d
    exact Exit.step same (fun _ => rfl) (fun _ => rfl) x G live r d v

/-! ## The counts -/
namespace Exit
omit F n N rel
theorem weigh (P : Setting E) (m s v z k) : Weigh Toss.Steady.Call.isLook k (((extraL P).reads m s v).oracle P m z) (max k 2) := by
  have one : 1 ≤ max k 2 := le_max_of_le_right one_le_two
  refine weigh_oracle P m (fun _ => weigh_cell one) (fun st o => ?_)
    (fun p => weigh_elim (weigh_below rfl (le_max_left ..)) fun _ => by exact trivial)
    (fun d i κ a => ?_) (fun _ _ => weigh_cell one) (fun _ x => ?_) z
  · show Weigh _ k (s.seals.read _ st o) _
    unfold Commit.State.read
    cases s.seals.place st o
    exacts [trivial, ⟨one, fun _ => ⟨Nat.le_sub_of_add_le (le_max_right ..), fun _ => trivial⟩⟩]
  · simp only [waitingExtra, Gate.State.ask]
    exact weigh_ite (weigh_elim (weigh_cell one) fun _ => by exact trivial) (weigh_cell one)
  · rcases x with _ | _ | _
    exacts [weigh_map _ (weigh_ite (weigh_cell one) trivial), trivial, weigh_cell one]
/-- A look, a plain call and a claim weigh 1. -/
abbrev rated (x : Toss.Steady.Call coins) : ℕ := (x.isLook || x.reads).toNat
abbrev price : Toss.Steady.Call coins ⊕ Table' → ℕ := Whole.sided rated 0
theorem marks {c : Toss.Steady.Call coins → Bool} (l : ∀ x, c x → x.isLook ∨ x.reads) : ∀ y, (onBelow c y).toNat ≤ price y := by
  rintro (x | z); swap; · exact le_rfl
  show (c x).toNat ≤ (x.isLook || x.reads).toNat
  cases e : c x
  · exact Nat.zero_le _
  · rcases l x e with u | u <;> simp [u]
theorem owed (P : Setting E) (κ : Dealt) : Follows (countJudge price) (waiting P κ (padAt P) boxed) (waiting P κ (padAt P) boxed)
    (Owes fun _ => none) ⟨0, 1, 1, 0, 0, 0, 1⟩ :=
  owes_follows boxed P κ (padAt P) (fun _ => rfl) (fun x p => (Still.padReal (j := countJudge price) (T := (· ≤ ·)) (fun _ _ _ => le_trans)
    (fun z => free_cell (R := Tossed) (fun _ => rfl) (.pad z)) x p 0 (0 : ℕ) le_rfl).costs)
    (by rintro (⟨_, _ | _⟩ | _) c <;> exact ⟨le_rfl, fun _ => trivial⟩) _
theorem owed_before (P : Setting E) (x) (m : Memory E) :
    Goes (countJudge price) (Owes fun _ => none) m.view 0 ((extraL P).before x m) ((extraL P).before x m) := by
  have streams : Whole.Costs price (coinStreams (R := Tossed)) 0 :=
    Whole.costs_map (Whole.costs_map (Whole.costs_each (n := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩))
  refine owes_goes _ (fun s => ?_) fun s => ?_ <;> cases x
  all_goals first | exact Whole.costs_map streams | exact leaves_map _ fun _ => rfl | exact trivial | exact rfl
theorem owed_after (P : Setting E) (x) (m : Memory E) :
    Goes (countJudge price) (Owes fun _ => none) m.view 0 ((extraL P).after x m) ((extraL P).after x m) := by
  have claims (y) : Goes (countJudge price) (Owes (π := Book (Input E)) fun _ => none) m.view 0 (claim P boxed m y) (claim P boxed m y) := by
    intro k s s' u r
    unfold claim
    by_cases e : Ripe P m s.seals y ∧ s.kept y = none
    swap; · rw [if_neg e]; exact ⟨s, r⟩
    rw [if_pos e]
    refine Spent.bind (still_pieces (j := countJudge price) (T := (· ≤ ·)) (fun _ _ _ => le_trans) P s.seals y
      (fun z => free_cell (R := Tossed) (fun _ => rfl) (.own (.inr z))) u u le_rfl) ?_
    rintro p u' ⟨_, -, l⟩
    have a (v) := unkept_keep (r := v) e.1.mem e.2
    have b : unkept m.listed s.kept + k ≤ u := r.1
    have := a (p, 0)
    refine ⟨show 1 ≤ u' by omega, fun v => ⟨s, ?_, nofun⟩⟩
    have := a (p, v)
    show unkept m.listed (update s.kept y (some (p, v))) + k ≤ u' - 1
    omega
  have loop : Goes (countJudge price) (Owes (π := Book (Input E)) fun _ => none) m.view 0
      (fun s => m.listed.foldlM (fun s y => claim P boxed m y s) s >>= fun s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close))
      fun s => m.listed.foldlM (fun s y => claim P boxed m y s) s >>= fun s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close) :=
    fun k s s' u r => Spent.bind (goes_fold claims _ k s s' u r) fun a _ ⟨_, e⟩ => ⟨Nat.zero_le _, fun _ => ⟨a, e⟩⟩
  cases x <;> first | exact loop | exact fun _ s _ _ r => ⟨s, r⟩
end Exit
theorem tossing_profile : (tossing F n N rel).Profile Call.isOra Toss.Steady.Call.isLook (max · 2) :=
  vault_profile F n N rel Exit.weigh
theorem tossing_own {B : Caller E} {m : ℕ} (h : Sends Call.isOra B m) {c : Toss.Steady.Call coins → Bool}
    (l : ∀ x, c x → x.isLook ∨ x.reads) : (tossing F n N rel).Own Call.isOra (onBelow c) B (2 * m) := by
  have := vault_own F n N rel (ν := Table'.law) (w := Exit.price) (c := onBelow c) (s₀ := Waiting.start (.start : Book (Input E)) fun _ => [])
    (up := fun z => table (.top z)) (ok := fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad) (extra := fun P => Exit.extraL P) (a := 0) (b := 0) (p := 2)
    (Exit.marks l) ⟨0, 1, 1, 0, 0, 0, 1⟩ (Owes fun _ => none) (fun _ _ _ z k u r => ⟨Nat.zero_le _, fun a => ⟨a, rfl, r⟩⟩) Exit.owed
    (fun P κ => owes_value boxed P κ (Exit.padAt P) (fun _ => rfl) _) Exit.owed_before Exit.owed_after le_rfl
    (fun k => ⟨(Nat.zero_add k).le, nofun⟩) h
  rw [show 11 * (⟨0, 1, 1, 0, 0, 0, 1⟩ : Rates).u + 2 * m = 2 * m from Nat.zero_add _] at this; exact this
omit F n N rel in
/-- Calls below that answer no oracle call are the layer's own. -/
theorem calls_own {I I' α' : Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' d : Q' → Bool} {c A m} (h : L.Profile o o' c)
    (apart : ∀ x, o' x → d x = false) (u : L.Own o (onBelow d) A m) (i) : Law.Calls d (L.run A i) m := by
  have silent {γ : Type} {f : Prog (Q' ⊕ L.Z) (Two R' L.V) γ} {k j} (w : Weigh o' k f j) : Law.Calls (onBelow d) f 0 := by
    induction f generalizing j with
    | ret a => trivial
    | draw p g ih => exact w.elim
    | ask y g ih =>
      rcases y with x | z
      · exact ⟨by simp [apart x w.1], fun r => by simpa using ih r (w.2.2 r)⟩
      · exact ⟨le_rfl, fun r => ih r (w.2 r)⟩
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, L.Mine o (onBelow d) p s n →
      Law.Calls (onBelow d) ((p.serve L.host s).bind fun r => L.last r.1 r.2) n := by
    induction p with
    | ret b => exact fun _ _ u => u
    | draw p f ih => exact fun s n u b hb => ih b s n (u b hb)
    | ask x f ih =>
      intro s n u
      unfold Layer.Mine at u
      rw [show (Prog.ask x f : Prog Q R α).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      split_ifs at u with hx
      · obtain ⟨g, e, w⟩ := h x s hx
        rw [e, Law.spends_map]
        exact Law.spends_of_calls (silent (w 0)) (Nat.zero_le _) fun r m l => Law.calls_mono (ih r s n (u r)) l
      · exact u.imp fun r m e => ih _ _ _ e
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 ((u i).imp fun y m e => all _ _ _ e))) _
theorem tossed : Tossing := fun waits box exit E F n N rel B h1 h2 h3 v m pos gains sends => by
  have pr := tossing_profile F n N rel
  have κ : Dealt := ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)
  have passed := (passes _ _ _ _ _ _ _ _ (tossing F n N rel) _ _ _ pr).1 ⟨(κ, .start, .start .start fun _ => [], 0)⟩ B v (2 * m)
    (tossing_own F n N rel sends fun _ => .inl) gains
  have near := box coins _ (v.under (max · 2) (2 * m)) (2 * m) (fun _ _ _ _ h => pos _ _ _ _ h) passed
    (calls_own pr (by rintro (_ | _ | _ | _ | _) h <;> first | rfl | cases h) (tossing_own F n N rel sends fun _ => .inr) ())
  simp only [Gains.under, show max 1 2 = 2 from rfl, show 2 * m + 1 * (2 * m) = 4 * m by omega] at near
  exact (Real.sqrt_le_sqrt (waits E F n N rel B h1 h2 h3)).trans
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (exit E F n N rel B h1 h2 h3) _) le_rfl near)
end Graupel.Falls.Wide.Steady
