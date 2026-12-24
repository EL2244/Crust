import Graupel.Adaptive.Quantum.Proof.WaitBase
/-! # The hop Waits with claimed coins: requests that open no piece, and oracle calls -/
noncomputable section
namespace Graupel.Falls.Wide.Steady.Claims
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge Wide.Wait
variable {E : Evaluator} {ρ : Type} {g g' : (z : Table') → z.Ans} {P : Setting E} {κ : Dealt}
  {m : Memory E} {a : Gate.State} {t : Late} {b : Side E} {s : Box}

/-- The request opens a piece of a coin. -/
def Opens : Call E → Prop | .reveal .. | .bare .. => True | _ => False
theorem serve_bare {Q σ : Type} {R : Q → Type} (c : Code R E σ) (f) (x : Call E) (e : ¬ Opens x) (u) :
    Code.serve P { c with bare := f } x u = c.serve P x u := by
  have tests (stem L o) (l : List Party) : ∀ u, Code.tests { c with bare := f } stem L o l u = c.tests stem L o l u := by
    induction l with
    | nil => exact fun _ => rfl
    | cons k l ih => intro s; simp only [Code.tests, ih]
  obtain ⟨m, u⟩ := u
  cases x
  case reveal => exact absurd trivial e
  case bare => exact absurd trivial e
  all_goals simp only [Code.serve, tests]; try rfl
/-- The routines on coins with no record of draws. -/
def quietR : Toss.Call coins → Unit → Prog (_ ⊕ Table') (Two TossReply Table'.Ans) (Digest × Unit)
  | .ask p d, _ => (·, ()) <$> call (Sum.inl (Toss.Call.ask p d))
  | .draw, _ => (·, ()) <$> sample (unif Digest)
def quietS : Toss.Call coins → Ahead → Prog (_ ⊕ Table') (Two Tossed Table'.Ans) (Digest × Ahead)
  | .ask p d, f => boxed (.ask p d) f
  | .draw, f => (·, f) <$> sample (unif Digest)
/-- The record of the game on coins of Adaptive/Whole/Proof/Boxes follows the state of the box, from a start with the plain points X and the due points D. -/
structure Tracks (X D : List Toss) (r : Rec) (s : Box) : Prop where
  (claimed : s.claimed = r.due) (draws : s.draws = r.draws) (idle : s.pending = []) (hit : r.hit = false)
  (plain : X ⊆ r.plain) (due : D ⊆ r.due) (bad : s.bad → r.bad ∨ ∃ p ∈ r.due, 128 < p.2.2.length)
theorem sim_pure {Q Q' τ τ' α β : Type} {R : Q → Type} {R' : Q' → Type} {H : (x : Q) → τ → PMF (R x × τ)}
    {H' : (x : Q') → τ' → PMF (R' x × τ')} {w w'} {p : Prog Q R α} {p' : Prog Q' R' β} {u u' v v'} (e : lawWith H p w = .pure (u, v))
    (e' : lawWith H' p' w' = .pure (u', v')) {post : α → β → τ × τ' → Prop} (h : post u u' (v, v')) : (simJudge H H').J (w, w') p p' post :=
  fun F F' l => by rw [e, e', avg_pure, avg_pure]; exact l _ _ h
theorem bridge {X D : List Toss} (cover : ∀ p : Toss, p.2.2.length ≤ 128 → p ∈ X ∨ ∃ p' ∈ D, coins.key p' = coins.key p) :
    Follows (simJudge (HR g g') (HS g g')) (waiting P κ (padR P) quietR) (waiting P κ (padS P) quietS)
      (fun _ _ u u' w => u.Same u' ∧ u.pads = u'.pads ∧ Tracks X D w.1 w.2) ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  refine waiting_follows κ (j := simJudge (HR g g') (HS g g')) (Low := fun _ u u' (w : Rec × Box) => u.1 = u'.1 ∧ Tracks X D w.1 w.2) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z _ => still_pure (gRight g g' z) (fun _ => lawWith_call ..) fun _ => lawWith_call ..) ?_ ?_
  · rintro x k p c _ c' w ⟨rfl, r⟩
    exact Judge.mono _ (Still.padReal (j := simJudge (HR g g') (HS g g')) (T := fun _ w => Tracks X D w.1 w.2) (fun _ _ _ _ r => r)
      (fun z => still_pure (g (.pad z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..) x p k w r)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  rintro (⟨p, _ | _⟩ | _) k u c _ c' ⟨r, s⟩ ⟨rfl, h⟩
  · obtain ⟨bad, law, flag⟩ := Toss.Steady.at_plain (S := coins) p (fun z => g (.coin z)) s
    refine Judge.map _ (sim_pure (toss_ask ..) ((box_call ..).trans law) (post := fun v v' w => v = v' ∧ Tracks X D w.1 w.2)
      ⟨rfl, h.claimed, h.draws, h.idle, h.hit, List.subset_cons_of_subset _ h.plain, h.due, fun v => ?_⟩) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    rcases flag.1 v with v | v | v
    · exact (h.bad v).imp_left fun v => (Toss.ask_plain ..).2 (.inl v)
    · exact nomatch h.idle ▸ v
    · exact .inl ((Toss.ask_plain ..).2 (.inr (h.claimed ▸ v)))
  · obtain ⟨left, bad, law, rest, -⟩ := Toss.Steady.at_claim (S := coins) p (fun z => g (.coin z)) s
    have none : left = [] := List.eq_nil_iff_forall_not_mem.2 fun q v => List.not_mem_nil ((show s.pending = [] from h.idle) ▸ ((rest q).1 v).1)
    refine Judge.map _ (sim_pure (toss_ask ..) ((box_call ..).trans law) (post := fun v v' w => v = v' ∧ Tracks X D w.1 w.2)
      ⟨rfl, congrArg (p :: ·) h.claimed, h.draws, none, h.hit, h.plain, List.subset_cons_of_subset _ h.due, fun _ => ?_⟩)
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    by_cases long : 128 < p.2.2.length
    · exact .inr ⟨p, List.mem_cons_self, long⟩
    · exact .inl ((Toss.ask_due ..).2 (.inr ((cover p (not_lt.1 long)).imp (h.plain ·) fun ⟨q, v, e⟩ => ⟨q, h.due v, e⟩)))
  · exact Judge.map _ (Still.sample (j := simJudge (HR g g') (HS g g')) (c := 0) (T := fun _ w => Tracks X D w.1 w.2)
      (fun _ _ _ _ r => r) _ k _ h) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
theorem short {c : Seals'} {y p} (h : Complete P (gs g) c y p) : p.length ≤ 128 := by
  rw [h.2, List.length_map, length_sort]; simpa using card_le_univ y.1.signers
variable (g P κ) in
/-- Equal replies and memories with no open claim, or a lost game. -/
def Next (x : (ρ × Memory E × Gate.State) × Late) (y : (ρ × Memory E × Side E) × Box) : Prop :=
  Dead x.1.2.1 x.2 ∨ x.1.1 = y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ Tied g P κ x.1.2.1 x.1.2.2 x.2 y.1.2.2 y.2
/-- A request that opens no piece makes no coin due. -/
theorem serve_plain (k : Tied g P κ m a t b s) (live : ¬ Dead m t) (x : Call E) (n : ¬ Opens x) :
    Sim (Next g P κ) (lawWith (HL g g') ((sealing P κ).serve P x (m, a)) t) (lawWith (HS g g') ((codeS P κ).serve P x (m, b)) s) := by
  have fin : {p : Toss | p.2.2.length ≤ 128}.Finite := ((Set.finite_univ.prod (Set.finite_univ.prod (List.finite_length_le Digest 128))).subset
    fun p l => ⟨trivial, trivial, l⟩)
  let X := (fin.subset (t := {p | p.2.2.length ≤ 128 ∧ ¬ Due g P m t.1 p}) fun _ l => l.1).toFinset.toList
  have mem (p) : p ∈ X ↔ p.2.2.length ≤ 128 ∧ ¬ Due g P m t.1 p := by rw [mem_toList, Set.Finite.mem_toFinset]; rfl
  have old (p) (d : Due g P m t.1 p) := (k.caught p d).resolve_right (by simp [k.idle])
  have one := serve_sim (g' := g') (k.rel.ghost (s := s) (X := X) rfl le_rfl fun p l => ((mem p).1 l).2) live x
  have two := (bridge (g := g) (g' := g') (P := P) (κ := κ) (X := X) (D := s.claimed) fun p l => or_iff_not_imp_left.2 fun u =>
    old p (by_contra fun d => u ((mem p).2 ⟨l, d⟩))).serve (P := P) x m 0 (plainOf b) b (ghost X s, s)
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, k.idle, rfl, List.Subset.refl _, List.Subset.refl _, by simp [k.fine]⟩
  rw [show (waiting P κ (padR P) quietR).serve P x _ = _ from serve_bare (codeR P κ) _ x n _,
    show (waiting P κ (padS P) quietS).serve P x _ = _ from serve_bare (codeS P κ) _ x n _] at two
  refine (Sim.join one two).mono ?_
  rintro ⟨⟨y, m', a'⟩, t'⟩ ⟨⟨_, _, ⟨_, _, _, _, _, _, _⟩⟩, s'⟩ ⟨⟨⟨_, _, ⟨_, _, _, _, _, _, _⟩⟩, r⟩, d | ⟨rfl, rfl, k'⟩, z⟩
  · exact .inl d
  obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, h⟩ := z
  dsimp only at k' h
  have calm : ¬ r.bad := fun u => nomatch h.hit.symm.trans (k'.tossed.bad u)
  refine .inr ⟨rfl, rfl, k'.ghost h.claimed h.draws.le nofun, Bool.eq_false_iff.2 fun u => (h.bad u).elim calm ?_,
    fun p => by simp [h.idle], fun p d => .inl ?_⟩
  · rintro ⟨p, l, long⟩
    obtain ⟨z, v, e, rfl⟩ := k'.tossed.due p l
    exact absurd (short (k'.sealing.kept e).2) (not_le.2 long)
  · obtain ⟨q, l, e⟩ := old p (by_contra fun u => (k'.tossed.plain p (h.plain ((mem p).2
      ⟨let ⟨_, _, _, _, c⟩ := d; short c, u⟩))).elim (by simp [h.hit]) (· d))
    exact ⟨q, h.claimed ▸ h.due l, e⟩

/-! ## Oracle calls -/
theorem readable (G : Good P m) {i j : Party} (h : (m.keys (i, j)).isSome) (n) : Readable P m.book (n, i, j) := by
  have out {k} (u : k ∈ m.book.marked ∧ m.falling ≠ some k) (x) (l : x ∈ m.book.seen) : k ∉ m.book.honest Input.set x :=
    fun q => u.2 (G.pads.synced x l k u.1 q)
  exact (G.seals.keys _ h).elim (fun u => ⟨.inl u.1, fun x l _ q _ => (out u x l q).elim⟩)
    fun u => ⟨.inr u.1, fun x l _ _ q => (out u x l q).elim⟩
/-- The additions to the two codes. -/
def extraL : Extra (Two Sealed Table'.Ans) E Gate.State := .only fun _ s v =>
  { up z := box (.ora (.inl z)), commit st o := box (.ora (.inr (st, o))), coin p := table (.coin p)
    gate d i κ a := s.ask (fun z => table (.gate z)) d i κ a, other k x := table (.prf k x)
    shown := shownBy (fun z => table (.pad z)) v }
variable (P) in
def extraS : Extra (Two Tossed Table'.Ans) E (Side E) :=
  waitingExtra P boxed (fun p _ => call (Sum.inl (Toss.Steady.Call.look p)))
    (fun z b => if Readable P b z then table (.pad z) else pure 0) (ahead P)
    fun _ s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close)
theorem agree (k : Tied g P κ m a t b s) (live : ¬ Dead m t) (v) : Agree (simJudge (HL g g') (HS g g')) (fun _ w => w = (t, s)) 0
    (extraL.reads m a v) ((extraS P).reads m b v) m.keys := by
  have one (z : Table') : (simJudge (HL g g') (HS g g')).Still (fun _ w => w = (t, s)) 0 (rL g z) (rS g z) :=
    still_at _ (at_ (givesL g g' z) t) (at_ (givesS g g' z) s)
  refine ⟨fun z => one (.top z), fun st o => ?_, fun p => ?_, fun d i κ' n => ?_, fun k x _ => one (.prf k x), fun key x e => ?_⟩
  · have d := ownedS g g' (noDraw_read b.seals st o)
    rw [Commit.read_via] at d
    exact still_at _ (box_read g g' t st o) ((show b.seals = t.1 from k.rel.seals) ▸ at_ d s)
  · refine still_at _ (at_ (givesL g g' (.coin p)) t) ?_
    show lawWith _ (Option.elim (keptAt P m b.kept p) _ _) _ = _
    cases e : keptAt P m b.kept p with
    | some c =>
      simp only [keptAt, Option.bind_eq_some_iff] at e
      obtain ⟨y, f, r, d, e⟩ := e
      have q := List.find?_some f
      rw [decide_eq_true_eq] at q
      split_ifs at e with w
      cases e
      rw [k.rel.tossed.value d, q.1, q.2, ← w]; rfl
    | none =>
      refine (box_call ..).trans (Toss.Steady.at_look _ _ _ (by simp [k.idle]) fun u => ?_)
      obtain ⟨y, r, d, rfl⟩ := k.rel.tossed.due p u
      unfold keptAt at e
      erw [k.rel.good.find (fun c => live (.inl c)) (k.rel.sealing.kept d).1] at e
      rw [Option.bind_some, show b.kept y = some r from d, Option.bind_some, if_pos rfl] at e
      cases e
  · have := Still.ask (j := simJudge (HL g g') (HS g g')) (T := fun _ w => w = (t, s)) (fun _ _ _ _ r => r) (fun z => one (.gate z)) a d i κ' n
    rw [← show b.gate = a from k.rel.gate] at this ⊢
    exact this
  · rcases x with ⟨i, j, n, x⟩ | _ | ⟨i, u, n, x⟩
    · refine Still.map _ ?_
      beta_reduce
      rw [if_pos (show Readable P b.pads _ from (show b.pads = m.book from k.rel.pads) ▸ readable k.rel.good (Option.isSome_of_mem e) _)]
      exact one (.pad _)
    · exact .pure (fun _ _ _ _ r => r) _
    · exact one (.place _)
end Graupel.Falls.Wide.Steady.Claims
