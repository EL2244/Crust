import Graupel.Adaptive.Quantum.Proof.CoinPlan
/-! # The hop Waits with claimed coins: the host on the right, the relation, and the claims after an opening -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open scoped ENNReal

section
variable {α β γ α' β' Q Q' τ τ' : Type} {R : Q → Type} {R' : Q' → Type}
theorem Sim.join {A : α → β → Prop} {B : β → γ → Prop} {p q r} (c : Sim A p q) (c' : Sim B q r) :
    Sim (fun a c => ∃ b, A a b ∧ B b c) p r := fun F F' l =>
  (c F (fun b => ⨆ a, ⨆ _ : A a b, F a) fun a b h => le_iSup₂ (f := fun a (_ : A a b) => F a) a h).trans
    (c' _ F' fun b c h => iSup₂_le fun a u => l a c ⟨b, u, h⟩)
variable {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {t : τ} {r : τ'}
/-- Two programs that are maps of one draw, and what follows them. -/
theorem sim_moves {p : Prog Q R α} {q : Prog Q' R' β} {d : PMF γ} {u : γ → α} {v : γ → β} {t' : γ → τ} {r' : γ → τ'}
    (h : lawWith H p t = d.bind fun x => .pure (u x, t' x)) (h' : lawWith H' q r = d.bind fun x => .pure (v x, r' x))
    {f : α → Prog Q R α'} {f' : β → Prog Q' R' β'} {Rel} (k : ∀ x, Sim Rel (lawWith H (f (u x)) (t' x)) (lawWith H' (f' (v x)) (r' x))) :
    Sim Rel (lawWith H (p >>= f) t) (lawWith H' (q >>= f') r) := by
  rw [lawWith_seq, lawWith_seq, h, h', PMF.bind_bind, PMF.bind_bind]
  exact .draw _ fun x _ => by rw [PMF.pure_bind, PMF.pure_bind]; exact k x
theorem still_at {p : Prog Q R α} {p' : Prog Q' R' α} (a : α) (e : lawWith H p t = .pure (a, t)) (e' : lawWith H' p' r = .pure (a, r)) :
    (simJudge H H').Still (fun _ w => w = (t, r)) 0 p p' := by
  rintro _ _ rfl F F' l
  rw [e, e', avg_pure, avg_pure]; exact l _ _ ⟨rfl, rfl⟩
end

namespace Toss
variable {S : Setup} (p : S.X)
theorem ask_due (r : Record S) : (r.ask p true).bad ↔ r.bad ∨ p ∈ r.plain ∨ ∃ p' ∈ r.due, S.key p' = S.key p := by simp [Record.ask]
theorem ask_plain (r : Record S) : (r.ask p false).bad ↔ r.bad ∨ p ∈ r.due := by simp [Record.ask]
theorem draw_hit (r : Record S) (u) : (r.draw u).hit ↔ r.hit ∨ r.draws < S.cap ∧ ∃ p ∈ r.plain, u ∈ (S.pieces p).take 128 := by
  simp [Record.draw]
namespace Steady
variable (g : S.X → Digest) (s : State S)
/-- The law of a call of the real game at a fixed table. -/
abbrev at' (x : Call S) : PMF (Digest × State S) := fixed (V := fun _ => Digest) g (host S call none x s)
theorem at_look (h : p ∉ s.pending) (h' : p ∉ s.claimed) : at' g s (.look p) = .pure (g p, s) := by
  simp only [at', host, h, h', or_self, if_false]; rfl
theorem at_plain : ∃ b : Bool, at' g s (.plain p) = .pure (g p, { s with bad := b }) ∧ (b ↔ s.bad ∨ p ∈ s.pending ∨ p ∈ s.claimed) :=
  ⟨_, rfl, by simp⟩
theorem at_claim : ∃ (l : List S.X) (b : Bool), at' g s (.claim p) = .pure (g p, ⟨s.draws, l, p :: s.claimed, b⟩) ∧
    (∀ q, q ∈ l ↔ q ∈ s.pending ∧ q ≠ p) ∧ (b ↔ s.bad ∨ p ∉ s.pending ∨ ∃ p' ∈ s.claimed, S.key p' = S.key p) :=
  ⟨_, _, rfl, by simp, by simp⟩
theorem at_opens (f) (h : s.pending = []) : ∃ l : Digest → List S.X,
    at' g s (.opens f) = ((unif Digest).bind fun u => .pure (u, ⟨s.draws + 1, l u, s.claimed, s.bad⟩)) ∧
    ∀ u q, q ∈ l u ↔ s.draws < S.cap ∧ q ∈ f u ∧ u ∈ (S.pieces q).take 128 :=
  ⟨fun u => if s.draws < S.cap then (f u).filter fun p => u ∈ (S.pieces p).take 128 else [], by
    simp only [at', host, h, ne_eq, not_true, decide_false, Bool.or_false]; rfl, fun u q => by split_ifs <;> simp [*]⟩
theorem at_close (h : s.pending = []) : at' g s .close = .pure (0, s) := by
  obtain ⟨_, _, _, _⟩ := s; cases h; simp only [at', host, ne_eq, not_true, decide_false, Bool.or_false]; rfl
end Steady
end Toss

namespace Wide.Steady.Claims
open Wide.Wait
variable {E : Evaluator} {α β : Type} (g g' : (z : Table') → z.Ans)

/-! ## The host and the code on the right -/
abbrev Box := Toss.Steady.State coins
def HS := Up.beside (gRight g g') fun x (s : Box) => Toss.Steady.at' (S := coins) (fun z => g (.coin z)) s x
theorem box_call (x s) : lawWith (HS g g') (call (Sum.inl x)) s = Toss.Steady.at' (S := coins) (fun z => g (.coin z)) s x := lawWith_call ..
def rS : (z : Table') → Prog (_ ⊕ Table') (Two Tossed Table'.Ans) z.Ans
  | .top z => table (.top z) | .own z => table (.own z) | .seal z => table (.seal z) | .coin z => pure (g (.coin z))
  | .gate z => table (.gate z) | .pad z => table (.pad z) | .place z => table (.place z) | .prf k x => table (.prf k x)
  | .fresh z => table (.fresh z)
theorem givesS (z) : Gives (HS g g') (rS g z) (g z) := fun t => by
  rw [PMF.pure_map]; cases z <;> first | rfl | exact lawWith_call ..
theorem ownedS {p : Prog _ (Commit.Own.Ans (seals caps engine)) α} (n : NoDraw p) :
    Gives (HS g g') (p.via fun z => table (.own z)) (eval (gOwn g) p) := Draws.eval (fun z => givesS g g' (.own z)) n
abbrev Side (E : Evaluator) := Waiting (Book (Input E)) Ahead
variable (P : Setting E) (κ : Dealt)
def padS := Pad.realHost (pads P) fun z => table (R := Tossed) (.pad z)
def codeS : Code (Two Tossed Table'.Ans) E (Side E) := waiting (π := Book (Input E)) P κ (padS P) boxed
/-- The claims on the lists l, and their end. -/
def claimAll (m : Memory E) (l : List (Task × ByParty Digest)) (b : Side E) : Prog (_ ⊕ Table') (Two Tossed Table'.Ans) (Side E) :=
  l.foldlM (fun s y => claim P boxed m y s) b >>= fun s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close)
theorem tests_side (stem L o) : ∀ l (s : Side E), Gives (HS g g') ((codeS P κ).tests stem L o l s)
    ((testedAll (gOwn g) stem L o l s.seals).1, { s with seals := (testedAll (gOwn g) stem L o l s.seals).2 })
  | [], _ => .pure _
  | k :: l, s => by
    have a := (ownedS g g' (noDraw_test s.seals (stem k) ((L k).getD 0) ((o k).getD 0))).map fun r => (r.1, { s with seals := r.2 })
    rw [Commit.test_via] at a
    exact Draws.then' a ((tests_side stem L o l _).map _)
theorem gives_streams : ∃ f : Stem × Digest → Stream, Gives (HS g g') coinStreams f ∧ ∀ tid j c, f (.coin tid j, c) = gs g (.coin tid j, c) :=
  ⟨_, ((Draws.each fun k => givesS g g' (.own (.inr (.coin ((Finite.equivFin (Digest × Party × Digest)).symm k).1
      ((Finite.equivFin (Digest × Party × Digest)).symm k).2.1, ((Finite.equivFin (Digest × Party × Digest)).symm k).2.2)))).map _).map _,
    fun tid j c => congrArg (fun z : Digest × Party × Digest => gs g (.coin z.1 z.2.1, z.2.2)) (Equiv.symm_apply_apply _ (tid, j, c))⟩
/-- The point of the list y. -/
def point (f : Stem × Digest → Stream) (s : Seals') (y : Task × ByParty Digest) : Toss :=
  (P.tid y.1, y.2, y.1.signers.sort.map fun k => (back f s (.coin (P.tid y.1) k) ((y.2 k).getD 0)).1)
theorem gives_pieces (s : Seals') (y) : Gives (HS g g') (pieces P s y fun z => table (.own (.inr z))) (point P (gs g) s y).2.2 := by
  have b (st c) : Gives (HS g g') (behind s (fun z => table (.own (.inr z))) st c) (back (gs g) s st c) := by
    unfold behind back; split_ifs; exacts [.pure _, givesS g g' (.own (.inr _))]
  have := (Draws.each fun k => Draws.ite (c := k ∈ y.1.signers) (fun _ => b (.coin (P.tid y.1) k) ((y.2 k).getD 0)) (.pure 0)).map
    fun f => y.1.signers.sort.map fun k => (f k).1
  rwa [List.map_congr_left fun k l => by rw [if_pos ((mem_sort _).1 l)]] at this

/-! ## The relation -/
/-- The state without the points that the next piece makes due. -/
abbrev plainOf (b : Side E) : Right E := ⟨b.seals, b.body, b.stream, b.gate, b.kept, b.pads, ()⟩
/-- A record of the game on coins of Adaptive/Whole/Proof/Boxes, with the points X of plain calls. -/
abbrev ghost (X : List Toss) (s : Box) : Rec := ⟨X, s.claimed, s.draws, false, false⟩
/-- The lists of l are still to be claimed. -/
structure Owed (l : List (Task × ByParty Digest)) (m : Memory E) (a : Gate.State) (t : Late) (b : Side E) (s : Box) : Prop where
  rel : Rel g P κ m a t (plainOf b) (ghost [] s)
  fine : s.bad = false
  pending : ∀ p, p ∈ s.pending ↔ ∃ y ∈ l, Ripe P m t.1 y ∧ b.kept y = none ∧ p = point P (gs g) t.1 y
  caught : ∀ p, Due g P m t.1 p → (∃ p' ∈ s.claimed, coins.key p' = coins.key p) ∨ p ∈ s.pending
/-- No claim is open. -/
abbrev Tied := Owed (E := E) g P κ []
variable {g g' P κ} {m : Memory E} {a : Gate.State} {t : Late} {b : Side E} {s : Box}
theorem _root_.Graupel.Falls.Wide.Wait.Rel.ghost {b : Right E} {r} (k : Rel g P κ m a t b r) {X} (due : s.claimed = r.due)
    (draws : s.draws ≤ r.draws) (h : ∀ p ∈ X, ¬ Due g P m t.1 p) : Rel g P κ m a t b (ghost X s) :=
  { k with tossed := ⟨nofun, k.tossed.value, fun p l => k.tossed.due p (due ▸ l), fun p l => .inr (h p l), draws.trans k.tossed.draws⟩ }
theorem Owed.idle (k : Tied g P κ m a t b s) : s.pending = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun p l => nomatch (k.pending p).1 l
theorem Ripe.listed {c : Seals'} {y} (r : Ripe P m c y) : y ∈ m.listed := List.mem_of_find?_eq_some r.1
theorem Ripe.due {c : Seals'} {y} (r : Ripe P m c y) : Due g P m c (point P (gs g) c y) := ⟨y, Ripe.listed r, rfl, rfl, r.2, rfl⟩
theorem Ripe.same {c : Seals'} {y z} (r : Ripe P m c y) (l : Ripe P m c z) (e : (P.tid z.1, z.2) = (P.tid y.1, y.2)) : z = y := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have := l.1; rw [e1, e2, r.1] at this; exact (Option.some.inj this).symm
/-- A list whose key was claimed has its coin. -/
theorem kept_of {l} (k : Owed g P κ l m a t b s) (live : ¬ m.bad) {y} (r : y ∈ m.listed) {p} (u : p ∈ s.claimed)
    (e : coins.key p = (P.tid y.1, y.2)) : ∃ v, b.kept y = some v ∧ p = (P.tid y.1, y.2, v.1) := by
  obtain ⟨z, v, d, rfl⟩ := k.rel.tossed.due p u
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have f := k.rel.good.find live (k.rel.sealing.kept d).1
  rw [show P.tid z.1 = P.tid y.1 from e1, show z.2 = y.2 from e2, k.rel.good.find live r] at f
  cases f; exact ⟨v, d, rfl⟩
/-- With no claim open, all lists may be passed again. -/
theorem Owed.again (k : Tied g P κ m a t b s) (live : ¬ m.bad) (l) : Owed g P κ l m a t b s := by
  refine { k with pending := fun p => ⟨fun u => (nomatch (k.pending p).1 u), ?_⟩ }
  rintro ⟨y, -, r, n, rfl⟩
  refine (k.caught _ (Ripe.due r)).resolve_left fun ⟨p, u, e⟩ => ?_
  obtain ⟨v, d, -⟩ := kept_of k live (Ripe.listed r) u e
  exact nomatch n.symm.trans d
theorem Owed.run (live : ¬ m.bad) : ∀ {l b s}, Owed g P κ l m a t b s →
    ∃ b' s', lawWith (HS g g') (claimAll P m l b) s = .pure (b', s') ∧ Tied g P κ m a t b' s'
  | [], b, s, k => ⟨b, s, (lawWith_map ..).trans ((congrArg _ ((box_call ..).trans (Toss.Steady.at_close _ _ k.idle))).trans
      (PMF.pure_map ..)), k⟩
  | y :: l, b, s, k => by
    have e : b.seals = t.1 := k.rel.seals
    have step : claimAll P m (y :: l) b = claim P boxed m y b >>= claimAll P m l := by
      simp only [claimAll, List.foldlM_cons, LawfulMonad.bind_assoc]; rfl
    rw [step, claim, e]
    split_ifs with c
    swap
    · refine Owed.run live (l := l) { k with pending := fun p => (k.pending p).trans ⟨?_, fun ⟨z, u, v⟩ => ⟨z, List.mem_cons_of_mem _ u, v⟩⟩ }
      rintro ⟨z, u, v⟩
      exact ⟨z, (List.mem_cons.1 u).resolve_left fun q => c ⟨q ▸ v.1, q ▸ v.2.1⟩, v⟩
    let p := point P (gs g) t.1 y
    have w := k.rel.tossed.ask k.rel.sealing k.rel.good live p.1 p.2.1 p.2.2
    have d : dueOf P (gs g) t.1 m b.kept p.1 p.2.1 p.2.2 = some (.inr y) := by
      unfold dueOf; erw [c.1.1]; rw [Option.bind_some, c.2]; exact if_pos ⟨c.1.2, rfl⟩
    rw [d] at w
    have new : ¬ ∃ p' ∈ s.claimed, coins.key p' = coins.key p := fun u => nomatch w.1.bad ((Toss.ask_due ..).2 (.inr (.inr u)))
    have mem : p ∈ s.pending := (k.pending p).2 ⟨y, List.mem_cons_self, c.1, c.2, rfl⟩
    obtain ⟨left, bad, law, rest, flag⟩ := Toss.Steady.at_claim (S := coins) p (fun z => g (.coin z)) s
    obtain rfl : bad = false := Bool.eq_false_iff.2 fun u => (flag.1 u).elim (by simp [k.fine]) fun u => u.elim (· mem) new
    obtain ⟨b', s'', run, k'⟩ := Owed.run live (l := l) (b := { b with kept := update b.kept y (some (p.2.2, g (.coin p))) })
      (s := ⟨s.draws, left, p :: s.claimed, false⟩)
      ⟨⟨k.rel.seals, k.rel.gate, k.rel.pads, k.rel.good, w.2, ⟨nofun, w.1.value, w.1.due, nofun, w.1.draws⟩, k.rel.hidden, k.rel.coin⟩, rfl,
        fun q => by
          simp only [rest, k.pending]
          constructor
          · rintro ⟨⟨z, u, r, n, rfl⟩, ne⟩
            have zy : z ≠ y := fun q => ne (q ▸ rfl)
            exact ⟨z, (List.mem_cons.1 u).resolve_left zy, r, (update_of_ne zy ..).trans n, rfl⟩
          · rintro ⟨z, u, r, n, rfl⟩
            have zy : z ≠ y := fun q => by rw [q, update_self] at n; cases n
            exact ⟨⟨z, List.mem_cons_of_mem _ u, r, (update_of_ne zy ..).symm.trans n, rfl⟩,
              fun q => zy (Ripe.same c.1 r (congrArg coins.key q))⟩,
        fun q u => by
          by_cases z : q = p
          · exact .inl ⟨p, List.mem_cons_self, z ▸ rfl⟩
          · exact (k.caught q u).imp (fun ⟨p', v, w⟩ => ⟨p', List.mem_cons_of_mem _ v, w⟩) fun v => (rest q).2 ⟨v, z⟩⟩
    refine ⟨b', s'', ?_, k'⟩
    rw [LawfulMonad.bind_assoc, (gives_pieces g g' P t.1 y).give, LawfulMonad.bind_assoc, lawWith_seq]
    erw [lawWith_map, box_call, law]
    rw [PMF.pure_map, PMF.pure_bind, pure_bind]
    refine Eq.trans (congrArg (fun c => lawWith _ (claimAll P m l { b with seals := c, kept := _ }) _) e.symm) run
end Wide.Steady.Claims
end Graupel.Falls
