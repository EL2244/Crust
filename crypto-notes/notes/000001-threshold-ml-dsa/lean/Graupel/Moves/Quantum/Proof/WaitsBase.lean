import Graupel.Adaptive.Quantum.Proof.WaitAll
import Graupel.Moves.Proof.PadWait
import Graupel.Moves.Proof.WaitAll
import Graupel.Moves.Quantum.Proof.LowerPlan
/-! # Across resharing, the hop Waits with claimed coins: the host on the right, the relation, and the claims after an opening -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady.Claims
export Graupel.Falls.Wide.Steady (Tossed Ahead)
export Graupel.Falls.Wide.Steady.Claims (Box ghost)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Graupel.Reshare.Moves.Wide.Wait
variable {E : Evaluator} {L : Line} {α β : Type} (g g' : (z : Table' L) → z.Ans)

/-! ## The host and the code on the right -/
def HS := Up.beside (gRight g g') fun x (s : Box) => Toss.Steady.at' (S := coins) (fun z => g (.coin z)) s x
theorem box_call (x s) : lawWith (HS g g') (call (Sum.inl x)) s = Toss.Steady.at' (S := coins) (fun z => g (.coin z)) s x := lawWith_call ..
def rS : (z : Table' L) → Prog (_ ⊕ Table' L) (Two Tossed Table'.Ans) z.Ans
  | .top z => table (.top z) | .own z => table (.own z) | .seal z => table (.seal z) | .coin z => pure (g (.coin z))
  | .gate z => table (.gate z) | .pad c z => table (.pad c z) | .place z => table (.place z) | .deal z => table (.deal z)
  | .fresh z => table (.fresh z)
theorem givesS (z) : Gives (HS g g') (rS g z) (g z) := fun t => by
  rw [PMF.pure_map]; cases z <;> first | rfl | exact lawWith_call ..
theorem ownedS {p : Prog _ (Commit.Own.Ans (seals caps engine)) α} (n : NoDraw p) :
    Gives (HS g g') (p.via fun z => table (.own z)) (eval (gOwn g) p) := Draws.eval (fun z => givesS g g' (.own z)) n
abbrev Side (E : Evaluator) (L : Line) := Waiting L (Books E L) Ahead
variable (P : Setting E) (κ : Dealt L)
def padS := Pads.realHost (pads L P) fun c z => table (R := Tossed) (L := L) (.pad c z)
def codeS : Code (Two Tossed (Table'.Ans (L := L))) E L (Side E L) := waiting (π := Books E L) P κ (padS P) boxed
/-- The claims on the lists l, and their end. -/
def claimAll (m : Memory E L) (l : List (Job L × ByParty Digest)) (b : Side E L) :
    Prog (_ ⊕ Table' L) (Two Tossed Table'.Ans) (Side E L) :=
  l.foldlM (fun s y => claim P boxed m y s) b >>= fun s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close)
theorem tests_side (stem l' o) : ∀ l (s : Side E L), Gives (HS g g') ((codeS P κ).tests stem l' o l s)
    ((testedAll (gOwn g) stem l' o l s.seals).1, { s with seals := (testedAll (gOwn g) stem l' o l s.seals).2 })
  | [], _ => .pure _
  | k :: l, s => by
    have a := (ownedS g g' (noDraw_test s.seals (stem k) ((l' k).getD 0) ((o k).getD 0))).map fun r => (r.1, { s with seals := r.2 })
    rw [Commit.test_via] at a
    exact Draws.then' a ((tests_side stem l' o l _).map _)
theorem gives_streams : ∃ f : Stem × Digest → Stream, Gives (HS g g') coinStreams f ∧ ∀ tid j c, f (.coin tid j, c) = gs g (.coin tid j, c) :=
  ⟨_, ((Draws.each fun k => givesS g g' (.own (.inr (.coin ((Finite.equivFin (Digest × Party × Digest)).symm k).1
      ((Finite.equivFin (Digest × Party × Digest)).symm k).2.1, ((Finite.equivFin (Digest × Party × Digest)).symm k).2.2)))).map _).map _,
    fun tid j c => congrArg (fun z : Digest × Party × Digest => gs g (.coin z.1 z.2.1, z.2.2)) (Equiv.symm_apply_apply _ (tid, j, c))⟩
/-- The point of the list y. -/
def point (f : Stem × Digest → Stream) (s : Seals') (y : Job L × ByParty Digest) : Toss :=
  (P.tid y.1, y.2, y.1.signers.sort.map fun k => (back f s (.coin (P.tid y.1) k) ((y.2 k).getD 0)).1)
theorem gives_pieces (s : Seals') (y : Job L × ByParty Digest) :
    Gives (HS g g') (pieces P s y fun z => table (.own (.inr z))) (point P (gs g) s y).2.2 := by
  have b (st c) : Gives (HS g g') (behind s (fun z => table (.own (.inr z))) st c) (back (gs g) s st c) := by
    unfold behind Falls.Wide.back; split_ifs; exacts [.pure _, givesS g g' (.own (.inr _))]
  have := (Draws.each fun k => Draws.ite (c := k ∈ y.1.signers) (fun _ => b (.coin (P.tid y.1) k) ((y.2 k).getD 0)) (.pure 0)).map
    fun f => y.1.signers.sort.map fun k => (f k).1
  rwa [List.map_congr_left fun k l => by rw [if_pos ((mem_sort _).1 l)]] at this

/-! ## The relation -/
/-- The state without the points that the next piece makes due. -/
abbrev plainOf (b : Side E L) : Right E L := ⟨b.seals, b.body, b.stream, b.gate, b.kept, b.pads, ()⟩
/-- The lists of l are still to be claimed. -/
structure Owed (l : List (Job L × ByParty Digest)) (W : Given L) (m : Memory E L) (a : Gate.State) (t : Late) (b : Side E L) (s : Box) :
    Prop where
  rel : Rel g P κ W m a t (plainOf b) (ghost [] s)
  fine : s.bad = false
  pending : ∀ p, p ∈ s.pending ↔ ∃ y ∈ l, Ripe P m t.1 y ∧ b.kept y = none ∧ p = point P (gs g) t.1 y
  caught : ∀ p, Due g P m t.1 p → (∃ p' ∈ s.claimed, coins.key p' = coins.key p) ∨ p ∈ s.pending
/-- No claim is open. -/
abbrev Paid := Owed (E := E) g P κ []
variable {g g' P κ} {W : Given L} {m : Memory E L} {a : Gate.State} {t : Late} {b : Side E L} {s : Box}
theorem ghostly {b : Right E L} {r} (k : Rel g P κ W m a t b r) {X} (due : s.claimed = r.due)
    (draws : s.draws ≤ r.draws) (h : ∀ p ∈ X, ¬ Due g P m t.1 p) : Rel g P κ W m a t b (ghost X s) :=
  { k with tossed := ⟨nofun, k.tossed.value, fun p l => k.tossed.due p (due ▸ l), fun p l => .inr (h p l), draws.trans k.tossed.draws⟩ }
theorem Owed.idle (k : Paid g P κ W m a t b s) : s.pending = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun p l => nomatch (k.pending p).1 l
theorem ripe_listed {c : Seals'} {y} (r : Ripe P m c y) : y ∈ m.listed := List.mem_of_find?_eq_some r.1
theorem ripe_due {c : Seals'} {y} (r : Ripe P m c y) : Due g P m c (point P (gs g) c y) := ⟨y, ripe_listed r, rfl, rfl, r.2, rfl⟩
theorem ripe_same {c : Seals'} {y z} (r : Ripe P m c y) (l : Ripe P m c z) (e : (P.tid z.1, z.2) = (P.tid y.1, y.2)) : z = y := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have := l.1; rw [e1, e2, r.1] at this; exact (Option.some.inj this).symm
/-- A list whose key was claimed has its coin. -/
theorem kept_of {l} (k : Owed g P κ l W m a t b s) (live : ¬ m.bad) {y} (r : y ∈ m.listed) {p} (u : p ∈ s.claimed)
    (e : coins.key p = (P.tid y.1, y.2)) : ∃ v, b.kept y = some v ∧ p = (P.tid y.1, y.2, v.1) := by
  obtain ⟨z, v, d, rfl⟩ := k.rel.tossed.due p u
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have f := k.rel.good.find live (k.rel.sealing.kept d).1
  rw [show P.tid z.1 = P.tid y.1 from e1, show z.2 = y.2 from e2, k.rel.good.find live r] at f
  cases f; exact ⟨v, d, rfl⟩
/-- With no claim open, all lists may be passed again. -/
theorem Owed.again (k : Paid g P κ W m a t b s) (live : ¬ m.bad) (l) : Owed g P κ l W m a t b s := by
  refine { k with pending := fun p => ⟨fun u => (nomatch (k.pending p).1 u), ?_⟩ }
  rintro ⟨y, -, r, n, rfl⟩
  refine (k.caught _ (ripe_due r)).resolve_left fun ⟨p, u, e⟩ => ?_
  obtain ⟨v, d, -⟩ := kept_of k live (ripe_listed r) u e
  exact nomatch n.symm.trans d
theorem Owed.run (live : ¬ m.bad) : ∀ {l b s}, Owed g P κ l W m a t b s →
    ∃ b' s', lawWith (HS g g') (claimAll P m l b) s = .pure (b', s') ∧ Paid g P κ W m a t b' s'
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
              fun q => zy (ripe_same c.1 r (congrArg coins.key q))⟩,
        fun q u => by
          by_cases z : q = p
          · exact .inl ⟨p, List.mem_cons_self, z ▸ rfl⟩
          · exact (k.caught q u).imp (fun ⟨p', v, w⟩ => ⟨p', List.mem_cons_of_mem _ v, w⟩) fun v => (rest q).2 ⟨v, z⟩⟩
    refine ⟨b', s'', ?_, k'⟩
    rw [LawfulMonad.bind_assoc, (gives_pieces g g' P t.1 y).give, LawfulMonad.bind_assoc, lawWith_seq]
    erw [lawWith_map, box_call, law]
    rw [PMF.pure_map, PMF.pure_bind, pure_bind]
    refine Eq.trans (congrArg (fun c => lawWith _ (claimAll P m l { b with seals := c, kept := _ }) _) e.symm) run
end Graupel.Reshare.Moves.Wide.Steady.Claims
