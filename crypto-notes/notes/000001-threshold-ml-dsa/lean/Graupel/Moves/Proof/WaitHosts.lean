import Graupel.Adaptive.Whole.Proof.WaitAll
import Graupel.Moves.Proof.WidePlan
/-! # Across resharing: the two games of the hop Waits at fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Wait
export Graupel.Falls.Wide.Wait (fixed_route fixed_leaves Late Rec TossReply pure_le)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide (Stream amongOf gives_among streamsOf tested testedAll noDraw_read noDraw_test)
variable {E : Evaluator} {L : Line} {α β : Type}

/-! ## The routines on tables commute with a route -/
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (P : Setting E) (r : (x : Q) → Prog Q' R' (R x))
  (read : (z : Place L) → Prog Q R z.Ans) (up : (z : Top) → Prog Q R (z.Ans engine))
theorem via_nonce (u : At E L) (v) : (u.nonce P read v).via r = u.nonce P (fun z => (read z).via r) v := by
  simp only [At.nonce, Common.via_bind, Common.via_pure]
theorem via_value (y : Live E L) (v) : (y.value P read v).via r = y.value P (fun z => (read z).via r) v := Common.via_map ..
theorem via_lock (y : Live E L) (v v' l') : (y.lock P read up v v' l').via r =
    y.lock P (fun z => (read z).via r) (fun z => (up z).via r) v v' l' := by
  simp only [Live.lock, Up.multipliers, Common.via_bind, Common.via_pure, via_each]
theorem via_response (y : Live E L) (v v' l') : (y.response P read up v v' l').via r =
    y.response P (fun z => (read z).via r) (fun z => (up z).via r) v v' l' := by
  simp only [Live.response, Up.masking, Common.via_bind, Common.via_pure, via_nonce]
theorem nonce_noDraw (h : ∀ z, NoDraw (read z)) (u : At E L) (v) : NoDraw (u.nonce P read v) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
end
variable (g g' : (z : Table' L) → z.Ans)
def gBox : (z : Top ⊕ Commit.Own (seals caps engine)) → Commit.Low (seals caps engine) z | .inl z => g (.top z) | .inr z => g (.own z)
def gLeft : (z : Table' L) → z.Ans
  | .top z => g' (.top z) | .own z => g' (.own z) | .seal z => g (.seal z) | .coin z => g (.coin z) | .gate z => g (.gate z)
  | .pad c z => g (.pad c z) | .place z => g (.place z) | .deal z => g (.deal z) | .fresh z => g (.fresh z)
def gRight : (z : Table' L) → z.Ans
  | .top z => g (.top z) | .own z => g (.own z) | .seal z => g (.seal z) | .coin z => g' (.coin z) | .gate z => g (.gate z)
  | .pad c z => g (.pad c z) | .place z => g (.place z) | .deal z => g (.deal z) | .fresh z => g (.fresh z)
def HL := Up.beside (gLeft g g') fun x (t : Late) => fixed (gBox g) (Commit.lastHost _ x t)
def HR := Up.beside (gRight g g') fun x (r : Rec) => fixed (V := fun _ : Toss => Digest) (fun z => g (.coin z)) (Toss.host coins call none x r)
def rL : (z : Table' L) → Prog (_ ⊕ Table' L) (Two Sealed Table'.Ans) z.Ans
  | .top z => box (.ora (.inl z)) | .own z => pure (g (.own z)) | .seal z => table (.seal z) | .coin z => table (.coin z)
  | .gate z => table (.gate z) | .pad c z => table (.pad c z) | .place z => table (.place z) | .deal z => table (.deal z)
  | .fresh z => table (.fresh z)
def rR : (z : Table' L) → Prog (_ ⊕ Table' L) (Two TossReply Table'.Ans) z.Ans
  | .top z => table (.top z) | .own z => table (.own z) | .seal z => table (.seal z) | .coin z => pure (g (.coin z))
  | .gate z => table (.gate z) | .pad c z => table (.pad c z) | .place z => table (.place z) | .deal z => table (.deal z)
  | .fresh z => table (.fresh z)
theorem givesL (z) : Gives (HL g g') (rL g z) (g z) := fun t => by
  rw [PMF.pure_map]; cases z <;> first | rfl | exact lawWith_call ..
theorem givesR (z) : Gives (HR g g') (rR g z) (g z) := fun t => by
  rw [PMF.pure_map]; cases z <;> first | rfl | exact lawWith_call ..
/-- The table of the commitments' private oracles, and its streams. -/
abbrev gOwn (z : Commit.Own (seals caps engine)) : z.Ans := g (.own z)
abbrev gs := streamsOf (gOwn g)
theorem boxed (p : Prog _ (Commit.Own.Ans (seals caps engine)) α) : fixed (gBox g) (p.via fun z => call (Sum.inr z)) = fixed (gOwn g) p :=
  fixed_route (fun _ => rfl) p
theorem owned {p : Prog _ (Commit.Own.Ans (seals caps engine)) α} (n : NoDraw p) :
    Gives (HR g g') (p.via fun z => table (.own z)) (eval (gOwn g) p) := Draws.eval (fun z => givesR g g' (.own z)) n
variable (t : Late)
theorem box_read (st o) : lawWith (HL g g') (box (.ora (.inr (st, o)))) t = .pure (eval (gOwn g) (t.1.read (Commit.factored _) st o), t) := by
  refine (lawWith_call ..).trans ((fixed_map ..).trans ?_)
  rw [← Commit.read_via, boxed, fixed_eval _ (noDraw_read ..), PMF.pure_map]
theorem box_test (st c o) : lawWith (HL g g') (box (.test st c o)) t =
    .pure ((tested (gOwn g) t.1 st c o).1, (tested (gOwn g) t.1 st c o).2, t.2) := by
  refine (lawWith_call ..).trans ((fixed_map ..).trans ?_)
  rw [← Commit.test_via, boxed, fixed_eval _ (noDraw_test ..), PMF.pure_map]; rfl
variable {t}
theorem box_lot {h : Handle} {st} (e : t.1.stage h = .new) (ok : (seals caps engine).kind st = h.1) (v) :
    lawWith (HL g g') (box (.lot h st v)) t = (unif Digest).bind fun c =>
      (if v.isSome then (unif Stream).map some else PMF.pure none).bind fun y =>
        .pure (some (c, y), t.1.sealAt h st c, update t.2 h (y.bind fun b => v.map (b - ·))) := by
  refine (lawWith_call ..).trans ((fixed_map ..).trans ?_)
  rw [Commit.lot_new e ok]
  exact (PMF.map_bind ..).trans (congrArg _ (funext fun c => (PMF.map_bind ..).trans (congrArg _ (funext fun y =>
    (PMF.pure_map _ (some (c, y), t.1.sealAt h st c)).trans (by simp only [Option.elim]; congr!)))))
theorem box_opens {h : Handle} {st c} (e : t.1.stage h = .sealed st c) :
    lawWith (HL g g') (box (.opens h)) t = ((t.2 h).elim (unif Stream) .pure).bind fun x => (unif Seed).bind fun n =>
      .pure (some n, t.1.openAt h st (c, x) n, t.2) := by
  refine (lawWith_call ..).trans ((fixed_bind ..).trans ?_)
  have (x : Stream) : fixed (gBox g) ((fun r => (r.1, r.2, t.2)) <$> t.1.opens h x) =
      (unif Seed).bind fun n => .pure (some n, t.1.openAt h st (c, x) n, t.2) := by rw [Commit.opens_sealed e]; rfl
  simp only [this]
  cases t.2 h
  · exact congrArg (PMF.bind · _) (PMF.bind_pure _)
  · rfl
theorem clash_stays {p : Prog _ (Two Sealed (Table'.Ans (L := L))) α} (c : t.1.clash) : ∀ r ∈ (lawWith (HL g g') p t).support, r.2.1.clash :=
  lawWith_inv (Inv := fun t : Late => t.1.clash) (fun x t c r m => by
    rcases x with x | z
    · exact (fixed_leaves _ (Commit.late_keeps _ _ _ _ x t) r m).clash c
    · cases (PMF.mem_support_pure_iff ..).1 m; exact c) p c
variable (r : Rec)
theorem toss_ask (p due) : lawWith (HR g g') (call (Sum.inl (Toss.Call.ask p due))) r = .pure (g (.coin p), r.ask p due) := by
  refine (lawWith_call ..).trans ?_; cases due <;> rfl
theorem toss_draw : lawWith (HR g g') (call (Sum.inl Toss.Call.draw)) r = (unif Digest).bind fun u => .pure (u, r.draw u) :=
  lawWith_call ..

/-! ## The codes -/
variable (P : Setting E) (κ : Dealt L)
abbrev Books (E : Evaluator) (L : Line) := (L.Place → Book (Input E L)) × Given L
abbrev Left (L : Line) := Gate.State × Given L
abbrev Right (E : Evaluator) (L : Line) := Waiting L (Books E L) Unit
def padR := Pads.realHost (pads L P) fun c z => table (R := TossReply) (L := L) (.pad c z)
def codeR : Code (Two TossReply (Table'.Ans (L := L))) E L (Right E L) :=
  waiting (π := Books E L) P κ (padR P) fun x _ => (·, ()) <$> call (Sum.inl x)
theorem tests_left (stem l' o) (s : Left L) : ∀ l (t : Late), lawWith (HL g g') ((sealing P κ).tests stem l' o l s) t =
    .pure (((testedAll (gOwn g) stem l' o l t.1).1, s), (testedAll (gOwn g) stem l' o l t.1).2, t.2)
  | [], _ => rfl
  | k :: l, t => by
    rw [Code.tests, lawWith_seq]
    erw [lawWith_map, box_test]
    rw [PMF.pure_map, PMF.pure_bind, lawWith_map, tests_left stem l' o s l, PMF.pure_map]; rfl
theorem tests_right (stem l' o) : ∀ l (s : Right E L), Gives (HR g g') ((codeR P κ).tests stem l' o l s)
    ((testedAll (gOwn g) stem l' o l s.seals).1, { s with seals := (testedAll (gOwn g) stem l' o l s.seals).2 })
  | [], _ => .pure _
  | k :: l, s => by
    have a := (owned g g' (noDraw_test s.seals (stem k) ((l' k).getD 0) ((o k).getD 0))).map fun r => (r.1, { s with seals := r.2 })
    rw [Commit.test_via] at a
    exact Draws.then' a ((tests_right stem l' o l _).map _)
/-- A pad, the noisy nonce, the signed pads and the rounded share of w of one attempt. -/
def cellOf (W : Given L) (c : L.Place) (z : Edge) : Pads := (W (c, z)).getD (g (.pad c z))
def nonceOf (u : At E L) : Pair := eval g (u.nonce P (fun z => call (Table'.place z)) (κ.2 (u.B.t.c, u.j)))
def padOf (W : Given L) (c : L.Place) (x : Input E L) (j : Party) : Pads := amongOf (cellOf g W c) (x.name P) x.set j
def wOf (W : Given L) (u : At E L) : Stream :=
  (0, round14 (Common.image P.T.A (nonceOf g P κ u) + (padOf g P W u.B.t.c (.w u.B u.a) u.j).1))
theorem nonce_left (u : At E L) : Gives (HL g g') (u.nonce P (fun z => table (.place z)) (κ.2 (u.B.t.c, u.j))) (nonceOf g P κ u) := by
  have := Draws.eval (givesL g g') (nonce_noDraw P (fun z => call (Table'.place z)) (fun _ => noDraw_call _) u (κ.2 (u.B.t.c, u.j)))
  rwa [via_nonce] at this
theorem nonce_right (u : At E L) : Gives (HR g g') (u.nonce P (fun z => table (.place z)) (κ.2 (u.B.t.c, u.j))) (nonceOf g P κ u) := by
  have := Draws.eval (givesR g g') (nonce_noDraw P (fun z => call (Table'.place z)) (fun _ => noDraw_call _) u (κ.2 (u.B.t.c, u.j)))
  rwa [via_nonce] at this
variable (W : Given L) (c : L.Place)
theorem cell_left (z) : Gives (HL g g') (W.read c z) (cellOf g W c z) := by
  unfold Given.read cellOf; cases W (c, z); exacts [givesL g g' (.pad c z), .pure _]
theorem cell_right (z) : Gives (HR g g') (W.read c z) (cellOf g W c z) := by
  unfold Given.read cellOf; cases W (c, z); exacts [givesR g g' (.pad c z), .pure _]
theorem pad_left (x : Input E L) (j) : Gives (HL g g') (W.pad P x j) (padOf g P W x.batch.t.c x j) :=
  gives_among (cell_left g g' W _) _ _ _
variable (b : L.Place → Book (Input E L))
theorem run_right {x v b'} (h : Gives (HR g g') (Pad.realHost (pads L P) (W.read c) x (b c)) (v, b')) :
    Gives (HR g g') (padR P (.run c x) (b, W)) (v, update b c b', W) := by
  have := h.map fun r => (r.1, @update _ _ (fun _ _ => propDecidable _) b c r.2, W)
  refine fun t => (this t).trans ?_; congr!
theorem give_right (z v) : Gives (HR g g') (padR P (.give c z v) (b, W))
    ((), update b c ((b c).edge (Input.name P) Input.set z.1 z.2.1 z.2.2), update W (c, z) (some v)) := by
  convert Draws.pure (H := HR g g') _ using 1; unfold padR Pads.realHost; congr!
theorem edge_right (n i k) : Gives (HR g g') (padR P (.run c (.edge n i k)) (b, W))
    (cellOf g W c (n, i, k), update b c ((b c).edge (Input.name P) Input.set n i k), W) :=
  run_right g g' P W c b ((cell_right g g' W c _).map _)
theorem pad_right (x : Input E L) (j) : Gives (HR g g') (padR P (.run c (.pad x j)) (b, W))
    (padOf g P W c x j, update b c ((b c).send (Input.name P) Input.set x j), W) :=
  run_right g g' P W c b ((gives_among (cell_right g g' W c) _ _ _).map _)
theorem all_right (x : Input E L) : Gives (HR g g') (padR P (.run c (.all x)) (b, W))
    (fun j => if j ∈ ((b c).touch (Input.name P) Input.set x).honest Input.set x then padOf g P W c x j else 0,
      update b c ((b c).all (Input.name P) Input.set x), W) :=
  run_right g g' P W c b ((Draws.each fun _ => Draws.ite (fun _ => gives_among (cell_right g g' W c) _ _ _) (.pure 0)).map _)
theorem edges_right (n j) : ∀ (l : List Party) b, Gives (HR g g') (edges P (padR P) c n j l (b, W))
    ((l.map fun k => Up.signed j k (cellOf g W c (n, min j k, max j k))).sum,
      update b c (l.foldl (fun b k => b.edge (Input.name P) Input.set n (min j k) (max j k)) (b c)), W)
  | [], b => by rw [List.foldl_nil, update_eq_self]; exact .pure _
  | k :: l, b => by
    have := edges_right n j l (update b c ((b c).edge (Input.name P) Input.set n (min j k) (max j k)))
    rw [update_idem, update_self] at this
    exact Draws.then' (edge_right g g' P W c b _ _ _) (this.map _)
end Graupel.Reshare.Moves.Wide.Wait
