import Graupel.Adaptive.Whole.Proof.WaitBase
/-! # The two games of the hop Waits at fixed tables -/
noncomputable section
namespace Graupel.Falls.Wide.Wait
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} {α β : Type} (g g' : (z : Table') → z.Ans)

theorem fixed_route {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {f : (z : Z) → V z} {f' : (z : Z') → V' z} {r : (z : Z) → Prog Z' V' (V z)}
    (h : ∀ z, fixed f' (r z) = .pure (f z)) (p : Prog Z V α) : fixed f' (p.via r) = fixed f p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask z k ih => exact (fixed_bind f' (r z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem fixed_leaves {Z : Type} {V : Z → Type} (f : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed f p).support, P a := by
  induction p with
  | ret a => intro b m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw d k ih => intro b m; obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih a (h a) b m
  | ask z k ih => exact ih _ (h _)
def gBox : (z : Top ⊕ Commit.Own (seals caps engine)) → Commit.Low (seals caps engine) z | .inl z => g (.top z) | .inr z => g (.own z)
def gLeft : (z : Table') → z.Ans
  | .top z => g' (.top z) | .own z => g' (.own z) | .seal z => g (.seal z) | .coin z => g (.coin z) | .gate z => g (.gate z)
  | .pad z => g (.pad z) | .place z => g (.place z) | .prf k x => g (.prf k x) | .fresh z => g (.fresh z)
def gRight : (z : Table') → z.Ans
  | .top z => g (.top z) | .own z => g (.own z) | .seal z => g (.seal z) | .coin z => g' (.coin z) | .gate z => g (.gate z)
  | .pad z => g (.pad z) | .place z => g (.place z) | .prf k x => g (.prf k x) | .fresh z => g (.fresh z)
abbrev Late := Commit.Late (seals caps engine)
abbrev Rec := Toss.Record coins
abbrev TossReply : Toss.Call coins → Type := fun _ => Digest
def HL := Up.beside (gLeft g g') fun x (t : Late) => fixed (gBox g) (Commit.lastHost _ x t)
def HR := Up.beside (gRight g g') fun x (r : Rec) => fixed (V := fun _ : Toss => Digest) (fun z => g (.coin z)) (Toss.host coins call none x r)
def rL : (z : Table') → Prog (_ ⊕ Table') (Two Sealed Table'.Ans) z.Ans
  | .top z => box (.ora (.inl z)) | .own z => pure (g (.own z)) | .seal z => table (.seal z) | .coin z => table (.coin z)
  | .gate z => table (.gate z) | .pad z => table (.pad z) | .place z => table (.place z) | .prf k x => table (.prf k x)
  | .fresh z => table (.fresh z)
def rR : (z : Table') → Prog (_ ⊕ Table') (Two TossReply Table'.Ans) z.Ans
  | .top z => table (.top z) | .own z => table (.own z) | .seal z => table (.seal z) | .coin z => pure (g (.coin z))
  | .gate z => table (.gate z) | .pad z => table (.pad z) | .place z => table (.place z) | .prf k x => table (.prf k x)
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
theorem clash_stays {p : Prog _ (Two Sealed Table'.Ans) α} (c : t.1.clash) : ∀ r ∈ (lawWith (HL g g') p t).support, r.2.1.clash :=
  lawWith_inv (Inv := fun t : Late => t.1.clash) (fun x t c r m => by
    rcases x with x | z
    · exact (fixed_leaves _ (Commit.late_keeps _ _ _ _ x t) r m).clash c
    · cases (PMF.mem_support_pure_iff ..).1 m; exact c) p c
variable (r : Rec)
theorem toss_ask (p due) : lawWith (HR g g') (call (Sum.inl (Toss.Call.ask p due))) r = .pure (g (.coin p), r.ask p due) := by
  refine (lawWith_call ..).trans ?_; cases due <;> rfl
theorem toss_draw : lawWith (HR g g') (call (Sum.inl Toss.Call.draw)) r = (unif Digest).bind fun u => .pure (u, r.draw u) :=
  lawWith_call ..
/-- The same program on tables, on both sides. -/
theorem both (p : Prog Table' Table'.Ans α) {α' β' : Type} {f : α → Prog _ (Two Sealed Table'.Ans) α'} {f' : α → Prog _ (Two TossReply Table'.Ans) β'}
    {Rel} {t r} (k : ∀ a, Sim Rel (lawWith (HL g g') (f a) t) (lawWith (HR g g') (f' a) r)) :
    Sim Rel (lawWith (HL g g') (p.via (rL g) >>= f) t) (lawWith (HR g g') (p.via (rR g) >>= f') r) := by
  rw [(Draws.via (givesL g g') p).seq, (Draws.via (givesR g g') p).seq]; exact .draw _ fun a _ => k a

/-! ## The codes -/
variable (P : Setting E) (κ : Dealt)
abbrev Right (E : Evaluator) := Waiting (Book (Input E)) Unit
def padR := Pad.realHost (pads P) fun z => table (R := TossReply) (.pad z)
def codeR : Code (Two TossReply Table'.Ans) E (Right E) :=
  waiting (π := Book (Input E)) P κ (padR P) fun x _ => (·, ()) <$> call (Sum.inl x)
theorem tests_left (stem L o) (s : Gate.State) : ∀ l (t : Late), lawWith (HL g g') ((sealing P κ).tests stem L o l s) t =
    .pure (((testedAll (gOwn g) stem L o l t.1).1, s), (testedAll (gOwn g) stem L o l t.1).2, t.2)
  | [], _ => rfl
  | k :: l, t => by
    rw [Code.tests, lawWith_seq]
    erw [lawWith_map, box_test]
    rw [PMF.pure_map, PMF.pure_bind, lawWith_map, tests_left stem L o s l, PMF.pure_map]; rfl
theorem tests_right (stem L o) : ∀ l (s : Right E), Gives (HR g g') ((codeR P κ).tests stem L o l s)
    ((testedAll (gOwn g) stem L o l s.seals).1, { s with seals := (testedAll (gOwn g) stem L o l s.seals).2 })
  | [], _ => .pure _
  | k :: l, s => by
    have a := (owned g g' (noDraw_test s.seals (stem k) ((L k).getD 0) ((o k).getD 0))).map fun r => (r.1, { s with seals := r.2 })
    rw [Commit.test_via] at a
    exact Draws.then' a ((tests_right stem L o l _).map _)
/-- The noisy nonce, the pad and the rounded share of w of one attempt. -/
def nonceOf (u : At E) : Pair := eval g (u.nonce P (fun z => call (Table'.place z)) (κ.2 u.j))
def padOf (x : Input E) (j : Party) : Pads := amongOf (fun z => g (.pad z)) (x.name P) x.set j
def wOf (u : At E) : Stream := (0, round14 (Common.image P.T.A (nonceOf g P κ u) + (padOf g P (.w u.B u.a) u.j).1))
theorem nonce_left (u : At E) : Gives (HL g g') (u.nonce P (fun z => table (.place z)) (κ.2 u.j)) (nonceOf g P κ u) := by
  have := Draws.eval (givesL g g') (nonce_noDraw P (fun z => call (Table'.place z)) (fun _ => noDraw_call _) u (κ.2 u.j))
  rwa [via_nonce] at this
theorem nonce_right (u : At E) : Gives (HR g g') (u.nonce P (fun z => table (.place z)) (κ.2 u.j)) (nonceOf g P κ u) := by
  have := Draws.eval (givesR g g') (nonce_noDraw P (fun z => call (Table'.place z)) (fun _ => noDraw_call _) u (κ.2 u.j))
  rwa [via_nonce] at this
theorem pad_left (x : Input E) (j) : Gives (HL g g') (Up.among (fun z => table (.pad z)) (x.name P) x.set j) (padOf g P x j) :=
  gives_among (fun z => givesL g g' (.pad z)) _ _ _
theorem pad_right (x : Input E) (j b) : Gives (HR g g') (padR P (.pad x j) b) (padOf g P x j, b.send (Input.name P) Input.set x j) :=
  (gives_among (fun z => givesR g g' (.pad z)) _ _ _).map _
theorem all_right (x : Input E) (b) : Gives (HR g g') (padR P (.all x) b) (fun j => if j ∈ (b.touch (Input.name P) Input.set x).honest Input.set x
    then padOf g P x j else 0, b.all (Input.name P) Input.set x) :=
  (Draws.each fun _ => Draws.ite (fun _ => gives_among (fun z => givesR g g' (.pad z)) _ _ _) (.pure 0)).map _
theorem edges_right (n j) : ∀ (l : List Party) b, Gives (HR g g') (edges P (padR P) n j l b)
    ((l.map fun k => Up.signed j k (g (.pad (n, min j k, max j k)))).sum, l.foldl (fun b k => b.edge (Input.name P) Input.set n (min j k) (max j k)) b)
  | [], _ => .pure _
  | k :: l, _ => Draws.then' ((givesR g g' (.pad (n, min j k, max j k))).map _) ((edges_right n j l _).map _)
end Graupel.Falls.Wide.Wait
