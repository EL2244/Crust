import Gyre.Keyed.Proof.TypedEval
import Gyre.Keyed.Proof.TypedTop
/-! # The relation between the parties with typed inputs and the extractor over the game below -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : Tables p π) (z z' : Seeds p.N π)
  (enc : Use × Digest → Bytes) (enc₀ : Keyed.Text p π.bare → Bytes)

abbrev Approvals (p : Setup) := List (Party p × (Rho × Vec 6 Fq) × Bytes)
def Logged (r : Rec p π) (x : Node p π) (d : Digest) : Prop := ∃ k, (In.hash x, d, k) ∈ r.2.log
/-- The parcels of an honest dealer for honest members travel on links and open to the hashed key. -/
def Fair (b : Below p π) (i : Party p) (w : Wires p π.bare) : Prop := ∀ l ∉ p.C, ∀ a ∈ w l, a.spare = false ∧ a.ct = (z.link i l).1 ∧
  ∃ k, a.kappa = g.1 (.kappa k b i l) ∧
    a.c = k + g.1 (.mask false ((uniformKey p.C True z l (z.link i l).1).getD (z.link i l).2) a.ct b i l a.kappa)
/-- A signed digest, its input, and its counterpart below. -/
def Signed (c₀ : Option (Record p π)) (ap : Approvals p) (r : Rec p π) (l₀ : List (Party p × Bytes)) (i : Party p) : Use × Digest → Prop
  | (.link, d) => ∃ u, Logged r (.link u (z.kem i).1) d
  | (.hello, d) => ∃ task v ek n j₀, Logged r (.hello task i v ek) d ∧ r.1.get v = some (.nonce n i task ek) ∧ r.1.task task = some j₀ ∧
      (i, enc₀ (.hello n j₀ ek)) ∈ l₀
  | (.header, d) => ∃ sid h b w, Logged r (.head sid i h) d ∧ r.1.batch sid = some b ∧ r.1.wires sid i h.digests = some w ∧ Fair g z b i w ∧
      (i, enc₀ (.head b ⟨w, coefficients b.2 i h.sums, g.1 (.deal b i w)⟩)) ∈ l₀
  | (.objection, d) => ∃ c ∈ c₀, ∃ j ∈ p.C, Logged r (.objection (c.keys i).2 (c.keys j).1) d ∧ (i, enc₀ (.objection j)) ∈ l₀
  | (.statement, d) => ∃ b y₀, r.1.get d = some (.claim b y₀) ∧ (i, enc₀ (.claim b y₀)) ∈ l₀
  | (.approval, d) => ∃ k m rho t, (∃ a, Logged r (.approval (a, k) m) d) ∧ r.1.get k = some (.key rho t) ∧ (i, (rho, t), m) ∈ ap
  | (.certificate, _) => True
structure Books (c₀ : Option (Record p π)) (ap : Approvals p) (r : Rec p π) (b b' : Book p.N π) (b₀ : Book p.N π.bare) : Prop where
  enrolled : b'.enrolled = b.enrolled
  signed : b'.signed = b.signed
  links : b₀.links = b.links
  below : ∀ i, b₀.enrolled i = (b.enrolled i).map fun k => ((), k.2)
  texts : ∀ y ∈ b.signed, ∃ m, y.2 = enc m ∧ Signed g z enc₀ c₀ ap r b₀.signed y.1 m
/-- The message was approved by the process's own caller, or by enough parties. -/
def Backed (ap : Approvals p) (x : Proc p π) (m : Bytes) : Prop := x.job ≠ .keygen →
  (x.party, (x.key.1, x.key.2.1), m) ∈ ap ∨ p.T ≤ #p.C + #{j | (j, (x.key.1, x.key.2.1), m) ∈ ap}
/-- A job and its meaning. -/
def Means (c : Core p π) : Job → Keyed.Job p π.bare → Prop
  | .keygen, j => j = .keygen
  | .sign name w B, j => ∃ a, c.label name = some a ∧ j = .sign a w B
/-- A process that has joined the batch `B`, which means `b`. -/
structure Joined (ap : Approvals p) (c : Core p π) (x : Proc p π) (y : Keyed.Proc p π.bare) (f : Face p π) (B : Batch p π) (b : Below p π) : Prop where
  listing : c.listing B.sid = some (b, B.objections)
  job : b.1 = y.job
  members : ∃ sp, y.members = some (b.2, sp) ∧ ∀ i, ∀ m ∈ B.M i, sp i = m.2
  listed : ∀ i, (b.2 i).isSome = (B.M i).isSome
  own : ∃ h w w₀, x.own = some (h, w) ∧ y.own = some ⟨w₀, coefficients b.2 x.party h.sums, g.1 (.deal b x.party w₀)⟩ ∧
    c.wires B.sid x.party h.digests = some w₀ ∧ (∀ l, (w₀ l).map (·.kappa) = (w l).map (·.kappa)) ∧
    ∀ l, (w l).isSome ↔ (B.M l).isSome ∧ l ≠ x.party
  seen : (x.seen = none ∧ y.script = none) ∨ ∃ V W, x.seen = some V ∧ y.script = some W ∧ c.script V.V = some (b, W) ∧ W.D = V.D ∧
    W.rest = V.rest ∧ f.V = V.V ∧ ∀ W' m, W = Script.push W' (.message m) → Backed ap x m
  said : List.Forall₂ (fun d y₀ => c.get d = some (.claim b y₀) ∧ ∀ W m, y₀ = .vouch (Script.push W (.message m)) → Backed ap x m) x.said y.said
structure Twins (ap : Approvals p) (r : Rec p π) (n : ℕ) (x : Proc p π) (y : Keyed.Proc p π.bare) (f : Face p π) : Prop where
  honest : x.party ∉ p.C
  party : y.party = x.party
  job : Means r.1 x.job y.job ∧ r.1.task x.task = some y.job
  key : ∀ a w B, y.job = .sign a w B → x.key.1 = a.rho ∧ x.key.2.1 = a.t ∧ r.1.get x.key.2.2 = some (.key a.rho a.t)
  nonce : r.1.get x.nonce = some (.nonce n x.party x.task x.spare.1)
  face : f.party = x.party ∧ f.job = x.job ∧ f.task = x.task ∧ f.key = x.key ∧ f.hello = (x.nonce, x.spare.1) ∧ f.batch = x.batch ∧
    f.own = x.own.map (·.1) ∧ f.approved = x.approved
  same : y.spare = x.spare ∧ y.out = x.out ∧ y.coins = x.coins ∧ y.mine = x.mine ∧ y.objected = x.objected ∧ y.keys = x.keys ∧
    y.points = x.points ∧ y.halted = x.halted
  objected : ∀ i ∈ x.objected, i ∈ p.C
  approved : ∀ d ∈ x.approved, ∃ m, Logged r (.message m) d ∧ (x.party, (x.key.1, x.key.2.1), m) ∈ ap
  idle : x.batch = none → y.members = none ∧ x.own = none ∧ x.seen = none ∧ y.script = none ∧ x.said = [] ∧ y.said = []
  joined : ∀ B, x.batch = some B → ∃ b, Joined g ap r.1 x y f B b
/-- The share that a process below reads from the disk. -/
def shareOf (t : Keyed.State p π.bare) (y : Keyed.Proc p π.bare) : Option (Vec 5 Fq) :=
  match y.job with | .sign a .. => t.stored y.party a | .keygen => some 0
/-- The relation between the two worlds. -/
structure Rel (s : State p π) (u : Book p.N π × Rec p π) (d : Desk p π) (t : Keyed.State p π.bare) (b₀ : Book p.N π.bare) : Prop where
  core : d.core = u.2.1
  good : Good mat Γ H E g u.2
  books : Books g z enc enc₀ s.record s.approved u.2 u.1 d.book b₀
  length : t.procs.length = s.procs.length ∧ d.faces.length = s.procs.length
  procs : ∀ n x, s.procs[n]? = some x → ∃ y f, t.procs[n]? = some y ∧ d.faces[n]? = some f ∧ Twins g s.approved u.2 n x y f ∧
    shareOf t y = some x.s1
  asked : ∀ n i j e, In.nonce n i j e ∈ u.2.1.seen → n < s.procs.length
  disk : List.Forall₂ (fun a a₀ => a₀.1 = a.party ∧ u.2.1.label a.name = some a₀.2.1 ∧ a₀.2.1.rho = a.rho ∧ a₀.2.1.t = a.t ∧
    a₀.2.2 = a.s1) s.disk t.disk
  first : List.Forall₂ (fun a a₀ => Means u.2.1 a.1 a₀.1.1 ∧ u.2.1.batch a.2.1 = some a₀.1 ∧
    u.2.1.script a.2.2.1 = some (a₀.1, a₀.2.1) ∧ a₀.2.2 = a.2.2.2) s.first t.first
  desk : d.linked = s.linked ∧ d.record = s.record ∧ d.names = s.disk.map fun k => (k.party, k.name, k.rho, k.t)
  sound : (s.forged = false ∧ (s.record = none → s.procs = [])) ∧ ∀ c ∈ s.record, s.procs ≠ [] → Function.Injective fun l => (c.keys l).1
abbrev law2 (m : Ex p π α) (d : Desk p π) (w : Keyed.State p π.bare × Book p.N π.bare) := lawWith (host2 Γ H E enc₀ g z) (m d) w
/-- Equal answers and related states, unless the record is bad. -/
def Alike (r : (α × State p π) × Book p.N π × Rec p π) (r' : (α × Desk p π) × Keyed.State p π.bare × Book p.N π.bare) : Prop :=
  r.2.2.2.bad ∨ (r.1.1 = r'.1.1 ∧ Rel mat Γ H E g z enc enc₀ r.1.2 r.2 r'.1.2 r'.2.1 r'.2.2)
structure Fine : Prop where
  keeps : Keeps
  one : OneToOne
  ok : p.Ok
  shaped : Shaped Γ
  inj : Function.Injective enc
  inj₀ : Function.Injective enc₀
  id : z'.id = z.id
  kem : ∀ i, (z'.kem i).1 = (z.kem i).1
/-- One move keeps the relation. -/
def Mirrors (mv : Move p π) : Prop := ∀ s u d t b₀, Rel mat Γ H E g z enc enc₀ s u d t b₀ →
  Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (drive enc mat Γ H E z.public mv s) u)
    (law2 Γ H E g z enc₀ (mimic z' enc mat Γ H E mv) d (t, b₀))

/-! ## Laws of the extractor's steps -/
variable {mat Γ H E g z z' enc enc₀}
theorem law2_bind (m : Ex p π α) (f : α → Ex p π β) (d w) : law2 Γ H E g z enc₀ (m >>= f) d w =
    (law2 Γ H E g z enc₀ m d w).bind fun r => law2 Γ H E g z enc₀ (f r.1.1) r.1.2 r.2 := lawWith_seq _ _ _ _
theorem law2_map (f : α → β) (m : Ex p π α) (d w) : law2 Γ H E g z enc₀ (f <$> m) d w =
    (law2 Γ H E g z enc₀ m d w).bind fun r => .pure ((f r.1.1, r.1.2), r.2) := lawWith_seq _ _ _ _
theorem law2_pure (a : α) (d w) : law2 Γ H E g z enc₀ (pure a) d w = .pure ((a, d), w) := rfl
theorem law2_get (d w) : law2 Γ H E g z enc₀ get d w = .pure ((d, d), w) := rfl
theorem law2_modify (f) (d w) : law2 Γ H E g z enc₀ (modify f) d w = .pure (((), f d), w) := rfl
theorem law2_setFace (n x) (d w) : law2 Γ H E g z enc₀ (setFace n x) d w = .pure (((), { d with faces := d.faces.set n x }), w) := rfl
theorem law2_move (mv) (d t b₀) : law2 Γ H E g z enc₀ (move mv) d (t, b₀) =
    (lawR g z (Keyed.drive enc₀ Γ H E mv t) b₀).map fun r => ((r.1.1, d), r.1.2, r.2) := by
  show PMF.bind (under _ _ _ _) _ = _
  simp only [under, PMF.bind_map]; rfl
theorem law2_routed (c : Core p π) (x : In p π) (w) : lawWith (host2 Γ H E enc₀ g z) (routed c x) w = .pure (val g c x, w) := by
  unfold routed val
  cases c.route x with
  | none => exact PMF.pure_bind _ _
  | some y =>
    show PMF.bind (under _ _ _ _) _ = _
    simp only [under, Keyed.answer, lawWith_map]
    show PMF.bind (PMF.map _ (PMF.map _ (PMF.bind (PMF.pure _) _))) _ = _
    simp only [PMF.pure_bind, lawWith, PMF.pure_map]; rfl
theorem law2_small {α : Type} (c : Tiny p π α) (hc : NoDraw c) (r : Rec p π) (w) : lawWith (host2 Γ H E enc₀ g z)
    (c.serve (fun y c => (fun v => (v, c.after mat Γ H E y.1 y.2 v)) <$> routed c y.1) r.1) w =
    .pure (((steps mat Γ H E g c r).1, (steps mat Γ H E g c r).2.1), w) := by
  induction c generalizing r with
  | ret a => rfl
  | draw => exact False.elim hc
  | ask x k ih =>
    refine (lawWith_seq _ _ _ _).trans ?_
    rw [lawWith_map, law2_routed, PMF.pure_map, PMF.pure_bind]
    exact ih _ (hc _) (r.after mat Γ H E x.1 x.2 _)
theorem law2_note (x : In p π) (r : Rec p π) (w) : lawWith (host2 Γ H E enc₀ g z) (note mat Γ H E routed x r.1) w =
    .pure ((val g r.1 x, (r.next mat Γ H E g x).1), w) := by
  rw [note, law2_small _ (noDraw_expand x), steps_value]; rfl
theorem peek_own (F : Fine Γ z z' enc enc₀) {c₀ ap r b b' b₀} (B : Books g z enc enc₀ c₀ ap r b b' b₀) {x : Service p.N π} (h : reads false x) :
    peek z' b' x = peek z b x := by
  cases x <;> simp only [reads, Bool.false_eq_true] at h
  simp only [peek, B.enrolled, B.signed, F.id]
/-- Public code gives the extractor the same result and record. -/
theorem law2_own (F : Fine Γ z z' enc enc₀) {c : Code p π α} (h : Calm false c) {b r d b₀ c₀ ap r₀} (B : Books g z enc enc₀ c₀ ap r₀ b d.book b₀)
    (e : d.core = r.1) (w) : law2 Γ H E g z enc₀ (own z' mat Γ H E c) d w =
      .pure (((ev mat Γ H E g z b c r).1, { d with core := (ev mat Γ H E g z b c r).2.1 }), w) := by
  induction c generalizing r d with
  | ret a => cases d; cases e; rfl
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · have hs : lawWith (host2 Γ H E enc₀ g z) (service p.C True True z' x d.book) w = .pure ((peek z b x, d.book), w) := by
        rw [← peek_own F B h.1]
        cases x <;> simp only [Calm, reads, Bool.false_eq_true, false_and] at h
        simp [service, serveWith, peek, lawWith, Prog.pure_eq]
      refine (lawWith_seq _ _ _ _).trans ?_
      cases x <;> try exact False.elim (by simpa [Calm, reads] using h.1)
      dsimp only
      rw [lawWith_map, hs, PMF.pure_map, PMF.pure_bind]
      exact ih _ (h.2 _) B e
    · refine (lawWith_seq _ _ _ _).trans ?_
      rw [lawWith_map, e, law2_note, PMF.pure_map, PMF.pure_bind]
      exact ih _ (h.2 _) (d := { d with core := _ }) B rfl
/-- The law of one signature. -/
def signLaw (z : Seeds p.N π) (i : Party p) (m : Bytes) : PMF (Option π.sig.Sig) := fixed (fun _ => ()) (π.sig.sign (z.id i).2 m)
theorem closed_law {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (c : Prog Empty Nil α) (s : σ) :
    lawWith h (closed c) s = (fixed (fun _ => ()) c).map (·, s) := by
  induction c with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih => simp only [closed, Prog.via, lawWith, fixed, PMF.map_bind] at ih ⊢; simp only [ih]
  | ask x => exact x.elim
theorem fixed_closed (c : Prog Empty Nil α) : fixed (fun _ : Empty => ()) (closed (R := Nil) c) = fixed (fun _ => ()) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => simp only [closed, Prog.via, fixed] at ih ⊢; simp only [ih]
  | ask x => exact x.elim
theorem fixed_map' (f : α → β) (c : Prog Empty Nil α) : fixed (fun _ : Empty => ()) (f <$> c) = (fixed (fun _ => ()) c).map f := by
  induction c with
  | ret a => exact (PMF.pure_map _ _).symm
  | draw l k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind _ _ _).symm
  | ask x => exact x.elim
theorem law1_sign {i} (hi : i ∉ p.C) (m b r) : law1 mat Γ H E g z (use (.sign i m)) (b, r) =
    (signLaw z i m).map fun σ => (σ, { b with signed := (i, m) :: b.signed }, r) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [host1, svc, service, serveWith, hi, if_false, fixed_map', fixed_closed, PMF.map_comp, signLaw]; rfl
theorem law2_sign (F : Fine Γ z z' enc enc₀) {i} (hi : i ∉ p.C) (m d w) : law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.sign i m))) d w =
    (signLaw z i m).map fun σ => ((σ, { d with book := { d.book with signed := (i, m) :: d.book.signed } }), w) := by
  refine (lawWith_seq _ _ _ _).trans ?_
  simp only [service, serveWith, hi, if_false, lawWith_map, closed_law, PMF.bind_map, PMF.map_comp, signLaw, F.id]; rfl
theorem lawR_sign {i} (hi : i ∉ p.C) (m b₀) : lawR g z (Keyed.use (.sign i m)) b₀ =
    .pure (some (), { b₀ with signed := (i, m) :: b₀.signed }) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [fixedly, svc, service, serveWith, hi, if_false]; rfl
end Gyre.Keyed.Typed
