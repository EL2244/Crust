import Gyre.Links.Proof.HashEval
/-! # The relation between the parties with digests and the extractor over the game below -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable (g : Tables p π) (z z' : Seeds p.N π) (enc : Text p π → Bytes) (enc₀ : Links.Text p π.bare → Bytes)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- The parcels of an honest dealer for honest members travel on links and open to the hashed key. -/
def Fair (b : Batch p π.bare) (i : Party p) (w : Wires p π.bare) : Prop := ∀ l ∉ p.C, ∀ a ∈ w l, a.spare = false ∧ a.ct = (z.link i l).1 ∧
  ∃ k, a.kappa = g.1 (.kappa k b i l) ∧
    a.c = k + g.1 (.mask false ((uniformKey p.C True z l (z.link i l).1).getD (z.link i l).2) a.ct b i l a.kappa)
/-- A signed text and its counterpart below. -/
def Signed (c : Core p π) (l₀ : List (Party p × Bytes)) (i : Party p) : Text p π → Prop
  | .hello job v ek => ∃ n j₀, c.get v = some (.nonce n i job ek) ∧ c.job job = some j₀ ∧ (i, enc₀ (.hello n j₀ ek)) ∈ l₀
  | .head sid h => ∃ b w, c.batch sid = some b ∧ c.wires sid i h.digests = some w ∧ Fair g z b i w ∧
      (i, enc₀ (.head b ⟨w, h.sigma, g.1 (.deal b i w)⟩)) ∈ l₀
  | .objection j => j ∈ p.C ∧ (i, enc₀ (.objection j)) ∈ l₀
  | .claim sid y => ∃ b y₀, c.batch sid = some b ∧ c.claim b y = some y₀ ∧ (i, enc₀ (.claim b y₀)) ∈ l₀
structure Books (c : Core p π) (b b' : Book p.N π) (b₀ : Book p.N π.bare) : Prop where
  enrolled : b'.enrolled = b.enrolled
  signed : b'.signed = b.signed
  links : b₀.links = b.links
  below : ∀ i, b₀.enrolled i = (b.enrolled i).map fun k => ((), k.2)
  texts : ∀ y ∈ b.signed, ∃ m, y.2 = enc m ∧ Signed g z enc₀ c b₀.signed y.1 m
/-- A process that has joined the batch `sid`, which means `b`. -/
structure Joined (c : Core p π) (x : Proc p π) (y : Links.Proc p π.bare) (f : Face p π) (sid : Digest) (M : Hellos p π)
    (b : Batch p π.bare) : Prop where
  batch : c.batch sid = some b
  job : b.1 = y.job
  members : ∃ sp, y.members = some (b.2, sp) ∧ ∀ i, ∀ m ∈ M i, sp i = m.2
  listed : ∀ i, (b.2 i).isSome = (M i).isSome
  own : ∃ h w, x.own = some (h, w) ∧ y.own = some ⟨w, h.sigma, g.1 (.deal b x.party w)⟩ ∧ c.wires sid x.party h.digests = some w ∧
    ∀ l, (w l).isSome → (M l).isSome
  seen : (x.seen = none ∧ y.script = none) ∨
    ∃ V W, x.seen = some V ∧ y.script = some W ∧ c.script V.V = some (b, W) ∧ W.D = V.D ∧ W.rest = V.rest ∧ f.V = V.V
  said : List.Forall₂ (fun a a₀ => c.claim b a.1 = some a₀ ∧ ∀ W, a₀ = .vouch W → W.rest = a.2) x.said y.said
structure Twins (c : Core p π) (n : ℕ) (x : Proc p π) (y : Links.Proc p π.bare) (f : Face p π) : Prop where
  honest : x.party ∉ p.C
  party : y.party = x.party
  job : c.job x.job = some y.job
  nonce : c.get x.nonce = some (.nonce n x.party x.job x.spare.1)
  face : f.party = x.party ∧ f.job = x.job ∧ f.hello = (x.nonce, x.spare.1) ∧ f.batch = x.batch ∧ f.own = x.own.map (·.1)
  same : y.spare = x.spare ∧ y.out = x.out ∧ y.fresh = x.fresh ∧ y.objected = x.objected ∧ y.keys = x.keys ∧
    y.points = x.points ∧ y.halted = x.halted
  objected : ∀ i ∈ x.objected, i ∈ p.C
  idle : x.batch = none → y.members = none ∧ x.own = none ∧ x.seen = none ∧ y.script = none ∧ x.said = [] ∧ y.said = []
  joined : ∀ sid M, x.batch = some (sid, M) → ∃ b, Joined g c x y f sid M b
/-- The relation between the two worlds. -/
structure Rel (s : State p π) (u : Book p.N π × Rec p π) (d : Desk p π) (t : Links.State p π.bare) (b₀ : Book p.N π.bare) : Prop where
  core : d.core = u.2.1
  good : Good g u.2
  books : Books g z enc enc₀ u.2.1 u.1 d.book b₀
  length : t.procs.length = s.procs.length ∧ d.faces.length = s.procs.length
  procs : ∀ n x, s.procs[n]? = some x → ∃ y f, t.procs[n]? = some y ∧ d.faces[n]? = some f ∧ Twins g u.2.1 n x y f
  holds : ∀ x ∈ s.procs, ∀ name w B, x.job = .sign name w B → (s.stored x.party name).isSome
  asked : ∀ n i j e, In.nonce n i j e ∈ u.2.1.seen → n < s.procs.length
  disk : List.Forall₂ (fun a a₀ => a₀.1 = a.party ∧ u.2.1.label a.name = some a₀.2.1 ∧ a₀.2.1.rho = a.rho ∧ a₀.2.1.t = a.t ∧
    a₀.2.2 = a.s1) s.disk t.disk
  first : List.Forall₂ (fun a a₀ => u.2.1.job a.1 = some a₀.1.1 ∧ u.2.1.batch a.2.1 = some a₀.1 ∧
    u.2.1.script a.2.2.1 = some (a₀.1, a₀.2.1) ∧ a₀.2.2 = a.2.2.2) s.first t.first
abbrev law2 (m : Ex p π α) (d : Desk p π) (w : Links.State p π.bare × Book p.N π.bare) := lawWith (host2 enc₀ Γ H E g z) (m d) w
/-- Equal answers and related states, unless the record is bad. -/
def Alike (r : (α × State p π) × Book p.N π × Rec p π) (r' : (α × Desk p π) × Links.State p π.bare × Book p.N π.bare) : Prop :=
  r.2.2.2.bad ∨ (r.1.1 = r'.1.1 ∧ Rel g z enc enc₀ r.1.2 r.2 r'.1.2 r'.2.1 r'.2.2)
structure Fine : Prop where
  keeps : Keeps
  one : OneToOne
  inj : Function.Injective enc
  inj₀ : Function.Injective enc₀
  id : z'.id = z.id
  kem : ∀ i, (z'.kem i).1 = (z.kem i).1
/-- One move keeps the relation. -/
def Mirrors (mv : Move p π) : Prop := ∀ s u d t b₀, Rel g z enc enc₀ s u d t b₀ →
  Coupled (Alike g z enc enc₀) 1 0 (law1 g z (drive enc Γ H E mv s) u) (law2 g z enc₀ Γ H E (mimic z' enc mv) d (t, b₀))

/-! ## Laws of the extractor's steps -/
variable {g z z' enc enc₀ Γ H E}
theorem law2_bind (m : Ex p π α) (f : α → Ex p π β) (d w) : law2 g z enc₀ Γ H E (m >>= f) d w =
    (law2 g z enc₀ Γ H E m d w).bind fun r => law2 g z enc₀ Γ H E (f r.1.1) r.1.2 r.2 := lawWith_seq _ _ _ _
theorem law2_map (f : α → β) (m : Ex p π α) (d w) : law2 g z enc₀ Γ H E (f <$> m) d w =
    (law2 g z enc₀ Γ H E m d w).bind fun r => .pure ((f r.1.1, r.1.2), r.2) := lawWith_seq _ _ _ _
theorem law2_pure (a : α) (d w) : law2 g z enc₀ Γ H E (pure a) d w = .pure ((a, d), w) := rfl
theorem law2_get (d w) : law2 g z enc₀ Γ H E get d w = .pure ((d, d), w) := rfl
theorem law2_modify (f) (d w) : law2 g z enc₀ Γ H E (modify f) d w = .pure (((), f d), w) := rfl
theorem law2_setFace (n x) (d w) : law2 g z enc₀ Γ H E (setFace n x) d w = .pure (((), { d with faces := d.faces.set n x }), w) := rfl
theorem law2_move (mv) (d t b₀) : law2 g z enc₀ Γ H E (move mv) d (t, b₀) =
    (lawR g z (Links.drive enc₀ Γ H E mv t) b₀).map fun r => ((r.1.1, d), r.1.2, r.2) := by
  show PMF.bind (under _ _ _ _) _ = _
  simp only [under, PMF.bind_map]; rfl
theorem law2_routed (c : Core p π) (x : In p π) (w) : lawWith (host2 enc₀ Γ H E g z) (routed c x) w = .pure (val g c x, w) := by
  unfold routed val
  cases c.route x with
  | none => exact PMF.pure_bind _ _
  | some y =>
    show PMF.bind (under _ _ _ _) _ = _
    simp only [under, Links.answer, lawWith_map]
    show PMF.bind (PMF.map _ (PMF.map _ (PMF.bind (PMF.pure _) _))) _ = _
    simp only [PMF.pure_bind, lawWith, PMF.pure_map]; rfl
theorem law2_note (x : In p π) (r : Rec p π) (w) : lawWith (host2 enc₀ Γ H E g z) (note routed x r.1) w =
    .pure ((val g (r.1.before x) x, (r.next g x).1), w) := by
  have he : ∀ {n} (f : Fin n → Prog _ (Below p π) (Ext Fq)) (v : Fin n → Ext Fq),
      (∀ i, lawWith (host2 enc₀ Γ H E g z) (f i) w = .pure (v i, w)) → lawWith (host2 enc₀ Γ H E g z) (each n f) w = .pure (v, w) := by
    intro n f v h
    induction n with
    | zero => exact congrArg (fun a => PMF.pure (a, w)) (funext fun i => i.elim0)
    | succ n ih =>
      rw [each_succ, lawWith_seq, h 0, PMF.pure_bind, lawWith_seq, ih _ (fun i => v i.succ) fun i => h i.succ, PMF.pure_bind]
      exact congrArg (fun a => PMF.pure (a, w)) (Fin.cons_self_tail v)
  have tail : ∀ γ, lawWith (host2 enc₀ Γ H E g z) (do
      let v ← routed (r.1.before x) x
      pure (v, r.1.after x γ v)) w = .pure ((val g (r.1.before x) x, r.1.after x γ (val g (r.1.before x) x)), w) := fun γ => by
    rw [lawWith_seq, law2_routed, PMF.pure_bind]; rfl
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | x | _
  case hash =>
    rcases x with _ | _ | ⟨sid, D, h⟩ | _ | _ | _
    case first =>
      refine (lawWith_seq _ _ _ _).trans ?_
      rw [he _ (gammas g (r.1.before (.hash (.first sid D h))) (.hash (.first sid D h))) fun i => ?_, PMF.pure_bind]
      · exact tail _
      · simp only [gammas]
        cases h i
        · rfl
        · exact law2_routed _ _ _
    all_goals exact tail 0
  all_goals exact tail 0
theorem peek_own (F : Fine z z' enc enc₀) {c b b' b₀} (B : Books g z enc enc₀ c b b' b₀) {x : Service p.N π} (h : reads false x) :
    peek z' b' x = peek z b x := by
  cases x <;> simp only [reads, Bool.false_eq_true] at h
  simp only [peek, B.enrolled, B.signed, F.id]
/-- Public code gives the extractor the same result and record. -/
theorem law2_own (F : Fine z z' enc enc₀) {c : Code p π α} (h : Calm false c) {b r d b₀ c₀} (B : Books g z enc enc₀ c₀ b d.book b₀)
    (e : d.core = r.1) (w) : law2 g z enc₀ Γ H E (own z' c) d w =
      .pure (((ev g z b c r).1, { d with core := (ev g z b c r).2.1 }), w) := by
  induction c generalizing r d with
  | ret a => cases d; cases e; rfl
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · have hs : lawWith (host2 enc₀ Γ H E g z) (service p.C True True z' x d.book) w = .pure ((peek z b x, d.book), w) := by
        rw [← peek_own F B h.1]
        cases x <;> simp only [Calm, reads, Bool.false_eq_true, false_and] at h
        simp [service, serveWith, peek, lawWith, Prog.pure_eq]
      refine (lawWith_seq _ _ _ _).trans ?_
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
theorem law1_sign {i} (hi : i ∉ p.C) (m b r) : law1 g z (use (.sign i m)) (b, r) =
    (signLaw z i m).map fun σ => (σ, { b with signed := (i, m) :: b.signed }, r) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [host1, svc, service, serveWith, hi, if_false, fixed_map', fixed_closed, PMF.map_comp, signLaw]; rfl
theorem law2_sign (F : Fine z z' enc enc₀) {i} (hi : i ∉ p.C) (m d w) : law2 g z enc₀ Γ H E (own z' (use (.sign i m))) d w =
    (signLaw z i m).map fun σ => ((σ, { d with book := { d.book with signed := (i, m) :: d.book.signed } }), w) := by
  refine (lawWith_seq _ _ _ _).trans ?_
  simp only [service, serveWith, hi, if_false, lawWith_map, closed_law, PMF.bind_map, PMF.map_comp, signLaw, F.id]; rfl
theorem lawR_sign {i} (hi : i ∉ p.C) (m b₀) : lawR g z (Links.use (.sign i m)) b₀ =
    .pure (some (), { b₀ with signed := (i, m) :: b₀.signed }) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [fixedly, svc, service, serveWith, hi, if_false]; rfl
end Gyre.Links.Hashed
