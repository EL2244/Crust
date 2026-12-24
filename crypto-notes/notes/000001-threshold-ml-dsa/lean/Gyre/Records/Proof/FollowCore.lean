import Gyre.Records.Proof.FollowAsk
import Gyre.Records.Proof.InvStep
import Gyre.Reshare.Proof.Program
import Gyre.Reshare.Proof.Hook
/-! # Game 4 and the simulator on whole tables: the invariant and the steps -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type}

/-! ## Programs that draw nothing -/
section Ev
variable {Z : Type} {V : Z → Type} (a : (z : Z) → V z)
def ev : Prog Z V α → α
  | .ret x => x | .draw l k => ev (k l.support_nonempty.some) | .ask z k => ev (k (a z))
@[simp] theorem ev_pure (x : α) : ev a (pure x : Prog Z V α) = x := rfl
@[simp] theorem ev_bind (c : Prog Z V α) (f : α → Prog Z V β) : ev a (c >>= f) = ev a (f (ev a c)) := by
  induction c with
  | ret => rfl
  | draw l k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem ev_map (c : Prog Z V α) (f : α → β) : ev a (f <$> c) = f (ev a c) := ev_bind a c _
@[simp] theorem ev_call (z : Z) : ev a (call z : Prog Z V (V z)) = a z := rfl
theorem ev_each {n : ℕ} (f : Fin n → Prog Z V α) : ev a (each n f) = fun i => ev a (f i) := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih => funext i; simp only [each, ev_bind, ev_pure, ih]; exact Fin.cases rfl (fun _ => rfl) i
theorem fixed_ev {c : Prog Z V α} (h : NoDraw c) : fixed a c = .pure (ev a c) := by
  induction c with
  | ret => rfl
  | draw => exact h.elim
  | ask z k ih => exact ih _ (h _)
end Ev

variable (g : Whole p π) (z : Seeds p.N π) (wd : Batch p π → Script p π → ℕ) (keys : ℕ → Party p → Key) (ω : Coins p)
  (gf : ℕ → Party p → Vec 5 Fq) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def askG : (x : Empty ⊕ Ask p) → Two Nil Ask.Reply x | .inl _ => () | .inr x => g (.inr x)
/-- The answer of the ideal game on whole tables. -/
def idealOn (mv : Reshare.Move p) (t : Reshare.State p) : List Fq × Reshare.State p :=
  let y := ev (askG g) (moveOn Γ H E ω mv t); (y.1, y.2.1)
/-- Code of the simulator in game 4, and against the ideal game. -/
def lft (c : Sim p π α) (s : Shadow p π) : PMF (α × Shadow p π) := fixed (ansG g) (c s)
def rgt (c : Sim p π α) (u : Shadow p π × Reshare.State p) : PMF (α × Shadow p π × Reshare.State p) := fixed g (right Γ H E ω c u)

/-- Game 4 on the shadow alone. `σ` holds the link keys drawn so far. -/
def dealSim (σ : Drawn p π) (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (a b : Sigs p π) : Sim p π (Sent p π) := do
  let j := x.party
  let coins ← StateT.lift (sample (unif (Party p → Key)))
  let some links ← run z (widthOf Γ H E) (checkList enc σ n x M e a b coins) | pure {}
  let some sid ← (batch (x.job, M)).run | pure {}
  let γ ← idealG (sid, .inl (j, none))
  let u ← StateT.lift (sample (unif (Party p → Rows p Fq)))
  let κ ← each p.N fun l => hidden (.kappa (keys n l) (x.job, M) j l)
  let item := gaps (x.job, M) j u; let r := rowsOf sid; let com := x.job.com; let c := dealt ω com n
  let (y, x') ← run z (widthOf Γ H E) (publish enc x M e links (keys n) coins (fun t => com.at (trim r c t) j) κ item (fun _ => pure γ) fun γ => (header r c γ).sigma)
  modify fun s => { s with
    state := { s.state with procs := s.state.procs.set n x' }
    items := Function.update s.items n item
    known := Function.update s.known n fun l => if l ∈ p.C ∩ com.members then some fun t => com.at (trim r c t) l else none }
  pure y
def sieved (s : Shadow p π) (mv : Move p π) : Move p π := if mv.proc ∈ s.opened then mv else sieve s.state mv
/-- The points of process `n` for member `l`. -/
def pointsAt (s : Shadow p π) (n : ℕ) (l : Party p) : Rows p Fq := ((s.state.procs[n]?).map fun x t =>
  x.job.com.at (trim ((x.members.map fun M => Batch.rows (x.job, M.1)).getD 0) (dealt ω x.job.com n) t) l).getD 0
/-- `gf` holds the shares of gifts as they are noted for this move. -/
def driveSim (mv : Move p π) : Sim p π (Sent p π) := do
  let s ← get
  ahead mv
  let (o, t) ← trueRun z (widthOf Γ H E) ω gf (drive enc Γ H E (sieved s mv) s.state)
  modify fun s => { s with state := t }
  if mv matches .disclose .. ∧ o.keys ≠ [] then modify fun s => { s with
    opened := mv.proc :: s.opened
    known := Function.update s.known mv.proc fun l => some (pointsAt ω s mv.proc l) }
  pure o
def hostSim : (x : In p π ⊕ Move p π) → Sim p π (Two In.Out (fun _ => Sent p π) x)
  | .inl x => read z (widthOf Γ H E) False x
  | .inr mv => fun s => match mv, s.state.procs[mv.proc]? with
    | .deal n M e a b, some x => dealSim z keys ω enc Γ H E s.state.seeds n x M e a b s
    | mv, _ => driveSim z ω gf enc Γ H E mv s
/-- The shares of gifts as they are noted before a call. -/
def noteAt (x : In p π ⊕ Move p π) (s : State p π) (gf : ℕ → Party p → Vec 5 Fq) : ℕ → Party p → Vec 5 Fq :=
  match x with | .inr mv => noted Γ H E s gf mv | _ => gf
def Shadow.Bad (s : Shadow p π) : Prop := q ^ 16 ≤ s.entries.length ∨ (∃ a ∈ s.hashed, ∃ b ∈ s.hashed, a.2 = b.2 ∧ a.1 ≠ b.1) ∨
  ∃ e ∈ s.entries, ∃ l ∉ p.C, ∃ w ∈ e.wires l, e.keys l = none ∧ ∃ k, (k, e.sid, e.i, l, w.kappa) ∈ s.hashed

/-! ## The invariant -/
def codeHost : (x : Service p.N π ⊕ In p π) → Sim p π (Two Service.Reply In.Out x)
  | .inl x => fun s => (fun y => (y.1, { s with book := y.2 })) <$> service p.C True True z x s.book
  | .inr x => trueRead z wd ω gf x
/-- The values that honest reads of masks and hashes of drawn keys have. -/
def Valued (s : Shadow p π) : (x : In p π) → x.Out → Prop
  | .mask b K ct sid i l κ, v => v = if True ∧ b = false ∧ secret z (sid.1.record.keys l) ct = some K then
      gPriv g (.mask b K ct sid i l κ) else gPub g (.mask b K ct sid i l κ)
  | .kappa k sid i l, v => v = if ∃ y ∈ s.dealer sid i, y.2.1 l = k then gPriv g (.kappa k sid i l) else gPub g (.kappa k sid i l)
  | _, _ => True
/-- The state without the values that the simulator does not know. -/
def Proc.bare (x : Proc p π) : Proc p π := { x with points := 0, mine := 0 }
def State.bare (s : State p π) : State p π := ⟨s.procs.map Proc.bare, s.disk.map fun y => (y.1, y.2.1, 0), [], s.seeds⟩
/-- The points that a shadow holds from itself. -/
def Proc.fill (x : Proc p π) : Rows p Fq := x.own.elim 0 (filler x.job.com ·.sigma x.party)
def Dressed (b a : State p π) : Prop := b.bare = a.bare ∧ ∀ x ∈ b.procs, x.mine = x.fill
def ownIdeal (x : Proc p π) : Option (Header p) :=
  x.members.bind fun M => x.own.map fun h => ⟨none, h.sigma, h.gamma, Batch.rows (x.job, M.1)⟩
/-- Process `n` of game 4 and its image in the ideal game. -/
structure Mirrors (s : Shadow p π) (t : Reshare.State p) (n : ℕ) (x : Proc p π) (a : Task p) (W : View p) : Prop where
  task : trTask s x.job = some a
  proc : t.procs[n]? = some ⟨x.party, a, x.members.map (·.1), W, x.halted, ownIdeal x⟩
  fresh : x.script = none → W = []
  dealt : ∀ M ∈ x.members, ∀ h ∈ x.own, let r := Batch.rows (x.job, M.1); let c := dealt ω x.job.com n
    h.gamma = gHash g ((a, M.1), .inl (x.party, none)) ∧ h.sigma = (header r c h.gamma).sigma ∧
    (∀ l, ∀ w ∈ h.wires l, w.item = s.items n l ∧ w.kappa = gPriv g (.kappa (x.out l) (x.job, M.1) x.party l)) ∧
    (∀ l, ∀ v ∈ s.known n l, v = fun t => x.job.com.at (trim r c t) l) ∧ (∀ l ∈ p.C ∩ x.job.com.members, (s.known n l).isSome) ∧
    (x.mine = fun t => x.job.com.at (trim r c t) x.party) ∧ ∀ l, trim r (s.items n l) = s.items n l
  script : ∀ V ∈ x.script, ∀ M ∈ x.members, trView s (x.job, M.1) V = some W ∧ x.party ∈ V.D ∧
    ∃ h', W = .dealt V.D h' :: V.rest ∧ ∀ i ∈ V.D, x.points i = pointsOf ω (a, M.1) h' i x.party ∧
    ∃ h ∈ V.heads i, i ∈ p.C → ∃ e ∈ s.find (x.job, M.1) i h.wires, e.keys x.party = x.keys i
  said : ∀ M ∈ x.members, ∀ y ∈ x.said, ∃ y' ∈ trClaim s (x.job, M.1) y, (x.party, (a, M.1), y') ∈ t.said
  voted : .vote ∈ x.said → x.halted
  opened : n ∈ s.opened → ∀ M ∈ x.members, x.halted ∧ .vote ∈ x.said ∧ x.job.com.T ≤ t.count (a, M.1) .vote
def Disclosed (t : Reshare.State p) (y : Party p × Sid p) : Prop := y ∈ t.disclosed
structure Tied (ρ : Reader z (Shadow p π)) (s s' : Shadow p π) (t : Reshare.State p) : Prop where
  twin : s' = s.on s'.state
  bare : Dressed s'.state s.state
  listed : Listed g s
  shows : Shows (Disclosed t) s
  good : Good ρ enc s.state s
  length : t.procs.length = s.state.procs.length
  procs : ∀ n x, s.state.procs[n]? = some x → ∃ a W, Mirrors g ω s t n x a W
  said : ∀ y ∈ t.said, ∃ (n : ℕ) (x : Proc p π) (M : Members p × (Party p → π.kem.EK)), s.state.procs[n]? = some x ∧ x.members = some M ∧ x.party = y.1 ∧
    trSid s (x.job, M.1) = some y.2.1 ∧ ∃ c ∈ x.said, trClaim s (x.job, M.1) c = some y.2.2
  disk : List.Forall₂ (fun a b => a.1 = b.1 ∧ trName s a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) s.state.disk t.disk
  first : List.Forall₂ (fun a b => trSid s a.1 = some b.1 ∧ trView s a.1 a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) s.state.first t.first
  shown : ∀ n ∈ s.opened, ∃ x, s.state.procs[n]? = some x ∧ x.members.isSome

theorem fixed_support {Z : Type} {V : Z → Type} {a : (z : Z) → V z} {ok} {P : α → Prop} {c : Prog Z V α}
    (h : Path ok (fun x r => r = a x) P c) : ∀ y ∈ (fixed a c).support, P y := by
  induction c with
  | ret x => intro y hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact h
  | draw l k ih => intro y hy; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih b (h b) y hb
  | ask x k ih => exact ih _ (h.2 _ rfl)
theorem leaves_fixed {Z : Type} {V : Z → Type} {a : (z : Z) → V z} {P : α → Prop} {c : Prog Z V α} (h : Leaves P c) :
    ∀ y ∈ (fixed a c).support, P y := by
  induction c with
  | ret x => intro y hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact h
  | draw l k ih => intro y hy; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih b (h b) y hb
  | ask x k ih => exact ih _ (h _)
theorem fixed_bind {Z : Type} {V : Z → Type} (a : (z : Z) → V z) (c : Prog Z V α) (f : α → Prog Z V β) :
    fixed a (c >>= f) = (fixed a c).bind fun x => fixed a (f x) := by
  induction c with
  | ret x => exact (PMF.pure_bind x fun x => fixed a (f x)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_map {Z : Type} {V : Z → Type} (a : (z : Z) → V z) (c : Prog Z V α) (f : α → β) :
    fixed a (f <$> c) = (fixed a c).map f := fixed_bind a c _
theorem fixed_serve {Z Q σ : Type} {V : Z → Type} {R : Q → Type} (a : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (c : Prog Q R α) (s : σ) : fixed a (c.serve h s) = lawWith (fun x s => fixed a (h x s)) c s := by
  induction c generalizing s with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind a _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_closed {Z : Type} {V : Z → Type} (a : (z : Z) → V z) (c : Prog Empty Nil α) : fixed a (closed c) = Env.closed.law c := by
  rw [show Env.closed = Env.fixed (fun _ => ()) from rfl, Env.law_fixed]
  induction c with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x => exact x.elim
theorem service_closed {Q : Type} {R : Q → Type} (x : Service p.N π) (b) :
    service (Q := Q) (R := R) p.C True True z x b = closed (service p.C True True z x b) := by
  have cc {α : Type} (c : Prog Empty Nil α) : (closed (closed c : Prog Empty Nil α) : Prog Q R α) = closed c := by
    induction c with
    | ret => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask x => exact x.elim
  have cm {α β : Type} (f : α → β) (c : Prog Empty Nil α) : (closed (f <$> c) : Prog Q R β) = f <$> closed c := via_map ..
  cases x <;> simp only [service, serveWith]
  · rfl
  · split; rfl; rw [cm, cc]
  · rfl
  · rfl
  · rfl
  · split; rfl; split; rfl; rw [cm, cc]
  · rw [cm]; cases uniformKey .. <;> rfl
theorem blind_trueRead (x : In p π) : Blind (trueRead z wd ω gf x) := by
  cases x with
  | stream =>
    refine .get (fun s t e => by rw [Blind.dealer_on e]; rfl) fun s => ?_
    split; exact (Blind.hidden _).map _; exact .table _
  | pad =>
    exact .ite _ (.read _ _ _ _) (.pairPad _ _ _ _ _ _ _ _)
  | give => exact (Blind.read z wd True _).map _
  | _ => unfold trueRead; exact .read z wd True _
theorem same_refl (t : State p π) : Same t t := fun _ _ _ => rfl
theorem Valued.congr {s u : Shadow p π} (e : u.state = s.state) {x v} (h : Valued g z s x v) : Valued g z u x v := by
  have : u.dealer = s.dealer := by funext a b; simp only [Shadow.dealer, e]
  cases x <;> simp only [Valued, this] at * <;> exact h
/-- The host of the parties' code in game 4. -/
def reader : Reader z (Shadow p π) where
  g c s := lft g (codeHost z wd ω gf c) s
  bk s := s.book
  Val := Valued g z
  keeps c s r hr x v h := by
    refine h.congr g z ?_
    cases c with
    | inl c => simp only [lft, codeHost, fixed_map] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
    | inr c => exact (leaves_fixed (blind_trueRead z wd ω gf c s _ (same_refl _)).2 r hr).1
  read x s r hr := by
    have b := leaves_fixed (blind_trueRead z wd ω gf x s _ (same_refl _)).2 r hr
    refine ⟨b.2, fun k => ?_⟩
    suffices h : Valued g z s x r.1 by
      refine ⟨h.congr g z b.1, fun v hv => ?_⟩
      cases x <;> first | exact k.elim | exact h.trans hv.symm
    cases x with
    | mask => have := (fixed_support (Tri.readMask (wd := wd) (D := fun _ => True) True _ _ _ _ _ _ _) r hr).2; unfold Valued; convert this
    | kappa k' sid i l =>
      rcases fixed_support (Tri.keyed (D := fun _ => True) True (.kappa k' sid i l) k' sid i l fun _ => id) r hr with ⟨y, a, b, -, -, c⟩ | ⟨a, b, -⟩
      · exact c.trans (if_pos ⟨y, a, b⟩).symm
      · exact b.trans (if_neg fun ⟨y, c, d⟩ => a ⟨y, c, d, .inl trivial⟩).symm
    | _ => exact k.elim
  serve x s r hr := by
    rw [← fixed_closed (ansG g), ← service_closed]
    simp only [lft, codeHost, fixed_map] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact hy
theorem lft_trueRun (c : Code p π α) (s) : lft g (trueRun z wd ω gf c) s = lawWith (reader g z wd ω gf).g c s := by
  refine (fixed_serve _ _ c s).trans (congrArg (lawWith · c s) ?_)
  funext x s; cases x <;> rfl

/-- One move keeps the two sides tied, unless game 4 turns bad. -/
def Step (P : Move p π ⊕ In p π → Prop) : Prop := ∀ x s s' t, P x.swap → Tied g z ω enc (reader g z (widthOf Γ H E) ω gf) s s' t → ¬ s.Bad →
  Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Tied g z ω enc (reader g z (widthOf Γ H E) ω gf) r.2 r'.2.1 r'.2.2) 1 0
    (lft g (hostSim z keys ω gf enc Γ H E x) s) (rgt g ω Γ H E (respond z enc Γ H E keys x) (s', t))
end Gyre.Records
