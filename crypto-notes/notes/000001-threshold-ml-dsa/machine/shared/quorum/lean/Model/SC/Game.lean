import Model.SK.NoHit
namespace E2E.RO
open Classical Skel E2E
variable {K : Kem1}

/-- The length of a period and the lifetime of a run or batch, in ticks. -/
structure Clock where
  per : Nat
  life : Nat
inductive CCmd (K : Kem1)
  | tick (d : Nat)
  | base (q : RCmd K)
/-- A process or clone: its party, the time of its draw, and whether it is a second one (a clone, or a repeat of a draw). -/
structure CProc where
  p : Party
  born : Nat
  second : Bool
structure CSt where
  now : Nat := 0
  procs : List CProc := []
  /-- the clones that have not resumed, and the inputs of all draws so far -/
  idle : List Nat := []
  draws : List Drawn := []
  /-- hits by the moment at which a clone resumes or a draw repeats -/
  hits : List (Party × Nat) := []
  /-- hits by each input that a second process takes, its draw included -/
  acts : List (Party × Nat) := []
/-- The process that takes the input. -/
def RCmd.target : RCmd K → Option Nat
  | .first h .. | .reply h .. | .handed h _ | .fin h | .request h .. | .unseal h .. | .phase h .. | .check h .. | .free h .. => some h
  | _ => none
/-- A new process with the inputs d of its draw. -/
noncomputable def CSt.drew (c : CSt) (p : Party) (d : Drawn) : CSt :=
  { c with
    procs := c.procs ++ [⟨p, c.now, decide (d ∈ c.draws)⟩], draws := d :: c.draws
    hits := if d ∈ c.draws then (p, c.now) :: c.hits else c.hits, acts := if d ∈ c.draws then (p, c.now) :: c.acts else c.acts }
/-- The process h takes an input. -/
noncomputable def CSt.took (c : CSt) (h : Nat) (X : CProc) : CSt :=
  { c with
    idle := c.idle.filter (· ≠ h), hits := if h ∈ c.idle then (X.p, c.now) :: c.hits else c.hits
    acts := if X.second then (X.p, c.now) :: c.acts else c.acts }
/-- A clone of the process h. It keeps the time of the draw. -/
def CSt.image (c : CSt) (h : Nat) : CSt :=
  match c.procs[h]? with
  | some X => { c with procs := c.procs ++ [{ X with second := true }], idle := c.procs.length :: c.idle }
  | none => c
/-- **The clock.** A draw reads the period from it, and an expired process is dropped and sends nothing. -/
noncomputable def clk (C : Clock) (c : CSt) : CCmd K → Prog (RCmd K) (RAns K) (RAns K × CSt)
  | .tick d => .ret (.quiet, { c with now := c.now + d })
  | .base (.task p hd name _ seed) => .ask (.task p hd name (c.now / C.per) seed) fun a => match a with
    | .hello .. => .ret (a, c.drew p (p, hd.byte, decide (hd.kind = .reshare ∧ p.1 = hd.newDesc), c.now / C.per, seed))
    | _ => .ret (a, c)
  | .base (.copy h) => .ask (.copy h) fun a => .ret (a, c.image h)
  | .base q => match q.target with
    | none => .ask q fun a => .ret (a, c)
    | some h => match c.procs[h]? with
      | none => .ret (.quiet, c)
      | some X => if X.born + C.life ≤ c.now then .ask (.drop h) fun _ => .ret (.quiet, c) else .ask q fun a => .ret (a, c.took h X)

abbrev CAdv (K : Kem1) (α : Type) := Env → Prog (CCmd K) (RAns K) α
/-- The adversary behind the clock, with the clock's state, and without it. -/
noncomputable def timed (C : Clock) {α : Type} (A : CAdv K α) : RAdv K (α × CSt) := fun E => (A E).via (clk C) {}
noncomputable def clocked (C : Clock) {α : Type} (A : CAdv K α) : RAdv K α := fun E => (timed C A E).map (·.1)

/-- In each window of Λ ticks, the corrupt parties of the committee d and those with a hit in l number less than b. -/
def Window (m : Cmt) (d Λ : Nat) (l : List (Party × Nat)) : Prop :=
  ∀ t, (m.parties.filter fun i => m.cor i ∨ ∃ u, t ≤ u ∧ u < t + Λ ∧ ((d, i), u) ∈ l).length < m.b
/-- How a hit is dated. act: at each input that a second process takes; the window is the longer of period and lifetime. moment: when
a clone resumes or a draw repeats; the window is one lifetime longer. -/
inductive Dated | act | moment
def Dated.holds (m : Dated) (C : Clock) (k : Cmt) (d : Nat) (c : CSt) : Prop :=
  match m with
  | .act => Window k d (max C.per C.life) c.acts
  | .moment => Window k d (C.life + max C.per C.life - 1) c.hits
noncomputable def cfin (m : Dated) (C : Clock) (U : Setup) {α : Type} (fin : Env → α → RWorld K → BP K Bool) (E : Env) (o : α × CSt)
    (s : RWorld K) : BP K Bool := if ∀ d, m.holds C (U.com d) d o.2 then fin E o.1 s else .ret false
noncomputable def cplay (m : Dated) (C : Clock) (U : Setup) (cap : Caps) (np : Nat) (named : Bool) {α : Type} (A : CAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (S : Sys (BQ K) (BA K)) : Rat :=
  rplay U cap np named (fun _ => True) (timed C A) (cfin m C U fin) S

/-- A tick costs nothing. -/
def CCmd.cost (f : RCmd K → Nat) : CCmd K → Nat | .tick _ => 0 | .base q => f q
theorem budget_timed (C : Clock) {α : Type} (f : RCmd K → Nat) (ht : ∀ p hd nm a b sd, f (.task p hd nm a sd) = f (.task p hd nm b sd))
    (hd : ∀ (q : RCmd K) h, q.target = some h → f (.drop h) ≤ f q) (T : Prog (CCmd K) (RAns K) α) (n : Nat) (c : CSt)
    (h : Prog.Budget (CCmd.cost f) T n) : Prog.Budget f (T.via (clk C) c) n := by
  refine Prog.Budget.via (fun c q => ?_) h c
  have one : ∀ (q' : RCmd K) (k : RAns K → Prog (RCmd K) (RAns K) (RAns K × CSt)) n, f q' ≤ n → (∀ a, ∃ x, k a = .ret x) →
      Prog.Budget f (.ask q' k) n := fun q' k n a b => ⟨a, fun x => let ⟨y, e⟩ := b x; e ▸ trivial⟩
  cases q with
  | tick d => trivial
  | base q =>
    have tg : ∀ h, q.target = some h → Prog.Budget f (match c.procs[h]? with
        | none => .ret (.quiet, c)
        | some X => if X.born + C.life ≤ c.now then .ask (.drop h) fun _ => .ret (.quiet, c) else .ask q fun a => .ret (a, c.took h X) :
          Prog (RCmd K) (RAns K) (RAns K × CSt)) (f q) := fun h e => by
      split
      · trivial
      · split
        · exact one _ _ _ (hd q h e) fun _ => ⟨_, rfl⟩
        · exact one _ _ _ (Nat.le_refl _) fun _ => ⟨_, rfl⟩
    cases q with
    | task p a b x y => exact one _ _ _ (Nat.le_of_eq (ht ..)) fun a => by cases a <;> exact ⟨_, rfl⟩
    | first | reply | handed | fin | request | «unseal» | phase | check | free => exact tg _ rfl
    | _ => exact one _ _ _ (Nat.le_refl _) fun _ => ⟨_, rfl⟩

end E2E.RO
