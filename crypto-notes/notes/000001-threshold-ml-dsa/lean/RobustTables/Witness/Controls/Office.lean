import RobustTables.Witness.Rows

/-! # Controls on progress: the coordinator with single tests dropped

`coordinatorBy r` is a copy of the coordinator, in which each field of `r` keeps or drops one test. With all tests kept it is the coordinator of `Progress`. -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent
variable {p : Profile} {X : Firm p}

/-- The tests that a control may drop. The value `True` keeps a test. -/
structure Tests where
  /-- The preparers of a batch are neither named nor late. -/
  active : Prop := True
  /-- Points of single keys that do not fit degree `f` go to accounts. -/
  keys : Prop := True

variable (r : Tests)
/-- `examine`, under the tests. -/
def examineBy (S : Finset p.Party) (K : Finset Name) (s : Salt) (a : Name) (slot : X.R.Slot) (c : p.Party → X.Claimed) (y : p.Party → X.Sums) : X.Work Unit := do
  let w : X.Blend ← orders (.early (.blend a K s))
  if ¬ ((∀ t, Fits X.R.pts₁ S fun j => (y j).1 t) ∧ (∀ t, Fits X.R.pts₂ S fun j => (y j).2.1 t) ∧ (Fits X.ptsF S fun j => (y j).2.2.1) ∧
      Fits X.R.ptsK S fun j => (y j).2.2.2) then accounts S fun j => .inl (.sums a K s (y j))
  raise { named := {j ∈ members a | ¬ (c j).Meets a slot w j (y j)} }
  let said : X.Keys := Sum.elim (fun j => (c j).η) fun e => (c e.out.1).keys e.out.2
  if (∃ j ∈ members a, ∃ l ∈ (members a).erase j, (c j).keys l ≠ (c l).keys j) ∨
      valueAt X.R.ptsK 0 S (fun j => (y j).2.2.2) ≠ ∑ o ∈ owners a, w.2.2.2 o * said o then
    let z : p.Party → X.Keys ← round S (.single a)
    if r.keys ∧ ¬ ∀ o ∈ owners a, Fits X.R.ptsK S (z · o) then accounts S fun j => .inl (.keys a (z j))
    let k o := valueAt X.R.ptsK 0 S (z · o)
    raise { named := {j ∈ members a | (c j).η ≠ k (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ k (.inr s(j, l))} }
/-- `prepare`, under the tests. -/
def prepareBy (A : Mat) (b : Name) (size : ℕ) : X.Work (List Stock) := do
  let S := X.crew b
  let slot : Name → X.R.Slot ← orders (.make b)
  settle b none
  let roots : p.Party → Dig ← round S (.lock b)
  orders (.notice S (.ready b))
  let K ← does (sample (subsets (X.attempts b).toFinset size))
  settle b (some K)
  let o : p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed) ← round S (.opens b K)
  let s ← does (sample (unif Salt))
  let y : p.Party → Name → X.Sums ← round S (.sums K s)
  K.toList.forM fun a => examineBy r S K s a (slot a) (fun j => ((o j).2 a).2) (y · a)
  let again : p.Party → Dig ← does (each p.N fun j => rootOf A b K j (o j))
  raise { named := {j ∈ S | again j ≠ roots j} }
  ((X.attempts b).filter (· ∉ K)).mapM fun a => do
    let x := X.stocked A a fun j => ((o j).1 a).2
    orders (.notice S (.take a x.w)); pure x
/-- `Books.Admits`, under the tests. -/
def AdmitsBy (B : Books p) (X : Firm p) (Q : ℕ) : Turn p → Prop
  | .batch b size => b ∉ B.batches.map (·.1) ∧ (r.active → X.crew b ⊆ B.active) ∧ size ≤ (X.attempts b).length ∧ B.tries + (X.attempts b).length ≤ Q
  | x => B.Admits X Q x
/-- `session`, under the tests. -/
def sessionBy (k : Public) (Q : ℕ) (next : Books p → Turn p) : ℕ → Books p → X.Office (Books p)
  | 0, B => pure B
  | n + 1, B => do
    let B ← if AdmitsBy r B X Q (next B) then match next B with
        | .batch b size => B.afterBatch X b <$> (prepareBy r k.1.2 b size).run
        | .list l plan => B.afterList l <$> serve k B.sum l plan
        | .rest => pure B
      else pure B
    sessionBy k Q next n B
/-- `coordinator`, under the tests. -/
def coordinatorBy (X : Firm p) (Q : ℕ) (next : Books p → Turn p) (n : ℕ) : X.Office (Books p) := do
  let k : Option Public ← order .key
  k.elim (pure {}) fun k => sessionBy r k Q next n {}
/-- `ends`, under the tests. Holders, network and cheaters are those of `Progress`. -/
def endsBy (C : Finset p.Party) (Z : X.Cheats) (C' : Finset p.Party) (Q : ℕ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n : ℕ) :
    PMF ((Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent)) := fixed (V := fun _ => Out) H (closed ν do
  let (y, s) ← played C C' Q key ((coordinatorBy r X Q next n).serve (network C Z) { own := Z.start })
  pure (y, s, ← honestly C' key s.1 s.2.2 (y.1.given.map (·.attempt))))

theorem prepareBy_all : prepareBy (X := X) {} = prepare := by
  have e : examineBy (X := X) {} = examine := by
    funext S K s a slot c y; simp only [examineBy, examine, true_and]
  funext A b size; simp only [prepareBy, prepare, e]
/-- **With all tests kept, this is the run of `Progress`.** -/
theorem endsBy_all (C : Finset p.Party) (Z : X.Cheats) : endsBy {} C Z = ends C Z := by
  have a (B : Books p) (Q x) : AdmitsBy {} B X Q x ↔ B.Admits X Q x := by cases x <;> simp only [AdmitsBy, Books.Admits, true_imp_iff]
  have s (k Q next n B) : sessionBy (X := X) {} k Q next n B = session k Q next n B := by
    induction n generalizing B with
    | zero => rfl
    | succ n ih => simp only [sessionBy, session, a, prepareBy_all, ih]; congr!
  funext C' Q H ν key next n
  simp only [endsBy, ends, together, coordinatorBy, coordinator, s]

theorem sessionBy_batch {k : Public} {Q n next} {B : Books p} {b size} (e : next B = .batch b size) (new : b ∉ B.batches.map (·.1)) (act : r.active → X.crew b ⊆ B.active)
    (sz : size ≤ (X.attempts b).length) (cap : B.tries + (X.attempts b).length ≤ Q) :
    sessionBy r k Q next (n + 1) B = (B.afterBatch X b <$> (prepareBy r k.1.2 b size).run) >>= sessionBy (X := X) r k Q next n := by
  rw [sessionBy, e, if_pos (show AdmitsBy r B X Q (.batch b size) from ⟨new, act, sz, cap⟩)]
/-- What each session ends with, on a network whose answers meet `ok`, holds at each end of a run under a key that passes its test. -/
theorem endsBy_holds {P : Books p → Prop} {C : Finset p.Party} {Z : X.Cheats} {ok} (net : ∀ x N, Holds free (fun y => ok x y.1) (network C Z x N)) {Q n : ℕ} {next}
    (h : ∀ k, Holds ok P (sessionBy (X := X) r k Q next n {})) (C' H ν) {key : Key} (hk : KeyTest key.2) : ∀ y ∈ (endsBy r C Z C' Q H ν key next n).support, P y.1.1 := by
  unfold endsBy closed
  refine Holds.fixed _ (Holds.aside _ (Holds.aside _ (Holds.aside _ (Holds.bind (P := fun y : (Books p × X.Net Z.σ) × X.State => P y.1.1) ?_
    fun ⟨_, _⟩ hr => Holds.seq _ fun _ => Holds.pure hr))))
  rw [Firm.played, coordinatorBy, serve_seq, order, serve_call, network, aloud, signers, play, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, serve_seq, serve_call]
  refine (key_shown C' Q hk _).bind fun y hr => Holds.served (P := fun y : Books p × X.Net Z.σ => P y.1) _ ?_ _
  simp only [LawfulMonad.bind_assoc, pure_bind, hr]
  exact Holds.seq _ fun _ => Holds.seq _ fun _ => Holds.serve net (h _) _

end RobustTables.Witness.Controls
