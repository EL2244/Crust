import RobustTables.Proof.Sworn.Defs

/-! # An honest account is given and answered: from a state in which the statement was told -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open RobustTools (Checks Accounting)
open RobustTables.Sworn (Fns Keys low more keysIn)
open Adaptive.Records (Scheme)
namespace Giving
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party} {α β : Type} (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C) (t : Y.Streams C)

/-- The steps of accounts on the streams `t`, as in the game. -/
abbrev steps := Accounting.real (G := Y.accounting C) (Q := Y.Oracle C ⊕ Y.Γ.Call p.N) (R := Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N))
  (fun r d e => lift (extra (.inl (.step r d e)))) t.1 t.2
/-- The service for signatures of the game, beside fixed oracles. -/
def desk : (x : Y.Oracle C ⊕ Y.Γ.Call p.N) → Keys Y × Unit → PMF (Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N) x × Keys Y × Unit) :=
  (Y.Γ.beside p.N False (Env.fixed g)).answer
theorem desk_left (z : Y.Oracle C) (b : Keys Y) : desk g (.inl z) (b, ()) = .pure (g z, b, ()) := PMF.pure_map (fun r : Oracle.Val z × Unit => (r.1, b, r.2)) _
theorem desk_right (x : Y.Γ.Call p.N) (b : Keys Y) : desk g (.inr x) (b, ()) =
    (lawWith (After.byFun g) (Scheme.serve False x b) ()).map fun r => (r.1.1, r.1.2, r.2) := rfl
/-- A run of the game with accounts from the state `s` and the keys `b`, under fixed oracles and streams. -/
def run (A : Y.Player C α) (s : X.State × Y.Oath C) (b : Keys Y) : PMF ((α × X.State × Y.Oath C) × Keys Y × Unit) :=
  lawWith (desk g) ((A.serve (host C' Q key) s).via (steps t)) (b, ())
/-- The host of honest code. -/
def bench (x : (Y.Oracle C ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act) (u : Keys Y × Unit) := lawWith (desk g) (steps t x) u
/-- The signer gives signatures that pass the test. -/
def Signs (b : Keys Y) (j : p.Party) : Prop := ∀ m, ∀ s ∈ (Y.Γ.sign (b.key j).2 m).support, ∃ σ, s = some σ ∧ Y.Γ.checks (b.key j).1 m σ
def call' (x : Y.Deed C) : Y.Player C x.Reply := call (R := Two (fun _ => Out) Deed.Reply) (.inr x)
/-- The account of `j` on the claim `c` with the statement `S`, and the answer of holder `l` on its summary. -/
def account (S : Y.Statement) (j l : p.Party) (c : X.Fore ⊕ X.Aft) :
    Y.Player C (Option ((Y.accounting C).Talk × Option Y.Γ.Sig) × Option ((c : Ring) → Y.carrier c)) := do
  let r ← call' (.prove j c)
  let st : Y.Dg ← call' (.ask (.name j c))
  match r with
  | some (m, some σ) => (r, ·) <$> call' (.answer l ⟨j, sourcesOf c, st, S, m, fun _ => [], fun _ => (0, 0)⟩ σ)
  | _ => pure (r, none)
/-- The prover has sent a message with a signature, and the holder has sent values. -/
def Served (r : Option ((Y.accounting C).Talk × Option Y.Γ.Sig) × Option ((c : Ring) → Y.carrier c)) : Prop := (∃ m σ, r.1 = some (m, some σ)) ∧ r.2 ≠ none

/-! ## Rules -/
theorem desk_lift (x : Y.Code C α) (b : Keys Y) : lawWith (desk g) (lift x) (b, ()) = (fixed g x).map (·, b, ()) := by
  induction x with
  | ret a => exact (PMF.pure_map (·, b, ()) a).symm
  | draw l k ih => simp only [lift, Prog.via, lawWith, fixed, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext ih)
  | ask z k ih =>
    show lawWith _ (call (R := Two Oracle.Val _) (.inl z) >>= fun r => lift (k r)) _ = _
    rw [lawWith_call_seq, desk_left, PMF.pure_bind]
    exact ih _
theorem bench_lift (x : Prog (Y.Oracle C ⊕ Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N)) α) (u) :
    lawWith (bench g t) (lift x) u = lawWith (desk g) x u := by
  rw [lift, lawWith_via]
  exact congrArg (lawWith · x u) (funext₂ fun z u => (lawWith_call (bench g t) (.inl z) u).trans (lawWith_call ..))
theorem bench_port (x : Y.Code C α) (b : Keys Y) : lawWith (bench g t) (port x) (b, ()) = (fixed g x).map (·, b, ()) := by
  rw [port, bench_lift, desk_lift]
theorem port_seq {x : Y.Code C α} {v} (h : fixed g x = .pure v) (f : α → Y.Over C (Y.Oracle C) Oracle.Val β) (b : Keys Y) :
    lawWith (bench g t) (port x >>= f) (b, ()) = lawWith (bench g t) (f v) (b, ()) := by
  rw [lawWith_seq, bench_port, h, PMF.pure_map, PMF.pure_bind]
theorem bench_check (j m σ) (b : Keys Y) : lawWith (bench g t) (service (.check j m σ)) (b, ()) =
    .pure (Y.Γ.checks (b.key j).1 m σ ∧ ¬ (False ∧ b.Forged j m σ), b, ()) := by
  rw [service, bench_lift, own, lawWith_call, desk_right]; exact PMF.pure_map _ _
theorem bench_sign (j m) (b : Keys Y) : lawWith (bench g t) (service (.sign j m)) (b, ()) =
    (Y.Γ.sign (b.key j).2 m).map fun s => (s, { b with signed := (j, m) :: b.signed }, ()) := by
  rw [service, bench_lift, own, lawWith_call, desk_right]
  simp only [Scheme.serve, Scheme.serveBy, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem bench_answer (j sm l y) (b : Keys Y) : ∃ v, lawWith (bench g t) (act (.answer j sm l y)) (b, ()) = .pure (v, b, ()) :=
  ⟨_, by rw [act, own, lawWith_call]; rfl⟩
/-- No coin of a level meets a node. -/
def Far (S : Y.Statement) : Prop := ∀ c, (S c).blocks = [] ∨ ∀ r d e, ¬ SeedEngine.Meets (Y.node c) ((more g (.step r d e)).2 c).2
theorem desk_talk {S : Y.Statement} (far : Far g S) (next : (Y.accounting C).Talk → (Y.accounting C).Part) (b : Keys Y) (n d) (u : (Y.accounting C).Talk)
    (old : ∀ y ∈ u, ∃ r d e, y.2 = (more g (.step r d e)).2) : ∃ m : (Y.accounting C).Talk, m.length = u.length + n ∧
    lawWith (desk g) (Checks.talk (G := (Y.accounting C).toChecks) S (fun r d e => lift (extra (.inl (.step r d e)))) (fun t => pure (next t)) n d u) (b, ()) =
      .pure (some m, b, ()) := by
  induction n generalizing d u with
  | zero => exact ⟨u, rfl, rfl⟩
  | succ n ih =>
    have new : ∀ y ∈ u ++ [(next u, (more g (.step (u.length + 1) d (next u))).2)], ∃ r d e, y.2 = (more g (.step r d e)).2 := fun y hy =>
      (List.mem_append.1 hy).elim (old y) fun k => by rw [List.mem_singleton.1 k]; exact ⟨_, _, _, rfl⟩
    obtain ⟨m, l, e⟩ := ih _ _ new
    refine ⟨m, by simp at l; omega, ?_⟩
    rw [Checks.talk, pure_bind, lawWith_seq, desk_lift, show fixed g (extra (.inl (.step (u.length + 1) d (next u)))) =
      .pure (more g (.step (u.length + 1) d (next u))) from rfl, PMF.pure_map, PMF.pure_bind]
    dsimp only
    rw [if_neg, e]
    rintro ⟨c, i, lt, hi, k⟩
    rcases far c with z | z
    · rw [z] at lt; exact Nat.not_lt_zero _ lt
    · obtain ⟨r, d, e, a⟩ := new _ (List.getElem_mem hi)
      rw [Checks.coin, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, a] at k
      exact z r d e k
theorem bench_prove {S : Y.Statement} (far : Far g S) {j st h} (sound : ∀ w e, Checks.Sound (G := (Y.accounting C).toChecks) S (Accounting.masked w j st S j (h j)) e)
    (b : Keys Y) : ∃ m : (Y.accounting C).Talk, m.length = Checks.depth (G := (Y.accounting C).toChecks) S + 2 ∧
    lawWith (bench g t) (act (.prove j st S h)) (b, ()) = .pure (some m, b, ()) := by
  obtain ⟨m, l, e⟩ := desk_talk g far (fun u => Checks.part (G := (Y.accounting C).toChecks) S u (Accounting.masked t.1 j st S j (h j))) b
    (Checks.depth (G := (Y.accounting C).toChecks) S + 2) st [] nofun
  refine ⟨m, by simpa using l, ?_⟩
  rw [act, own, lawWith_call, bench, steps, Accounting.real, Checks.prove, if_pos (sound _ _), e]

/-- Each end of the program meets `P`. -/
def Ends (P : α → X.State × Y.Oath C → Keys Y → Prop) (A : Y.Player C α) (s : X.State × Y.Oath C) (b : Keys Y) : Prop :=
  ∀ y ∈ (run C' Q key g t A s b).support, P y.1.1 y.1.2 y.2.1
variable {C' Q key g t} {P : β → X.State × Y.Oath C → Keys Y → Prop} {s : X.State} {O : Y.Oath C} {b : Keys Y}
theorem run_eq (A : Y.Player C α) (u) : run C' Q key g t A u b = lawWith (bench g t) (A.serve (host C' Q key) u) (b, ()) := lawWith_via ..
theorem ends_pure {a : β} {u} (h : P a u b) : Ends C' Q key g t P (pure a) u b := fun y hy => by
  rw [run_eq] at hy; rw [mem_lawWith_pure.1 hy]; exact h
theorem ends_then {T : α → X.State × Y.Oath C → Keys Y → Prop} {A : Y.Player C α} {f : α → Y.Player C β} {u} (h : Ends C' Q key g t T A u b)
    (nx : ∀ a u b, T a u b → Ends C' Q key g t P (f a) u b) : Ends C' Q key g t P (A >>= f) u b := fun y hy => by
  rw [run_eq, serve_seq] at hy
  obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
  exact nx _ _ _ (h z ((run_eq A u).symm ▸ hz)) y ((run_eq ..).symm ▸ hy)
theorem ends_call (x : Y.Deed C) {P : x.Reply → X.State × Y.Oath C → Keys Y → Prop} {u}
    (h : ∀ y ∈ (lawWith (bench g t) (host C' Q key (.inr x) u) (b, ())).support, P y.1.1 y.1.2 y.2.1) : Ends C' Q key g t P (call' x) u b := fun y hy => by
  rw [run_eq, call', serve_call] at hy; exact h y hy

/-- **From a state in which the statement was told,** if its rows are zero on the true points of the prover. -/
theorem account_ends {j l c k W S} (hj : j ∉ C) (hl : l ∉ C) (fix : O.fixed = some k) (new : O.proved j c = none) (told : Sworn.Told s j c)
    (named : Y.Stands s.1 (sourcesOf c)) (world : fixed g ((truePorts key s).world (sourcesOf c) k.1) = .pure W)
    (claim : fixed g (statement (truePorts key s).early (truePorts key s).late s.1 j c) = .pure S)
    (valid : Checks.Valid (G := (Y.accounting C).toChecks) S) (straight : Checks.Straight (G := (Y.accounting C).toChecks) S)
    (sound : ∀ (h : (Y.accounting C).Hand) e, (∀ r, (h r).1 = W.hand C' Y.away Y.toWords j r) → Checks.Sound (G := (Y.accounting C).toChecks) S h e)
    (far : Far g S) (signs : Signs b j) : Ends C' Q key g t (fun r _ _ => Served r) (account S j l c) (s, O) b := by
  let z (m : (Y.accounting C).Talk) : Y.Summary C := ⟨j, sourcesOf c, more g (.name j c), S, m, fun _ => [], fun _ => (0, 0)⟩
  refine ends_then (T := fun r u b' => u.1 = s ∧ u.2.fixed = some k ∧ b'.key = b.key ∧ ∃ m σ, r = some (m, some σ) ∧
    m.length = Checks.depth (G := (Y.accounting C).toChecks) S + 2 ∧ Y.Γ.checks (b.key j).1 (Y.code (.summary j (more g (.summary (z m))))) σ)
    (ends_call (.prove j c) fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    simp only [deed, proving, fix, new, Option.elim_some, Option.elim_none, if_neg hj] at hu
    rw [port_seq g t (v := Sworn.Told s j c) rfl, if_pos told, port_seq g t world, port_seq g t claim, port_seq g t (v := more g (.name j c)) rfl] at hu
    obtain ⟨m, len, e⟩ := bench_prove g t far (j := j) (st := more g (.name j c))
      (h := fun l => withKnown k.2 j (more g (.name j c)) S l (W.hand C' Y.away Y.toWords l)) (fun w e => sound _ e fun _ => rfl) b
    rw [lawWith_seq, e, PMF.pure_bind] at hu
    obtain ⟨v, hv, hu⟩ := mem_lawWith_seq.1 hu
    rw [mem_lawWith_pure.1 hu]
    rw [Option.elim_some, port_seq g t (v := more g (.summary (z m))) rfl, lawWith_map, bench_sign, PMF.map_comp, PMF.mem_support_map_iff] at hv
    obtain ⟨σ, hσ, rfl⟩ := hv
    obtain ⟨σ, rfl, ok⟩ := signs _ σ hσ
    exact ⟨rfl, rfl, rfl, m, σ, rfl, len, ok⟩
  rintro _ ⟨s', O'⟩ b' ⟨e, fix', keys, m, σ, rfl, len, ok⟩
  obtain rfl : s = s' := e.symm
  dsimp only at fix'
  refine ends_then (T := fun r u b'' => r = more g (.name j c) ∧ u = (s, O') ∧ b'' = b') (ends_call (.ask (.name j c)) fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
    rw [bench_port, show fixed g ((truePorts key s).extra (.inl (.name j c))) = .pure (more g (.name j c)) from rfl, PMF.pure_map,
      PMF.mem_support_pure_iff] at hv
    rw [hv]; exact ⟨rfl, rfl, rfl⟩
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  refine ends_then (T := fun r _ _ => r ≠ none) (ends_call (.answer l (z m) σ) fun y hy => ?_) fun r _ _ h => ends_pure ⟨⟨m, σ, rfl⟩, h⟩
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  simp only [answering, fix', Option.elim_some] at hv
  rw [if_pos ⟨hl, named, valid, straight, len⟩, port_seq g t (v := more g (.summary (z m))) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hv
  dsimp only at hv
  rw [if_pos ⟨keys ▸ ok, fun e => e.1⟩] at hv
  obtain ⟨_, -, hv⟩ := mem_lawWith_seq.1 hv
  obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hv
  exact nofun
end Giving

end RobustTables.Witness
