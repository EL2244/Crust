import KeyMoves.Witness.Premises

/-! # Controls on key runs and set-ups

Each control changes one step, and a claim then fails on a written course. The unchanged step refuses this course.

* `hides_needs_drop`: `SetupHides` fails if Accept keeps the run and it may still be disclosed. In `one_rule_hides` one of these two rules stands, and the course shows no key.
* `agrees_needs_entries`: `SetupAgrees` fails if Accept does not test the own entries.
* `coins_need_signature`: `CoinsStay` fails if a dispute needs no signature.

A control shows that the claim reads the rule. It does not show that the rule is the weakest one that serves. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- Accept, but the run stays in the memory at step 4, where it may still be disclosed. In the model the drop of the run does the work of two rules: no disclosure after Accept, and the erasure at Accept. -/
def acceptKeeps : Steps := fun _ D C k x st => match x with
  | .accept p n list => do let r ← st.run D p n 4; (fun y => (y.1, y.2.putRun p n (some r))) <$> accept D st p n list
  | x => step D C k x st
def Hides (T : Sorts) (D : Design T) (st : State T) : Prop := ∀ su j s, Wrote st su j s → (∀ l ∈ (s.L \ s.K.bad D).erase j, ¬ st.Knows D (s.pair l)) ∧
  ∀ U ∈ (D.forest s.K s.kind s.L).family, j ∉ U → s.K.bad D ∩ s.L ⊆ U → ¬ st.Knows D (s.node U)
theorem hides_step : ClaimIn model Hides = SetupHides := rfl
/-- A whole set-up of four lines beside the named line 4. Then `x` asks two members to disclose. -/
def thenDisclose (x : Act T₀ → Script T₀ Unit) : Script T₀ ℕ := do
  let D := design [4]; let K := com 0 0 4
  enterAll D K
  let z ← setUp D K .whole K.all K.all
  x (.disclose 1 0); x (.disclose 2 0)
  pure (z.su D)
/-- **One of two rules must stand at Accept.** If it keeps the run and the run may still be disclosed, two members disclose after Admit, and their pair key shows. The theorem speaks of symbols, and it
does not compute the signing key. -/
theorem hides_needs_drop : ¬ ClaimIn acceptKeeps Hides := fun h => by
  obtain ⟨r, e, a, s, b, c, d⟩ : ∃ r ∈ (thenDisclose fun x => each [x] id).ends (acceptKeeps.beside [4]) table, r.1 ∈ r.2.1.past.admitted ∧
      ∃ s ∈ r.2.1.past.accepted r.1 1, 2 ∈ (s.L \ s.K.bad (design [4])).erase 1 ∧ r.2.1.Knows (design [4]) (s.pair 2) := by decide +kernel
  exact (h.at_end e _ 1 s ⟨a, b⟩).1 2 c d
/-- The unchanged steps refuse both disclosures. -/
theorem disclose_refused : ((thenDisclose refuse).ends (model.beside [4]) table).isSome := by decide +kernel

/-- Accept under one of the two rules. With `shut` the run keeps its halves and stands past the steps of disclosure. Else it has lost its halves and may be disclosed. -/
def acceptOne (shut : Bool) : Steps := fun _ D C k x st => match x with
  | .accept p n list => do
    let r ← st.run D p n 4
    (fun y => (y.1, y.2.putRun p n (some (if shut then { r with step := 7 } else { r with step := 5, out := fun _ => none, got := fun _ => none })))) <$>
      accept D st p n list
  | x => step D C k x st
/-- **Each rule alone stops this course.** Both disclosures are refused, or both pass, and no key has shown after Admit. This is one course on one table. -/
theorem one_rule_hides : ∀ shut, ∃ r ∈ (thenDisclose fun x => if shut then refuse x else each [x] id).ends ((acceptOne shut).beside [4]) table,
    r.1 ∈ r.2.1.past.admitted ∧ r.2.1.logs.shown = [] := by decide +kernel

/-- Accept, which tests the own entries only if `b` holds. -/
def acceptIf (b : Bool) : Steps := fun T D C k x st => match x with
  | .accept p n list => do
    let (r, K, kind, y) ← st.setupRun D p n 4
    let j := r.me.index; let L := r.sets.1
    guard (list.map Prod.fst = pairs L ∧ (b → ∀ l ∈ L.erase j, r.entry D y l ∈ list))
    let su := D.H (.su r.rid list); let s : Setup T := { K, kind, L, rid := r.rid, pair := r.pairKey D, node := r.node }
    let st := st.putRun p n none; let x := st.place p
    let st := (st.put p { x with setups := update x.setups su (some s) }).sign D p [.claim K j .accept su]
    pure ([], { st with past.accepted := update st.past.accepted su (update (st.past.accepted su) j (some s)) })
  | x => step D C k x st
theorem acceptIf_true : acceptIf true = model := by
  funext T D C k x st; cases x <;> first | rfl | simp only [acceptIf, step, accept, forall_const]
def Agrees (T : Sorts) (D : Design T) (st : State T) : Prop := (∀ su ∈ st.past.admitted, ∃ j s, Wrote st su j s) ∧
  (∀ su j s, Wrote st su j s → j ∈ s.L \ s.K.bad D ∧ s.rid ∉ st.past.opened ∧ (∀ U ∈ (D.forest s.K s.kind s.L).family, s.K.f + 1 ≤ #(s.L \ U)) ∧
    ∀ l ∈ s.L \ s.K.bad D, ∃ s', Wrote st su l s' ∧ (s'.K, s'.kind, s'.L, s'.rid) = (s.K, s.kind, s.L, s.rid) ∧ (l ≠ j → s'.pair j = s.pair l) ∧
      ∀ U ∈ (D.forest s.K s.kind s.L).family, j ∉ U → l ∉ U → s'.node U = s.node U) ∧
  ∀ p su s K j, (st.place p).setups su = some s → (st.place p).seat = some (K, j) → s.K = K ∧ (s.admitted = true → su ∈ st.past.admitted) ∧
    ∃ s', st.past.accepted su j = some s' ∧ s' = { s with admitted := false }
theorem agrees_step : ClaimIn model Agrees = SetupAgrees := rfl
/-- A whole set-up of four lines, in which the named line 1 sends a false part. -/
def falseSeed : Script T₀ ℕ := do
  let D := design [1]; let K := com 0 0 4
  enterAll D K
  Record.su D <$> setUp D K .whole K.all K.all true
/-- **Accept must test the own entries.** Else the named line 1 gives line 3 a false seed, and the lines 2 and 3 admit one name with two seeds. The test
that the list has one entry for each pair is not varied. -/
theorem agrees_needs_entries : ¬ ClaimIn (acceptIf false) Agrees := fun h => by
  obtain ⟨r, e, a, s, b, c, d, s', f, g⟩ : ∃ r ∈ falseSeed.ends ((acceptIf false).beside [1]) table, let D := design [1]
      r.1 ∈ r.2.1.past.admitted ∧ ∃ s ∈ r.2.1.past.accepted r.1 2, 3 ∈ s.L \ s.K.bad D ∧ {4} ∈ (D.forest s.K s.kind s.L).family ∧
        ∃ s' ∈ r.2.1.past.accepted r.1 3, s'.node {4} ≠ s.node {4} := by decide +kernel
  obtain ⟨s'', w, -, -, same⟩ := ((h.at_end e).2.1 _ 2 s ⟨a, b⟩).2.2.2 3 c
  cases f.symm.trans w.2
  exact g (same _ d (by decide) (by decide))
/-- The unchanged Accept refuses this list at line 3. -/
theorem accept_refused : ((do
    enterAll (design [1]) (com 0 0 4); let y ← toRoots (design [1]) (com 0 0 4) .whole {1, 2, 3, 4} {1, 2, 3, 4} true
    refuse (.accept 3 0 y.2.list)).ends (model.beside [1]) table).isSome := by decide +kernel

/-- Coins open, on a signed dispute only if `b` holds. -/
def openIf (b : Bool) : Steps := fun T D C k x st => match x with
  | .openCoins p n l => do
    let r ← st.run D p n 0 <|> st.run D p n 1
    let a ← some? (r.out l); let K := r.invite.side l.new; let x := st.place p
    guard (b → st.Signed D K l.index (.dispute r.invite (p, n) a))
    let kept (K' : Com T) (j : ℕ) := (x.kept K' j).filter fun m => Key.kept p K' j m ≠ a.ct.secret
    pure ([], ((st.put p { x with kept }).putRun p n (some { r with opened := (K, l.index) :: r.opened })).show [a.ct.secret])
  | x => step D C k x st
theorem openIf_true : openIf true = model := by
  funext T D C k x st; cases x <;> first | rfl | simp only [openIf, step, openCoins, forall_const]
def Stay (T : Sorts) (D : Design T) (st : State T) : Prop := ∀ p K j n, D.named p = false → j ∈ K.all \ K.bad D → ¬ st.Knows D (.kept p K j n)
theorem stay_step : ClaimIn model Stay = CoinsStay := rfl
/-- Round 0 of a set-up. Place 1 opens its coins toward the named line 4, and `x` asks the same toward line 2. -/
def thenOpen (x : Act T₀ → Script T₀ Unit) : Script T₀ Unit := do
  let D := design [4]; let K := com 0 0 4
  enterAll D K
  let _ ← inviteAll D (.setup K .whole K.all)
  let _ ← pass (.openCoins 1 0 (old 4))
  x (.openCoins 1 0 (old 2))
/-- **A dispute must be signed.** Else the coins of place 1 toward the honest line 2 show. The theorem does not follow what these coins open later. -/
theorem coins_need_signature : ¬ ClaimIn (openIf false) Stay := fun h => by
  obtain ⟨r, e, a⟩ : ∃ r ∈ (thenOpen fun x => each [x] id).ends ((openIf false).beside [4]) table,
      r.2.1.Knows (design [4]) (.kept 1 (com 0 0 4) 2 0) := by decide +kernel
  exact h.at_end e 1 _ 2 0 (by decide) (by decide) a
/-- The unchanged step opens toward the named line and refuses toward the honest one. -/
theorem open_refused : ∃ r ∈ (thenOpen refuse).ends (model.beside [4]) table, r.2.1.logs.shown = [.kept 1 (com 0 0 4) 4 0] := by decide +kernel

end KeyMoves.Witness
