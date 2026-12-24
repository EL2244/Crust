import KeyMoves.Witness.FanoTools
import KeyMoves.Witness.LifeStart
import KeyMoves.Proof.FalseShifts

/-! # Controls for true points and true shifts

* `store_any_false`, `store_refused`: with no test of confirmations a new place stores a false point, on one table. The step of the model refuses.
* `hold_any_false`, `hold_refused`: `TrueShifts` fails if a place holds a key from a bare load with no certificate. The step of the model refuses.
* `dropped_counts`: a false shift that was held and then dropped is found in the record, and not in the last state. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- At `f = 1` the point of line 1 and the named point of line 4 fix the value at 0. -/
theorem not_trueState {C k tr s} {K : Com T₀} {R p : ℕ} {G row} (hs : s ∈ tr) (f : K.f = 1) (a : (s.place p).seat = some (K, 1)) (b : (s.place p).gen = some G)
    (c : (s.place p).rows.lookup R = some row) (d : 4 ∈ C.plus K) (ne : (4 : F) • row.point - namedPoints D₁ C s K G row 4 ≠ (3 : F) • k G.key) :
    ¬ TrueState D₁ C k tr := fun h => by
  obtain ⟨l, len, zero, all⟩ := h K R G.key
  obtain _ | ⟨x, _ | ⟨y, _ | _⟩⟩ := l <;> simp [f] at len
  refine ne ?_
  rw [(all s hs p 1 a).1 _ (.inl ⟨G, b, rfl, row, c, rfl⟩), (all s hs p 1 a).2 G b rfl row c 4 d, ← Option.some.inj zero]
  simp only [poly, design, rings, List.foldr, smul_zero, add_zero, Nat.cast_one, Nat.cast_ofNat, one_smul]
  module
/-- The steps of the model, but a new party stores with no confirmation. -/
def storeAny (k : ℕ → F × F) (x : Act T₀) (st : State T₀) : Step T₀ := match x with
  | .store p n offset _ => do
    let (r, old, new) ← st.rowsRun D₁ p n 7; let G ← some? (st.place p).gen
    (st.putRun p n none).keepRow D₁ p new r.me.index (fun u => poly r.row ((D₁.at p).pt u)) ⟨r.rid, old, new, r.sets.2, r.seals, r.coin, r.rows, offset, G.key⟩
  | x => steps₁ k x st
/-- A resharing up to the echo of round 6. Then `act` asks one new place to store under the offset `(1, 1)`. -/
def falseStore (act : Act T₀ → Script T₀ Unit) : Script T₀ ℕ := do
  let (_, G) ← born
  let news := (← toEcho D₁ table K₀ {1, 2, 4} G.kid K₁ {1, 2, 3} 1).filter (·.1.new)
  let y ← need news.head?; let r ← runOf y
  act (.store y.2.1 y.2.2 (1, 1) {1, 2, 4})
  pure (name (.sheet ⟨r.rid, K₀, K₁, {1, 2, 3}, r.seals, r.coin, r.rows, (1, 1), 1⟩))
/-- **A store needs confirmations.** Without them one place stores a false point, and this counts though no other place holds the name. This is one table,
and it gives no chance. -/
theorem store_any_false : ∃ r ∈ (falseStore fun x => each [x] id).ends storeAny table, ¬ TrueState D₁ (picks D₁) r.2.2 [r.2.1] := by
  obtain ⟨r, e, a, G, b, row, c, ne⟩ : ∃ r ∈ (falseStore fun x => each [x] id).ends storeAny table, (r.2.1.place 11).seat = some (K₁, 1) ∧
      ∃ G ∈ (r.2.1.place 11).gen, ∃ row ∈ (r.2.1.place 11).rows.lookup r.1,
        (4 : F) • row.point - namedPoints D₁ (picks D₁) r.2.1 K₁ G row 4 ≠ (3 : F) • r.2.2 G.key := by decide +kernel
  exact ⟨r, e, not_trueState (.head _) (by decide) a b c (by decide) ne⟩
theorem store_refused : ((falseStore refuse).ends steps₁ table).isSome := by decide +kernel

/-- `TrueShifts` with the steps `f`. -/
def ShiftsIn (f : Steps) : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q₁ q₂ q₃ : ℕ) (A : Environment T Unit),
  D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin A q₁ → Law.Calls Act.weighs A q₂ → Law.Calls Act.tests A q₃ →
  chance (lazy (fun _ => unif (Val T)) (do let b ← A.serve (noting (world (f T D C))) (({}, 0), []); falseShifts D b.2.1.2 (statesOf b)) fun _ => none) id ≤
    q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃
theorem shiftsIn_step : ShiftsIn model = TrueShifts := rfl
/-- The steps of the model, but a member holds a key from a bare load with no signature. -/
def holdAny (T : Sorts) (D : Design T) (C : Picks T) (k : ℕ → T.V) (x : Act T) (st : State T) : Step T := match x with
  | .holdBare p R su shift rest _ => do
    let (K, _, G) ← st.member D p; let _ ← st.admitted D p su
    st.hold D p K (D.H (.bare (D.H (.genesis G)) K R su shift rest)) ∅ ⟨su, .shift R, shift⟩
  | x => step D C k x st
/-- Of two working keys with the same pieces and other shifts one is false, on each table. -/
theorem one_false {T : Sorts} {D : Design T} {k} {st : State T} {p a b} {w w' : Work T} (e : (st.place p).works a = some w) (e' : (st.place p).works b = some w')
    (su : w'.su = w.su) (use : w'.use = w.use) (ne : w'.shift ≠ w.shift) (t) (m : (val t (st.member D p)).isSome) (ad : (val t (st.admitted D p w.su)).isSome) :
    ∃ kid, val t (falseShift D k st p kid) = some () := by
  obtain ⟨⟨K, j, G⟩, m⟩ := Option.isSome_iff_exists.1 m
  obtain ⟨⟨s, l, y⟩, ad⟩ := Option.isSome_iff_exists.1 ad
  have all := val_sumOver t y.members (fun U => (·.1.1) <$> read D (namedSeeds D st w.su s U) (.seed w.su U w.use)) _ fun _ _ => val_map ..
  by_contra n
  have h₁ := not_exists.1 n a; have h₂ := not_exists.1 n b
  simp only [falseShift, val_bind, m, val_some?, e, e', su, use, ad, all, Option.bind_some, val_guard, ite_eq_left_iff, not_not, reduceCtorEq, imp_false] at h₁ h₂
  exact ne (add_right_cancel (h₂.trans h₁.symm))
/-- After genesis `act` asks line 1 to hold two keys on the first sharing, with the shifts 0 and `(1, 0)`. -/
def twoShifts (act : Act T₀ → Script T₀ Unit) : Script T₀ (ℕ × ℕ) := do
  let (z, G) ← born
  [0, (1, 0)].forM fun x => act (.holdBare 1 G.kid (z.su D₁) x 0 K₀.all)
  let kid (x) := name (.bare (name (.genesis G)) K₀ G.kid (z.su D₁) x 0)
  pure (kid 0, kid (1, 0))
def twoRan := (twoShifts fun x => each [x] id).run (world (holdAny T₀ D₁ (picks D₁))) (·.1) 0 ({}, 0)
@[irreducible] def twoActs : List (Act T₀) := (twoRan.map (·.2.2)).getD []
@[irreducible] def twoNames : ℕ × ℕ := (twoRan.map (·.1)).getD 0
set_option maxRecDepth 100000 in
theorem two_facts : (∃ z ∈ quiet (noting (world (holdAny T₀ D₁ (picks D₁)))) twoActs (({}, 0), []),
      ∃ w ∈ (z.1.1.place 1).works twoNames.1, ∃ w' ∈ (z.1.1.place 1).works twoNames.2, w'.su = w.su ∧ w'.use = w.use ∧ w'.shift ≠ w.shift ∧
        (still (z.1.1.member D₁ 1).run).join.isSome ∧ (still (z.1.1.admitted D₁ 1 w.su).run).join.isSome) ∧
    ∀ o ∈ [Act.opensCoin, Act.weighs, Act.tests], twoActs.countP o = 0 := by decide +kernel
/-- **A working key needs its certificate.** Without it a false shift is held on each table, with no counted call. -/
theorem hold_any_false : ¬ ShiftsIn holdAny := fun h => by
  obtain ⟨⟨z, e, w, a, w', b, su, use, ne, m, ad⟩, c⟩ := two_facts
  have calls (o) (ho : o ∈ [Act.opensCoin, Act.weighs, Act.tests]) : Law.Calls o (making twoActs (.ret ())) 0 := by
    simpa [c o ho] using making_calls o twoActs (A := .ret ()) (q := 0) trivial
  have here {α : Type} (t) {c : Code T₀ α} (e : (still c.run).join.isSome) : (val t c).isSome := by
    unfold val; rcases e' : c.run with a | _ | _ <;> rw [e'] at e <;> first | exact e | cases e
  have := h _ _ _ _ _ _ _ _ _ _ (design_ok [4, 14]) (picks_ok _) (calls _ (by simp)) (calls _ (by simp)) (calls _ (by simp))
  rw [chance_one fun t => ?_] at this
  · norm_num at this
  obtain ⟨r, e', found, -⟩ := falseShifts_val (D := D₁) (k := z.1.2) (tr := statesOf ((), z)) t
  exact ⟨r, (tabVal_bind ..).trans (by rw [quiet_val e t]; exact e'), found ⟨_, .head _, 1, one_false a b su use ne t (here t m) (here t ad)⟩⟩
theorem hold_refused : ((twoShifts refuse).ends steps₁ table).isSome := by decide +kernel

/-- A padded load with a false reply. The sums of Verdict are guessed right, which is the event that `q₃ e₃` prices. Then all three holders drop the set-up. -/
def guessed : Script T₀ ℕ := do
  let (G, R, z) ← mended
  let su := z.su D₁; let P := [1, 2, 3]
  let salts ← P.mapM fun j => do
    let n := ((← look).place (K₁.owner j)).count; let _ ← pass (.drawSalt (K₁.owner j) R su); pure (K₁.owner j, n)
  let o : Order T₀ := ⟨name (.genesis G), K₁, R, su, P, salts⟩; let nm := name (.order o)
  let e := (← P.mapM fun j => vec <$> pass (.sendTerm (K₁.owner j) o)).sum + (1, 0)
  each P fun j => .sendVerdict (K₁.owner j) nm e
  let st ← look
  each P fun j => .testVerdict (K₁.owner j) nm (- ((((st.place (K₁.owner j)).loads nm).bind (·.last)).map (·.2)).getD 0)
  each P fun j => .holdPadded (K₁.owner j) o e P.toFinset
  each P fun j => .dropSetup (K₁.owner j) su
  pure (name (.padded (name (.chain nm e))))
/-- The record holds a state with a false shift, and the last state holds no such key. This is one course of the model on one table. -/
theorem dropped_counts : ∃ r ∈ guessed.run (noting (world steps₁)) (·.1.1) table (({}, 0), []), let k := r.2.1.1.2
    (∃ s ∈ statesOf (r.1, r.2.1), val table (falseShift D₁ k s 11 r.1) = some ()) ∧
      ∀ p ∈ [11, 12, 13], ((r.2.1.1.1.place p).works r.1).isNone := by
  simp only [guessed, mended, moved, born, setUp, toRoots, reshare, toEcho, keyRun, inviteAll_count]
  decide +kernel

end KeyMoves.Witness
