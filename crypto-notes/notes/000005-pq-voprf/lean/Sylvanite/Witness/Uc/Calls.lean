import Sylvanite.Witness.Uc.ClausesMore
/-! Each call of the functionality on small inputs: what it checks in the answer of the simulator, what it records,
what it tells the simulator, and at which point it reads a value. -/
namespace Sylvanite.Witness.UcClauses
open Final Uc Model

/-- A simulator that refuses nothing. It offers `r` as public key, reference, request and secret, and writes down the
numbers that it is given at the start of a session and with a verdict. -/
noncomputable def eager (r : Bytes) : Simulator (fixed (Q := Empty) (R := Empty.elim) fun q => q.elim) W₀ Unit :=
  { spy with step := fun
      | .inr (.key _), s => pure (([], some (r, [5])), s)
      | .inr (.corrupt _), s => pure (some r, s)
      | .inr (.upkeep _), s | .inr (.load _), s => pure (([], some r), s)
      | .inr (.accept ..), s | .inr (.permit ..), s => pure (([], true), s)
      | .inr (.verdict _ _ n m b), s => pure ([], n :: m :: b.toNat :: s)
      | .inr (.start j k _ l), s => pure (([], some r), j :: k :: l.append s)
      | .inr (.finish ..), s => pure (([], some [none]), s)
      | q, s => spy.step q s }

variable (S : Scheme Empty Empty.elim Unit)

/-- One call in the state `f`, for `n` inputs per request. -/
noncomputable abbrev step (n : ℕ) (r : Bytes) (q : Call fun _ : Empty => False) (f : Uc.Fn) :=
  functionality { S with reqId := id, nOut := n } (eager r) false ⊤ q ([], f)

/-! ### Keys and references -/

/-- A new key has a public key that was neither made nor accepted before. -/
theorem key_named : (·.1.2) <$> step S 1 [1] (.key none) f₁ = pure none := rfl
/-- Its reference is recorded. -/
theorem key_names : (·.2.2.named.lookup [7]) <$> step S 1 [7] (.key none) f₁ = pure (some [5]) := rfl
/-- A client gets the reference that it names or none, for a key in full or in short form. -/
theorem load_named : (·.1.2) <$> step S 1 [6] (.cli (.load (.full [0] (some [5])))) f₁ = pure none ∧
    (·.1.2) <$> step S 1 [6] (.cli (.load (.short [0] [5]))) f₁ = pure none ∧
    (·.1.2) <$> step S 1 [5] (.cli (.load (.full [0] (some [5])))) f₁ = pure (some [5]) := ⟨rfl, rfl, rfl⟩
/-- A public key keeps its reference. -/
theorem load_kept : (·.1.2) <$> step S 1 [6] (.cli (.load (.full [1] none))) f₁ = pure none := rfl
/-- The reference of an accepted key is recorded. -/
theorem load_names : (·.2.2.named.lookup [7]) <$> step S 1 [6] (.cli (.load (.full [7] none))) f₁ = pure (some [6]) := rfl
/-- A compromise unlocks the key that it names, and only if the key exists. -/
theorem corrupt_one : (·.2.2.corrupt) <$> step S 1 [] (.corrupt 1) f₁ = pure [1] ∧
    (fun o => (o.1, o.2.2.corrupt)) <$> step S 1 [] (.corrupt 2) f₁ = pure (none, []) := ⟨rfl, rfl⟩
/-- The simulator cannot read a locked point. -/
theorem locked_blank : (·.1) <$> access (W := W₀) (.inl (.inr (.inr (.own 0, [], [])))) f₀ = pure () := rfl

/-! ### Requests -/

/-- An accepted request gives one ticket for each output, and its answer is recorded. -/
theorem eval_grants : (fun o => (o.2.2.tickets 0 [], o.2.2.answers.head?)) <$> step S 2 [] (.eval 0 [] [5]) f₁ =
    pure (2, some ((0, [], [5]), [])) := rfl
/-- A refused request gives none, and there is no answer without a key. -/
theorem eval_refused : (·.2.2.tickets 0 []) <$>
      functionality { S with reqId := id, nOut := 1 } spy false ⊤ (free := fun _ => False) (.eval 0 [] [5]) ([], f₁) = pure 0 ∧
    (fun o => (o.1.2, o.2.2.tickets 2 [])) <$> step S 1 [] (.eval 2 [] [5]) f₁ = pure (none, 0) := ⟨rfl, rfl⟩

/-! ### Direct evaluations and tests -/

/-- Value and Check read the function of the key at the tag and the input. -/
theorem value_reads : (·.1.2) <$> step S 1 [] (.value 1 [5] [7]) f₁ = (fun _ => some []) <$> read (W := W₀) (.own 1, [5], [7]) := rfl
theorem check_reads : (·.1.2) <$> step S 1 [] (.check 1 [5] [7] []) f₁ = (fun _ => true) <$> read (W := W₀) (.own 1, [5], [7]) ∧
    (·.1.2) <$> step S 1 [] (.check 1 [5] [7] [0]) f₁ = (fun _ => false) <$> read (W := W₀) (.own 1, [5], [7]) := ⟨rfl, rfl⟩
/-- A test that the simulator refuses finds the output wrong, here a correct one. -/
theorem check_refused : (·.1.2) <$> functionality S spy false ⊤ (free := fun _ => False) (.check 1 [5] [7] []) ([], f₁) =
    pure false := rfl
/-- With the verdict the simulator is told the lengths of the input and of the output. -/
theorem verdict_tells : (·.2.1) <$> step S 1 [] (.check 1 [] [7, 7, 7] [8, 8]) f₁ =
    (fun _ => [3, 2, 0]) <$> read (W := W₀) (.own 1, [], [7, 7, 7]) := rfl

/-! ### Sessions -/

/-- A session cannot take the prefix of another session or of an answered request. -/
theorem start_fresh : (·.1.2) <$> step S 1 [2] (.cli (.start 0 [] [[7]])) f₁ = pure none ∧
    (·.1.2) <$> step S 1 [4] (.cli (.start 0 [] [[7]])) f₁ = pure none := ⟨rfl, rfl⟩
/-- It has as many inputs as an answer gives tickets. -/
theorem start_count : (·.1.2) <$> step S 1 [5] (.cli (.start 0 [] [[7], [8]])) f₁ = pure none := rfl
/-- It runs under the reference of the key that the client holds, and not without one. -/
theorem start_held : (·.2.2.sessions.getLast?) <$> step S 1 [5] (.cli (.start 1 [3] [[7]])) f₁ =
      pure (some (some ⟨[6], [3], [5], [[7]], true⟩)) ∧
    (·.1.2) <$> step S 1 [5] (.cli (.start 2 [] [[7]])) f₁ = pure none := ⟨rfl, rfl⟩
/-- The simulator is told the numbers of the session and of the held key, and the lengths of the inputs. -/
theorem start_tells : (·.2.1) <$> step S 2 [5] (.cli (.start 0 [] [[7, 7, 7], [8, 8]])) f₁ = pure [1, 0, 3, 2] := rfl
/-- On the honest response a session outputs the value of its key at its tag and input. -/
theorem finish_reads : (·.1.2) <$> step S 1 [] (.cli (.finish 0 [3])) { f₁ with answers := [((0, [], [2]), [3])] } =
    (fun _ => some [[]]) <$> read (W := W₀) (.own 0, [], [7]) := rfl
/-- It finishes once. -/
theorem finish_once : (·.2.2.sessions.map (·.map (·.isOpen))) <$> step S 1 [] (.cli (.finish 0 [])) f₁ = pure [some false] ∧
    (·.1.2) <$> step S 1 [] (.cli (.finish 0 [])) { f₁ with sessions := [some ⟨[6], [], [2], [[7]], false⟩] } = pure none :=
  ⟨rfl, rfl⟩
/-- The simulator names one function for each output, and pays for each value of an honest key. -/
theorem each_output : (f₁.settle id false ⟨[6], [], [2], [[7], [8]], true⟩ [] (some [none])).isNone ∧
    ((f₀.grant id 1 0 [] [5]).settle id false ⟨[9], [], [2], [[7], [8]], true⟩ [] (some [none, none])).isNone := by decide

end Sylvanite.Witness.UcClauses
