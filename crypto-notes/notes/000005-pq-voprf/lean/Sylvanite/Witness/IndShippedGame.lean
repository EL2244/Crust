import Sylvanite.Witness.IndShippedWeak
/-! The exchange game of Spec/Ind/ShippedExchange.lean: weakened clients lose it, what it lets through, and why it refuses the rest. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped.Weak
open Final hiding Bytes
open Final.Model Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {X α β : Type} {g : Config}
set_option maxHeartbeats 2000000

/-! ### What passes in a window -/

theorem ask_passes (bit) (w : Window) (x) : turned (M := M) g bit (.wire (.ask x)) (some w) =
    (some ·, some w) <$> call (RG := Wire.Ans) (.ask x) := rfl

theorem others_pass (bit) (w : Window) (m i) (h : ¬ w.has m) : turned (M := M) g bit (.wire (.step m i)) (some w) =
    (some ·, some w) <$> call (RG := Wire.Ans) (.step m i) := by simp [turned, h]

/-- While the budget is positive, every call of a named object on its own jobs passes, checks of responses included, and
the budget falls by the rise in the count. -/
theorem named_pass (bit) (w : Window) (u c e) (hu : u ≠ w.v) (j : ∀ j ∈ jobs c, j ∉ w.jobs) (b : 1 ≤ w.budget w.n) :
    turned (M := M) g bit (.wire (.step w.n (.on u c e))) (some w) = (do
      let x ← call (RG := Wire.Ans) (.peek w.n)
      let o ← call (RG := Wire.Ans) (.step w.n (.on u c e))
      (fun y => (some o, some { w with budget := update w.budget w.n (w.budget w.n - (y.count - x.count)) })) <$>
        call (RG := Wire.Ans) (.peek w.n)) := by
  have : checks c ≤ w.budget w.n := le_trans (by cases c <;> simp [checks]) b
  simp only [turned, Window.has, true_or, not_true, if_false, if_neg hu]
  exact if_pos ⟨j, this⟩

/-- A new period renews the budget. -/
theorem period_renews (bit) (w : Window) (t : U64) (h : w.period < t.val / g.period.val) :
    turned (M := M) g bit (.wire (.step w.n (.clock t))) (some w) = (do
      let _ ← call (RG := Wire.Ans) (.step w.n (.clock t))
      (some ·, some { w with period := t.val / g.period.val, budget := fun _ => g.limit.val - g.burst.val - 1 }) <$>
        call (RG := Wire.Ans) (.step w.n' (.clock t))) := by
  simp [turned, Window.has, h.not_ge]

/-- Each user gets their own inputs. -/
theorem give_apart (bit) (w : Window) (c x x') (l : x.val.map (·.length) = x'.val.map (·.length)) (j : c.val ∈ w.jobs) :
    turned (M := M) g bit (.give c x x') (some w) = (do
      call (RG := Wire.Ans) (.tell w.n c x)
      (·, some w) <$> call (RG := Wire.Ans) (.tell w.n' c x')) := if_pos ⟨l, j⟩

/-- A new object does not show the period of its client's clock. -/
theorem period_unseen (x : Ideal g) (p p' no ref c) :
    ({ x with period := p } : Ideal g).see ⟨no, ref, p, 0⟩ c = ({ x with period := p' } : Ideal g).see ⟨no, ref, p', 0⟩ c := by
  cases c <;> simp [Ideal.see]

/-- Calls on objects pass unchanged for the adversary of `Private.inputs`, from which outputs are withheld. -/
theorem unshown_passes (n v c e) : unshown (call (M := M) (RG := Wire.Ans) (.step n (.on v c e))) =
    call (RG := Wire.Ans) (.step n (.on v c e)) := by
  simp only [unshown]; erw [Model.wrap_call, Functor.map_map]; exact id_map _

/-- Whether outputs are revealed makes no difference to a call on an object, in either world, and the reply to Finalize
shows the verdict. -/
theorem verdicts_pass {T K St Sk E D Leak} (I : sylvanite_core.scheme.Scheme T K St Sk E) (one : D) (Y : Keeper M D Leak) (n v c e) :
    step (Q := Q) (R := R) I g false (.on v c e) = step I g true (.on v c e) ∧
    Ideal.world (g := g) false one Y (.step n (.on v c e)) = Ideal.world true one Y (.step n (.on v c e)) ∧
    shown (.Fail .Verify) = .error .Verify ∧ ∀ y, shown (.Outputs y) = .ok [] :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-! ### Trusted lists and faults of the host -/

theorem trusted_publishes (l) (s : Shared) (h : ∀ r ∈ l.val, b r ∈ s.valid) : publish g l s = (true, { s with list := l }) :=
  if_pos fun _ => h

/-- A key is vouched for, and its short form loads. -/
theorem trusted_loads (h : g.trusted = true) (r : V) (s : Seats) (no j) :
    (det ((toy g).ask (.vouch r r) s)).map (fun o => (o.1, o.2.shared.valid)) = some (true, b r :: s.shared.valid) ∧
    (det (serve g shape (fun _ => pure (some [])) (.Load r) fine { no, ref := b r } {} j)).map (fun o => (o.1, o.2.2.1.loaded)) =
      some (ok [], true) := by
  constructor
  · simp only [toy, keeper]; erw [det_map, det_call]; simp [ans, vouched]
  · simp [serve, h, Holder.simKey, det_map, Model.call, Comp.ask, det, ans, ok, Comp.pure_def]

/-- A record that is not read, a write that fails and missing coins each show in the reply. -/
theorem faults_show (c y t l j) (x : Seat) (hx : (x.phase c.val).isSent = true) (s : x.spent < g.burst.val) (w w' coins) :
    let reply call e v x := (det (serve g shape (fun _ => pure (some [])) call e v x j)).map (·.1)
    reply (.Finalize c y t) ⟨false, coins, w, w'⟩ l x = some (no .Store) ∧
    reply (.Finalize c y t) ⟨true, coins, ⟨false, true⟩, w'⟩ ⟨0, [], [], true, false⟩ x = some (no .Store 1) ∧
    reply (.Blind c nil (.new _) t) ⟨true, false, w, w'⟩ ⟨0, [], [1], true, false⟩ { loaded := true } = some (no .Blind) := by
  have : nil.length = 0 := rfl
  refine ⟨by simp [serve, det_pure', Comp.pure_def, no], by simp [serve, hx, s.not_ge, det_pure', Comp.pure_def, no], ?_⟩
  simp [serve, Fits, shape, this, (Nat.zero_le _).trans_lt s |>.ne', Holder.simJob, Holder.Phase.isSent, det_map, det_pure', Comp.pure_def, no]

/-! ### Weakened clients lose the game -/

/-- A program against the clients `P`, whose counts and jobs are read from the ideal part of the state. -/
noncomputable def meets (P : Plain (W g × X)) : M₀.Adv Wire Wire.Ans α → W g × X → Option (α × W g × X)
  | .pure a, s => some (a, s)
  | .query (.inr (.step n i)) k, s => meets P (k (P.move (.step n i) s).1) (P.move (.step n i) s).2
  | .query (.inr (.peek n)) k, s => meets P (k (s.1.1 n).peek) s
  | _, _ => none

theorem meets_bind (P : Plain (W g × X)) (c : M₀.Adv Wire Wire.Ans α) (f : α → M₀.Adv Wire Wire.Ans β) (s) :
    meets P (c >>= f) s = (meets P c s).bind fun o => meets P (f o.1) o.2 := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => rcases q with (e | e) | _ | _ | _ | _; exacts [e.elim, e.elim, ih .., rfl, rfl, ih ..]
  | sample => rfl

/-- Calls under the name of client 0, and the last answer. -/
noncomputable def probing : List In → Shown → M₀.Adv Turned Turned.Ans Shown
  | [], y => pure y
  | i :: is, _ => call (RG := Turned.Ans) (.wire (.step 0 i)) >>= fun a => probing is (a.getD unmade)

theorem here_goes (bit : Bool) (p budget i) (o : Here i) : turned (M := M₀) g bit (.wire (.step 0 i)) (some ⟨0, 1, 0, [0], p, budget⟩) =
    (some ·, some ⟨0, 1, 0, [0], p, budget⟩) <$> call (RG := Wire.Ans) (.step bit.toNat i) := by
  cases i <;> simp only [Here] at o
  · subst o; cases bit <;> simp [turned, Window.has]; rfl
  · obtain ⟨rfl, o⟩ := o
    rename_i c e
    have : ∀ j ∈ jobs c, j = 0 := by cases c <;> simp_all [jobs, jobNo]
    cases bit <;> simp [turned, Window.has] <;> first | exact fun x m n => (n (this x m)).elim | (rw [if_pos this]; rfl)

theorem meets_probing (P : Plain (W g × X)) (bit : Bool) (p budget) (is) (o : ∀ i ∈ is, Here i) (y s) :
    (meets P (wrap (turned g bit) (probing is y) (some ⟨0, 1, 0, [0], p, budget⟩)) s).map (·.1.1) =
      some (P.run (is.map (.step bit.toNat)) (y, s)).1 := by
  induction is generalizing y s with
  | nil => rfl
  | cons i is ih =>
    simp only [probing, wrap_bind, Model.wrap_call, here_goes bit p budget i (o i (by simp)), bind_map_left]
    exact ih (fun i m => o i (by simp [m])) _ _

theorem run_append (P : Plain X) (a c x) : P.run (a ++ c) x = P.run c (P.run a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons m a ih => exact ih _

/-- The state in which the window opens. -/
def Attack.before (a : Attack) (P : Plain X) : X := (P.run (Attack.moves { a with probe := [] } 0) (unmade, P.init)).2

/-- The last answer when object 0 and job 0 of clients 0 and 1 are hidden after the history. -/
noncomputable def Attack.hidden (a : Attack) (P : Plain (W g × X)) (bit : Bool) : Option Shown :=
  (meets P (wrap (turned g bit) (call (RG := Turned.Ans) (.hide 0 1 0 [0]) >>= fun ok => if ok then probing a.probe unmade else pure unmade)
    none) (a.before P)).map (·.1.1)

section
variable {P : Plain (W g × X)} (a : Attack) (i is) (e : a.probe = i :: is) (p : ∀ i ∈ a.probe, Here i)
  (l : Level g 0 [0] ((a.before P).1.1 0).peek ((a.before P).1.1 1).peek)
include e p l

/-- If the game admits the exchange, the probe reaches the client that the bit names. -/
theorem Attack.hidden_eq (bit : Bool) : a.hidden P bit = some (P.last (a.moves bit.toNat)) := by
  simp only [hidden, wrap_bind, Model.wrap_call, turned, bind_assoc, pure_bind]
  erw [meets_bind, Option.bind_some, meets_bind, Option.bind_some]
  have c : (0 ≠ 1 ∧ Level g 0 [0] ((a.before P).1.1 0).peek ((a.before P).1.1 1).peek) = True := eq_true ⟨by simp, l⟩
  simp only [c, if_true]
  refine (meets_probing P bit _ _ _ p _ _).trans ?_
  simp only [Plain.last, moves, before, ← List.append_assoc, run_append, List.map_nil, List.append_nil, e, List.map_cons, Plain.run]

theorem Attack.tells (ne : P.last (a.moves 0) ≠ P.last (a.moves 1)) : a.hidden P false ≠ a.hidden P true := by
  rw [a.hidden_eq i is e p l, a.hidden_eq i is e p l]
  exact fun c => ne (Option.some.inj c)
end

private theorem one_val {α} (x : α) : (one x).val = [x] := alloc.vec.Vec.from_val ..
private theorem two_val {α} (x y : α) : (two x y).val = [x, y] := alloc.vec.Vec.from_val ..
private theorem b_one (x : U8) : b (one x) = [x.bv] := by simp [b, Impl.bytesV, one_val]

attribute [local simp] Attack.moves Attack.before Plain.last Plain.run varied base_tell base_publish base_open base_close base_clock
  base_collect base_valid base_load base_blind base_answer base_unknown at' more recount ok no done unmade Stage.close
  Holder.Phase.isSent one_val two_val b_one update_apply honest Except.map Aside Here jobNo weight

/-- The eight variants in `unrealised` lose the exchange game. The last loses it to a server that only withholds responses. -/
theorem exchange_lost :
    (let a := after (failing 9 9#u64) asks; a.hidden (countShown (cfg 3#u64)) false ≠ a.hidden (countShown (cfg 3#u64)) true) ∧
    (let a := after (failing 9 9#u64) [.open 0]; a.hidden (echoing (cfg 3#u64)) false ≠ a.hidden (echoing (cfg 3#u64)) true) ∧
    (let a := after [.open 9, valid 9, .close 9] [.open 0, load 0]; a.hidden (pinsKept (cfg 3#u64)) false ≠ a.hidden (pinsKept (cfg 3#u64)) true) ∧
    (let a := after (failing 9 9#u64) [.open 0, valid 0]; a.hidden (fallingBack (cfg 3#u64)) false ≠ a.hidden (fallingBack (cfg 3#u64)) true) ∧
    (let a := after [] (asks ++ [answer 0 0#u64 0#u8]) 8#u8; a.hidden (namingCheck (cfg 3#u64)) false ≠ a.hidden (namingCheck (cfg 3#u64)) true) ∧
    (let a := after [] [.open 0, load 0, blind 0 0#u64] 8#u8; a.hidden (shortUnproved (cfg 3#u64)) false ≠ a.hidden (shortUnproved (cfg 3#u64)) true) ∧
    (let a := after held [.open 0]; a.hidden (lockHeld (cfg 3#u64)) false ≠ a.hidden (lockHeld (cfg 3#u64)) true) ∧
    (let a := after heldTwice asks; a.hidden (countingAtBlind (cfg 2#u64)) false ≠ a.hidden (countingAtBlind (cfg 2#u64)) true) := by
  refine ⟨Attack.tells _ _ _ rfl (by simp) ?_ (by simp [countShown]),
    Attack.tells _ _ _ rfl (by simp) ?_ (by simp [echoing]),
    Attack.tells _ _ _ rfl (by simp) ?_ (by simp [pinsKept]),
    Attack.tells _ _ _ rfl (by simp) ?_ (by simp [fallingBack]),
    Attack.tells _ _ _ rfl (by simp) ?_ (by simp [namingCheck]),
    Attack.tells _ _ _ rfl (by simp) ?_ (by simp [shortUnproved]),
    Attack.tells _ _ _ rfl (by simp) ?_ (by simp [lockHeld]),
    Attack.tells _ _ _ rfl (by simp) ?_ (by simp [countingAtBlind])⟩ <;>
    simp [Level, Ideal.peek, countShown, echoing, pinsKept, fallingBack, namingCheck, shortUnproved, lockHeld, countingAtBlind] <;>
    intro c <;> by_cases e : c = 9 <;> by_cases e' : c = 8 <;> simp [e, e']

/-- At a limit above the burst, the game admits the exchange after each of these histories, the probe reaches `honest`, and
its last answer is the same in both worlds. -/
theorem exchange_kept : ∀ x ∈ attacks, x.2 ≠ 1#u64 → ∀ bit,
    x.1.hidden (honest (cfg x.2)) bit = some ((honest (cfg x.2)).last (x.1.moves 0)) := fun x m n bit => by
  have l : Level (cfg x.2) 0 [0] ((x.1.before (honest (cfg x.2))).1.1 0).peek ((x.1.before (honest (cfg x.2))).1.1 1).peek ∧
      (∃ i is, x.1.probe = i :: is) ∧ ∀ i ∈ x.1.probe, Here i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact (n rfl).elim
      | (refine ⟨?_, ⟨_, _, rfl⟩, by simp⟩; simp [Level, Ideal.peek] <;> intro c <;> by_cases e : c = 9 <;> by_cases e' : c = 8 <;> simp [e, e'])
  obtain ⟨l, ⟨i, is, e⟩, p⟩ := l
  rw [x.1.hidden_eq i is e p l]
  cases bit
  exacts [rfl, congrArg some (controls x m).symm]

/-! ### Why the game refuses further checks -/

/-- `Limits::default()`. -/
abbrev usual : Config := ⟨3#u8, 8#u64, 2#u64, 86400#u64, false⟩

/-- Object 0 runs at client `n`; one of its responses passes and one fails. Then seven responses to client 0 fail under its name. -/
abbrev marking (n : ℕ) : List Move :=
  [.ask (.publish refs), .tell n 0#u64 (text 5#u8), .tell n 1#u64 (text 5#u8),
    .tell 0 2#u64 (text 5#u8), .tell 0 3#u64 (text 5#u8), .tell 0 4#u64 (text 5#u8), .tell 0 5#u64 (text 5#u8), .tell 0 6#u64 (text 5#u8), .tell 0 7#u64 (text 5#u8), .tell 0 8#u64 (text 5#u8), .tell 0 9#u64 (text 5#u8)] ++
  [In.open 0, valid 0, blind 0 0#u64, answer 0 0#u64 1#u8, blind 0 1#u64, answer 0 1#u64 0#u8].map (.step n) ++
  (failing 2 2#u64 ++ failing 3 3#u64 ++ failing 4 4#u64 ++ failing 5 5#u64 ++ failing 6 6#u64 ++ failing 7 7#u64 ++ failing 8 8#u64 ++
    [In.open 9, valid 9, blind 9 9#u64]).map (.step 0)

private theorem not_sent : Holder.Phase.isSent (.over : Holder.Phase Unit) = false ∧ Holder.Phase.isSent (.fresh : Holder.Phase Unit) = false :=
  ⟨rfl, rfl⟩

/-- Eight wrong responses in a day tell which client ran an object with an accepted job. -/
theorem marked : (honest usual).last (marking 0) = no .Limit ∧ (honest usual).last (marking 1) = ok [[1, 1]] := by
  constructor <;> simp [-Holder.Phase.isSent, not_sent, apply_ite Holder.Phase.isSent]

/-- Client 0 acts under its name before and after object 0 runs at client `n`. -/
abbrev around (before hidden later : List In) (n : ℕ) : List Move :=
  [.ask (.publish refs), .tell n 0#u64 (text 5#u8), .tell 0 2#u64 (text 5#u8), .tell 0 3#u64 (text 5#u8), .tell 0 4#u64 (text 5#u8)] ++
    before.map (.step 0) ++ hidden.map (.step n) ++ later.map (.step 0)
abbrev again : List In := [.open 4, valid 4, blind 4 4#u64]

private theorem base_none (d : ℕ → Ideal g) (z s n c) (h : (d n).job c.val = .fresh) :
    base g (.step n (.collect c)) (d, z, s) = (unmade, d, z, s) := by simp only [base, Ideal.world, h]; rfl

private theorem base_got (d : ℕ → Ideal g) (z s n c) (h : (d n).job c.val = .got [1#8] [] ()) (i : (d n).inputs c.val = some [[5#8]]) :
    (base g (.step n (.collect c)) (d, z, s)).1 = ok [[1, 5]] := by simp only [base, Ideal.world, h, i]; rfl

/-- The margins are exact: a count of limit − burst, or one more failure of named objects than the budget, shows the client; so does
an output that is collected by name. -/
theorem margins :
    (∀ x ∈ [(around (failing 2 2#u64) (asks ++ [answer 0 0#u64 0#u8]) again, 2#u64),
        (around [] (asks ++ [answer 0 0#u64 0#u8]) (failing 2 2#u64 ++ failing 3 3#u64 ++ again), 3#u64)],
      (honest (cfg x.2)).last (x.1 0) ≠ (honest (cfg x.2)).last (x.1 1)) ∧
    (honest (cfg 3#u64)).last (around [] (asks ++ [answer 0 0#u64 1#u8]) [.collect 0#u64] 0) ≠
      (honest (cfg 3#u64)).last (around [] (asks ++ [answer 0 0#u64 1#u8]) [.collect 0#u64] 1) := by
  simp only [List.forall_mem_cons]
  exact ⟨⟨by simp, by simp, nofun⟩, by simp [-base_collect, base_none, base_got]⟩

end Sylvanite.Ind.Shipped.Weak
