import Ml87.ShortLived.Proof.ManyPlan
import Ml87.ShortLived.Proof.Ends
import Ml87.ShortLived.Proof.Defer
-- A copy of `ShortLived.Proof.ManyEndShift` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The end of the bound for many signers, part 1: each ideal key vector drawn whole

In game 0 every signer is ideal, with a key image `t` drawn when the signer is made and the key vector `t + o` at the
offset `o` of its key request. Nothing reads `t` before that request, so the key vector may be drawn whole when the signer is
made and the image be `T - o`: the two games give one win, under each fixed function in place of `H`. -/
noncomputable section
namespace ShortLived.Many.EndProof
open Common Common.KeyOnly ShortLived ShortLived.Many ShortLived.Many.Plan Classical Finset Function
open scoped ENNReal
variable {S : Signer} (g : Bytes → Out) (a : Rho × Mat) {α : Type}

/-! ## Key functions, which only a key request reads -/
def _root_.ShortLived.Many.Move.isNew {X Off : Type} : Move X Off → Bool | .new => true | _ => false
def _root_.ShortLived.Many.Slot.setKey (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) : Slot S → Slot S
  | .sim p t ss => .sim { p with key := κ } t ss
  | s => s
def _root_.ShortLived.Many.Desk.setKey (j : ℕ) (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (d : Desk S) : Desk S :=
  { d with slots := update d.slots j ((d.slots j).map (Slot.setKey κ)) }
/-- The desk with every key function forgotten. -/
def _root_.ShortLived.Many.Desk.forget (d : Desk S) : Desk S := { d with slots := fun i => (d.slots i).map (Slot.setKey fun _ => (0, 0)) }
theorem _root_.ShortLived.Many.Slot.setKey_setKey (κ κ' : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (s : Slot S) :
    (s.setKey κ).setKey κ' = s.setKey κ' := by cases s <;> rfl
theorem forget_setKey (j : ℕ) (κ) (d : Desk S) : (d.setKey j κ).forget = d.forget := by
  simp only [Desk.forget, Desk.setKey]
  congr 1; funext i
  by_cases h : i = j
  · subst h; rw [update_self]; cases d.slots i <;> simp [Slot.setKey_setKey]
  · rw [update_of_ne h]

variable (U : ℕ) (make : ℕ → Prg (Slot S × Vec 7 ℤ))
theorem simStep_setKey (p : Fixed) (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (m : ShortLived.Move S.X S.Off) (st : Sim)
    (h : ∀ r o, m = .key r o → st.t ≠ none) : simStep S a { p with key := κ } m st = simStep S a p m st := by
  cases m with
  | hash x => rfl
  | key r o =>
    rcases e : st.t with _ | T
    · exact absurd e (h r o rfl)
    · simp only [simStep, e]
  | «open» k msg r o => rfl
  | answer k => rfl
@[simp] theorem setKey_table (j : ℕ) (κ) (d : Desk S) : (d.setKey j κ).table = d.table := rfl
@[simp] theorem setKey_next (j : ℕ) (κ) (d : Desk S) : (d.setKey j κ).next = d.next := rfl
@[simp] theorem setKey_shifts (j : ℕ) (κ) (d : Desk S) : (d.setKey j κ).shifts = d.shifts := rfl
/-- A step reads no key function but a key request at a slot whose key is not fixed, and the key function of slot `j`
moves with it. -/
theorem host_setKey (j : ℕ) (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (x : Move S.X S.Off) (d : Desk S) (p : Fixed) (t)
    (ss : ℕ → Option Session) (hj : d.slots j = some (.sim p t ss)) (hn : j < d.next)
    (hx : ∀ r o, x = .signer j (.key r o) → t ≠ none) :
    simHost S U a make x (d.setKey j κ) = (fun r => (r.1, r.2.setKey j κ)) <$> simHost S U a make x d := by
  have dj : (d.setKey j κ).slots j = some (.sim { p with key := κ } t ss) := by
    simp only [Desk.setKey, update_self, hj, Option.map_some]; rfl
  cases x with
  | hash y =>
    show (·, d.setKey j κ) <$> look d.table y = _
    rw [simHost, Functor.map_map]
  | new =>
    by_cases h : d.next < U
    · have h' : (d.setKey j κ).next < U := h
      rw [simHost, simHost, if_pos h', if_pos h]
      simp only [_root_.map_bind, map_pure, setKey_next, setKey_table, setKey_shifts]
      refine congrArg _ (funext fun m => ?_)
      have ne : d.next ≠ j := (Nat.ne_of_lt hn).symm
      congr 2
      simp only [Desk.setKey]
      congr 1
      rw [update_of_ne (Ne.symm ne), update_comm ne]
    · have h' : ¬ (d.setKey j κ).next < U := h
      rw [simHost, simHost, if_neg h', if_neg h]
      simp only [map_pure]
  | signer i m =>
    by_cases hi : i = j
    · subst hi
      simp only [simHost, dj, hj, Functor.map_map, setKey_next, setKey_table, setKey_shifts]
      rw [simStep_setKey a p κ m ⟨d.table, t, ss⟩ fun r o e => hx r o (by rw [e])]
      refine congrArg (· <$> _) (funext fun r => ?_)
      simp only [Desk.setKey, update_self, update_idem, Option.map_some]; rfl
    · have di : (d.setKey j κ).slots i = d.slots i := by simp only [Desk.setKey, update_of_ne hi]
      simp only [simHost, di, setKey_next, setKey_table, setKey_shifts]
      rcases d.slots i with _ | sl
      · simp only [Functor.map_map]
      · cases sl with
        | real st =>
          simp only [Functor.map_map]
          refine congrArg (· <$> _) (funext fun r => ?_)
          simp only [Desk.setKey]; congr 1
          rw [update_of_ne (Ne.symm hi), update_comm hi]
        | sim q u vs =>
          simp only [Functor.map_map]
          refine congrArg (· <$> _) (funext fun r => ?_)
          simp only [Desk.setKey]; congr 1
          rw [update_of_ne (Ne.symm hi), update_comm hi]

/-! ## What a step keeps -/
theorem leaves_fixed {Z : Type} {V : Z → Type} (g' : (z : Z) → V z) {P : α → Prop} (p : Prog Z V α) (h : Leaves P p) :
    ∀ r ∈ (fixed g' p).support, P r := by
  induction p with
  | ret b => intro r hr; rw [fixed, PMF.mem_support_pure_iff] at hr; subst hr; exact h
  | draw l f ih =>
    intro r hr; rw [fixed, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b (h b) r hb
  | ask x f ih => intro r hr; exact ih _ (h _) r hr
/-- A step of the simulated signer keeps its key, unless it fixes a key that was open. -/
theorem simStep_t (p : Fixed) (m : ShortLived.Move S.X S.Off) (st : Sim) (h : ∀ r o, m = .key r o → st.t ≠ none) :
    Leaves (fun r => r.2.t = st.t) (simStep S a p m st) := by
  cases m with
  | hash x => exact Steps.leaves_map _ fun _ => rfl
  | key r o =>
    rcases e : st.t with _ | T
    · exact absurd e (h r o rfl)
    · simp only [simStep, e]; exact e
  | «open» k msg r o =>
    simp only [simStep]
    split
    · split_ifs
      · exact Steps.leaves_seq' _ fun _ => rfl
      · rfl
    · rfl
  | answer k =>
    simp only [simStep]
    split
    · split_ifs <;> rfl
    · rfl
/-- A step keeps slot `j` with its fixed values and key, unless it fixes an open key, and never lowers the next number. -/
theorem host_slot (j : ℕ) (x : Move S.X S.Off) (d : Desk S) (p : Fixed) (t) (ss : ℕ → Option Session)
    (hj : d.slots j = some (.sim p t ss)) (hn : j < d.next) (hx : ∀ r o, x = .signer j (.key r o) → t ≠ none) :
    Leaves (fun r => d.next ≤ r.2.next ∧ ∃ ss', r.2.slots j = some (.sim p t ss')) (simHost S U a make x d) := by
  cases x with
  | hash y => exact Steps.leaves_map _ fun _ => ⟨le_rfl, ss, hj⟩
  | new =>
    rw [simHost]
    split_ifs with h
    · refine Steps.leaves_seq' _ fun m => ⟨Nat.le_succ _, ss, ?_⟩
      show update d.slots d.next (some m.1) j = _
      rw [update_of_ne (Nat.ne_of_lt hn), hj]
    · exact ⟨le_rfl, ss, hj⟩
  | signer i m =>
    by_cases hi : i = j
    · subst hi
      simp only [simHost, hj]
      refine Steps.leaves_seq (simStep_t a p m _ fun r o e => hx r o (by rw [e])) fun r hr => ?_
      refine ⟨le_rfl, r.2.sessions, ?_⟩
      show update d.slots i (some (.sim p r.2.t r.2.sessions)) i = _
      rw [update_self, hr]
    · simp only [simHost]
      rcases e : d.slots i with _ | sl
      · exact Steps.leaves_map _ fun _ => ⟨le_rfl, ss, hj⟩
      · cases sl with
        | real st =>
          refine Steps.leaves_map _ fun r => ⟨le_rfl, ss, ?_⟩
          show update d.slots i _ j = _
          rw [update_of_ne (Ne.symm hi), hj]
        | sim q u vs =>
          refine Steps.leaves_map _ fun r => ⟨le_rfl, ss, ?_⟩
          show update d.slots i _ j = _
          rw [update_of_ne (Ne.symm hi), hj]
/-- A key request at an open slot fixes its key by the slot's key function. -/
theorem host_key (j : ℕ) (r : ZMod 512) (o : Vec 8 Fq) (d : Desk S) (p : Fixed) (ss : ℕ → Option Session)
    (hj : d.slots j = some (.sim p none ss)) :
    simHost S U a make (.signer j (.key r o)) d =
      pure (some (p.key o).1, { d with slots := update d.slots j (some (.sim p (some (p.key o)) ss)) }) := by
  simp only [simHost, hj, simStep]; rfl

/-! ## The run under a fixed function, with the key functions forgotten -/
/-- The run of a program under `g`, with each key function forgotten at the end. -/
def R (A : Prog (Move S.X S.Off) Move.Reply α) (d : Desk S) : PMF (α × Desk S) :=
  (fixed (V := fun _ => Out) g (A.serve (simHost S U a make) d)).map fun r => (r.1, r.2.forget)
theorem R_ret (x : α) (d : Desk S) : R g a U make (.ret x) d = .pure (x, d.forget) := by
  simp only [R, Prog.serve, fixed, PMF.pure_map]
theorem R_draw {β : Type} (l : PMF β) (k : β → Prog (Move S.X S.Off) Move.Reply α) (d : Desk S) :
    R g a U make (.draw l k) d = l.bind fun b => R g a U make (k b) d := by
  simp only [R, Prog.serve, fixed]
  rw [PMF.map_bind]
theorem R_ask (x : Move S.X S.Off) (k : x.Reply → Prog (Move S.X S.Off) Move.Reply α) (d : Desk S) :
    R g a U make (.ask x k) d =
      (fixed (V := fun _ => Out) g (simHost S U a make x d)).bind fun r => R g a U make (k r.1) r.2 := by
  simp only [R]
  rw [Prog.serve, ← bind_eq, fixed_bind, PMF.map_bind]
/-- Once slot `j`'s key is fixed, no step reads its key function. -/
theorem R_shut (j : ℕ) (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (A : Prog (Move S.X S.Off) Move.Reply α) :
    ∀ (d : Desk S) (p : Fixed) (T) (ss : ℕ → Option Session), d.slots j = some (.sim p (some T) ss) → j < d.next →
      R g a U make A (d.setKey j κ) = R g a U make A d := by
  induction A with
  | ret x => intro d p T ss _ _; rw [R_ret, R_ret, forget_setKey]
  | draw l k ih => intro d p T ss hj hn; rw [R_draw, R_draw]; exact congrArg _ (funext fun b => ih b d p T ss hj hn)
  | ask x k ih =>
    intro d p T ss hj hn
    rw [R_ask, R_ask, host_setKey a U make j κ x d p (some T) ss hj hn fun _ _ _ => Option.some_ne_none T, fixed_map,
      PMF.bind_map]
    refine Common.bind_congr_support _ fun r hr => ?_
    obtain ⟨hnext, ss', hs⟩ := leaves_fixed g _ (host_slot a U make j x d p (some T) ss hj hn
      fun _ _ _ => Option.some_ne_none T) r hr
    exact ih r.1 r.2 p T ss' hs (lt_of_lt_of_le hn hnext)

theorem unif_add (o : Vec 8 Fq) {β : Type} (F : Vec 8 Fq → PMF β) :
    (unif (Vec 8 Fq)).bind (fun t => F (t + o)) = (unif (Vec 8 Fq)).bind F := by
  have u := Ladder.unif_shift (T := Vec 8 Fq) (-o)
  rw [PMF.monad_map_eq_map] at u
  conv_rhs => rw [← u, PMF.bind_map]
  simp only [Function.comp_def, sub_neg_eq_add]
/-- Slot `j` with its key fixed at `T`. -/
def fixAt (d : Desk S) (j : ℕ) (p : Fixed) (T : Vec 8 Fq × Vec 8 Fq) (ss : ℕ → Option Session) : Desk S :=
  { d with slots := update d.slots j (some (.sim p (some T) ss)) }
theorem fixAt_setKey (d : Desk S) (j : ℕ) (p : Fixed) (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (T) (ss : ℕ → Option Session) :
    fixAt (d.setKey j κ) j { p with key := κ } T ss = (fixAt d j p T ss).setKey j κ := by
  simp only [fixAt, Desk.setKey, update_idem, update_self, Option.map_some]; rfl
theorem R_key (j : ℕ) (r : ZMod 512) (o : Vec 8 Fq) (k : Option (Vec 8 Fq) → Prog (Move S.X S.Off) Move.Reply α) (d : Desk S)
    (p : Fixed) (ss : ℕ → Option Session) (hj : d.slots j = some (.sim p none ss)) (hn : j < d.next)
    (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) :
    R g a U make (.ask (.signer j (.key r o)) k) (d.setKey j κ) = R g a U make (k (some (κ o).1)) (fixAt d j p (κ o) ss) := by
  have dj : (d.setKey j κ).slots j = some (.sim { p with key := κ } none ss) := by
    simp only [Desk.setKey, update_self, hj, Option.map_some]; rfl
  rw [R_ask, host_key a U make j r o _ _ ss dj, fixed_pure, PMF.pure_bind]
  show R g a U make (k (some (κ o).1)) (fixAt (d.setKey j κ) j { p with key := κ } (κ o) ss) = _
  rw [fixAt_setKey]
  exact R_shut g a U make j κ _ _ p (κ o) ss (by simp [fixAt]) hn
/-- **The key vector drawn whole.** At an open slot, the key image `t` with key vector `t + o` gives the run of the key vector
`t` with image `t - o`, for `t` uniform. -/
theorem R_shift (j : ℕ) (A : Prog (Move S.X S.Off) Move.Reply α) :
    ∀ (d : Desk S) (p : Fixed) (ss : ℕ → Option Session), d.slots j = some (.sim p none ss) → j < d.next →
      (unif (Vec 8 Fq)).bind (fun t => R g a U make A (d.setKey j fun o => (t + o, t))) =
        (unif (Vec 8 Fq)).bind (fun t => R g a U make A (d.setKey j fun o => (t, t - o))) := by
  induction A with
  | ret x => intro d p ss _ _; simp only [R_ret, forget_setKey]
  | draw l k ih =>
    intro d p ss hj hn
    simp only [R_draw]
    rw [PMF.bind_comm (unif (Vec 8 Fq)) l, PMF.bind_comm (unif (Vec 8 Fq)) l]
    exact congrArg _ (funext fun b => ih b d p ss hj hn)
  | ask x k ih =>
    intro d p ss hj hn
    by_cases hx : ∃ r o, x = .signer j (.key r o)
    · obtain ⟨r, o, rfl⟩ := hx
      simp only [R_key g a U make j r o k d p ss hj hn]
      have := unif_add o (fun t => R g a U make (k (some t)) (fixAt d j p (t, t - o) ss))
      simp only [add_sub_cancel_right] at this
      exact this
    · have hx' : ∀ r o, x = .signer j (.key r o) → (none : Option (Vec 8 Fq × Vec 8 Fq)) ≠ none :=
        fun r o e => absurd ⟨r, o, e⟩ hx
      have step : ∀ κ, R g a U make (.ask x k) (d.setKey j κ) =
          (fixed (V := fun _ => Out) g (simHost S U a make x d)).bind fun r => R g a U make (k r.1) (r.2.setKey j κ) := by
        intro κ
        rw [R_ask, host_setKey a U make j κ x d p none ss hj hn hx', fixed_map, PMF.bind_map]; rfl
      simp only [step]
      rw [PMF.bind_comm (unif (Vec 8 Fq)), PMF.bind_comm (unif (Vec 8 Fq))]
      refine Common.bind_congr_support _ fun r hr => ?_
      obtain ⟨hnext, ss', hs⟩ := leaves_fixed g _ (host_slot a U make j x d p none ss hj hn hx') r hr
      exact ih r.1 r.2 p ss' hs (lt_of_lt_of_le hn hnext)

/-! ## One slot at a time -/
/-- A step raises the next number by one at most, and only a request for a new signer raises it. -/
theorem host_next (x : Move S.X S.Off) (d : Desk S) :
    Leaves (fun r => d.next ≤ r.2.next ∧ r.2.next ≤ d.next + 1 ∧ (x.isNew = false → r.2.next = d.next))
      (simHost S U a make x d) := by
  cases x with
  | hash y => exact Steps.leaves_map _ fun _ => ⟨le_rfl, Nat.le_succ _, fun _ => rfl⟩
  | new =>
    rw [simHost]
    split_ifs
    · exact Steps.leaves_seq' _ fun _ => ⟨Nat.le_succ _, le_rfl, fun h => absurd h (by simp [Move.isNew])⟩
    · exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl⟩
  | signer i m =>
    simp only [simHost]
    rcases d.slots i with _ | sl
    · exact Steps.leaves_map _ fun _ => ⟨le_rfl, Nat.le_succ _, fun _ => rfl⟩
    · cases sl with
      | real st => exact Steps.leaves_map _ fun _ => ⟨le_rfl, Nat.le_succ _, fun _ => rfl⟩
      | sim q u vs => exact Steps.leaves_map _ fun _ => ⟨le_rfl, Nat.le_succ _, fun _ => rfl⟩

/-- The two hosts agree on every request but a new signer's. -/
theorem host_congr (make' : ℕ → Prg (Slot S × Vec 7 ℤ)) (x : Move S.X S.Off) (hx : x.isNew = false) (d : Desk S) :
    simHost S U a make x d = simHost S U a make' x d := by
  cases x with
  | hash y => rfl
  | new => exact absurd hx (by simp [Move.isNew])
  | signer i m => rfl
/-- Makers that agree from `n` on give one run from a desk whose next number is at least `n`. -/
theorem R_congr (make' : ℕ → Prg (Slot S × Vec 7 ℤ)) (n : ℕ) (e : ∀ i, n ≤ i → make i = make' i)
    (A : Prog (Move S.X S.Off) Move.Reply α) : ∀ d : Desk S, n ≤ d.next → R g a U make A d = R g a U make' A d := by
  induction A with
  | ret x => intro d _; rfl
  | draw l k ih => intro d hd; rw [R_draw, R_draw]; exact congrArg _ (funext fun b => ih b d hd)
  | ask x k ih =>
    intro d hd
    have hs : simHost S U a make x d = simHost S U a make' x d := by
      cases x with
      | new => rw [simHost, simHost, e _ hd]
      | hash y => rfl
      | signer i m => rfl
    rw [R_ask, R_ask, hs]
    refine Common.bind_congr_support _ fun r hr => ih r.1 r.2 ?_
    exact hd.trans (leaves_fixed g _ (host_next a U make' x d) r hr).1
theorem idealSlot_key (W : Widths) (κ κ' : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (sh : Vec 7 ℤ) :
    idealSlot S W κ sh = (fun m => (m.1.setKey κ, m.2)) <$> idealSlot S W κ' sh := by
  simp only [idealSlot, _root_.map_bind, map_pure]; rfl
theorem idealSlot_open (W : Widths) (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (sh : Vec 7 ℤ) :
    Leaves (fun m => ∃ p, m.1 = .sim p none fun _ => none) (idealSlot S W κ sh) := by
  simp only [idealSlot]
  exact Steps.leaves_seq' _ fun _ => Steps.leaves_seq' _ fun _ => Steps.leaves_seq' _ fun _ => ⟨_, rfl⟩

/-- The desk after signer `n` is made as `m`. -/
def made (d : Desk S) (m : Slot S × Vec 7 ℤ) : Desk S :=
  ⟨d.table, update d.slots d.next (some m.1), update d.shifts d.next m.2, d.next + 1⟩
theorem made_setKey (d : Desk S) (m : Slot S × Vec 7 ℤ) (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) :
    made d (m.1.setKey κ, m.2) = (made d m).setKey d.next κ := by
  simp only [made, Desk.setKey, update_idem, update_self, Option.map_some]
theorem host_new (d : Desk S) (h : d.next < U) :
    simHost S U a make .new d = make d.next >>= fun m => pure (some d.next, made d m) := by
  rw [simHost, if_pos h]; rfl
/-- **One slot's key drawn whole.** Two makers that differ only at `j`, where one draws the key image `t` with key vector
`t + o` and the other the key vector `t` with image `t - o`, give one run until and after signer `j` is made. -/
theorem R_swap (make' : ℕ → Prg (Slot S × Vec 7 ℤ)) (j : ℕ) (base : Prg (Slot S × Vec 7 ℤ))
    (hbase : Leaves (fun m => ∃ p, m.1 = .sim p none fun _ => none) base)
    (e1 : make j = sample (unif (Vec 8 Fq)) >>= fun t => (fun m => (m.1.setKey fun o => (t + o, t), m.2)) <$> base)
    (e2 : make' j = sample (unif (Vec 8 Fq)) >>= fun t => (fun m => (m.1.setKey fun o => (t, t - o), m.2)) <$> base)
    (e : ∀ i, i ≠ j → make i = make' i) (A : Prog (Move S.X S.Off) Move.Reply α) :
    ∀ d : Desk S, d.next ≤ j → R g a U make A d = R g a U make' A d := by
  induction A with
  | ret x => intro d _; rfl
  | draw l k ih => intro d hd; rw [R_draw, R_draw]; exact congrArg _ (funext fun b => ih b d hd)
  | ask x k ih =>
    intro d hd
    by_cases hnew : x.isNew = false
    · rw [R_ask, R_ask, host_congr a U make make' x hnew d]
      refine Common.bind_congr_support _ fun r hr => ih r.1 r.2 ?_
      rw [(leaves_fixed g _ (host_next a U make' x d) r hr).2.2 hnew]; exact hd
    · cases x with
      | hash y => exact absurd rfl hnew
      | signer i m => exact absurd rfl hnew
      | new =>
        by_cases hU : d.next < U
        · by_cases hj : d.next = j
          · subst hj
            have after : ∀ (k' : Prog (Move S.X S.Off) Move.Reply α) (d' : Desk S), d.next + 1 ≤ d'.next →
                R g a U make k' d' = R g a U make' k' d' := fun k' d' h' =>
              R_congr g a U make make' (d.next + 1) (fun i hi => e i (by omega)) k' d' h'
            rw [R_ask, R_ask, host_new a U make d hU, host_new a U make' d hU, e1, e2]
            simp only [fixed_bind, fixed_sample, fixed_map, fixed_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
              Function.comp_def, made_setKey]
            have hA : ∀ (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (m : Slot S × Vec 7 ℤ),
                R g a U make (k (some d.next)) ((made d m).setKey d.next κ) =
                  R g a U make' (k (some d.next)) ((made d m).setKey d.next κ) := fun κ m =>
              after _ _ (by simp [made])
            simp only [hA]
            rw [PMF.bind_comm (unif (Vec 8 Fq)), PMF.bind_comm (unif (Vec 8 Fq))]
            refine Common.bind_congr_support _ fun m hm => ?_
            obtain ⟨p, hp⟩ := leaves_fixed g _ hbase m hm
            exact R_shift g a U make' d.next (k (some d.next)) (made d m) p (fun _ => none)
              (by simp [made, hp]) (by simp [made])
          · have hs : simHost S U a make .new d = simHost S U a make' .new d := by
              rw [simHost, simHost, e _ hj]
            rw [R_ask, R_ask, hs]
            refine Common.bind_congr_support _ fun r hr => ih r.1 r.2 ?_
            have := (leaves_fixed g _ (host_next a U make' .new d) r hr).2.1
            omega
        · have hs : simHost S U a make .new d = simHost S U a make' .new d := by
            rw [simHost, simHost, if_neg hU, if_neg hU]
          rw [R_ask, R_ask, hs]
          have h0 : simHost S U a make' .new d = pure (none, d) := by rw [simHost, if_neg hU]
          rw [h0, fixed_pure, PMF.pure_bind, PMF.pure_bind]
          exact ih _ d hd

/-! ## All slots -/
variable (W : Widths)
/-- Each ideal signer's key vector drawn whole when it is made. -/
def plainMake (U : ℕ) (i : ℕ) : Prg (Slot S × Vec 7 ℤ) :=
  if i < U then do let T ← sample (unif (Vec 8 Fq)); idealSlot S W (fun o => (T, T - o)) 0 else realSlot S
/-- The first `j` signers as in `plainMake`, the others as in game 0. -/
def mixMake (U j : ℕ) (i : ℕ) : Prg (Slot S × Vec 7 ℤ) := if i < j then plainMake W U i else makeAt S W 0 i
theorem R_mix (U : ℕ) (A : Prog (Move S.X S.Off) Move.Reply α) :
    ∀ j, j ≤ U → R g a U (makeAt S W 0) A .empty = R g a U (mixMake W U j) A .empty := by
  intro j
  induction j with
  | zero => intro _; exact congrArg (fun m => R g a U m A .empty) (funext fun i => by simp [mixMake])
  | succ j ih =>
    intro hj
    rw [ih (Nat.le_of_succ_le hj)]
    refine R_swap g a U (mixMake W U j) (mixMake W U (j + 1)) j (idealSlot S W (fun _ => (0, 0)) 0)
      (idealSlot_open W _ 0) ?_ ?_ ?_ A .empty (Nat.zero_le _)
    · simp only [mixMake, lt_irrefl, if_false, makeAt, Nat.not_lt_zero]
      exact congrArg _ (funext fun t => idealSlot_key W _ _ 0)
    · simp only [mixMake, Nat.lt_succ_self, if_true, plainMake, if_pos (Nat.lt_of_succ_le hj)]
      exact congrArg _ (funext fun t => idealSlot_key W _ _ 0)
    · intro i hi
      simp only [mixMake]
      by_cases h : i < j
      · rw [if_pos h, if_pos (Nat.lt_succ_of_lt h)]
      · rw [if_neg h, if_neg (by omega)]
/-- Makers that agree below `U` give one host, since no signer is made from `U` on. -/
theorem host_below {make make' : ℕ → Prg (Slot S × Vec 7 ℤ)} (U : ℕ) (e : ∀ i, i < U → make i = make' i) :
    simHost S U a make = simHost S U a make' := by
  funext x d
  cases x with
  | hash y => rfl
  | signer i m => rfl
  | new =>
    rw [simHost, simHost]
    split_ifs with h
    · rw [e _ h]
    · rfl
theorem mix_all (U : ℕ) : simHost S U a (mixMake W U U) = simHost S U a (plainMake W U) :=
  host_below a U fun i h => by simp only [mixMake, if_pos h]

theorem Slot.key_setKey (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (s : Slot S) : (s.setKey κ).key = s.key := by cases s <;> rfl
theorem Slot.sessions_setKey (κ : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (s : Slot S) : (s.setKey κ).sessions = s.sessions := by
  cases s <;> rfl
/-- The win reads no key function. -/
theorem winsOn_forget (r : (ℕ × Bytes × List Sig) × Desk S) : winsOn S a (r.1, r.2.forget) = winsOn S a r := by
  simp only [winsOn, Desk.forget]
  congr 2
  · funext j; cases r.2.slots j <;> simp [Slot.key_setKey]
  · funext j k; cases r.2.slots j <;> simp [Slot.sessions_setKey]
/-- **Game 0 with each ideal key vector drawn whole**, for any last test that reads no key function. -/
theorem played_plain (U : ℕ) (𝒜 : Adversary S) (fin : Rho × Mat → (ℕ × Bytes × List Sig) × Desk S → Prg Prop)
    (hfin : ∀ a r, fin a (r.1, r.2.forget) = fin a r) :
    Pr (sample (unif (Rho × Mat)) >>= fun a => played S U 𝒜 a (makeAt S W 0) >>= fin a) =
      Pr (sample (unif (Rho × Mat)) >>= fun a => played S U 𝒜 a (plainMake W U) >>= fin a) := by
  have run (g : Bytes → Out) (a) (make : ℕ → Prg (Slot S × Vec 7 ℤ)) :
      fixed (V := fun _ => Out) g (played S U 𝒜 a make >>= fin a) =
        (R g a U make (𝒜 a) .empty).bind fun r => fixed (V := fun _ => Out) g (fin a r) := by
    rw [fixed_bind, R, PMF.bind_map]
    exact congrArg _ (funext fun r => by simp only [Function.comp_def, hfin])
  have e (g : Bytes → Out) : fixed (V := fun _ => Out) g
      (sample (unif (Rho × Mat)) >>= fun a => played S U 𝒜 a (makeAt S W 0) >>= fin a) = fixed (V := fun _ => Out) g
      (sample (unif (Rho × Mat)) >>= fun a => played S U 𝒜 a (plainMake W U) >>= fin a) := by
    rw [fixed_bind, fixed_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [run, run, R_mix g a W U (𝒜 a) U le_rfl]
    simp only [R, mix_all]
  exact le_antisymm (Plan.pr_le_of_fixed fun g => (congrFun (congrArg DFunLike.coe (e g)) True).le)
    (Plan.pr_le_of_fixed fun g => (congrFun (congrArg DFunLike.coe (e g)) True).ge)
end ShortLived.Many.EndProof
