import Common.Hops.Growing
/-! # Layers that meet the forms with growing counts, and controls -/
noncomputable section
namespace Common.Hop.Witness
open Classical Quantum

abbrev Cells := Prog (Empty ⊕ ℕ) (Two Nothing fun _ => Bool)
/-- Reads `n` private cells. -/
def spin : ℕ → Cells Unit | 0 => .ret () | n + 1 => .ask (.inr n) fun _ => spin n
def firstCell (_ : ℕ) (_ : Bool) : Cells Bool := .ask (.inr 0) .ret
/-- The call `true` is an oracle call and `false` is a message. The layer counts the messages, and at the end it reads as many cells as
the square of the count. -/
def tally : Layer Unit (fun _ : Bool => Bool) Bool Unit Nothing Bool where
  σ := ℕ
  Z := ℕ
  V _ := Bool
  ν _ := unif _
  first _ := pure ((), 0)
  host | true, s => (·, s) <$> firstCell s true | false, s => pure (false, s + 1)
  last a s := (fun _ => a) <$> spin (s ^ 2)
/-- The layer meets `Growing` with `N ^ 2` calls of its own and a count of at most `N` as its data. It meets `Reduction` at no count for
a message, and it does not meet `Growing` with a smaller bound on its data. -/
def TallyGrows : Prop :=
  Growing tally id (fun _ => false) tally.run id (fun N (d : ℕ) => d ≤ N) firstCell [Bool] 1 (· ^ 2) 1 ∧
  (∀ (T : Type) (data : ℕ → T) fits ans kinds k w c, ¬ Reduction tally id (fun _ => false) tally.run data fits ans kinds k w c) ∧
  ∀ ans kinds k own c, ¬ Growing tally id (fun _ => false) tally.run id (fun N (d : ℕ) => d < N) ans kinds k own c

theorem spin_calls {n b : ℕ} : Law.Calls (Sum.elim (fun _ => false) fun _ => true) (spin n) b ↔ n ≤ b := by
  induction n generalizing b with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | succ n ih =>
    exact ⟨fun h => by have := ih.1 (h.2 true); have : 1 ≤ b := h.1; simp at *; omega,
      fun h => ⟨show 1 ≤ b by omega, fun _ => ih.2 (show n ≤ b - 1 by omega)⟩⟩
theorem tally_own (N : ℕ) (p : Prog Bool (fun _ => Bool) Bool) {n s : ℕ} (h : Law.Calls (!id ·) p n) (l : s + n ≤ N) :
    (tally.wrap (· ≤ N) firstCell id ()).Own id (Sum.elim (fun _ => false) fun _ => true) p s (N ^ 2) := by
  induction p generalizing n s with
  | ret a => exact ⟨show s ≤ N by omega, Law.calls_map.2 (spin_calls.2 (Nat.pow_le_pow_left (by omega) 2))⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    cases x
    · have : 1 ≤ n := h.1
      exact ih false (h.2 false) (show s + 1 + (n - 1) ≤ N by omega)
    · exact ⟨show s ≤ N by omega, fun r => ih r (h.2 r) l⟩
abbrev bare : Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
def talk : ℕ → Tree bare Bool (fun _ => Bool) Bool | 0 => .ret true | n + 1 => .ask false fun _ => talk n
/-- Sends `n` messages. -/
def talker (n : ℕ) : Quantum.Attacker Unit Bool (fun _ => Bool) Bool := ⟨bare, fun _ => 1, fun _ => talk n⟩
theorem talk_caps (ok) : ∀ n, (talk n).Caps id ok 0 0 0
  | 0 => trivial
  | n + 1 => ⟨le_rfl, fun _ => talk_caps ok n⟩
theorem talk_sends (ψ) : ∀ n, Law.Calls (!id ·) ((talk n).shadow ψ) n
  | 0 => trivial
  | n + 1 => ⟨Nat.le_add_left 1 n, fun _ => talk_sends ψ n⟩
theorem talk_own {T : Type} {data : ℕ → T} {fits ans ψ b} : ∀ n s : ℕ, (tally.wrap fits ans data ()).Own id
    (Sum.elim (fun _ => false) fun _ => true) ((talk n).shadow ψ) s b → fits (data (s + n)) ∧ (s + n) ^ 2 ≤ b
  | 0, _, h => ⟨h.1, spin_calls.1 (Law.calls_map.1 h.2)⟩
  | n + 1, s, h => by have := talk_own n (s + 1) h; rwa [show s + 1 + n = s + (n + 1) by omega] at this
theorem talk_bound {T : Type} {data : ℕ → T} {fits ans kinds k own c}
    (h : Growing tally id (fun _ => false) tally.run data fits ans kinds k own c) (n : ℕ) : fits n (data n) ∧ n ^ 2 ≤ own n := by
  have one : mass (talker n).start = 1 := by simp [mass, talker]; rfl
  have := talk_own n 0 (((h.2.2.2.2.2.2 (talker n) 0 0 0 n fun _ => talk_sends _ n).1 ⟨one, fun _ => talk_caps _ n⟩).1 ()).2.2.1
  rwa [Nat.zero_add] at this
theorem tallyGrows : TallyGrows := by
  refine ⟨grows _ _ _ _ _ _ _ _ _ tally _ _ id _ firstCell _ (fun _ => 1) _ 1 ⟨fun s x hx => ?_, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
    (fun A N _ hN => tally_own N _ (hN ()) (Nat.zero_add _).le) ⟨fun _ => ⟨_, ⟨true⟩, rfl⟩, fun _ => List.mem_singleton_self _⟩
    (small_const _) ⟨0, fun x => x.elim⟩ (.inr (.inr ⟨fun x s hx => ?_, le_rfl⟩)), fun _ _ _ _ _ _ w _ h => ?_,
    fun _ _ _ _ _ h => lt_irrefl _ (talk_bound h 0).1⟩
  · obtain rfl : x = true := hx; rfl
  · obtain rfl : x = true := hx; exact .inr ⟨.inr (0 : ℕ), rfl, rfl, rfl⟩
  · have := (talk_bound ((steady ..).1 h) (w + 3)).2
    nlinarith
/-- Answers the message `n` by `n` messages below. -/
def chat : ℕ → Prog (Unit ⊕ Empty) (Two (fun _ => Unit) Nothing) Unit | 0 => .ret () | n + 1 => .ask (.inl ()) fun _ => chat n
def chatty : Layer Unit (fun _ : ℕ => Unit) Unit Unit (fun _ : Unit => Unit) Unit :=
  ⟨Unit, Empty, Nothing, fun e => e.elim, fun _ => pure ((), ()), fun n s => (·, s) <$> chat n, fun a _ => pure a⟩
/-- Messages below are free in `Growing`: the layer meets it with no call of its own, and it meets `Sending` at no count. -/
def MessagesFree : Prop :=
  Growing chatty (fun _ => false) (fun _ => false) chatty.run id (fun _ _ => True) (fun _ _ => pure ()) [] 0 (fun _ => 0) 0 ∧
  ∀ sends, ¬ Sending chatty (fun _ => false) (fun _ => false) sends
theorem chat_free : ∀ n, Law.Calls (Sum.elim (fun _ => false) fun _ => true) (chat n) 0
  | 0 => trivial
  | n + 1 => ⟨le_rfl, fun _ => chat_free n⟩
def chatted : ℕ → Prog Unit (fun _ => Unit) Unit | 0 => .ret () | n + 1 => .ask () fun _ => chatted n
theorem chat_run (n : ℕ) : chatty.run (fun _ => .ask n .ret) () = chatted n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Prog.ask ()) (funext fun _ => ih)
theorem chatted_calls : ∀ {n b}, Law.Calls (fun _ => !false) (chatted n) b → n ≤ b
  | 0, _, _ => Nat.zero_le _
  | n + 1, b, h => by have := chatted_calls (h.2 ()); have : 1 ≤ b := h.1; simp at *; omega
theorem messagesFree : MessagesFree :=
  ⟨grows _ _ _ _ _ _ _ _ _ chatty _ _ id _ _ _ (fun _ => 0) _ 0 ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    ((pacedCounts _ _ _ _ _ _ _ _ _ chatty _ _ (fun _ _ => True) 0 0 (fun _ => 0) _ fun _ => by simp).1 _ _ _
      ⟨fun _ => trivial, fun n _ _ _ _ => Law.spends_map.2 (Law.calls_iff.1 (chat_free n)), fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩
      fun _ _ _ => trivial) ⟨fun e => e.elim, fun e => e.elim⟩ ⟨0, fun _ h => nomatch h⟩ ⟨0, fun _ h => nomatch h⟩ (.inl le_rfl),
    fun sends h => Nat.not_succ_le_self _ (chatted_calls (chat_run (sends 1 + 1) ▸
      h (fun _ => .ask (sends 1 + 1) .ret) 1 (fun _ => ⟨le_rfl, fun _ => trivial⟩) ()))⟩
/-- Passes an oracle call on, and sends two messages below for a message. -/
def twice : Layer Unit (fun _ : Bool => Bool) Bool Unit (fun _ : Bool => Bool) Bool where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), ())
  host | true, s => (·, s) <$> Prog.ask (.inl true) .ret | false, s => .ask (.inl false) fun _ => .ask (.inl false) fun r => .ret (r, s)
  last a _ := pure a
/-- The layer meets `Sending` at `2 N` and not at `2 N - 1`. Above `tally` it meets the rule on single steps with a last step of `(2 j) ^ 2` calls,
and that count is reached after one message. -/
def RulesMet : Prop := Sending twice id id (2 * ·) ∧ ¬ Sending twice id id (2 * · - 1) ∧
  (∃ Inv, Paced (twice.comp tally) id (Sum.elim (fun _ => false) fun _ => true) Inv 0 0 fun j => (2 * j) ^ 2) ∧
  ∀ Inv f, Paced (twice.comp tally) id (Sum.elim (fun _ => false) fun _ => true) Inv 0 0 f → 4 ≤ f 1
theorem tally_paced : Paced tally id (Sum.elim (fun _ => false) fun _ => true) (fun j (s : ℕ) => s ≤ j) 0 0 (· ^ 2) := by
  refine ⟨fun _ => Nat.le_refl 0, fun x s j hx hs => ?_, fun a s j hs => ?_, fun j s hs => Nat.le_succ_of_le hs⟩
  · cases x
    · exact Nat.succ_le_succ hs
    · exact absurd rfl hx
  · exact Law.calls_map.2 (spin_calls.2 (Nat.pow_le_pow_left hs 2))
theorem twice_marks : Paced twice id (Sum.elim id fun _ => true) (fun _ _ => True) 0 0 (fun _ => 0) := by
  refine ⟨fun _ => trivial, fun x s j hx _ => ?_, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  cases x
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact absurd rfl hx
theorem twice_sent : Paced twice id (onBelow (!id ·)) (fun _ _ => True) 0 2 (fun _ => 0) := by
  refine ⟨fun _ => trivial, fun x s j hx _ => ?_, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  cases x
  · exact ⟨show 1 ≤ 2 by omega, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact absurd rfl hx
theorem twice_profile : twice.Profile id id id := fun x s hx => by
  obtain rfl : x = true := hx
  exact ⟨_, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem twice_sending : Sending twice id id (fun N => 2 * N) :=
  (pacedCounts _ _ _ _ _ _ Unit _ _ twice id id _ 0 2 (fun _ => 0) _ fun _ => by simp).2 _ twice_profile twice_sent
theorem twice_tight : ¬ Sending twice id id (fun N => 2 * N - 1) := fun h => by
  have u := h (fun _ => .ask false .ret) 1 (fun _ => ⟨le_rfl, fun _ => trivial⟩) ()
  exact Nat.not_succ_le_zero 0 (u.2 true).1
theorem tally_profile : tally.Profile id (fun _ => false) (fun _ => 1) := fun x s hx => by
  obtain rfl : x = true := hx
  exact ⟨_, rfl, fun k => ⟨le_rfl, fun _ => trivial⟩⟩
theorem both_paced : ∃ Inv, Paced (twice.comp tally) id (Sum.elim (fun _ => false) fun _ => true) Inv 0 0 (fun j => (2 * j) ^ 2) := by
  have u := pacedCompose _ _ _ _ _ _ _ _ _ _ _ _ twice tally id id (fun _ => false) _ _ _ _ _ _ _ _ _ _ _ _
    tally_profile twice_marks twice_sent tally_paced
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at u
  exact ⟨_, u⟩
theorem both_tight (Inv f) (h : Paced (twice.comp tally) id (Sum.elim (fun _ => false) fun _ => true) Inv 0 0 f) : 4 ≤ f 1 := by
  have a : Inv 0 ((), (0 : ℕ)) := h.first ()
  have b : Inv 1 ((), (2 : ℕ)) := h.host false _ 0 (by simp) a
  have c := h.last true _ 1 b
  have d : 1 ≤ f 1 - 1 - 1 - 1 := (((c.2 true).2 true).2 true).1
  omega
theorem rulesMet : RulesMet := ⟨twice_sending, twice_tight, both_paced, both_tight⟩
end Common.Hop.Witness
