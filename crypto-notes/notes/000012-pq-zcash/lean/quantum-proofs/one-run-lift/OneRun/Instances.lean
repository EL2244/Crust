import OneRun.Chains
/-! Instances without an oracle: a qubit, a guessed secret and a commitment opened twice. -/
open Finset QuantumRewinding
noncomputable section
namespace OneRun
open Classical

theorem Law.unif_ex {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (Law.unif α).ex f = (Fintype.card α : ℝ)⁻¹ * ∑ a, f a := (Finset.mul_sum _ _ _).symm

/-! ### A qubit -/

/-- The projector for the outcome a, in the basis |0⟩, |1⟩ (x false) or |+⟩, |−⟩ (x true). -/
def proj (x a : Bool) : Reg Bool ℂ →ₗ[ℂ] Reg Bool ℂ where
  toFun ξ := WithLp.toLp 2 fun b =>
    if x then (ξ b + (if a then -1 else 1) * ξ (!b)) / 2 else if b = a then ξ b else 0
  map_add' ξ η := by ext b; cases x <;> cases a <;> cases b <;> simp <;> ring
  map_smul' c ξ := by ext b; cases x <;> cases a <;> cases b <;> simp <;> ring

theorem proj_ap (x a b : Bool) (ξ : Reg Bool ℂ) : proj x a ξ b =
    if x then (ξ b + (if a then -1 else 1) * ξ (!b)) / 2 else if b = a then ξ b else 0 := rfl

/-- One qubit that starts in |s⟩. It is measured in the basis that the message names, and the outcome is sent. -/
def qubit (s : Bool) : Attacker Bool Bool where
  E := Reg Bool ℂ
  M := Unit
  start := .one () (LinearMap.toSpanSingleton ℂ _ (WithLp.toLp 2 fun b => if b = s then 1 else 0))
  unit := by cases s <;> simp [Prog.wt, PiLp.norm_sq_eq_of_L2]
  step _ x := .meas (fun a => ((), a)) (proj x)
  whole _ x ψ := by
    cases x <;> simp [Prog.wt, PiLp.norm_sq_eq_of_L2, proj_ap, Complex.sq_norm, Complex.normSq_apply] <;> ring

theorem qubit_pr {O : Type} (s : Bool) (G : Game Bool Bool O) (P : O → Prop) : (qubit s).pr G P =
    (qubit s).v G (fun o => if P o then 1 else 0) () (WithLp.toLp 2 fun b => if b = s then 1 else 0) :=
  (Attacker.pr_v _ _ _).trans ((Fintype.sum_unique (ι := Unit) _).trans (congrArg _ (one_smul _ _)))
theorem qubit_ask {O : Type} (s x : Bool) (k : Bool → Game Bool Bool O) (f : O → ℝ) (ψ : Reg Bool ℂ) :
    (qubit s).v (.ask x k) f () ψ = (qubit s).v (k true) f () (proj x true ψ) + (qubit s).v (k false) f () (proj x false ψ) :=
  (Attacker.v_ask _ _ _ _ _ _).trans (Fintype.sum_bool _)
theorem qubit_done {O : Type} (s : Bool) (o : O) (f : O → ℝ) (ψ : Reg Bool ℂ) :
    (qubit s).v (.done o) f () ψ = (‖ψ true‖ ^ 2 + ‖ψ false‖ ^ 2) * f o :=
  (Attacker.v_done _ _ _ _ _).trans (congrArg (· * f o) ((PiLp.norm_sq_eq_of_L2 _ ψ).trans (Fintype.sum_bool _)))

/-- Three messages. The event is that the first and the last answer agree. -/
def thrice (x y z : Bool) : Trial Bool Bool := ⟨.ask x fun a => .ask y fun _ => .ask z fun c => .done (a = c), id⟩

theorem qubit_thrice : (thrice true true true).qu (qubit false) = 1 ∧ (thrice false true false).qu (qubit false) = 1 / 2 := by
  simp only [thrice, Trial.qu, qubit_pr, qubit_ask, qubit_done, proj_ap]
  norm_num

/-- One message x. The event is the answer b. -/
def once (x b : Bool) : Trial Bool Bool := ⟨.ask x .done, (· = b)⟩

theorem qubit_once : (once true true).qu (qubit false) = 1 / 2 ∧ ∀ b, (once false b).qu (qubit b) = 1 := by
  simp only [once, Trial.qu, qubit_pr, qubit_ask, qubit_done, proj_ap]
  refine ⟨by norm_num, fun b => by cases b <;> norm_num⟩

theorem once_cl (x b : Bool) (σ : Strategy Bool Bool) : (once x b).cl σ = if σ [] x = b then 1 else 0 := by
  simp only [once, Trial.cl, Strategy.pr, Game.val]; congr

/-- The qubit with an extractor that, after each answer, measures in the other basis and sends that outcome too. -/
def probe : Attacker Bool (Bool × Bool) :=
  { qubit false with
    step := fun _ x => .meas (fun a => ((), a)) fun a => proj (!x) a.2 ∘ₗ proj x a.1
    whole := fun _ x ψ => by
      show ∑ a : Bool × Bool, ‖proj (!x) a.2 (proj x a.1 ψ)‖ ^ 2 = _
      rw [Fintype.sum_prod_type, ← (qubit false).whole () x ψ]
      exact Finset.sum_congr rfl fun a _ => (qubit false).whole () (!x) (proj x a ψ) }

theorem probe_pr {O : Type} (G : Game Bool (Bool × Bool) O) (P : O → Prop) : probe.pr G P =
    probe.v G (fun o => if P o then 1 else 0) () (WithLp.toLp 2 fun b => if b = false then 1 else 0) :=
  (Attacker.pr_v _ _ _).trans ((Fintype.sum_unique (ι := Unit) _).trans (congrArg _ (one_smul _ _)))
theorem probe_ask {O : Type} (x : Bool) (k : Bool × Bool → Game Bool (Bool × Bool) O) (f : O → ℝ) (ψ : Reg Bool ℂ) :
    probe.v (.ask x k) f () ψ = ∑ a, ∑ b, probe.v (k (a, b)) f () (proj (!x) b (proj x a ψ)) :=
  (Attacker.v_ask _ _ _ _ _ _).trans (Fintype.sum_prod_type _)
theorem probe_done {O : Type} (o : O) (f : O → ℝ) (ψ : Reg Bool ℂ) :
    probe.v (.done o) f () ψ = (‖ψ true‖ ^ 2 + ‖ψ false‖ ^ 2) * f o :=
  qubit_done false o f ψ

/-- Two messages that name the same basis. The outcome says whether the answers agree. -/
def twice : Game Bool Bool Prop := .ask false fun a => .ask false fun b => .done (a = b)

theorem probe_once (x : Bool) : Extends probe (qubit false) (.ask x .done) := fun S => by
  simp only [Game.log, Game.beside, qubit_pr, qubit_ask, qubit_done, probe_pr, probe_ask, probe_done, proj_ap,
    Fintype.sum_bool, List.map]
  cases x <;> norm_num <;> split_ifs <;> norm_num

theorem probe_twice : (qubit false).pr twice id = 1 ∧ probe.pr (twice.beside Bool) id = 1 / 2 := by
  simp only [twice, Game.beside, qubit_pr, qubit_ask, qubit_done, probe_pr, probe_ask, probe_done, proj_ap,
    Fintype.sum_bool]
  norm_num

/-- A reduction that asks the attacker once, and then repeats the answer from its memory. -/
def echo (A : Type) : Reduction Unit A Unit A where
  S := Option A
  s₀ := none
  step s _ := s.elim (.ask () fun a => .done (some a, a)) fun a => .done (some a, a)

/-! ### A secret that opens a bit -/

section lock
variable {K S : Type} [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]

/-- n guesses at the secret s. The outcome says whether one was right. -/
def tries (s : S) : ℕ → Game (Option Bool) (S × Bool) Prop
  | 0 => .done False
  | n + 1 => .ask none fun a => if a.1 = s then .done True else tries s n

/-- After the guesses, the bit b is shown if a guess was right and the lock opens. The attacker then names a bit.
The outcome says whether it named b, and whether a guess was right. -/
def lock (n : ℕ) (opens : Prop) (s : S) : Game (Option Bool) (S × Bool) (Prop × Prop) :=
  .coin (.unif Bool) fun b => (tries s n).bind fun hit =>
    .ask (if hit ∧ opens then some b else none) fun a => .done (a.2 = b, hit)

/-- The secret is F k for a uniform key k. The event is that the attacker names the bit. -/
def keyedLock (F : K → S) (n : ℕ) : Trial (Option Bool) (S × Bool) := ⟨.coin (.unif K) fun k => lock n True (F k), Prod.fst⟩

/-- The assumption that F k looks uniform: the challenger shows F k, or a uniform value, and the event is the reply 1. -/
def shows (F : K → S) : Trial S Bool := ⟨.coin (.unif K) fun k => .ask (F k) .done, (· = true)⟩

/-- The reduction plays the lock with the value that it is shown, and replies 1 if the attacker names the bit. -/
def lockReduction (n : ℕ) : Reduction (Option Bool) (S × Bool) S Bool where
  S := Unit
  s₀ := ()
  step _ s := (lock n True s).bind fun o => .done ((), decide o.1)

omit [Nonempty S] in
theorem tries_sum (σ : Strategy (Option Bool) (S × Bool)) : ∀ n c, ∑ s : S, (tries s n).val σ c ind ≤ n
  | 0, c => by simp [tries, Game.val]
  | n + 1, c => by
    have := tries_sum σ n ((none, σ c none) :: c)
    have e : ∀ s : S, (tries s (n + 1)).val σ c ind ≤ (if (σ c none).1 = s then 1 else 0) +
        (tries s n).val σ ((none, σ c none) :: c) ind := fun s => by
      have := (tries s n).val_mono σ (f := fun _ => 0) ind_nonneg ((none, σ c none) :: c)
      rw [Game.val_const] at this
      simp only [tries, Game.val]; split_ifs <;> simp [Game.val, this]
    refine (Finset.sum_le_sum fun s _ => e s).trans ?_
    rw [Finset.sum_add_distrib]; simp; linarith

omit [Fintype S] [Nonempty S] in
theorem on_shows (F : K → S) (n : ℕ) (σ) : ((lockReduction n).on (shows F)).cl σ = (keyedLock F n).cl σ := by
  simp [Reduction.on, shows, keyedLock, Trial.cl, Strategy.pr_ind, Reduction.inside, Game.val, lockReduction,
    Game.val_map]

theorem lock_hit (n : ℕ) (σ : Strategy (Option Bool) (S × Bool)) :
    σ.pr (.coin (.unif S) fun s => lock n False s) Prod.snd ≤ n / Fintype.card S := by
  have e : ∀ s : S, (lock n False s).val σ [] (fun o => ind o.2) = (tries s n).val σ [] ind := fun s => by
    simp only [lock, Game.val, Game.val_bind]
    exact (Law.ex_congr _ fun _ => Game.val_log σ _ ind [] []).trans (Law.ex_const _ _)
  simp only [Strategy.pr_ind, Game.val, Law.unif_ex, e]
  rw [div_eq_inv_mul]; gcongr; exact tries_sum σ n []

theorem lock_chain (F : K → S) (n : ℕ) : ∃ B, Chain (keyedLock F n) .never B ∧
    ∀ 𝒜, B 𝒜 = (shows F).adv (shows id) ((lockReduction n).around 𝒜) + n / Fintype.card S + 1 / 2 := by
  let G (o : Prop) : Game (Option Bool) (S × Bool) (Prop × Prop) := .coin (.unif S) fun s => lock n o s
  have c1 : Chain (keyedLock F n) ⟨G True, Prod.fst⟩ _ :=
    .linear (ι := Unit) _ _ _ _ (fun _ => 1) 0 (fun _ => zero_le_one)
      (fun σ => by simp only [on_shows]; simp [keyedLock, G]) fun _ => .reduce (lockReduction n) (shows F) (shows id)
  have c2 : Chain ⟨G False, Prod.snd⟩ .never _ := .last _ (n / Fintype.card S) (lock_hit n)
  have c3 : Chain ⟨G True, Prod.fst⟩ ⟨G False, Prod.fst⟩ _ := .flag _ _ _ Prod.snd (fun σ P => by
    simp only [Strategy.pr_ind, G, lock, Game.val, Game.val_bind]
    congr 1; ext s; congr 1; ext b; congr 1; ext r
    by_cases h : r.2 <;> simp [h]) c2
  have c4 : Chain ⟨G False, Prod.fst⟩ .never _ := .last _ (1 / 2) fun σ => by
    simp only [Trial.cl, Strategy.pr_ind, G, Game.val]
    refine (Law.ex_mono _ (g := fun _ => 1 / 2) fun s => ?_).trans_eq (Law.ex_const _ _)
    simp only [lock, Game.val, Game.val_bind, Law.unif_ex, Fintype.sum_bool, ← Game.val_add, and_false, if_false]
    rw [show (fun r : Conv (Option Bool) (S × Bool) × Prop => ind ((σ r.1 none).2 = true) + ind ((σ r.1 none).2 = false))
      = fun _ => 1 from funext fun r => by cases (σ r.1 none).2 <;> simp, Game.val_const]
    norm_num
  exact ⟨_, (c1.trans c3).trans c4, fun 𝒜 => by simp⟩

omit [Fintype S] [Nonempty S] in
theorem lock_constant (s : S) : (keyedLock (fun _ : K => s) 1).cl (fun _ q => (s, q.getD false)) = 1 := by
  simp [keyedLock, Trial.cl, Strategy.pr_ind, lock, tries, Game.val, Game.bind, Law.ex_const]
end lock

/-- The game takes one message, and drops it if a uniform value equals s. -/
def drops {S : Type} [Fintype S] [Nonempty S] (A : Type) (s : S) : Game Unit A (Option A) :=
  .coin (.unif S) fun x => .ask () fun a => .done (if x = s then none else some a)

theorem drops_near {S A : Type} [Fintype S] [Nonempty S] (s : S) (σ : Strategy Unit A) (P : Option A → Prop) :
    σ.pr (drops A s) P ≤ σ.pr (.ask () fun a => .done (some a)) P + (Fintype.card S : ℝ)⁻¹ := by
  simp only [Strategy.pr_ind, drops, Game.val]
  refine (Law.ex_mono _ (g := fun x => ind (P (some (σ [] ()))) + ind (x = s)) fun x =>
    ind_le fun p n => by_contra fun e => n (by rwa [if_neg e] at p)).trans_eq ?_
  rw [Law.ex_add, Law.ex_const, Law.unif_ex, Finset.sum_eq_single s (fun _ _ n => ind_neg n) (by simp)]; simp

/-! ### A commitment that is opened to two values -/

section note
variable {K D M V Pf : Type} [Fintype K] [Nonempty K] (H : K → M → D) (value : M → V) (ok : K → D × V × Pf → Prop)

/-- Under a uniform key, the attacker sends two claims, each a commitment, a value and a proof. -/
def twoClaims : Game K (D × V × Pf) (K × (D × V × Pf) × (D × V × Pf)) :=
  .coin (.unif K) fun k => .ask k fun a => .ask k fun b => .done (k, a, b)

/-- Both proofs are accepted, for one commitment and two values. -/
def twoValues (o : K × (D × V × Pf) × (D × V × Pf)) : Prop :=
  ok o.1 o.2.1 ∧ ok o.1 o.2.2 ∧ o.2.1.1 = o.2.2.1 ∧ o.2.1.2.1 ≠ o.2.2.2.1

/-- The extractor's error: a proof is accepted, and the contents beside it do not open the commitment to the value. -/
def badWitness : Trial K ((D × V × Pf) × M) :=
  ⟨((twoClaims (K := K)).beside M).log [], fun r => ∃ e ∈ r.1, ok e.1 e.2.1 ∧ ¬(H e.1 e.2.2 = e.2.1.1 ∧ value e.2.2 = e.2.1.2.1)⟩

/-- Finding a collision under a uniform key. -/
def collision : Trial K (M × M) :=
  ⟨.coin (.unif K) fun k => .ask k fun m => .done (m.1 ≠ m.2 ∧ H k m.1 = H k m.2), id⟩

/-- The reduction passes the key on and hands over the two witnesses. -/
def twoWitnesses : Reduction K ((D × V × Pf) × M) K (M × M) where
  S := Unit
  s₀ := ()
  step _ k := .ask k fun a => .ask k fun b => .done ((), a.2, b.2)

theorem note_chain : ∃ B, Chain ⟨twoClaims.beside M, twoValues ok⟩ .never B ∧
    ∀ 𝒳, B 𝒳 = (badWitness H value ok).adv .never 𝒳 + (collision H).adv .never (twoWitnesses.around 𝒳) := by
  refine ⟨_, .linear (ι := Fin 2) _ _ ![badWitness H value ok, twoWitnesses.on (collision H)]
    ![.never, twoWitnesses.on .never] (fun _ => 1) 0
    (B := ![(badWitness H value ok).adv .never, fun 𝒳 => (collision H).adv .never (twoWitnesses.around 𝒳)])
    (fun _ => zero_le_one) (fun σ => ?_) (Fin.forall_fin_two.2 ⟨.assume _ _, .reduce _ _ _⟩), fun 𝒳 => by simp⟩
  have z : ((twoWitnesses (K := K) (D := D) (M := M) (V := V) (Pf := Pf)).on .never).cl σ = 0 := never_cl σ
  simp only [Fin.sum_univ_two, Matrix.cons_val, never_cl, z, one_mul, sub_zero, add_zero]
  simp only [Trial.cl, Strategy.pr_ind, badWitness, collision, twoClaims, twoWitnesses, Reduction.on, Reduction.inside,
    Game.beside, Game.log, Game.bind, Game.val, ← Law.ex_add]
  refine Law.ex_mono _ fun k => ind_le fun ⟨oa, ob, e, n⟩ h => ?_
  have ha := not_not.1 fun x => h ⟨_, .tail _ (.head _), oa, x⟩
  have hb := not_not.1 fun x => h ⟨_, .head _, ob, x⟩
  exact ⟨fun m => n (ha.2.symm.trans ((congrArg value m).trans hb.2)), ha.1.trans (e.trans hb.1.symm)⟩

omit [Fintype K] [Nonempty K] in
/-- The proof is the contents of the commitment, and the verifier checks it. -/
def opens (k : K) (a : D × V × M) : Prop := H k a.2.2 = a.1 ∧ value a.2.2 = a.2.1

theorem opens_valid (𝒜 : Attacker K (D × V × M)) : (badWitness H value (opens H value)).qu (𝒜.mark (·.2.2)) = 0 := by
  simp only [badWitness, Trial.qu, twoClaims, Game.beside, Game.log, Attacker.pr_coin]
  refine (Law.ex_congr _ (g := fun _ => 0) fun k => ?_).trans (Law.ex_const _ _)
  simp only [Attacker.pr_v, Attacker.v_ask, Attacker.v_done]
  refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
  rw [if_neg, mul_zero]
  rintro ⟨e, m, a, n⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> exact n a
end note

/-- Claims the value 0 and then the value 1 for the commitment d, each with itself as the contents. -/
def twoFaced {D : Type} (d : D) : Attacker Unit ((D × Bool × Unit) × Bool) :=
  Strategy.attacker fun c _ => ((d, !c.isEmpty, ()), !c.isEmpty)

theorem twoFaced_wins {D : Type} (d : D) : (twoFaced d).pr (twoClaims.beside Bool) (twoValues fun _ _ => True) = 1 := by
  simp [twoFaced, Strategy.attacker_pr, Strategy.pr_ind, twoClaims, Game.beside, Game.val, twoValues, Law.ex_const]
theorem twoFaced_valid : (badWitness (fun _ _ => ()) id fun _ _ => True).qu (twoFaced ()) = 0 := by
  simp [twoFaced, Trial.qu, badWitness, Strategy.attacker_pr, Strategy.pr_ind, twoClaims, Game.beside, Game.log, Game.val,
    Law.ex_const]
theorem no_collision (𝒜 : Attacker Unit (Bool × Bool)) : (collision fun _ m => m).qu 𝒜 = 0 := by
  obtain ⟨μ, h⟩ := mixture_family (fun _ : Unit => collision fun (_ : Unit) (m : Bool) => m) 𝒜
  rw [h (), ← μ.ex_const 0]
  exact μ.ex_congr fun i => by simp [collision, Trial.cl, Strategy.pr_ind, Game.val, Law.ex_const]

end OneRun
