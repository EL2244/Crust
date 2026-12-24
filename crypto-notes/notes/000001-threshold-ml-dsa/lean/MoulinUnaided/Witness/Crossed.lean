import MoulinUnaided.Proof.Active.ChainPath
import Common.Channels.Main
/-! # An echo passes on the true ciphertexts, and it fails on a crossed one

One session has the parties 0 and 1, each with one host. The slots 0 and 2 go to host 0, and the slots 1 and 3 go to host 1. Party 0 sends
slot 1 and gets the ciphertext of slot 0, and party 1 sends slot 0. An input says whether it takes the stored key and carries one more bit.
In an echo, one side makes a tag by reading a stream, and the other tests it by reading the stream of the same input. -/
noncomputable section
namespace MoulinUnaided.Crossed.Witness
open Classical Common Common.Channels Function Suite
open KeyChain (Context)
open scoped ENNReal

abbrev fourSlots : Slots := ⟨2, 4, fun t => ⟨t % 2, by omega⟩, ![1, 0, 3, 2], by decide, by decide⟩
@[reducible] def plan : KeyChain.Plan := ⟨Bool × Bool, Unit, Unit, Fin 2, Unit, fun x => some ((), x.1), id, fun _ => (0, 1), id⟩
variable {K₀ K X Y : Type} (κ : Capsule K₀)
abbrev Game (K Y : Type) := Reader plan κ fourSlots Empty (fun _ => Unit) Unit K Y
variable {κ}
def shown (t : Fin 4) (p : κ.CT → Game κ K Y) : Game κ K Y := .ask (.inl (.inr (.inl (.send t)))) p
/-- Both exchanges, where party 1 gets `f` of the ciphertexts of the slots 0, 1 and 3. What follows learns whether this is that of slot 1. -/
def handed (f : κ.CT → κ.CT → κ.CT → κ.CT) (p : Prop → Game κ K Y) : Game κ K Y :=
  shown 0 fun c₀ => shown 1 fun c₁ => shown 3 fun c₃ => .ask (.inl (.inr (.inr (((), false), (1 : Fin 4), (0 : Fin 2), c₀)))) fun _ =>
    .ask (.inl (.inr (.inr (((), true), (0 : Fin 4), (1 : Fin 2), f c₀ c₁ c₃)))) fun _ => p (f c₀ c₁ c₃ = c₁)
/-- Two reads, which win if they agree and `P` holds. -/
def agree (y y' : Bool × Bool × Bool) (P : Prop) : Game κ K Y := .ask (.inr y) fun r => .ask (.inr y') fun r' => .ret (r = r' ∧ P)
/-- An echo on the input `x` after the true ciphertexts, and one after another ciphertext for party 1. -/
def honest (x : Bool × Bool) : Game κ K Y := handed (fun _ c _ => c) fun _ => agree (false, x) (true, x) True
def crossed (f : κ.CT → κ.CT → κ.CT → κ.CT) (x : Bool × Bool) : Game κ K Y := handed f fun same => agree (false, x) (true, x) ¬ same
/-- Party 0 reads two inputs that differ in the last bit. -/
def twice : Game κ K Y := handed (fun _ c _ => c) fun _ => agree (false, false, false) (false, false, true) True
abbrev Always (p : ∀ (K₀ K X Y : Type) (κ : Capsule K₀) [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀]
    (_ : K₀ → Half κ fourSlots (Context plan κ fourSlots Unit) → K) (_ : K → X ⊕ Unit → Y × K), (Bool × Bool → X) → Prop) : Prop :=
  ∀ K₀ K X Y κ [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] F₀ F hashed, p K₀ K X Y κ F₀ F hashed
/-- **On the true ciphertexts the echo passes** unless a decapsulation fails, under the key of the session and under the stored key. -/
def Passes : Prop := Always fun _ _ _ _ κ _ _ _ _ _ _ F₀ F hashed => ∀ x, 1 - 2 * κ.failure ≤ chance id F₀ F hashed (honest x) .closed
/-- **On any other ciphertext it fails**, such as that of slot 3. In the game of the claim it passes only by a guess, so under real keys it
passes with at most that chance and the terms of the keys. -/
def Fails : Prop := Always fun _ _ _ Y κ _ _ _ _ _ _ F₀ F hashed => ∀ f x,
  Env.closed.Pr (aside (fun _ => unif Y) (apart (judged id F₀ (crossed f x)))) =
    ((drawAll (κ := κ) (σ := fourSlots)).map (fun w => f (w.2 0).1 (w.2 1).1 (w.2 3).1 ≠ (w.2 1).1) True).toReal / Fintype.card Y ∧
  (Injective hashed → chance id F₀ F hashed (crossed f x) .closed ≤
    1 / Fintype.card Y + faults κ fourSlots + terms id F₀ F hashed (crossed f x) .closed)
/-- **A read before the exchange loses the run**, and so does a cut after a read. -/
def Early : Prop := Always fun _ _ _ Y _ _ _ _ _ _ _ F₀ F hashed => ∀ y, chance id F₀ F hashed (agree y y True) .closed = 0 ∧
  Env.closed.Pr (aside (fun _ => unif Y) (apart (π := plan) (.ask (.inr (.inr y)) fun _ => .ask (.inr (.inl ((), y.1))) fun _ => .ret True))) = 0
/-- **Two inputs with one hash read one stream, and the solver finds them.** So the term for collisions is needed. -/
def Clashes : Prop := Always fun _ _ _ Y _ _ _ _ _ _ _ F₀ F hashed => hashed (false, false) = hashed (false, true) → ∀ x₀,
  chance id F₀ F hashed twice .closed = 1 ∧
    collision .closed (fun x => pure (hashed x)) (toClash (Y := Y) hashed (apart (judged id F₀ twice)) x₀) = 1
/-- **The premises on the KEM and on hosts can be met**, on any set of `2^240` secrets or more. -/
def Meets : Prop := Injective (id : Fin fourSlots.U → plan.Id) ∧ fourSlots.n ≤ 2 ^ 38 ∧ ∀ (K₀ : Type) [Fintype K₀], 2 ^ 240 ≤ Fintype.card K₀ →
  ∃ κ : Capsule K₀, κ.failure ≤ 1 / 2 ^ 174 ∧ Spread κ (1 / 2 ^ 240)

/-! ## Proofs -/
def put {π : KeyChain.Plan} {σ : Slots} (T : Holds π κ σ) (s : Side π) (p : Held κ σ) : Holds π κ σ := update T s (some p)
theorem put_apply {π : KeyChain.Plan} {σ : Slots} (T : Holds π κ σ) (s p t) : put T s p t = if t = s then some p else T t := update_apply ..
def first (c c' : κ.CT) : Holds plan κ fourSlots := put (fun _ => none) ((), false) (held (π := plan) ((), false) (1 : Fin 4) (0 : Fin 2) c c')
theorem free₀ : Free (π := plan) (κ := κ) (σ := fourSlots) id (fun _ => none) ((), false) (1 : Fin 4) (0 : Fin 2) :=
  ⟨rfl, rfl, rfl, by decide, fun _ _ e => nomatch e⟩
theorem free₁ (c c' : κ.CT) : Free (π := plan) id (first c c') ((), true) (0 : Fin 4) (1 : Fin 2) :=
  ⟨by simp [first, put_apply], rfl, rfl, by decide, fun t p e => by
    rcases held_get (π := plan) (T := fun _ => none) (s := ((), false)) e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [(by decide : (1 : Fin 4) ≠ 0), nomatch e]⟩
/-- What both sides hold, where party 1 got `c`. -/
def both (c₀ c₁ c : κ.CT) : Holds plan κ fourSlots
  | (_, false) => some ⟨(1 : Fin 4), (0 : Fin 2), c₁, c₀⟩ | (_, true) => some ⟨(0 : Fin 4), (1 : Fin 2), c, c₀⟩
theorem both_eq (c₀ c₁ c : κ.CT) : put (first c₁ c₀) ((), true) (held (π := plan) ((), true) (0 : Fin 4) (1 : Fin 2) c₀ c) = both c₀ c₁ c := by
  funext ⟨_, b⟩; cases b <;> simp [first, put_apply, both, held]
variable [Inhabited Y] [AddCommGroup K] (F₀ : K₀ → Half κ fourSlots (Context plan κ fourSlots Unit) → K) (F : K → X ⊕ Unit → Y × K)
  (hashed : Bool × Bool → X) (w : (Fin fourSlots.U → κ.EK × κ.DK) × (Fin fourSlots.n → κ.CT × K₀))
theorem handed_real (f p) (m) : (gated id (handed f p : Game κ K Y)).via (keyed F hashed F₀ w m) = let c := f (w.2 0).1 (w.2 1).1 (w.2 3).1
    ((fun r => r.1 ∧ ¬ r.2.2) <$> (p (c = (w.2 1).1)).serve (gate id) (both (w.2 0).1 (w.2 1).1 c, False)).via (keyed F hashed F₀ w m) := by
  simp only [gated, handed, shown, Prog.serve, gate, if_pos free₀, Prog.bind, Prog.map_eq, Prog.via, keyed, Prog.pure_eq]
  erw [if_pos (free₁ ..)]
  simp only [Prog.bind, Prog.via, keyed, Prog.pure_eq]
  rw [← both_eq]; rfl
theorem pr_sure {p : Prog Empty (fun _ => Unit) Prop} (v : Prop) (l : Leaves (· = v) p) : Env.closed.Pr p = if v then 1 else 0 := by
  have : lawWith Env.closed.answer p () = .pure (v, ()) := by
    induction p with
    | ret => exact congrArg (fun a => PMF.pure (a, ())) l
    | draw d k ih => exact (congrArg _ (funext fun b => ih b (l b))).trans (PMF.bind_const ..)
    | ask x => exact x.elim
  refine (congrArg (fun p : PMF Prop => (p True).toReal) ((PMF.pure_bind ..).trans (by erw [this, PMF.pure_map]))).trans ?_
  by_cases h : v <;> simp [h]
variable [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀]
theorem passes : Passes := fun K₀ K X Y κ _ _ _ _ _ _ F₀ F hashed x => by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  have a := KeyChain.pr_unless Env.closed (drawAll (κ := κ) (σ := fourSlots)) (p := fun _ => .ret True)
    (q := fun w => (gated id (honest x : Game κ K Y)).via (keyed F hashed F₀ w fun _ p => (w.2 p.slot).2))
    (fun w => κ.decaps (w.1 (fourSlots.host 1)).2 (w.2 1).1 ≠ (w.2 1).2 ∨ κ.decaps (w.1 (fourSlots.host 0)).2 (w.2 0).1 ≠ (w.2 0).2) fun w ok => by
      push Not at ok
      refine le_sure ?_ _
      rw [honest, handed_real]
      refine ⟨⟨?_, trivial⟩, id⟩
      show stream (π := plan) F hashed (_ + F₀ (κ.decaps (w.1 (fourSlots.host 0)).2 (w.2 0).1) _) _ _ _ =
        stream (π := plan) F hashed (_ + F₀ (κ.decaps (w.1 (fourSlots.host 1)).2 (w.2 1).1) _) _ _ _
      rw [ok.1, ok.2, add_comm]; rfl
  rw [pr_sure True (by exact fun _ => rfl), if_pos trivial, ← real_eq, ← mean_ind_true, mean_map] at a
  have b := ENNReal.toReal_le_of_le_ofReal (by positivity) (fails_two (κ := κ) (σ := fourSlots) 1 0)
  unfold chance; linarith
omit [Fintype K₀] [Inhabited K₀] in
theorem handed_cut (f p) : (handed f p : Game κ K Y).serve (judging id F₀ w) (fun _ => none, .init) = let c := f (w.2 0).1 (w.2 1).1 (w.2 3).1
    (p (c = (w.2 1).1)).serve (judging id F₀ w) (both (w.2 0).1 (w.2 1).1 c, fun _ => none,
      ⟨fun t => c ≠ (w.2 1).1 ∧ t = ((), true), fun _ => False, False⟩, fun _ => none) := by
  simp only [handed, shown, Prog.serve, judging, judge, if_pos free₀, Prog.bind, Prog.map_eq, beneath, KeyChain.publicSide, Prog.pure_eq,
    Option.not_mem_none, false_and, exists_false, if_false]
  erw [if_pos (free₁ ..)]
  simp only [Prog.bind, Prog.serve, beneath, KeyChain.publicSide, Prog.pure_eq, Prog.map_eq]
  split_ifs with h
  · have : f (w.2 0).1 (w.2 1).1 (w.2 3).1 ≠ (w.2 1).1 := by simpa [Side.peer, held, eq_comm, update_apply] using h
    simp only [Prog.bind, Prog.serve, beneath, Prog.pure_eq, Under.init, this, ne_eq, not_false_eq_true, true_and, false_or, or_self]
    rw [← both_eq]; rfl
  · have : f (w.2 0).1 (w.2 1).1 (w.2 3).1 = (w.2 1).1 := by simpa [Side.peer, held, eq_comm, update_apply] using h
    simp only [Prog.bind, Prog.serve, Under.init, this, ne_eq, not_true_eq_false, false_and]
    rw [← both_eq]; rfl
theorem one_guess (P : Prop) (W : Option Bool × Bool × Bool → Option Y) {z z'} (ne : z' ≠ z) (h : W z = none) (h' : W z' = none) {γ : Type}
    (k : (Option Bool × Bool × Bool → Option Y) → γ) : Env.closed.law (Prod.fst <$> (lookup W z >>= fun r => lookup r.2 z' >>= fun r' =>
      pure (r.1 = r'.1 ∧ P, k r'.2) : Prog Empty (fun _ => Unit) _)) True = ind P * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [Exchanges.lookup_none h, ← mean_ind_true, Env.closed, Env.law_fixed]
  simp only [Prog.bind_eq, Prog.bind, Exchanges.lookup_none ((Exchanges.setAt_ne ne).trans h'), Prog.map_eq, Prog.pure_eq, fixed, mean_bind, mean_pure]
  refine (mean_congr _ fun y _ => ?_).trans (mean_const ..)
  by_cases c : P
  · simp only [c, and_true, eq_comm (a := y), mean_ind_eq, unif_apply]; simp [ind]
  · simp [c, ind, mean_const]
theorem fails_guess (f x) : Env.closed.law (aside (fun _ => unif Y) (apart (judged id F₀ (crossed f x : Game κ K Y)))) True =
    (drawAll (κ := κ) (σ := fourSlots)).map (fun w => f (w.2 0).1 (w.2 1).1 (w.2 3).1 ≠ (w.2 1).1) True * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [aside, apart_serve, _root_.map_bind, law_sample, ← mean_ind_true, mean_map, ← mean_mul_const]
  refine mean_congr _ fun w _ => ?_
  rw [crossed, handed_cut]
  by_cases c : f (w.2 0).1 (w.2 1).1 (w.2 3).1 = (w.2 1).1
  · rw [show ind (f (w.2 0).1 (w.2 1).1 (w.2 3).1 ≠ (w.2 1).1) = 0 by simp [ind, c], zero_mul, ← Env.ofReal_pr, pr_sure False, if_neg id, ENNReal.ofReal_zero]
    refine Leaves.map _ (Leaves.map _ (Exchanges.leaves_first (P := fun r : Prop => ∀ l, (r ∧ l) = False) ?_ _ _ |>.mono fun r h => h _))
    exact fun _ _ l => eq_false fun q => q.1.2 c
  · refine Eq.trans (congrArg (Env.closed.law · True) ?_) (one_guess _ (fun _ => none) (z := (none, x)) (z' := (some true, x)) nofun rfl rfl id)
    simp only [agree, Prog.serve, judging, judge, beneath, stat, Prog.map_eq, Prog.bind_assoc, Prog.bind_eq, Prog.bind_ret_left, Prog.pure_eq]
    simp [c, Prog.bind]
theorem refuses : Fails := fun K₀ K X Y κ _ _ _ _ _ _ F₀ F hashed f x => by
  have e : Env.closed.Pr (aside (fun _ => unif Y) (apart (judged id F₀ (crossed f x : Game κ K Y)))) = _ := congrArg ENNReal.toReal (fails_guess F₀ f x)
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv] at e
  refine ⟨e, fun inj => ?_⟩
  have a := claim_of pair_keys _ _ _ _ _ _ _ plan κ fourSlots id F₀ F hashed (crossed f x) .closed injective_id x
  have b : collision Env.closed (fun x => pure (hashed x)) (toClash (Y := Y) hashed (apart (judged id F₀ (crossed f x : Game κ K Y))) x) = 0 :=
    (pr_sure False ((Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun y _ => by
      exact eq_false fun q : y.1 ≠ y.2 ∧ hashed y.1 = hashed y.2 => q.1 (inj q.2))).trans (if_neg id)
  have c : ((drawAll (κ := κ) (σ := fourSlots)).map (fun w => f (w.2 0).1 (w.2 1).1 (w.2 3).1 ≠ (w.2 1).1) True).toReal / Fintype.card Y ≤
    1 / Fintype.card Y := div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one _ _).trans_eq ENNReal.ofReal_one.symm)) (by positivity)
  dsimp only at a
  linarith
theorem early : Early := fun K₀ K X Y κ _ _ _ _ _ _ F₀ F hashed y => by
  refine ⟨?_, (pr_sure False ?_).trans (if_neg id)⟩
  · rw [chance, real_eq]
    refine (pr_sure False ?_).trans (if_neg id)
    intro w
    exact eq_false fun q => q.2 trivial
  · exact fun _ => eq_false fun q => q.2 (.inr (.inr ⟨_, rfl, rfl⟩))
theorem clashes : Clashes := fun K₀ K X Y κ _ _ _ _ _ _ F₀ F hashed e x₀ => by
  refine ⟨?_, (pr_sure True ?_).trans (if_pos trivial)⟩
  · rw [chance, real_eq]
    refine (pr_sure True fun w => ?_).trans (if_pos trivial)
    show Leaves _ (Prog.via _ _)
    rw [twice, handed_real]
    exact eq_true ⟨⟨by simp only [stream, e], trivial⟩, id⟩
  · rw [toClash, apart_serve]
    refine Leaves.bind (P := fun x => x.1 ≠ x.2 ∧ hashed x.1 = hashed x.2) (Leaves.bind (P := fun r => Clash hashed r.2) (fun w => ?_) fun r h => ?_)
      fun _ h => eq_true h
    · show Leaves _ (_ <$> _)
      rw [twice, handed_cut]
      simp only [agree, Prog.serve, judging, judge, beneath, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
      have one {W : Option Bool × Bool × Bool → Option Y} (z) : Leaves (fun r => r.2 z ≠ none ∧ ∀ u, W u ≠ none → r.2 u ≠ none)
          (lookup W z : Prog Empty (fun _ => Unit) _) := Leaves.and (by
        rcases q : W z with _ | y
        · rw [Exchanges.lookup_none q]; exact fun y => by show Exchanges.setAt W z y z ≠ none; rw [Exchanges.setAt_self]; nofun
        · rw [Exchanges.lookup_some q]; show W z ≠ none; rw [q]; nofun) (lookup_keeps z)
      exact (one _).bind fun r h => (one _).bind fun r' h' => ⟨((false, false), false, true), ⟨_, h'.2 _ h.1⟩, ⟨_, h'.1⟩, nofun, e⟩
    · unfold Clash at h
      show _ ∧ _
      rw [dif_pos h]
      exact h.choose_spec.2.2
theorem meets : Meets := ⟨injective_id, by decide, fun K₀ _ h => by
  have : Nonempty K₀ := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by positivity) h)
  refine ⟨⟨Unit, Unit, K₀, .pure ((), ()), fun _ => (unif K₀).map fun k => (k, k), fun _ c => c⟩, le_of_eq_of_le ?_ (by positivity), fun _ k => ?_⟩
  · rw [Capsule.failure, ← mean_ind_true]
    exact (congrArg _ ((mean_ind_eq_zero ..).2 fun a m => by
      obtain ⟨k, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨c, q, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 q
      cases (PMF.mem_support_pure_iff ..).1 m
      exact fun z => z rfl)).trans rfl
  · rw [PMF.map_comp, show (Prod.snd ∘ fun k : K₀ => (k, k)) = id from rfl, PMF.map_id, unif_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)⟩
end MoulinUnaided.Crossed.Witness
