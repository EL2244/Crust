import MoulinUnaided.Witness.Crossed
/-! # What each part of the exchange protects, and what the layout allows

The setting of `Crossed`: parties 0 and 1 with one host each, and four slots. Two controls show that the party's own encapsulation and the term for the
KEM are needed. Two sessions of one pair show that a host can take two encapsulations, and that two sessions can share a key. -/
noncomputable section
namespace MoulinUnaided.Crossed.Witness
open Classical Common Common.Channels Function Suite
open KeyChain (Context)
open scoped ENNReal
variable {K₀ K X Y : Type} {κ : Capsule K₀}

/-! ## Keys that the network foretells -/
section
variable [Inhabited Y] [AddCommGroup K] (F₀ : K₀ → Half κ fourSlots (Context plan κ fourSlots Unit) → K) (F : K → X ⊕ Unit → Y × K) (hashed : Bool × Bool → X)
/-- The network encapsulates to the KEM key of party 0 itself, hands it this ciphertext and foretells a stream. It takes as the key its own
half plus `g` of the two ciphertexts. -/
def foretell (g : κ.CT → κ.CT → K) (x : Bool × Bool) : Game κ K Y := .ask (.inl (.inr (.inl .keys))) fun ek => .draw (κ.encaps (ek (0 : Fin 2))) fun c =>
  shown 1 fun c₁ => .ask (.inl (.inr (.inr (((), false), (1 : Fin 4), (0 : Fin 2), c.1)))) fun _ => .ask (.inr (false, x)) fun r =>
    .ret (r = stream (π := plan) F hashed (g c₁ c.1 + F₀ c.2 (.inr (.inr ((), true, c₁, c.1)))) () x.1 x)
/-- The game `real` with the half under the side's own secret struck out. -/
def oneHalf (D : Game κ K Y) : Prog Empty (fun _ => Unit) Prop := do
  let (keys, cap) ← sample (drawAll (κ := κ) (σ := fourSlots))
  (gated id D).via fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure fun j => (keys j).1
    | .inl (.inr (.send a)) => pure (cap a).1
    | .inl (.inr (.half j c z)) => pure (F₀ (κ.decaps (keys j).2 c) (.inr (.inl (z, j, c))))
    | .inr ((s, b), p, stored, x) =>
      pure (stream F hashed (F₀ (κ.decaps (keys p.host).2 (p.from !b)) (.inr (.inr (plan.origin s, !b, p.both)))) s stored x)
end
/-- **The party's own encapsulation is needed.** Under any KEM, the network foretells a stream under a key from the received ciphertext alone.
Under the real key it does so only by a guess, but for the terms of the keys. -/
def Falls : Prop := Always fun _ _ _ Y κ _ _ _ _ _ _ F₀ F hashed => ∀ x, let D := foretell F₀ F hashed (fun _ _ => 0) x
  1 - κ.failure ≤ Env.closed.Pr (oneHalf F₀ F hashed D) ∧ (Injective hashed →
    chance id F₀ F hashed D .closed ≤ 1 / Fintype.card Y + faults κ fourSlots + terms id F₀ F hashed D .closed)
/-- **The term for the KEM is needed.** If ciphertexts show their secrets, the network foretells a stream under the real key. -/
def Leaky : Prop := Always fun K₀ _ _ _ κ _ _ _ _ _ _ F₀ F hashed => ∀ (leak : κ.CT → K₀) x, (∀ d c, κ.decaps d c = leak c) →
  1 - 2 * κ.failure ≤ chance id F₀ F hashed (foretell F₀ F hashed (fun c₁ c => F₀ (leak c₁) (.inr (.inr ((), false, c₁, c)))) x) .closed

/-! ## Two sessions of one pair -/
/-- Two sessions of the parties 0 and 1 on one task, such as a try and its retry. An input names its session and whether it takes the stored key. -/
@[reducible] def tries : KeyChain.Plan := ⟨Bool × Bool, Bool, Unit, Fin 2, Bool, some, fun _ => (), fun _ => (0, 1), id⟩
abbrev Tries (κ : Capsule K₀) (K Y : Type) := Reader tries κ fourSlots Empty (fun _ => Unit) Unit K Y
/-- Side `b` of session `s`, on its host `u`, sends slot `a` and gets the ciphertext of slot `a'`. -/
def hand (s b : Bool) (u : Fin 2) (a a' : Fin 4) (p : Tries κ K Y) : Tries κ K Y :=
  .ask (.inl (.inr (.inl (.send a')))) fun c => .ask (.inl (.inr (.inr ((s, b), a, u, c)))) fun _ => p
/-- Party 0 reads `x` and party 1 reads `x'`. What follows learns whether they agree. -/
def echo (x x' : Bool × Bool) (p : Prop → Tries κ K Y) : Tries κ K Y := .ask (.inr (false, x)) fun r => .ask (.inr (true, x')) fun r' => p (r = r')
/-- Both sessions on true ciphertexts, so that each host gets two encapsulations, with an echo in each. -/
def retried (d : Bool) : Tries κ K Y := hand false false 0 1 0 <| hand false true 1 0 1 <| hand true false 0 3 2 <| hand true true 1 2 3 <|
  echo (false, d) (false, d) fun P => echo (true, d) (true, d) fun P' => .ret (P ∧ P')
/-- Party 0 acts in the first session and party 1 in the second, and each gets the ciphertext of the other. -/
def across : Tries κ K Y := hand false false 0 1 0 <| hand true true 1 0 1 <| echo (false, false) (true, false) .ret
/-- **A host can take two encapsulations, and two sessions can share a key.** Both echoes pass unless a decapsulation fails. Across two sessions
the run is not lost, and two inputs with one hash read one stream. -/
def Twice : Prop := ∀ (K₀ K X Y : Type) (κ : Capsule K₀) [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀]
  (F₀ : K₀ → Half κ fourSlots (Context tries κ fourSlots Unit) → K) (F : K → X ⊕ Bool → Y × K) (hashed : Bool × Bool → X),
  (∀ d, 1 - 4 * κ.failure ≤ chance id F₀ F hashed (retried d) .closed) ∧
  (hashed (false, false) = hashed (true, false) → 1 - 4 * κ.failure ≤ chance id F₀ F hashed across .closed)
/-- **Limits of the layout**, for any plan. Once the slots to the host of its peer are spent, a side gets no key. All sides that encapsulate to
one host name one peer. -/
def Spent : Prop := ∀ (K₀ : Type) (π : KeyChain.Plan) (κ : Capsule K₀) (σ : Slots) (party : Fin σ.U → π.Id) (T T' : Side π → Option (Held κ σ)) s a u,
  ((∀ t, party (σ.host t) = s.peer.owner → ∃ s', ∃ p ∈ T s', p.slot = t) → ¬ Free party T s a u) ∧
  ∀ s' a' u', Free party T s a u → Free party T' s' a' u' → σ.host a = σ.host a' → s.peer.owner = s'.peer.owner

/-! ## Proofs -/
theorem fails_own (j : Fin fourSlots.U) : mean (drawAll (κ := κ) (σ := fourSlots)) (fun w => mean (κ.encaps (w.1 j).1) fun c =>
    ind (κ.decaps (w.1 j).2 c.1 ≠ c.2)) = .ofReal κ.failure := by
  rw [Capsule.failure, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true, mean_drawAll, mean_each_update _ j]
  refine (mean_congr _ fun k _ => ?_).trans (mean_bind ..).symm
  refine Eq.trans ?_ (mean_bind ..).symm
  simp only [update_self, mean_const]
  exact mean_congr _ fun c _ => (mean_pure _ ind).symm
theorem pr_two {A B : Type} (d : PMF A) (e : A → PMF B) {p : A → B → Prog Empty (fun _ => Unit) Prop} (bad : A → B → Prop) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ a b, ¬ bad a b → Leaves id (p a b)) (hb : mean d (fun a => mean (e a) fun b => ind (bad a b)) ≤ .ofReal ε) :
    1 - ε ≤ Env.closed.Pr (.draw d fun a => .draw (e a) (p a)) := by
  have a := KeyChain.pr_unless Env.closed (d.bind fun a => (e a).map (a, ·)) (p := fun _ => .ret True) (q := fun z => p z.1 z.2)
    (fun z => bad z.1 z.2) fun z ok => le_sure (h _ _ ok) _
  rw [pr_sure True (by exact fun _ => rfl), if_pos trivial, ← mean_ind_true, mean_map, mean_bind] at a
  simp only [mean_map] at a
  have b := ENNReal.toReal_le_of_le_ofReal h0 hb
  have c : Env.closed.Pr (sample (d.bind fun a => (e a).map (a, ·)) >>= fun z => p z.1 z.2) = Env.closed.Pr (.draw d fun a => .draw (e a) (p a)) := by
    refine congrArg ENNReal.toReal ((law_sample ..).trans (.trans ?_ (law_sample (E := Env.closed) d fun a => .draw (e a) (p a)).symm))
    rw [mean_bind]
    exact mean_congr _ fun a _ => (mean_map ..).trans (law_sample (E := Env.closed) (e a) (p a)).symm
  linarith
theorem leaky : Leaky := fun K₀ K X Y κ _ _ _ _ _ _ F₀ F hashed leak x h => by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  rw [chance, real_eq]
  refine (pr_two (drawAll (κ := κ) (σ := fourSlots)) (fun w => κ.encaps (w.1 (0 : Fin 2)).1) (fun w c =>
    κ.decaps (w.1 (fourSlots.host 1)).2 (w.2 1).1 ≠ (w.2 1).2 ∨ κ.decaps (w.1 (0 : Fin 2)).2 c.1 ≠ c.2) (by positivity) (fun w c ok => ?_) ?_).trans_eq rfl
  · push Not at ok
    simp only [shown, Prog.serve, gate, if_pos free₀, Prog.bind, Prog.via, keyed, Prog.pure_eq, Option.bind_some,
      update_self, Option.map_some, held, Held.from, Bool.false_eq_true, if_false, Bool.not_false, if_true]
    refine ⟨?_, id⟩
    rw [← ok.1, ← ok.2, h]
  · refine (mean_mono _ fun w _ => mean_ind_or_le ..).trans ?_
    simp only [mean_const, mean_add]
    rw [fails, fails_own, two_mul, ENNReal.ofReal_add f0 f0]
theorem falls : Falls := fun K₀ K X Y κ _ _ _ _ _ _ F₀ F hashed x => by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  refine ⟨(pr_two (drawAll (κ := κ) (σ := fourSlots)) (fun w => κ.encaps (w.1 (0 : Fin 2)).1) (fun w c =>
    κ.decaps (w.1 (0 : Fin 2)).2 c.1 ≠ c.2) f0 (fun w c ok => ?_) (fails_own _).le).trans_eq rfl, fun inj => ?_⟩
  · simp only [shown, Prog.serve, gate, if_pos free₀, Prog.bind, Prog.via, Prog.pure_eq, Option.bind_some,
      update_self, Option.map_some, held, Held.from, Bool.false_eq_true, if_false, Bool.not_false, if_true]
    refine ⟨?_, id⟩
    rw [← not_not.1 ok, zero_add]
  have a := claim_of pair_keys _ _ _ _ _ _ _ plan κ fourSlots id F₀ F hashed (foretell F₀ F hashed (fun _ _ => 0) x) .closed injective_id x
  have b : collision Env.closed (fun x => pure (hashed x)) (toClash (Y := Y) hashed (apart (judged id F₀ (foretell F₀ F hashed (fun _ _ => 0) x))) x) = 0 :=
    (pr_sure False ((Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun y _ => by
      exact eq_false fun q : y.1 ≠ y.2 ∧ hashed y.1 = hashed y.2 => q.1 (inj q.2))).trans (if_neg id)
  have c : Env.closed.law (aside (fun _ => unif Y) (apart (judged id F₀ (foretell F₀ F hashed (fun _ _ => 0) x)))) True ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    rw [aside, apart_serve, _root_.map_bind, law_sample]
    refine mean_le _ fun w _ => (law_sample (E := Env.closed) (κ.encaps (w.1 (0 : Fin 2)).1) _).trans_le (mean_le _ fun c _ => ?_)
    simp only [shown, Prog.serve, judging, judge, if_pos free₀, Prog.bind, Prog.map_eq, beneath, KeyChain.publicSide, Prog.pure_eq,
      Option.not_mem_none, false_and, exists_false, if_false, Under.init, Prog.bind_assoc]
    rw [Exchanges.lookup_none rfl]
    generalize stream (π := plan) F hashed _ () x.1 x = v
    refine (law_sample (E := Env.closed) (unif Y) _).trans_le ((mean_mono _ fun y _ => ?_).trans_eq ((mean_ind_eq _ (b := v)).trans (unif_apply ..)))
    rw [← Env.ofReal_pr, pr_sure (y = v) (by exact propext ⟨And.left, (⟨·, id⟩)⟩)]
    by_cases e : y = v <;> simp [e, ind]
  have d := ENNReal.toReal_mono (by simp) c
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at d
  dsimp only at a
  unfold Env.Pr at a
  linarith
theorem twice_passes : Twice := fun K₀ K X Y κ _ _ _ _ _ _ F₀ F hashed => by
  have sure {D : Tries κ K Y} (h : ∀ w : _ × (Fin fourSlots.n → κ.CT × K₀), (∀ a, κ.decaps (w.1 (fourSlots.host a)).2 (w.2 a).1 = (w.2 a).2) →
      Leaves id ((gated id D).via (keyed F hashed F₀ w fun _ p => (w.2 p.slot).2))) : 1 - 4 * κ.failure ≤ chance id F₀ F hashed D .closed := by
    have a := KeyChain.pr_unless Env.closed (drawAll (κ := κ) (σ := fourSlots)) (p := fun _ => .ret True)
      (fun w => ∃ a, κ.decaps (w.1 (fourSlots.host a)).2 (w.2 a).1 ≠ (w.2 a).2) fun w ok => le_sure (h w fun a => not_not.1 fun n => ok ⟨a, n⟩) _
    rw [pr_sure True (by exact fun _ => rfl), if_pos trivial, ← real_eq] at a
    have b := failures κ fourSlots
    unfold chance; push_cast at b; linarith
  have step (w) {s b u a a' p T l} (f : Free (π := tries) id T (s, b) a u) :
      ((fun r => r.1 ∧ ¬ r.2.2) <$> (hand s b u a a' p : Tries κ K Y).serve (gate id) (T, l)).via (keyed F hashed F₀ w fun _ p => (w.2 p.slot).2) =
      ((fun r => r.1 ∧ ¬ r.2.2) <$> p.serve (gate id) (put T (s, b) (held (π := tries) (s, b) a u (w.2 a).1 (w.2 a').1), l)).via
        (keyed F hashed F₀ w fun _ p => (w.2 p.slot).2) := by
    simp only [hand, Prog.serve, gate, if_pos f, Prog.bind, Prog.map_eq, Prog.via, keyed, Prog.pure_eq]; rfl
  have free {T : Holds tries κ fourSlots} {s a u} (h : T s = none) (e : u = s.owner ∧ fourSlots.host a = s.peer.owner ∧ fourSlots.host a ≠ u)
      (n : ∀ s', ((T s').map (·.slot) ≠ some a)) : Free (π := tries) id T s a u :=
    ⟨h, e.1, e.2.1, e.2.2, fun s' p m c => n s' (by rw [m, ← c]; rfl)⟩
  refine ⟨fun d => sure fun w ok => ?_, fun e => sure fun w ok => ?_⟩
  all_goals
    rw [gated]
    first | rw [retried] | rw [across]
    repeat rw [step w (free (by simp [put_apply]) (by decide) (by rintro ⟨_ | _, _ | _⟩ <;> simp [put_apply, held] <;> decide))]
    simp only [echo, Prog.serve, gate, Option.bind_some, put_apply, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_true, and_false,
      false_and, if_true, if_false, Option.map_some, Prog.bind, Prog.map_eq, Prog.via, keyed, Prog.pure_eq, held, Held.from, Bool.not_false, Bool.not_true]
    have o₀ : κ.decaps (w.1 0).2 (w.2 0).1 = _ := ok (0 : Fin 4); have o₁ : κ.decaps (w.1 1).2 (w.2 1).1 = _ := ok (1 : Fin 4)
    have o₂ : κ.decaps (w.1 0).2 (w.2 2).1 = _ := ok (2 : Fin 4); have o₃ : κ.decaps (w.1 1).2 (w.2 3).1 = _ := ok (3 : Fin 4)
  · exact ⟨⟨by rw [o₀, o₁, add_comm], by rw [o₂, o₃, add_comm]⟩, id⟩
  · exact ⟨by simp only [stream, o₀, o₁, e, Bool.false_eq_true, if_false]; rw [add_comm], id⟩
theorem spent : Spent := fun _ _ _ _ _ _ _ _ a _ =>
  ⟨fun h f => let ⟨s', p, m, e⟩ := h a f.2.2.1; f.2.2.2.2 s' p m e, fun _ _ _ f f' e => by rw [← f.2.2.1, ← f'.2.2.1, e]⟩
end MoulinUnaided.Crossed.Witness
