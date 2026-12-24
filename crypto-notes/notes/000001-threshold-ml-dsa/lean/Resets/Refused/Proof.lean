import Resets.Refused.Statement
import Resets.Refused.Logs
import Resets.Refused.Unfitted
import Resets.Proof.Named
/-! # The last steps of the compilers, on logs with voided commands -/
noncomputable section
namespace Resets.Refused.Proof
open Classical Function Common Common.Threshold Finset
open scoped ENNReal

theorem guarded : Guarded := by
  intro τ O RO P U f E C R
  refine ⟨fun A l => ?_, fun β secret A => guarded_le C f R A _ _ fun a g gb e m k s => ?_⟩
  · have key : ∀ (W : Log (P.guarded U) → Forgery τ → Prop) (W' : Log P.plain → Forgery τ → Prop),
        (∀ w w' a, Match w w' → W w a → W' w' a) →
        (Model.static f).adv E C (within ((Model.static f).forged l W).voided) A ≤
          (Model.static f).adv E C ((Model.static f).forged l W').voided (unguard C A) := fun W W' hW =>
      guarded_le C f R A _ _ fun a g gb e m _ s => by
        simp only [Goal.voided, voided_pub, Model.forged, Model.valid, mean_lawWith_seq, mean_lawWith_pure, e]
        exact mean_mono _ fun _ _ => ind_mono fun y => ⟨⟨y.1.1, m.voided.protects f y.1.2⟩, hW _ _ _ m.voided y.2⟩
    exact ⟨key _ _ fun w w' a m => m.new f fun _ _ => m.approved,
      key _ _ fun w w' a m => m.new f fun c r => (m.answered c r).1,
      key _ _ fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)⟩
  · simp only [Goal.voided, Model.recovered, mean_lawWith_pure, k]
    exact ind_mono fun y => ⟨m.voided.protects f y.1, y.2⟩
theorem keyed : Keyed := by
  intro τ O RO P U K T _ _ _ _ _ f E C q Q R
  obtain ⟨g1, g2⟩ := guarded τ O RO P U f E C R
  refine ⟨fun A l L => ?_, fun β secret A L => le_trans (keyed_le C f A (fun _ _ => pure True) L
    (fun a w s => (Model.static f).Protects w.voided false a.1 ∧ secret s a.1 a.2)
    (fun a w s => (Model.static f).Protects w.voided false a.1 ∧ secret s a.1 a.2) (fun a g => ?_) (fun a g => ?_)
    fun a w w' s m y => ⟨m.voided.protects f y.1, y.2⟩) (add_le_add (g2 β secret (unkey C A)) le_rfl)⟩
  · have key : ∀ (W : Log (P.keyed U K T) → Forgery τ → Prop) (W' : Log (P.guarded U) → Forgery τ → Prop),
        (∀ w w' a, Match w w' → W w a → W' w' a) →
        keyedAdv C (.static f) E (withinTags ((Model.static f).forged l W).voided) A ≤
          (Model.static f).adv E C (within ((Model.static f).forged l W').voided) (unkey C A) +
            (q / Fintype.card K + Q / Fintype.card T) := fun W W' hW =>
      keyed_le C f A (fun a pub => P.verify pub a.origin.key a.msg a.sig) L
        (fun a w _ => (Model.static f).Protects w.voided (strictAt l) a.origin ∧ W w.voided a)
        (fun a w _ => (Model.static f).Protects w.voided (strictAt l) a.origin ∧ W' w.voided a)
        (fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        (fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        fun a w w' _ m y => ⟨m.voided.protects f y.1, hW _ _ _ m.voided y.2⟩
    obtain ⟨h1, h2, h3⟩ := g1 (unkey C A) l
    refine ⟨le_trans (key _ (fun w => (Model.static f).New w w.Approved false l) ?_) (add_le_add h1 le_rfl),
      le_trans (key _ (fun w => (Model.static f).New w w.Answered true l) ?_) (add_le_add h2 le_rfl),
      le_trans (key _ (fun w a => ∀ y, (Model.static f).New w (w.Released y) true l a) ?_) (add_le_add h3 le_rfl)⟩
    exacts [fun w w' a m => m.new f fun _ _ => m.approved, fun w w' a m => m.new f fun c r => (m.answered c r).1,
      fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)]
  all_goals exact congrArg Prog.ret (true_and _).symm
theorem sealed : Sealed := by
  intro τ O RO P U lead f ν C
  refine ⟨fun A l hA => ?_, fun β secret A hA => sealed_le ν C f A hA (fun _ _ => pure True)
    (fun a w s => (Model.static f).Protects w.voided false a.1 ∧ secret s a.1 a.2)
    (fun a w s => (Model.static f).Protects w.voided false a.1 ∧ secret s a.1 a.2) (fun a g => ?_) (fun a g => ?_)
    fun a w w' s m y => ⟨m.voided.protects f y.1, y.2⟩⟩
  · have key : ∀ (W : Log (P.sealed U lead) → Forgery τ → Prop) (W' : Log P.plain → Forgery τ → Prop),
        (∀ w w' a, Match w w' → W w a → W' w' a) →
        (Model.static f).adv (.random (wide ν P U)) C (withinSeals ((Model.static f).forged l W).voided) A ≤
          (Model.static f).adv (.random ν) C ((Model.static f).forged l W').voided (unwrap C A) := fun W W' hW =>
      sealed_le ν C f A hA (fun a pub => P.verify pub a.origin.key a.msg a.sig)
        (fun a w _ => (Model.static f).Protects w.voided (strictAt l) a.origin ∧ W w.voided a)
        (fun a w _ => (Model.static f).Protects w.voided (strictAt l) a.origin ∧ W' w.voided a)
        (fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        (fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        fun a w w' _ m y => ⟨m.voided.protects f y.1, hW _ _ _ m.voided y.2⟩
    exact ⟨key _ _ fun w w' a m => m.new f fun _ _ => m.approved,
      key _ _ fun w w' a m => m.new f fun c r => (m.answered c r).1,
      key _ _ fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)⟩
  all_goals exact congrArg Prog.ret (true_and _).symm
theorem padded : Padded := by
  intro τ O RO P U K T _ _ _ _ _ _ _ lead tell f ν C q q' hq ht
  obtain ⟨g1, g2⟩ := sealed τ O RO P U lead f ν C
  have blind : ∀ {α : Type} (A : Adversary (P.padded U K T lead tell) α), Blind C (unpad C A) := fun A =>
    unpad_calls A (fun _ => false) _ (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      fun _ => Prog.Calls.none _ 0
  refine ⟨fun A l hA => ?_, fun β secret A hA => le_trans (padded_le f A (fun _ _ => pure True) hq ht hA
    (fun a w s => (Model.static f).Protects w.voided false a.1 ∧ secret s a.1 a.2)
    (fun a w s => (Model.static f).Protects w.voided false a.1 ∧ secret s a.1 a.2) (fun a g => ?_) (fun a g => ?_)
    fun a w w' s m y => ⟨m.voided.protects f y.1, y.2⟩) (add_le_add (g2 β secret _ (blind A)) le_rfl)⟩
  · have key : ∀ (W : Log (P.padded U K T lead tell) → Forgery τ → Prop) (W' : Log (P.sealed U lead) → Forgery τ → Prop),
        (∀ w w' a, Loose w w' → W w a → W' w' a) →
        paddedAdv C (.static f) ν (withinPads ((Model.static f).forged l W).voided) A ≤
          (Model.static f).adv (.random (wide ν P U)) C (withinSeals ((Model.static f).forged l W').voided) (unpad C A) +
            (q / Fintype.card K + q' / Fintype.card T) := fun W W' hW =>
      padded_le f A (fun a pub => P.verify pub a.origin.key a.msg a.sig) hq ht hA
        (fun a w _ => (Model.static f).Protects w.voided (strictAt l) a.origin ∧ W w.voided a)
        (fun a w _ => (Model.static f).Protects w.voided (strictAt l) a.origin ∧ W' w.voided a)
        (fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        (fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        fun a w w' _ m y => ⟨m.voided.protects f y.1, hW _ _ _ m.voided y.2⟩
    obtain ⟨s1, s2, s3⟩ := g1 (unpad C A) l (blind A)
    refine ⟨le_trans (key _ (fun w => (Model.static f).New w w.Approved false l) ?_) (add_le_add s1 le_rfl), fun hl =>
      ⟨le_trans (key _ (fun w => (Model.static f).New w w.Answered true l) ?_) (add_le_add s2 le_rfl),
        le_trans (key _ (fun w a => ∀ y, (Model.static f).New w (w.Released y) true l a) ?_) (add_le_add s3 le_rfl)⟩⟩
    exacts [fun w w' a m => m.new f (fun _ _ => m.approved) (.inl rfl),
      fun w w' a m => m.new f (fun c r ⟨y, e⟩ => ⟨y, m.release e⟩) (.inr hl),
      fun w w' a m x y => m.new f (fun c r => m.release) (.inr hl) (x y)]
  all_goals exact congrArg Prog.ret (true_and _).symm
section
open Prehash
variable {τ : Types} {O Z N D β : Type} {RO : O → Type} {W : Z → Type} [Fintype D] [Nonempty D]
  {S : Scheme τ (O ⊕ Z × N) (Two RO (At W N))} (f : Committee τ → ℕ) (μ : (z : Z) → PMF (W z)) {P : Sessions τ O RO} {U : Headers τ}
theorem forged_le (one : Once f S) (E : Env O RO) (C : Finset τ.Id) (A : Adversary (digested D S) (Forgery τ)) {q s : ℕ}
    (hA : Capped A q s) (hv : ∀ p k m s, S.verify p k m s = onOracles (P.verify p k m s)) (read : Log S → Log (P.guarded U))
    (l : Fin 5) (V' : Log (digested D S) → Forgery τ → Prop) (V : Log S → Forgery τ → Prop)
    (hV : ∀ w w' a, Match w w' → V' w a → V w' a) :
    shortAdv μ (.static f) E C (withinDigests read ((Model.static f).forged l V').voided) A ≤
      E.Pr (aside (fun p : Z × N => μ p.1) ((Model.static f).game C (fun a g => do
        pure ((← ((Model.static f).forged l V).voided a g) ∧ Budget (read g.log))) (lengthen μ A))) + (q + s) ^ 2 / Fintype.card D :=
  digested_le f μ one E C A hA (fun a pub => P.verify pub a.origin.key a.msg a.sig)
    (fun a g => (Model.static f).Protects g.log.voided (strictAt l) a.origin ∧ V g.log.voided a ∧ Budget (read g.log))
    (fun a g => (Model.static f).Protects g.log.voided (strictAt l) a.origin ∧ V' g.log.voided a ∧ Budget (read (long g.log)))
    (fun _ g y => ⟨(long_match g.log).voided.protects f y.1, hV _ _ _ (long_match g.log).voided y.2.1, y.2.2⟩)
    (fun a g => by simp only [withinDigests, Goal.voided, voided_pub, Model.forged, Model.valid, hv, shorten_onOracles, LawfulMonad.bind_assoc, pure_bind,
      map_eq_pure_bind, and_assoc])
    fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, hv, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc]
theorem recovered_le (one : Once f S) (E : Env O RO) (C : Finset τ.Id) (A : Adversary (digested D S) (Holding τ × β)) {q s : ℕ}
    (hA : Capped A q s) (read : Log S → Log (P.guarded U)) (secret : (τ.Id → S.State) → Holding τ → β → Prop) :
    shortAdv μ (.static f) E C (withinDigests read ((Model.static f : Model (digested D S)).recovered fun g => secret g.state).voided) A ≤
      E.Pr (aside (fun p : Z × N => μ p.1) ((Model.static f).game C (fun a g => do
        pure ((← ((Model.static f).recovered fun g => secret g.state).voided a g) ∧ Budget (read g.log))) (lengthen μ A))) +
        (q + s) ^ 2 / Fintype.card D :=
  digested_le f μ one E C A hA (fun _ _ => pure True)
    (fun a g => ((Model.static f).Protects g.log.voided false a.1 ∧ secret g.state a.1 a.2) ∧ Budget (read g.log))
    (fun a g => ((Model.static f).Protects g.log.voided false a.1 ∧ secret g.state a.1 a.2) ∧ Budget (read (long g.log)))
    (fun _ g y => ⟨⟨(long_match g.log).voided.protects f y.1.1, y.1.2⟩, y.2⟩)
    (fun _ _ => congrArg Prog.ret (true_and _).symm) fun _ _ => congrArg Prog.ret (true_and _).symm
end
theorem keyedDigests : KeyedDigests := by
  intro τ O RO P U K T D _ _ _ _ _ _ _ f E C q s R S G M μ ε
  obtain ⟨g1, g2⟩ := keyed τ O RO P U K T f E C q s R
  have lim : ∀ {α : Type} (A : Adversary S α), Capped A q s → Limited (lengthen μ A) q s := fun A hA x =>
    ⟨lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ y => y) (fun _ _ _ y => y) (fun _ => rfl) (fun _ _ => rfl)
      (fun x => (hA x).1) x, lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ y => y) (fun _ _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun x => (hA x).2) x⟩
  have join : ∀ {a b c : ℝ}, a ≤ b + (q + s) ^ 2 / Fintype.card D → b ≤ c + (q / Fintype.card K + s / Fintype.card T) →
    a ≤ c + ε := fun h1 h2 => by simp only [ε]; linarith
  refine ⟨fun A l hA => ?_, fun β secret A hA => join (recovered_le f μ (keyed_once f) E C A hA untagged
    fun st => secret fun i => (st i).1.store) (g2 β secret _ (lim A hA))⟩
  obtain ⟨h1, h2, h3⟩ := g1 _ l (lim A hA)
  have key := forged_le f μ (keyed_once f) E C A hA (fun _ _ _ _ => rfl) untagged l
  refine ⟨join (key _ (fun w => (Model.static f).New w w.Approved false l) ?_) h1,
    join (key _ (fun w => (Model.static f).New w w.Answered true l) ?_) h2,
    join (key _ (fun w a => ∀ y, (Model.static f).New w (w.Released y) true l a) ?_) h3⟩
  exacts [fun w w' a m => m.new f fun _ _ => m.approved, fun w w' a m => m.new f fun c r => (m.answered c r).1,
    fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)]
theorem paddedDigests : PaddedDigests := by
  intro τ O RO P U K T D _ _ _ _ _ _ _ _ _ lead tell f ν C q s hq ht S G M μ E ε
  obtain ⟨g1, g2⟩ := padded τ O RO P U K T lead tell f ν C q q hq ht
  have lim : ∀ {α : Type} (A : Adversary S α), Capped A q s → Bounded (lengthen μ A) q q := fun A hA x =>
    ⟨lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ _ => rfl) (fun _ _ _ y => y) (fun _ => rfl) (fun _ _ => rfl)
      (fun x => (hA x).1) x, lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ _ => rfl) (fun _ _ _ y => y) (fun _ => rfl)
      (fun _ _ => rfl) (fun x => (hA x).1) x⟩
  have join : ∀ {a b c : ℝ}, a ≤ b + (q + s) ^ 2 / Fintype.card D → b ≤ c + (q / Fintype.card K + q / Fintype.card T) →
    a ≤ c + ε := fun h1 h2 => by simp only [ε]; linarith
  refine ⟨fun A l hA => ?_, fun β secret A hA => join (recovered_le f μ (padded_once f lead tell) E C A hA unpadded
    fun st => secret fun i => (st i).1.store) (g2 β secret _ (lim A hA))⟩
  obtain ⟨h1, h2⟩ := g1 _ l (lim A hA)
  have key := forged_le f μ (padded_once f lead tell) E C A hA (fun _ _ _ _ => rfl) unpadded l
  refine ⟨join (key _ (fun w => (Model.static f).New w w.Approved false l) ?_) h1, fun hl =>
    ⟨join (key _ (fun w => (Model.static f).New w w.Answered true l) ?_) (h2 hl).1,
      join (key _ (fun w a => ∀ y, (Model.static f).New w (w.Released y) true l a) ?_) (h2 hl).2⟩⟩
  exacts [fun w w' a m => m.new f fun _ _ => m.approved, fun w w' a m => m.new f fun c r => (m.answered c r).1,
    fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)]
section
variable {τ : Types} {O I β : Type} {RO : O → Type} [Fintype I] [Nonempty I] {P : Sessions τ O RO} {code : I ↪ ℕ}
  {C : Finset τ.Id} (f : Committee τ → ℕ)
theorem named_forged (E : Env O RO) (A : Adversary (P.named code).plain (Forgery τ)) {q s : ℕ} (hA : Counted A q s) (l : Fin 5) :
    let G : Model (P.named code).plain := .static f; let M : Model P.plain := .static f
    let ε : ℝ := (q + s) ^ 2 / Fintype.card I
    G.adv (beside I E) C (G.unapproved l).voided A ≤ M.adv E C (M.unapproved l).voided (rename C A) + ε ∧
    G.adv (beside I E) C (G.unanswered l).voided A ≤ M.adv E C (M.unanswered l).voided (rename C A) + ε ∧
    G.adv (beside I E) C (G.unreleased l).voided A ≤ M.adv E C (M.unreleased l).voided (rename C A) + ε := by
  have key : ∀ (W' : Log (P.named code).plain → Forgery τ → Prop) (W : Log P.plain → Forgery τ → Prop),
      (∀ w w' a, Match w w' → W' w a → W w' a) → (Model.static f).adv (beside I E) C ((Model.static f).forged l W').voided A ≤
        (Model.static f).adv E C ((Model.static f).forged l W).voided (rename C A) + (q + s) ^ 2 / Fintype.card I := fun W' W hW =>
    named_le f E A hA (fun a pub => P.verify pub a.origin.key a.msg a.sig)
      (fun a g => (Model.static f).Protects g.log.voided (strictAt l) a.origin ∧ W g.log.voided a)
      (fun a g => (Model.static f).Protects g.log.voided (strictAt l) a.origin ∧ W' g.log.voided a)
      (fun _ _ _ m _ y => ⟨m.voided.protects f y.1, hW _ _ _ m.voided y.2⟩)
      (fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
      fun a g => by simp only [Goal.voided, voided_pub, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc]
  exact ⟨key _ _ fun w w' a m => m.new f fun _ _ => m.approved, key _ _ fun w w' a m => m.new f fun c r => (m.answered c r).1,
    key _ _ fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)⟩
theorem named_recovered (E : Env O RO) (A : Adversary (P.named code).plain (Holding τ × β)) {q s : ℕ} (hA : Counted A q s)
    (secret : (τ.Id → P.Store) → Holding τ → β → Prop) :
    let G : Model (P.named code).plain := .static f; let M : Model P.plain := .static f
    G.adv (beside I E) C (G.recovered fun g => secret fun i => (g.state i).1).voided A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1).voided (rename C A) + (q + s) ^ 2 / Fintype.card I :=
  named_le f E A hA (fun _ _ => pure True)
    (fun a g => (Model.static f).Protects g.log.voided false a.1 ∧ secret (fun i => (g.state i).1) a.1 a.2)
    (fun a g => (Model.static f).Protects g.log.voided false a.1 ∧ secret (fun i => (g.state i).1) a.1 a.2)
    (fun _ _ _ m k y => ⟨m.voided.protects f y.1, by simp only [k]; exact y.2⟩)
    (fun _ _ => congrArg Prog.ret (true_and _).symm) fun _ _ => congrArg Prog.ret (true_and _).symm
end
theorem keyedNamed : KeyedNamed := by
  intro τ O RO P U K T D I _ _ _ _ _ _ _ _ _ code f E C q s R S G M μ E' ε
  obtain ⟨g1, g2⟩ := keyedDigests τ _ _ (P.named code) U K T D f E' C q s (repeats_beside R)
  obtain ⟨-, -, g3⟩ := keyedDigests_holds τ _ _ (P.named code) U K T D f E' C q s (repeats_beside R)
  have join : ∀ {a b c : ℝ}, a ≤ b + (q / Fintype.card K + s / Fintype.card T + (q + s) ^ 2 / Fintype.card D) →
    b ≤ c + (q + s) ^ 2 / Fintype.card I → a ≤ c + ε := fun h1 h2 => by simp only [ε]; linarith
  refine ⟨fun A l hA => ?_, fun β secret A hA => join (g2 β secret A hA.capped)
    (named_recovered (P := P) (code := code) f E _ (hA.cheap (g3 _ A)) secret)⟩
  obtain ⟨h1, h2, h3⟩ := g1 A l hA.capped
  obtain ⟨k1, k2, k3⟩ := named_forged (P := P) (code := code) (C := C) f E _ (hA.cheap (g3 _ A)) l
  exact ⟨join h1 k1, join h2 k2, join h3 k3⟩
theorem paddedNamed : PaddedNamed := by
  intro τ O RO P U K T D I _ _ _ _ _ _ _ _ _ _ _ code lead tell f ν C q s hq ht S G M μ E E' ε
  obtain ⟨g1, g2⟩ := paddedDigests τ _ _ (P.named code) U K T D lead tell f (idLaw ν) C q s hq ht
  obtain ⟨-, -, g3⟩ := paddedDigests_holds τ _ _ (P.named code) U K T D lead tell f (idLaw ν) C q s hq ht
  simp only [shortAdv, Model.adv, ← beside_random] at g1 g2
  have join : ∀ {a b c : ℝ}, a ≤ b + (q / Fintype.card K + q / Fintype.card T + (q + s) ^ 2 / Fintype.card D) →
    b ≤ c + (q + s) ^ 2 / Fintype.card I → a ≤ c + ε := fun h1 h2 => by simp only [ε]; linarith
  refine ⟨fun A l hA => ?_, fun β secret A hA => join (g2 β secret A hA.capped)
    (named_recovered (P := P) (code := code) f E _ (hA.cheap (g3 _ A)) secret)⟩
  obtain ⟨h1, h2⟩ := g1 A l hA.capped
  obtain ⟨k1, k2, k3⟩ := named_forged (P := P) (code := code) (C := C) f E _ (hA.cheap (g3 _ A)) l
  exact ⟨join h1 k1, fun hl => ⟨join (h2 hl).1 k2, join (h2 hl).2 k3⟩⟩
theorem below : Below := fun τ O α RO P f E C win B u => by
  have deaf : (Model.static f : Model P.plain).Deaf :=
    ⟨fun i run x => funext fun c => funext fun s => by simp only [u i], fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have c := (Common.Threshold.Refused.Proof.swapCounts τ O α RO P.plain).1 B
  exact ⟨Common.Threshold.Refused.Proof.swapExact _ _ _ _ _ _ deaf E C win B, fun n =>
    ⟨fun h x => ((c x).1 _ n fun _ _ _ => rfl).2 (h x), fun h x => ((c x).1 _ n fun _ _ _ => rfl).2 (h x)⟩⟩
theorem composed : Composed := fun τ O RO P U f E C A l R u => by
  obtain ⟨b, c⟩ := below τ O _ RO P f E C ((Model.static f : Model P.plain).unapproved l) (unguard C A) u
  have c0 := (guarded_holds τ O RO P U f E C R).2.2 _ A
  exact ⟨b ▸ ((guarded τ O RO P U f E C R).1 A l).1, fun n => ⟨fun h => (c n).1 ((c0 n).1 h), fun h => (c n).2 ((c0 n).2 h)⟩⟩
theorem above {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S)
    {chance : {α : Type} → Goal S α → Adversary S α → ℝ}
    (mono : ∀ {α : Type} (win win' : Goal S α) A, (∀ a g, (win a g).Le (win' a g)) → chance win A ≤ chance win' A) : Above M chance := by
  have forged (l) {W : Log S → Forgery τ → Prop} (h : ∀ w f, W w f → W w.voided f) (a g) :
      (M.forged l W a g).Le ((M.forged l W).voided a g) := by
    simp only [Goal.voided, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, Common.Threshold.Refused.Proof.protects_voided b⟩, h _ _ c⟩
  open Common.Threshold.Refused.Proof in
  exact ⟨fun A l => ⟨mono _ _ A (forged l fun w f n => by rw [approved_voided]; exact new_voided n),
      mono _ _ A (forged l fun w f n => by rw [answered_voided]; exact new_voided n),
      mono _ _ A (forged l fun w f n y => by rw [released_voided]; exact new_voided (n y))⟩,
    fun β secret A => mono _ _ A fun a g => Prog.Le.ret fun y => ⟨protects_voided y.1, y.2⟩⟩
theorem le_and {O : Type} {RO : O → Type} {p q : Prog O RO Prop} (h : p.Le q) (B : Prop) :
    (do pure ((← p) ∧ B) : Prog O RO Prop).Le (do pure ((← q) ∧ B)) := fun σ g s => by
  by_cases b : B
  · simpa only [b, and_true, bind_pure] using h σ g s
  · simp only [b, and_false]
    have z (r : Prog O RO Prop) : (lawWith g (r >>= fun _ => pure False) s).toOuterMeasure {x | x.1} = 0 := by
      rw [show (r >>= fun _ => pure False : Prog O RO Prop) = (fun _ => False) <$> r from rfl, Common.lawWith_map,
        PMF.toOuterMeasure_map_apply]
      simp
    rw [z, z]
theorem le_aside {O Z : Type} {RO : O → Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) {p q : Prog (O ⊕ Z) (Two RO W) Prop}
    (h : p.Le q) : (aside ν p).Le (aside ν q) := fun σ g s => by
  simp only [aside, Common.lawWith_map, Common.lawWith_serve, PMF.toOuterMeasure_map_apply]
  exact h _ _ _
theorem game_le {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (C) {win win' : Goal S α} (A)
    (h : ∀ a g, (win a g).Le (win' a g)) : (M.game C win A).Le (M.game C win' A) := Prog.Le.bind fun r => h r.1 r.2
theorem stricter : Stricter := fun τ O RO P U f C =>
  ⟨fun E => above _ fun _ _ A h => (game_le _ C A fun a g => le_and (h a g) _).pr E,
    fun _ E => above _ fun _ _ A h => (game_le _ C A fun a g => le_and (h a g) _).pr E,
    fun _ _ _ _ _ _ _ E => above _ fun _ _ A h => (le_aside _ (game_le _ C A fun a g => le_and (h a g) _)).pr E,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => above _ fun _ _ A h => (le_aside _ (game_le _ C A fun a g => le_and (h a g) _)).pr _,
    fun _ _ _ _ _ _ _ _ E _ => above _ fun _ _ A h => (le_aside _ (game_le _ C A fun a g => le_and (h a g) _)).pr E⟩
end Resets.Refused.Proof
