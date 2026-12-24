import Rep3.Protocol.Games
import Rep3.Protocol.Coins
import Rep3.Protocol.Histories
/-! The real world against the ideal one. -/
namespace Faest.Rep3.Three.Asm
open Prog hiding pure bind
open Games Hist

structure Steps : Prop where
  order : OrderStep
  causal : CausalStep
  tag : TagStep
  miss : MissStep
  privacy : PrivacyStep
  setup : SetupStep
  script : ScriptStep
  agree : AgreeStep
  honest : HonestStep
  reads : ReadsStep

/-- After `h₀`, the set-up has fixed the instance `I`. -/
structure Fixed (I : Inst) (choice : Bits → Choice) (E : Setting) (h₀ : List Action) : Prop where
  ready : Ready E h₀
  choice : ∀ h, h₀ <+: h → choice (identOf h E.hidden) = I.C
  streams : ∀ h σ, h₀ <+: h → streamsAfter E σ.getLsbD h = I.streams σ

abbrev realWorld (P : Program) (B : Nat) (choice : Bits → Choice) (E : Setting) (σ : BitVec B) : World := E.real (protocol P.inputs choice) σ.getLsbD
abbrev idealWorld (P : Program) (B : Nat) (choice : Bits → Choice) (E : Setting) (x : BitVec P.coins × BitVec B) : World :=
  ideal E.corrupt P x.1 (simulator P.inputs choice E x.2.getLsbD)

def inputs (I : Inst) (h₀ : List Action) (sent : Sent) := inputsOf I.P (some I.c) h₀ (extract (I.P.inputs I.c) (I.known (I.c + 1)) (sent (I.c + 2)))
def box (I : Inst) (h₀ : List Action) (coins : BitVec I.P.coins) (x : Bits) : Result := (I.P.run (inputsOf I.P (some I.c) h₀ x) coins).to I.c

theorem full_inputs (I : Inst) (h₀ σ sent out) : (I.full σ (inputOf h₀) sent out).inputs I.P = inputs I h₀ sent := by
  have e : opAt (I.C.path I.P.inputs out.1) 0 = .input I.P.inputs := rfl
  have : (I.full σ (inputOf h₀) sent out).got (I.c + 2) 0 ⊻ (I.full σ (inputOf h₀) sent out).blocks (I.c + 1) 0 .main =
      extract (I.P.inputs I.c) (I.known (I.c + 1)) (sent (I.c + 2)) := by
    by_cases z : I.P.inputs I.c = 0 <;>
      simp [Inst.full, Choice.full, incoming, block, e, Op.size, Op.sizeToPrev, Op.draw, Op.need, Op.start, Inst.streams, extract, bitsRead, z]
  funext i
  simp only [inputs, inputsOf, ← this, Option.some.injEq, eq_comm (a := I.c)]; rfl

theorem add_le {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind

section
variable (S : Steps) {I : Inst} {choice : Bits → Choice} {E : Setting} {h₀ h : List Action} (fx : Fixed I choice E h₀)
include S fx

theorem real_eq (s : h₀ <+: h) (σ) : realWorld I.P I.B choice E σ h = play E (I.real σ (inputOf h₀)) h := by
  rw [realWorld, (S.setup E h).real, fx.streams h σ s]
  refine (S.setup E h).honest _ _ fun i n => ?_
  simp only [Inst.real, protocol, fx.choice h s, inputOf, joined_of_all s fx.ready.1 n]

theorem ideal_corrupt (hc : E.corrupt = some I.c) (s : h₀ <+: h) {sent} (sb : Sub (sentOf h) sent) (coins σ) :
    idealWorld I.P I.B choice E (coins, σ) h = withOutput (I.P.run (inputs I h₀ sent) coins) (play E (I.sim (box I h₀ coins) σ sent).body h) := by
  have q : queue h (I.c + 1) ≠ [] := (head_mono (queue_mono s _) ((fx.ready.2 _ (by simp [hc])).2 (by simp [hc]))).1
  have eo := boxOutput_eq I.P choice σ.getLsbD coins s fx.ready.1
  rw [supply_eq _ _ _ hc, fx.streams h σ s, Inst.streams, ite_eq_right (ne12 _)] at eo
  have ev (out) (x : Supplied I.P I.c (sentOf h) → (I.P.run (inputs I h₀ sent) coins).to I.c = out) :
      play E (bodyOf I.P E (choice (identOf h E.hidden)) (streamsAfter E σ.getLsbD h) (sentOf h) out) h =
        play E (I.sim (box I h₀ coins) σ sent).body h := by
    rw [(S.script E h (I.full σ (fun _ => []) (sentOf h) out) hc).1 (I.sim (box I h₀ coins) σ sent) rfl (S.causal I σ _ _ _ _ _ sb x),
      fx.choice h s, fx.streams h σ s]
    unfold bodyOf; rw [hc]; rfl
  by_cases sp : Supplied I.P I.c (sentOf h)
  · rw [ite_eq_left ⟨q, sp⟩, ← (extract_mono sb sp _).2] at eo
    exact ideal_eq _ _ _ S.setup eo (ev _ fun _ => by rw [hc]; rfl) (.inl (by rw [hc]; rfl))
  · exact ideal_eq _ _ _ S.setup eo (ev _ (absurd · sp)) (.inr fun i out e =>
      sp ((S.order (I.sim (box I h₀ coins) σ sent) _ _ _ _ (I.good ..)).ends ⟨i, (S.script E h _ hc).2 i out e⟩))

theorem adaptive (hc : E.corrupt = some I.c) (D : Det) (coins) :
    I.Adaptive (box I h₀ coins) fun σ => sentOf (D.run (idealWorld I.P I.B choice E (coins, σ)) h₀).2 := fun σ σ' => by
  rcases run_or (idealWorld I.P I.B choice E (coins, σ)) (idealWorld I.P I.B choice E (coins, σ')) D h₀ with e | ⟨p, s, a, b, n⟩
  · exact .inl (congrArg (sentOf ·.2) e)
  · refine .inr ⟨sentOf p, sub a, sub b, fun e => n ?_⟩
    rw [ideal_corrupt S fx hc s (sub List.prefix_rfl), ideal_corrupt S fx hc s (sub List.prefix_rfl),
      (S.script E p (I.sim _ σ _) hc).1 (I.sim _ σ' _) rfl e]

theorem corrupt_le (hc : E.corrupt = some I.c) (D b) :
    chance (idealWorld I.P I.B choice E) D h₀ b ≤ chance (realWorld I.P I.B choice E) D h₀ b + 170 / 2 ^ 128 := by
  refine Rat.le_trans (by_histories (w' := realWorld I.P I.B choice E) (fun h x =>
    (I.sim (box I h₀ x.1) x.2 (sentOf h)).Forged (sentOf h) ∨ (I.sim (box I h₀ x.1) x.2 (sentOf h)).Miss (sentOf h))
      (fun h Q s hQ => ?_) D b) (Rat.add_le_add_left.2 ?_)
  · rw [← coinStep I (inputs I h₀ (sentOf h)) fun σ => ind (Q (realWorld I.P I.B choice E σ)), avg_prod, avg_prod]
    refine avg_mono fun coins => ?_
    obtain ⟨Ψ, inj, hΨ⟩ := S.privacy I (inputOf h₀) (sentOf h) ((I.P.run (inputs I h₀ (sentOf h)) coins).to I.c) coins.getLsbD
    conv => rhs; rw [← avg_inj Ψ inj]
    refine avg_mono fun σ => ind_mono fun ⟨q, good⟩ => hQ _ _ (fun p a b => ?_) q
    obtain ⟨e, f, m⟩ := hΨ σ
    rw [real_eq S fx a, ideal_corrupt S fx hc a (sub b)]
    refine (S.agree I E p _ (inputOf h₀) (sentOf h) _ coins hc (sub b) (Coins.hasCoins I (Ψ σ) _ _ _ _)
      (by rw [full_inputs]) (fun x => good (.inl (f x))) fun x => good (.inr (m x))).trans (congrArg _ ?_)
    exact (S.script E p (I.sim (box I h₀ coins) σ (sentOf h)) hc).1 (I.full ..) rfl (congrFun e _)
  · rw [avg_prod, ← (by decide +kernel : (2 / 2 ^ 128 + 168 / 2 ^ 128 : Rat) = 170 / 2 ^ 128)]
    refine avg_le fun coins => Rat.le_trans (avg_ind_or_le ..) ?_
    have a := adaptive S fx hc D coins
    have t := S.tag I _ _ a
    have m := S.miss I _ _ a
    dsimp only
    exact add_le t m

theorem honest_eq (hc : E.corrupt = none) (D b) :
    chance (idealWorld I.P I.B choice E) D h₀ b = chance (realWorld I.P I.B choice E) D h₀ b := by
  refine Eq.trans (avg_congr fun ⟨coins, σ⟩ => ?_) (coinStep I (fun i => ofBits _ (inputOf h₀ i)) _)
  refine congrArg (fun x : Bool × _ => ind (x.1 = b)) ((run_or _ _ D h₀).resolve_right fun ⟨p, s, _, _, n⟩ => n ?_)
  rw [real_eq S fx s, S.honest I E p σ _ coins hc]
  refine ideal_eq _ _ _ S.setup (out := some _) ?_ ?_ (.inl rfl)
  · rw [boxOutput_eq _ _ _ _ s fx.ready.1]; simp only [simulator, hc]; rfl
  · rw [fx.choice p s, fx.streams p σ s]; unfold bodyOf; rw [hc]; rfl

end

theorem secure (S : Steps) : Secure := fun P choice B valid => by
  refine ⟨S.reads P choice B valid, fun E Z => ?_, fun E σ σ' coins h n => idle P choice σ' S.setup (fun r => by simp [r.1] at n) ..⟩
  have e1 : realProb (protocol P.inputs choice) B E Z = avg fun σ => val (realWorld P B choice E σ) Z [] := by
    simp only [realProb, prob_eq, bind_eq, expect_bind, expect_bits, expect_interact]
  have e2 : idealProb P (simulator P.inputs choice E) B E.corrupt Z = avg fun x => val (idealWorld P B choice E x) Z [] := by
    simp only [idealProb, prob_eq, bind_eq, expect_bind, expect_bits, expect_interact, avg_prod]
    exact avg_comm _
  have pos : (0 : Rat) ≤ 170 / 2 ^ 128 := by decide +kernel
  rw [e1, e2]
  refine close_of_det (fun D b => from_ready pos (Ready E) (fun h n _ _ => idle P choice _ S.setup n ..) (fun h₀ r D => ?_) D []) Z
  let I : Inst := ⟨P, choice (identOf h₀ E.hidden), B, valid _, E.corrupt.getD 0, streamsAfter E (fun _ => false) h₀⟩
  have fx : Fixed I choice E h₀ := ⟨r, fun h s => by rw [identOf, joined_of_all s r.1 (hidden_honest E)]; rfl, fun h σ s => by
    rw [streams_ready r s]; funext j
    show _ = if j = E.hidden then _ else streamsAfter E _ h₀ j
    by_cases e : j = E.hidden <;> simp only [streamsAfter, Setting.streams, e, ite_true, ite_false]⟩
  rcases Option.eq_none_or_eq_some E.corrupt with hc | ⟨c, hc⟩
  · exact (by grind : ∀ a b e : Rat, a = b → 0 ≤ e → a ≤ b + e) _ _ _ (honest_eq S fx hc D b) pos
  · exact corrupt_le S fx (by simp only [I, hc, Option.getD_some]) D b

end Faest.Rep3.Three.Asm
