import Shamir.Protocol.Games
import Shamir.Protocol.Histories
import Rep3.Protocol.Assemble
/-! The real world against the ideal one. -/
namespace Faest.Shamir.Asm
open Prog hiding pure bind
open Rep3 (Program Output)
open Games Hist
variable {n : Nat}

/-- After h₀, the set-up has fixed the instance I. -/
structure Fixed (I : Inst n) (choice : Bits → Choice n) (E : Setting n) (h₀ : List (Action n)) : Prop where
  ready : Ready E h₀
  corrupt : E.corrupt = I.corrupt
  choice : ∀ h, h₀ <+: h → choice (identOf E.corrupt h) = I.C
  streams : ∀ h σ, h₀ <+: h → streamsAfter E I.G.ids (cut I.G.ids I.D σ) h = I.streams σ

abbrev realWorld (G : Committee n) (P : Program) (D : Nat) (choice : Bits → Choice n) (E : Setting n) (σ : BitVec (G.ids.length * D)) : World n :=
  E.real (protocol G P.inputs choice) G.ids (cut G.ids D σ)
abbrev idealWorld (G : Committee n) (P : Program) (D : Nat) (choice : Bits → Choice n) (E : Setting n)
    (x : BitVec P.coins × BitVec (G.ids.length * D)) : World n :=
  ideal E.corrupt G.roles P x.1 (simulator G P.inputs choice E (cut G.ids D x.2))

/-- The collision finder succeeds. -/
def Found (G : Committee n) (P : Program) (D : Nat) (choice : Bits → Choice n) (E : Setting n)
    (x : BitVec P.coins × BitVec (G.ids.length * D)) (h : List (Action n)) : Prop :=
  let S := simulator G P.inputs choice E (cut G.ids D x.2)
  let y := S.pair (h.map Action.hide) ((boxOutput E.corrupt G.roles P x.1 S h).map (G.roles.only E.corrupt))
  y.1 ≠ y.2 ∧ G.hash y.1 = G.hash y.2

def honestInput (I : Inst n) (h₀ : List (Action n)) (i : Fin n) : Input := if I.corrupt i then fun _ => [] else inputOf h₀ i
def result (I : Inst n) (h₀ : List (Action n)) (coins : BitVec I.P.coins) (sent : Sent n) : Output :=
  I.P.run (I.inputs (honestInput I h₀) sent) coins
def box (I : Inst n) (h₀ : List (Action n)) (coins : BitVec I.P.coins) (x : Input) : Output :=
  I.G.roles.only I.corrupt (I.P.run (inputsOf I.G I.P I.corrupt h₀ x) coins)

theorem inputs_eq (I : Inst n) (h₀ sent) : I.inputs (honestInput I h₀) sent = inputsOf I.G I.P I.corrupt h₀ (I.extract sent) := by
  unfold Inst.inputs inputsOf honestInput
  congr 1; funext i; cases I.corrupt i <;> rfl

theorem sim_eq (I : Inst n) (h₀ coins σ sent) : I.sim (box I h₀ coins) σ sent =
    I.full σ (fun _ _ => []) sent (I.G.roles.only I.corrupt (result I h₀ coins sent)) := by
  simp only [Inst.sim, box, result, inputs_eq]

theorem Sub.refl (a : Sent n) : Sub a a := fun _ _ => List.prefix_rfl

section
variable (S : Steps) {I : Inst n} {choice : Bits → Choice n} {E : Setting n} {h₀ h : List (Action n)} (fx : Fixed I choice E h₀)
include S fx

theorem real_eq (s : h₀ <+: h) (σ) : realWorld I.G I.P I.D choice E σ h = play E I.G.ids (I.real σ (honestInput I h₀)) h := by
  rw [realWorld, (S.setup n E _ h).real, fx.streams h σ s]
  refine (S.setup n E _ h).honest _ _ fun i k => ?_
  have k' : I.corrupt i = false := fx.corrupt ▸ k
  simp only [Inst.real, protocol, fx.choice h s, inputOf, joined_of_all s fx.ready.1 k, honestInput, k', Bool.false_eq_true, ite_false]

open Classical in
theorem box_eq (s : h₀ <+: h) (coins σ) :
    boxOutput E.corrupt I.G.roles I.P coins (simulator I.G I.P.inputs choice E (cut I.G.ids I.D σ)) h =
      if I.supplied (sentOf h) then some (result I h₀ coins (sentOf h)) else none := by
  have st : Strings E h := Strings.mono fx.ready.2.2 s
  have now : (simulator I.G I.P.inputs choice E (cut I.G.ids I.D σ)).supply h =
      if I.supplied (sentOf h) then some (I.extract (sentOf h)) else none := by
    rw [supply_eq, fx.choice h s, fx.streams h σ s, fx.corrupt, (S.extract n I).1]
    simp only [st, true_and]; congr
  rw [boxOutput_eq _ _ _ _ coins s fx.ready.1 fun q x sq jq e => ?_, now]
  · split
    · simp only [Option.map_some, result, inputs_eq, fx.corrupt]
    · rfl
  · rw [supply_eq] at e
    obtain ⟨⟨a, b⟩, e⟩ := Option.ite_none_right_eq_some.1 e
    rw [← streams_mono a sq, ← ident_mono sq jq, fx.choice h s, fx.streams h σ s, fx.corrupt, (S.extract n I).1] at e
    rw [fx.corrupt] at b
    rw [now, ite_eq_left (show I.supplied (sentOf h) from supplied_mono (sub sq) b), (S.extract n I).2 _ _ (sub sq) b, e]

omit S in
theorem fullOf_eq (s : h₀ <+: h) (σ out) : fullOf I.G I.P choice (cut I.G.ids I.D σ) E h out =
    I.full σ (fun _ _ => []) (sentOf h) (out.getD ⟨[], fun _ => []⟩) := by
  rw [fullOf, fx.choice h s, fx.streams h σ s, fx.corrupt]; rfl

/-- What the box has told the simulator is what sim uses, once the inputs are supplied. -/
theorem told (s : h₀ <+: h) {sent} (sb : Sub (sentOf h) sent) (coins σ) (sp : I.supplied (sentOf h)) :
    I.G.roles.only I.corrupt (result I h₀ coins sent) =
      ((boxOutput E.corrupt I.G.roles I.P coins (simulator I.G I.P.inputs choice E (cut I.G.ids I.D σ)) h).map
        (I.G.roles.only E.corrupt)).getD ⟨[], fun _ => []⟩ := by
  rw [box_eq S fx s, ite_eq_left sp, fx.corrupt]
  simp only [result, inputs_eq, (S.extract n I).2 _ _ sb sp, Option.map_some, Option.getD_some]

theorem ideal_view (s : h₀ <+: h) {sent} (sb : Sub (sentOf h) sent) (coins σ) :
    idealWorld I.G I.P I.D choice E (coins, σ) h =
      withOutput I.G.roles (result I h₀ coins sent) (play E I.G.ids (I.sim (box I h₀ coins) σ sent).body h) := by
  refine ideal_eq _ _ _ _ S.setup rfl ?_ ?_
  · rw [fullOf_eq fx s, sim_eq]
    exact ((S.script n I.G E _ h (I.full σ _ (sentOf h) _) fx.corrupt).1 (I.full σ _ sent _) rfl
      (S.causal n I σ _ _ _ _ _ _ (Sub.refl _) sb (told S fx s sb coins σ)).1).symm
  · by_cases sp : I.supplied (sentOf h)
    · refine .inl ?_
      rw [box_eq S fx s, ite_eq_left sp]
      simp only [result, inputs_eq, (S.extract n I).2 _ _ sb sp]
    · exact .inr fun i out e => sp ((S.order n I.G (I.sim (box I h₀ coins) σ sent) _ _ _ _ (I.good ..)).ends i
        ((S.script n I.G E _ h _ fx.corrupt).2 i out e))

theorem found (s : h₀ <+: h) (coins σ) (c : (I.sim (box I h₀ coins) σ (sentOf h)).Coll (sentOf h)) :
    Found I.G I.P I.D choice E (coins, σ) h := by
  rw [sim_eq] at c
  have := S.clash n I σ _ _ _ _ (fun sp => (told S fx s (Sub.refl _) coins σ sp).symm) c
  simpa only [Found, pair_eq, fullOf_eq fx s] using this

theorem adaptive (D : Det n) (coins) :
    I.Adaptive (box I h₀ coins) fun σ => sentOf (D.run (idealWorld I.G I.P I.D choice E (coins, σ)) h₀).2 := fun σ σ' => by
  rcases run_or (idealWorld I.G I.P I.D choice E (coins, σ)) (idealWorld I.G I.P I.D choice E (coins, σ')) D h₀ with e | ⟨p, s, a, b, k⟩
  · exact .inl (congrArg (sentOf ·.2) e)
  · refine .inr ⟨sentOf p, sub a, sub b, fun e => k ?_⟩
    rw [ideal_view S fx s (Sub.refl _), ideal_view S fx s (Sub.refl _),
      (S.script n I.G E _ p (I.sim _ σ _) fx.corrupt).1 (I.sim _ σ' _) rfl e]

theorem ready_le (D b) :
    safe (idealWorld I.G I.P I.D choice E) (Found I.G I.P I.D choice E) D h₀ b ≤
      chance (realWorld I.G I.P I.D choice E) D h₀ b + 200 / 2 ^ 128 := by
  have hist := by_histories (w := idealWorld I.G I.P I.D choice E) (w' := realWorld I.G I.P I.D choice E) (h₀ := h₀)
    (fun h x => (I.sim (box I h₀ x.1) x.2 (sentOf h)).Bad (sentOf h)) (fun h Q s hQ => ?_) D b
  rotate_left
  · obtain ⟨Ψ, reg, hΨ⟩ := S.couple n I (honestInput I h₀) (sentOf h) fun i c => by simp only [honestInput, c, ite_true]
    rw [← reg fun σ => ind (Q (realWorld I.G I.P I.D choice E σ))]
    refine avg_mono fun ⟨coins, σ⟩ => ind_mono fun ⟨q, good⟩ => hQ _ _ (fun p a b => ?_) q
    obtain ⟨hc, θ, fits, sh, bal⟩ := hΨ coins σ
    rw [sim_eq] at good
    obtain ⟨e, nb⟩ := S.privacy n I.G _ _ θ _ _ _ (I.good ..) (I.good ..) fits sh bal good
    rw [real_eq S fx a, ideal_view S fx a (sub b), sim_eq]
    refine (S.agree n I E p _ _ (sentOf h) coins fx.corrupt (sub b) hc nb).trans (congrArg _ ?_)
    exact (S.script n I.G E _ p (I.full σ _ _ _) fx.corrupt).1 (I.full ..) rfl (e _ (sub b))
  let run (x : BitVec I.P.coins × I.Ω) := sentOf (D.run (idealWorld I.G I.P I.D choice E x) h₀).2
  let sim (x : BitVec I.P.coins × I.Ω) := I.sim (box I h₀ x.1) x.2 (run x)
  have rare : avg (fun x => ind ((sim x).Uncert (run x) ∨ (sim x).Miss (run x) ∧ ¬ (sim x).Coll (run x) ∧ ¬ (sim x).Uncert (run x))) ≤
      200 / 2 ^ 128 := by
    rw [avg_prod, (by decide +kernel : (200 / 2 ^ 128 : Rat) = 32 / 2 ^ 128 + 168 / 2 ^ 128)]
    refine avg_le fun coins => Rat.le_trans (avg_ind_or_le ..) ?_
    have a := adaptive S fx D coins
    have t := S.cert n I _ _ a
    have m := S.miss n I _ _ a
    dsimp only [run, sim] at t m ⊢
    exact Rep3.Three.Asm.add_le t m
  refine Rat.le_trans (Rat.le_trans (avg_mono fun x => ind_mono fun ⟨e, nf⟩ => ?_) (avg_ind_or_le ..)) (Rep3.Three.Asm.add_le hist rare)
  have c : ¬ (sim x).Coll (run x) := fun c => nf (found S fx (prefix_run ..) x.1 x.2 c)
  by_cases bad : (sim x).Bad (run x)
  · rcases bad with y | y | y
    · exact absurd y c
    · exact .inr (.inl y)
    · exact .inr (Classical.or_iff_not_imp_left.2 fun u => ⟨y, c, u⟩)
  · exact .inl ⟨e, bad⟩

end

theorem det_le (S : Steps) {G : Committee n} {P choice D} (laws : G.scheme.Laws) (valid : ∀ ident, Choice.Valid (choice ident) G P D)
    {E : Setting n} (few : E.corrupt.size ≤ G.scheme.d) (Dt b) :
    safe (idealWorld G P D choice E) (Found G P D choice E) Dt [] b ≤ chance (realWorld G P D choice E) Dt [] b + 200 / 2 ^ 128 := by
  refine from_ready (by decide +kernel) (Ready E) (fun h k _ _ => idle G P choice _ S.setup k ..) (fun h₀ r Dt => ?_) Dt []
  let I : Inst n := ⟨G, P, choice (identOf E.corrupt h₀), D, laws, valid _, E.corrupt, few, streamsAfter E G.ids (fun _ _ => false) h₀⟩
  have fx : Fixed I choice E h₀ := ⟨r, rfl, fun h s => by rw [ident_mono s r.1], fun h σ s => by
    rw [streams_mono r.2.2 s]; funext i t
    by_cases e : hidden E.corrupt t = true <;> simp only [I, Inst.streams, streamsAfter, Setting.streams, e, ite_true, ite_false, Bool.false_eq_true]⟩
  exact ready_le S fx Dt b

theorem real_val (G : Committee n) (P choice D) (E : Setting n) (Z) : (G.frame D).realProb (protocol G P.inputs choice) E Z =
    avg fun σ => val (realWorld G P D choice E σ) (fun r => ind (r.1 = true)) Z [] := by
  simp only [Frame.realProb, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits, expect_pure, expect_interact]; rfl

theorem ideal_val (G : Committee n) (P choice D) (E : Setting n) (Z) (f : Bool → Prop → Prop) (g : Bool → Msg × Msg → Bool)
    (e : ∀ b x, g b x = true ↔ f b (x.1 ≠ x.2 ∧ G.hash x.1 = G.hash x.2)) :
    (G.frame D).idealRun P (simulator G P.inputs choice E) E.corrupt Z g =
      avg fun x => val (idealWorld G P D choice E x) (fun r => ind (f r.1 (Found G P D choice E x r.2))) Z [] := by
  simp only [Frame.idealRun, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits, expect_pure, expect_interact, avg_prod, e]
  exact avg_comm _

theorem secure (S : Steps) : Secure := fun n G P choice D laws valid => by
  refine ⟨S.reads n G P choice D laws valid, fun E Z few => ?_, fun E Z few => ?_,
    fun E σ σ' coins h k => idle G P choice σ' S.setup (fun r => by simp [r.1] at k) ..⟩
  · simp only [real_val, Frame.idealProb, Frame.collisionProb]
    rw [ideal_val G P choice D E Z (fun b _ => b = true) _ fun _ _ => Iff.rfl,
      ideal_val G P choice D E Z (fun _ c => c) (fun _ x => (G.frame D).collides x) fun _ _ => decide_eq_true_iff]
    refine close_of_det (fun Dt b => Rat.le_trans (chance_le _ (Found G P D choice E) ..) ?_) Z
    rw [← Rat.add_assoc]
    exact Rat.add_le_add_right.2 (det_le S laws valid few Dt b)
  · rw [real_val, ideal_val G P choice D E Z (fun b c => b = true ∧ ¬ c) (fun g x => g && !(G.frame D).collides x) fun _ _ => by
      rw [Bool.and_eq_true, Bool.not_eq_true']; exact and_congr_right fun _ => decide_eq_false_iff_not]
    exact le_of_det (w := idealWorld G P D choice E) (w' := realWorld G P D choice E)
      (φ := fun x r => ind (r.1 = true ∧ ¬ Found G P D choice E x r.2)) (φ' := fun _ r => ind (r.1 = true)) (fun Dt => det_le S laws valid few Dt true) Z

end Faest.Shamir.Asm
