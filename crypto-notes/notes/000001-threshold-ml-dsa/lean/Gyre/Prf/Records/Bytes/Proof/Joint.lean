import Gyre.Prf.Records.Bytes.Statement
import Gyre.Prf.Records.Proof.Links
import Gyre.Party.Many.Quantum.Proof.Twins
import Gyre.Party.Many.Quantum.Proof.Stays
/-! # The translator's table and the parties' oracle, exchanged together -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Finset Quantum Prog Quantum.Lifting.Prf
open Gyre.Engine (Setup)
open Gyre.Keyed (Digest)
open Gyre.Records (Public chance)
open Gyre.Party (Fixed Label Input Table)
open Gyre.Party.Bridge (Costs mat suiteOf)
open Gyre.Party.Lifted (costs_serve costs_map)
open Gyre.Party.Many (Adversary Move Move.Reply Desk Replies Inner DeskOK primitives enc hashB weigh unitCost moveCost frameCost wServed sc_answerM callsOf)
open Gyre.Party.Many.Lifted (isHash answerQ keysOf code own translatorOn hash_shape own_sends answerQ_move good_empty wAll code_run)
open Gyre.Prf.Bytes.Main (fix_via fix_joint layer_same layer_draw mine_of_own quiet pr_mean of_calls)
open Gyre.Prf.Links.Main (run_same)
open scoped BigOperators
variable {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {w : Bool} {Ends : Rho → Prop}

theorem fix_translating (g : Table) (𝒜 : Adversary p) (k) :
    fixSide g (bare (translating κ K H E w Ends) 𝒜 k) = translatorOn κ K w H E Ends g 𝒜 k := by
  rw [code_run]
  refine (fix_bind _ _ _).trans ((fix_bind _ _ _).trans (congrArg₂ Prog.bind ((fix_serve _ _ _ _).trans ?_) rfl))
  refine congrArg (fun h => Prog.serve h _ _) (funext fun x => funext fun s => ?_)
  exact (fix_map _ _ _).trans (congrArg _ ((fix_via g _).trans (congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl))))
theorem translating_point : Law.Pointwise isHash (Sum.elim Sum.isLeft fun _ => true) 2 (translating (p := p) κ K H E w Ends).host := by
  intro x s hx
  cases x
  case hash y =>
    obtain ⟨f, a, e⟩ := hash_shape (κ := κ) (K := K) (wide := w) y s.2
    refine ⟨call (R := Inner p κ K) (.inr y) >>= fun r => (f r).via fun x => call (R := Inner p κ K) (.inl x), ⟨rfl, two_pos, fun r => ?_⟩, ?_⟩
    · show Law.Plain _ ((f r).via _) 1
      rcases a r with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
      exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
    · show _ <$> hashB κ K w (y.1, y.2.1) s.2 = _
      rw [e, Functor.map_map]; rfl
  all_goals cases hx
theorem joint_own (NG N) {𝒜 : Adversary p} {a b G} (hs : ∀ k, Party.Many.Lifted.Sends (𝒜 k) a b G) :
    (((translating κ K H E w Ends).comp (parties enc (mat E) H E w NG N)).comp (serviceCode p _ False).layer).Own isHash (ownCalls _ _) 𝒜
      (2 * own p a b) := by
  letI : Party.Bridge.Width := ⟨w⟩
  let T := translating (p := p) κ K H E w Ends; let C := parties (p := p) (π := primitives p κ K) enc (mat E) H E w NG N
  let S := (serviceCode p (primitives p κ K) False).layer
  have below (y) (t : S.σ) : Costs (fun x => (ownCalls _ _ x).toNat) (S.inner (T.comp C).V y t) (Sum.isRight y).toNat fun _ => True := by
    rcases y with y | y
    exacts [of_calls (quiet (fun _ => rfl) _), ⟨le_rfl, fun _ => trivial⟩]
  have lift {γ : Type} {u : Prog _ (Two (Gyre.Records.Service.Reply (n := p.N) (π := primitives p κ K)) C.V) γ} {n} (h : u.Calls Sum.isRight n) :
      (right (V₀ := T.V) u).Calls Sum.isRight n := by
    induction u generalizing n with
    | ret => trivial
    | draw l k ih => exact fun b => ih b (h b)
    | ask y k ih => rcases y with y | y <;> exact ⟨h.1, fun v => ih v (h.2 v)⟩
  have mine (k s) (hs' : DeskOK s.1.1.2) : ((T.comp C).comp S).Mine isHash (ownCalls _ _) (𝒜 k) s (2 * own p a b) := by
    refine mine_of_own (fun x s => ?_) (own_sends (I := fun s : ((T.comp C).comp S).σ => DeskOK s.1.1.2) (cH := 2) (cD := unitCost (wAll p κ K))
      (cO := moveCost (wAll p κ K)) (fun x u hx hu => ?_) (𝒜 k) a b _ s hs' (hs k) ?_)
    · refine Prog.Calls.law (Prog.Calls.bind_le (a := 1 * 0) (b := 0) (Prog.Calls.serve (fun y t => ?_) (lift (Keyed.Typed.Lifted.Busy.closed' _ 0)) _)
        (fun _ => trivial) le_rfl)
      rcases y with y | y
      exacts [quiet (fun _ => rfl) _, ⟨le_rfl, fun _ => trivial⟩]
    · have sc : Costs (wAll p κ K).w (answerQ κ K w H E Ends u.1.1.1 x u.1.1.2) (weigh 2 (unitCost (wAll p κ K)) (moveCost (wAll p κ K)) x)
          fun r => DeskOK r.2 := by
        rw [answerQ_move hx]; exact sc_answerM (W := wAll p κ K) κ K w H E Ends u.1.1.1 x u.1.1.2 hu
      refine costs_map (costs_serve (w := fun x => (Sum.isRight x).toNat) (φ := fun r : x.Reply × (T.comp C).σ => DeskOK r.2.1.2) below
        (costs_map (costs_serve (w := (wAll p κ K).w) (φ := fun r : x.Reply × T.σ => DeskOK r.2.2) (fun y s => ?_) (costs_map sc) _)) _)
      rcases y with y | y
      exacts [of_calls (lift (.map (Gyre.Records.Typed.Lifted.marked_calls _ _ _ _ _ (Gyre.Records.Typed.Tally.asks_answer _ _ _ _ _ s.1 y s.2.1)))), ⟨le_rfl, fun _ => trivial⟩]
    · unfold own callsOf
      have a₁ : unitCost (wAll p κ K) ≤ 2 * (2 ^ 23 + 32 * p.N) := by simp only [unitCost, frameCost, wAll, wServed]; omega
      have a₂ : moveCost (wAll p κ K) ≤ 2 * (2 ^ 23 + 32 * p.N) := by simp only [moveCost, wAll, wServed]; omega
      nlinarith [Nat.mul_le_mul_right b a₁, Nat.mul_le_mul_right a a₂]
  intro _
  exact Law.spends_bind.2 (Law.spends_of_calls (quiet (fun _ => rfl) _).law (Nat.zero_le _) fun y m l =>
    Hop.Pass.mine_mono (mine _ _ good_empty) l)
section
variable {J G β : Type} {RG : G → Type} (C : Layer (Public p.N (primitives p κ K)) (Replies p κ K) (Digest × Bytes × Sig) J RG β)
  (S : Code J RG β Unit (fun _ : Empty => Unit) Prop)
theorem drawn_first (𝒜 : Adversary p) : Env.closed.Pr (S.run (((translating κ K H E w Ends).comp C).run 𝒜) ()) =
    𝔼 g, Env.closed.Pr (S.run (C.run (translatorOn κ K w H E Ends g 𝒜)) ()) := by
  rw [← pr_mean]
  refine Prog.Same.pr (Prog.Same.trans (run_same S fun k => ?_) (run_draw (unif Table) S (fun g => C.run (translatorOn κ K w H E Ends g 𝒜)) ())) _
  refine Prog.Same.trans (.of_eq (Hop.run_comp ..))
    (Prog.Same.trans (layer_same C (fun x => ?_) k) (layer_draw C (unif Table) (fun g => translatorOn κ K w H E Ends g 𝒜) k))
  exact Prog.Same.trans (Prog.Same.symm (same_whole (i := _) (V := fun x : Label × Input => x.1.Out) (bare (translating κ K H E w Ends) 𝒜 x)))
    (Prog.Same.right (sample (unif Table)) fun g => .of_eq (fix_translating g 𝒜 x))
theorem keyed_first {X : Type} [Fintype X] [Nonempty X] (f : X → Table) (F' : Family C.V) (𝒜 : Adversary p)
    (B : X → Gyre.Records.Typed.Adversary p (primitives p κ K)) (e : ∀ k y, Quantum.Same (translatorOn κ K w H E Ends (f k) 𝒜 y) (B k y)) :
    Env.closed.Pr (S.run ((keyed ((translating κ K H E w Ends).comp C) (Bytes.both f F')).run 𝒜) ()) =
      𝔼 k, Env.closed.Pr (S.run ((keyed C F').run (B k)) ()) := by
  rw [← pr_mean]
  refine Prog.Same.pr (Prog.Same.trans (run_same S fun x => ?_) (run_draw (unif X) S (fun k => (keyed C F').run (B k)) ())) _
  refine Prog.Same.trans (.of_eq (run_keyed ((translating κ K H E w Ends).comp C) (Bytes.both f F') 𝒜 x))
    (Prog.Same.trans (Prog.Same.sample_bind _ _ _) (Prog.Same.right _ fun k => ?_))
  refine Prog.Same.trans (Prog.Same.sample_map _ _ _) (Prog.Same.trans ?_ (layer_same (keyed C F') (e k) x))
  refine .of_eq (.trans (congrArg _ (funext fun k' => (fix_joint _ C _ 𝒜 x).trans ?_)) (run_keyed C F' _ x).symm)
  exact congrArg (fun P => fixSide (F'.value k') (bare C P x)) (funext fun y => fix_translating (f k) 𝒜 y)
end
end Gyre.Prf.Records
