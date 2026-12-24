import Graupel.Keygen.Links.Proof.JoinPlan
import Graupel.Keygen.Links.Proof.JoinClash
import Graupel.Keygen.Links.Proof.JoinRange
import Common.Channels.Proof.Digests
import Common.OracleGames.Proof.Move
/-! # The keys of coins, and uniform keys of pairs -/
noncomputable section
namespace Graupel.Keygen.Links.Join
open Classical Function Common Common.Threshold Common.Channels Whole MoulinUnaided
open MoulinUnaided.EngineWire (Limits)

section
variable {O X Y α : Type} {RO : O → Type} {π : KeyChain.Plan}
theorem random_aside {Z : Type} {V : Z → Type} (ν : (z : O) → PMF (RO z)) (ν' : (z : Z) → PMF (V z)) (μ : (z : O ⊕ Z) → PMF (Two RO V z))
    (e : ∀ z, μ (.inl z) = ν z) (e' : ∀ z, μ (.inr z) = ν' z) (p : Prog (O ⊕ Z) (Two RO V) Prop) :
    (Env.random ν).Pr (aside ν' p) = (Env.random μ).Pr p := by
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, aside, moved]
  congr 3 <;> funext c <;> cases c <;> first | exact (e _).symm | exact (e' _).symm | rfl
def up : (y : O ⊕ Bool × π.H) → Crossed.Cutter π O RO Y (Two RO (fun _ => Y) y)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (.inr y)) .ret
/-- With no cut, no side reads under its own name. -/
theorem uncut (D : Prog (O ⊕ Bool × π.H) (Two RO fun _ => Y) Prop) :
    Crossed.apart (D.via up) = D.via (Channels.through fun y => (none, y.2)) := by
  have go (D : Prog (O ⊕ Bool × π.H) (Two RO fun _ => Y) Prop) (read) : (fun r => r.1 ∧ ¬ r.2.late) <$>
      (D.via up).serve Crossed.marking ⟨fun _ => False, read, False⟩ = D.via (Channels.through fun y => (none, y.2)) := by
    induction D generalizing read with
    | ret a => exact congrArg Prog.ret (by simp)
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b read)
    | ask x k ih =>
      rcases x with y | ⟨b, x⟩
      · exact congrArg (Prog.ask _) (funext fun r => ih r read)
      · simp only [Prog.via, up, Prog.bind, Prog.serve]
        rw [Crossed.marking, if_neg (by simp)]
        exact congrArg (Prog.ask _) (funext fun r => ih r _)
  exact go D _
variable [Fintype Y] [Inhabited Y]
theorem hashed_le {S : Type} (E : Env O RO) (hashed : π.H → X) (key : π.H → S) (D : Prog (O ⊕ π.H) (Two RO fun _ => Y) Prop) (x₀) :
    let p := D.via (Channels.through fun x => ((none : Option Bool), x))
    E.Pr (aside (fun _ => unif Y) (D.via (Channels.through fun x => (key x, hashed x)))) ≤
      E.Pr (aside (fun _ => unif Y) p) + Common.collision E (fun x => pure (hashed x)) (Crossed.toClash hashed p x₀) := by
  intro p
  have e : D.serve (keeps fun _ => unif Y) (fun _ => none) =
      (fun r => (r.1, fun x => r.2 (none, x))) <$> p.serve (keeps fun _ => unif Y) fun _ => none := by
    rw [serve_via]
    refine (serve_abs (fun (T : Option Bool × π.H → Option Y) x => T (none, x)) (h' := keeps fun _ => unif Y) ?_ D fun _ => none).symm
    rintro (y | x) T
    · rfl
    · simp only [Channels.through, Prog.serve, keeps]
      cases T (none, x); swap; · rfl
      refine congrArg (Prog.draw _) (funext fun v => congrArg (fun T => Prog.ret (v, T)) (funext fun z => ?_))
      by_cases c : z = x <;> simp [c]
  rw [Common.collision, Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun s _ => (through_le E _ D s).trans ?_
  rw [e, mean_lawWith_map]
  refine (mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [aside, mean_lawWith_map]
  · simp only [Crossed.toClash, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun r _ => ind_mono ?_
    rintro ⟨x, x', hx, hx', ne, c⟩
    have ex : ∃ y : π.H × π.H, (∃ b, r.1.2 (b, y.1) ≠ none) ∧ (∃ b, r.1.2 (b, y.2) ≠ none) ∧ y.1 ≠ y.2 ∧ hashed y.1 = hashed y.2 :=
      ⟨(x, x'), ⟨_, hx⟩, ⟨_, hx'⟩, ne, congrArg Prod.snd c⟩
    rw [dif_pos ex]
    exact ex.choose_spec.2.2
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ)
theorem owned_le (hK : Keys) (Y : Prog (Outer J) Outer.Ans Prop) : (Env.random Public.dist).Pr (owned Y) ≤
    (Env.random Outer.dist).Pr Y + coinTerms (asReader Y) (.random Public.dist) := by
  have e : aside (fun _ => unif Lines) (toPair (asReader Y)) = owned Y := by
    rw [aside, toPair, hashing, asReader, owned, via_via, via_via, serve_via, serve_via, serve_map, passed_serve, Functor.map_map,
      Functor.map_map]
    rintro (z | y) T U
    · rfl
    · cases y <;> simp only [Tools.Drawn.hashed, drawing, Prog.via, Prog.bind, Prog.serve, underKeys, Suite.lookup] <;> split <;> rfl
  refine (e ▸ hK _ _ _ (asReader Y) _).trans (add_le_add_left ((Tables.hop _ Sum.inr (fun _ => id) (g := call) (ν := fun _ => unif Coins)
    (fun _ => PMF.map_id _) Sum.inr_injective Y ?_).trans_eq ?_) _)
  · rintro (_ | _) <;> rfl
  · rw [via_self]; exact random_aside Public.dist (fun _ => unif Coins) Outer.dist (fun _ => rfl) (fun _ => rfl) Y
theorem alone_keys (A : Player J loads F Q (Empty.elim : Empty → Type)) :
    OnKeys.alone A = fun y => Prod.fst <$> (kept A y).serve (within fun z (_ : Unit) => z.elim) () := funext fun y => by
  rw [OnKeys.alone, ← id_map' (Prog.via ..), ← Functor.map_map (·, ()) Prod.fst, ← serve_still]
  congr 2; funext x u; rcases x with x | x; exacts [rfl, x.elim]
attribute [local irreducible] Cut.opened Env.Pr collisions coinTerms in
/-- Under uniform keys the streams are a random function of their inputs before the hash, and no side is cut. -/
theorem uniform_le (hK : Keys) (s : Program.Sized T N C) (A : Player J loads F Q (Empty.elim : Empty → Type)) : OnKeys.forgery L n A ≤
    (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (sided L n (OnKeys.alone A)))) + OnKeys.keyTerms L n A := by
  let i₀ : Fin N := ⟨0, by have := s.1; have := s.2.1; omega⟩
  let key (x : J.Plain) : J.plan.S := ((J.plan.root x).map (·.1)).getD (J.late.neN.default, i₀, i₀)
  let D : Prog (Outer J ⊕ J.Plain) (Two Outer.Ans fun _ => Broad) Prop := (reading L n A).via fun
    | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => z.elim | .inr y => .ask (.inr y.2) .ret
  have a : (OnKeys.toPrf L n A).Same (D.via (Channels.through fun x => (key x, J.flat x))) := by
    rw [OnKeys.toPrf, reading, via_via, via_via, reading, via_via]
    refine (safe_opened s.2.1 ..).same ?_
    rintro ((z | y | y) | z | y) c
    any_goals rfl
    · simp only [Sum.elim_inl, far, decide_eq_false_iff_not, not_not] at c
      simp only [Prog.via, Channels.through, key, Joint.plan, Sum.elim_inr, pairIn]
      rw [dif_pos c]; rfl
    · exact z.elim
  have b : Crossed.apart (sided L n (OnKeys.alone A)) = D.via (Channels.through fun x => ((none : Option Bool), x)) := by
    have e' : sided L n (OnKeys.alone A) = ((reading L n A).via fun
        | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => z.elim | .inr y => .ask (.inr y) .ret).via up := by
      rw [sided, alone_keys, ← opened_serve, via_map, via_serve, reading, via_via, via_via, ← id_map' (Prog.via ..),
        ← Functor.map_map (·, ()) Prod.fst, ← serve_still]
      congr 2; funext x u; rcases x with (z | y | y) | z | y; exacts [rfl, rfl, rfl, z.elim, rfl]
    rw [e', uncut, via_via, via_via]
    congr 1; funext x; rcases x with (z | z) | y; exacts [rfl, z.elim, rfl]
  have sum {f r c P P' p k k' : ℝ} (h₁ : f ≤ r + c) (h₂ : P = P') (h₃ : P' ≤ p + k) (h₄ : k ≤ k') : f ≤ p + (c + (r - P) + k') := by linarith
  rw [b]
  refine sum (owned_le hK _) (((a.serve (keeps fun _ => unif Broad) fun _ => none).map Prod.fst).pr _)
    (hashed_le (π := J.plan) _ J.flat key D _) ((clash_le _).trans_eq (congrArg collisions ?_))
  rw [via_via]; congr 1; funext x; rcases x with (z | z) | y; exacts [rfl, z.elim, rfl]
end Graupel.Keygen.Links.Join
