import Gyre.Party.Quantum.Statement.Claim
import Gyre.Party.Quantum.Proof.Pass
import Quantum.Lift.Proof.Serve
import Gyre.Keyed.Quantum.Proof.StaysJoin
/-! # The translator keeps the adversary quantum -/
noncomputable section
namespace Gyre.Party.Lifted
open Common Gyre.Engine Classical Gyre.Party.Bridge Prog Quantum
variable {p : Setup} {κ : Fixed} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {α β : Type}

theorem code_run (g) (𝒜 : Adversary) (k) : translatorOn κ wide H E Ends g 𝒜 k = (code (p := p) κ H E wide Ends g).run 𝒜 k := by
  show _ = (𝒜 (keysOf κ k)).serve (code (p := p) κ H E wide Ends g).host (k, .empty) >>= _
  have := serve_abs (fun s : Desk p => (k, s)) (h := fun x s => (answerQ κ wide H E Ends k x s).via fun | .inl y => call y | .inr y => pure (g y))
    (h' := (code (p := p) κ H E wide Ends g).host) (fun _ _ => rfl) (𝒜 (keysOf κ k)) .empty
  refine Eq.trans ?_ (congrArg (· >>= _) this)
  refine Eq.trans ?_ (bind_map_left _ _ _).symm
  rw [translatorOn, via_serve]; rfl
theorem staysQuantum : StaysQuantum := by
  intro wide p κ H E Ends A a F G q d h g y ok caps hs B
  have N : 1 ≤ p.N := by have := ok.2.1; have := ok.2.2.1; omega
  have pt : Law.Pointwise isHash Sum.isLeft 1 (code (p := p) κ H E wide Ends g).host := by
    intro x s hx
    cases x
    case hash y =>
      obtain ⟨f, a, e⟩ := hash_shape (κ := κ) (wide := wide) y s.2
      refine ⟨f (g y), ?_, ?_⟩
      · rcases a (g y) with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
        exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
      · show _ <$> (hashB κ wide (y.1, y.2.1) s.2).via _ = _
        rw [e, via_map, via_bind, via_call, pure_bind, via_via, Functor.map_map]
        rcases a (g y) with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a] <;> rfl
    all_goals cases hx
  have mine (W : Wt p κ) (c : Calls p κ → Bool) (hw : ∀ x, (c x).toNat ≤ W.w (.inl x)) (k) {n} (l : unitCost W * F + moveCost W * a ≤ n) :
      Law.Own isHash c (code (p := p) κ H E wide Ends g).host (A.shadow (keysOf κ k)) (k, .empty) n := by
    refine own_sends (I := fun s => Good s.2) (cH := W.cI) (fun x s hx hs => ?_) _ a F n _ good_empty (hs _) l
    show Costs _ (_ <$> (answerQ κ wide H E Ends s.1 x s.2).via _) _ _
    rw [answerQ_move hx]
    refine ((costs_via (fun y => ?_) (sc_answerM (W := W) κ wide H E Ends s.1 x s.2 hs)).bind (n := 0) (ψ := fun r => Good r.2.2)
      (f := fun r : x.Reply × Desk p => pure (r.1, s.1, r.2)) fun _ h => h).mono le_rfl fun _ h => h
    rcases y with y | y
    exacts [⟨hw y, fun _ => trivial⟩, trivial]
  have moves (k) : Law.Own isHash Sum.isRight (code (p := p) κ H E wide Ends g).host (A.shadow (keysOf κ k)) (k, .empty) (movesOf p a G) := by
    refine own_sendsBy (I := fun s => Good s.2) (cH := 0) (fun x s hx hs => ?_) _ a G _ _ good_empty (hs _).2 (le_moves (κ := κ))
    show Costs _ (_ <$> (answerQ κ wide H E Ends s.1 x s.2).via _) _ _
    rw [answerQ_move hx]
    refine ((costs_via (fun y => ?_) (sc_frames s.1 x s.2 hs)).bind (n := 0) (ψ := fun r => Good r.2.2)
      (f := fun r : x.Reply × Desk p => pure (r.1, s.1, r.2)) fun _ h => h).mono le_rfl fun _ h => h
    rcases y with y | y
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  obtain ⟨w, -⟩ := (Lifting.serve _ _ _ _ _ _ _ _ A (code (p := p) κ H E wide Ends g) isHash Sum.isLeft q d h 0 (own p a F) 0
    (fun k => mine (wOwn p κ) _ (fun _ => le_rfl) k (le_own (by simp only [unitCost, frameCost, wOwn]; nlinarith) (by simp only [moveCost, wOwn]; nlinarith)))
    fun _ _ => trivial).1 1 caps pt
  simp only [zero_add, add_zero, one_mul] at w
  have al (k) : Alike ((code (p := p) κ H E wide Ends g).run A.shadow k) (B.shadow k) :=
    (shadow_serve (code (p := p) κ H E wide Ends g).last (caps.2 _) (fun f v => stays_plain pt v) _ _).trans
      (Log.cutOff _ _ _ _ _ Sum.isLeft y A.start _ _ _ q d 0 (w.2 k) (w.1.2 k)).1.symm
  refine ⟨(Lifting.trims _ _ _ _ _ _ _ q d _ y w).1, fun k => ⟨code_run g A.shadow k ▸ same_of_alike (al k), ((al k).calls_iff _).1 ?_⟩⟩
  show Law.Calls _ ((A.shadow (keysOf κ k)).serve (code (p := p) κ H E wide Ends g).host (k, .empty) >>= _) _
  refine Law.calls_bind.2 (Law.spends_of_calls (k := movesOf p a G) (calls_of_own pt ?_ _ _ _ (moves k)) le_rfl fun _ _ _ => trivial)
  rintro (y | y) h <;> first | rfl | cases h
theorem tables : Tables := by
  intro p κ g M ids links x s hx
  cases x
  case hash y => exact ⟨.ret (g y), trivial, rfl⟩
  all_goals cases hx
open Gyre.Keyed.Typed.Lifted in
theorem terms_same {T T' : Gyre.Keyed.Typed.Adversary p (prims κ)} (u : ∀ k, Quantum.Same (T k) (T' k)) (NG N L : ℕ) :
    linkTerms κ H E wide T NG N = linkTerms κ H E wide T' NG N ∧ keyTerms κ H E wide T NG N L = keyTerms κ H E wide T' NG N L := by
  have cl (k) : Prog.Same (Gyre.Keyed.Typed.client enc (mat E) (suiteOf wide) H E NG N T k) (Gyre.Keyed.Typed.client enc (mat E) (suiteOf wide) H E NG N T' k) :=
    Quantum.Same.bind (Quantum.Same.aside _ (Quantum.Same.serve (u k) _ _)) fun _ => Quantum.Same.refl _
  have lay {I Q α J G β : Type} {R : Q → Type} {RG : G → Type} (L : Layer I R α J RG β) {P P' : I → Prog Q R α} (e : ∀ i, Quantum.Same (P i) (P' i)) (j) :
      Quantum.Same (L.run P j) (L.run P' j) := Same.aside L.ν (Prog.Same.right _ fun _ => Prog.Same.left (Prog.Same.serve (e _) _ _) _)
  have sim (Γ) : Prog.Same (simulator enc (mat E) Γ H E T) (simulator enc (mat E) Γ H E T') :=
    Prog.Same.right _ fun z => Prog.Same.map (Same.aside _ (Prog.Same.serve (u _) _ _)) _
  have on (g k) : Prog.Same (online enc (mat E) H E g N T k) (online enc (mat E) H E g N T' k) :=
    Prog.Same.map (Prog.Same.right _ fun ω => Prog.Same.map (Same.aside _ (Prog.Same.serve (sim _) _ _)) _) _
  have bd (g k) : Prog.Same (Band.Keyed.Lifted.banded enc (mat E) H E g N T k) (Band.Keyed.Lifted.banded enc (mat E) H E g N T' k) :=
    Prog.Same.map (Prog.Same.right _ fun ω => Prog.Same.map (Same.aside _ (Prog.Same.serve (sim _) _ _)) _) _
  have e₁ (i) := euf_same (prims κ).sig Env.closed (lay (forgerLayer i) cl)
  have e₂ (i l) := cca_same (prims κ).kem Env.closed (lay (distinguisherLayer i l) cl)
  simp only [forger_run, distinguisher_run] at e₁ e₂
  have k₁ (g) : (World.plain H E).euf65 true L (Band.toStock _ L (Band.Keyed.Lifted.banded enc (mat E) H E g N T)) =
      (World.plain H E).euf65 true L (Band.toStock _ L (Band.Keyed.Lifted.banded enc (mat E) H E g N T')) :=
    euf_same ((World.plain H E).mldsa true Stock.key L 55) _ fun k => Prog.Same.via (bd g k) _
  have k₂ (g) : (World.plain H E).euf65 true L (Online.toStock _ L (online enc (mat E) H E g N T)) =
      (World.plain H E).euf65 true L (Online.toStock _ L (online enc (mat E) H E g N T')) :=
    euf_same ((World.plain H E).mldsa true Stock.key L 55) _ fun k => Prog.Same.via (on g k) _
  have k₃ (g τ) : (World.plain H E).mlwe65 (Online.toMlwe _ false L (online enc (mat E) H E g N T) τ) =
      (World.plain H E).mlwe65 (Online.toMlwe _ false L (online enc (mat E) H E g N T') τ) := mlwe_same _ _ fun x y => by
    have := lay (mlweLayer H E L false τ) (on g) (x, y)
    rwa [run_mlwe, run_mlwe] at this
  exact ⟨by simp only [linkTerms, e₁, e₂], by simp only [keyTerms, k₁, k₂, k₃]⟩
theorem joins : Joins := fun wide p κ H E Ends A NG N L a F G q d h g y ok caps hs =>
  terms_same (fun k => ((staysQuantum wide p κ H E Ends A a F G q d h g y ok caps hs).2 k).1) NG N L
end Gyre.Party.Lifted
