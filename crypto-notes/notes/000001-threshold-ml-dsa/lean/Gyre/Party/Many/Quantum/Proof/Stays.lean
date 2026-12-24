import Gyre.Party.Many.Quantum.Statement.Claim
import Gyre.Party.Many.Quantum.Proof.Pass
import Quantum.Lift.Proof.Serve
import Gyre.Keyed.Quantum.Proof.StaysJoin
/-! # The translator keeps the adversary quantum -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Prog Quantum
open Gyre.Engine (Setup mlweLayer run_mlwe euf_same mlwe_same)
open Gyre.Records (distinguisher)
open Gyre.Records.Typed.Givers (client)
open Gyre.Records.Typed.Lifted (online simulator)
open Gyre.Band.Records.Lifted (banded)
open Gyre.Keyed.Typed.Lifted (cca_same)
open Gyre.Party.Bridge (Costs mat suiteOf)
open Gyre.Party.Lifted (costs_via calls_of_own)
variable {p : Setup} {κ : Fixed} {K : ℕ} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {α β : Type}

theorem code_run (g) (𝒜 : Adversary p) (k) : translatorOn κ K wide H E Ends g 𝒜 k = (code κ K H E wide Ends g).run 𝒜 k := by
  show _ = (𝒜 (keysOf κ K k)).serve (code κ K H E wide Ends g).host (k, .empty) >>= _
  have := serve_abs (fun s : Desk p => (k, s)) (h := fun x s => (answerQ κ K wide H E Ends k x s).via fun | .inl y => call y | .inr y => pure (g y))
    (h' := (code κ K H E wide Ends g).host) (fun _ _ => rfl) (𝒜 (keysOf κ K k)) .empty
  refine Eq.trans ?_ (congrArg (· >>= _) this)
  refine Eq.trans ?_ (bind_map_left _ _ _).symm
  rw [translatorOn, via_serve]; rfl
theorem staysQuantum : StaysQuantum := by
  intro wide p κ K H E Ends A a F G q d h g y caps hs B
  have pt : Law.Pointwise isHash Sum.isLeft 1 (code (p := p) κ K H E wide Ends g).host := by
    intro x s hx
    cases x
    case hash y =>
      obtain ⟨f, a, e⟩ := hash_shape (κ := κ) (K := K) (wide := wide) y s.2
      refine ⟨f (g y), ?_, ?_⟩
      · rcases a (g y) with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
        exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
      · show _ <$> (hashB κ K wide (y.1, y.2.1) s.2).via _ = _
        rw [e, via_map, via_bind, via_call, pure_bind, via_via, Functor.map_map]
        rcases a (g y) with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a] <;> rfl
    all_goals cases hx
  have mine (k) : Law.Own isHash Sum.isLeft (code κ K H E wide Ends g).host (A.shadow (keysOf κ K k)) (k, .empty) (own p a F) := by
    refine own_sends (I := fun s => DeskOK s.2) (cH := (wOwn p κ K).cI) (fun x s hx hs => ?_) _ a F _ _ good_empty (hs _) (own_wOwn (κ := κ) (K := K))
    show Costs _ (_ <$> (answerQ κ K wide H E Ends s.1 x s.2).via _) _ _
    rw [answerQ_move hx]
    refine ((costs_via (fun y => ?_) (sc_answerM (W := wOwn p κ K) κ K wide H E Ends s.1 x s.2 hs)).bind (n := 0) (ψ := fun r => DeskOK r.2.2)
      (f := fun r : x.Reply × Desk p => pure (r.1, s.1, r.2)) fun _ h => h).mono le_rfl fun _ h => h
    rcases y with y | y
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  have moves (k) : Law.Own isHash Sum.isRight (code κ K H E wide Ends g).host (A.shadow (keysOf κ K k)) (k, .empty) (movesOf a G) := by
    refine own_sendsBy (I := fun s => DeskOK s.2) (cH := 0) (fun x s hx hs => ?_) _ a G _ _ good_empty (hs _).2 (le_moves (p := p) (κ := κ) (K := K))
    show Costs _ (_ <$> (answerQ κ K wide H E Ends s.1 x s.2).via _) _ _
    rw [answerQ_move hx]
    refine ((costs_via (fun y => ?_) (sc_frames s.1 x s.2 hs)).bind (n := 0) (ψ := fun r => DeskOK r.2.2)
      (f := fun r : x.Reply × Desk p => pure (r.1, s.1, r.2)) fun _ h => h).mono le_rfl fun _ h => h
    rcases y with y | y
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  obtain ⟨w, -⟩ := (Lifting.serve _ _ _ _ _ _ _ _ A (code κ K H E wide Ends g) isHash Sum.isLeft q d h 0 (own p a F) 0 mine fun _ _ => trivial).1 1 caps pt
  simp only [zero_add, add_zero, one_mul] at w
  have al (k) : Alike ((code κ K H E wide Ends g).run A.shadow k) (B.shadow k) :=
    (shadow_serve (code κ K H E wide Ends g).last (caps.2 _) (fun f v => stays_plain pt v) _ _).trans
      (Log.cutOff _ _ _ _ _ Sum.isLeft y A.start _ _ _ q d 0 (w.2 k) (w.1.2 k)).1.symm
  refine ⟨(Lifting.trims _ _ _ _ _ _ _ q d _ y w).1, fun k => ⟨code_run g A.shadow k ▸ same_of_alike (al k), ((al k).calls_iff _).1 ?_⟩⟩
  show Law.Calls _ ((A.shadow (keysOf κ K k)).serve (code κ K H E wide Ends g).host (k, .empty) >>= _) _
  refine Law.calls_bind.2 (Law.spends_of_calls (k := movesOf a G) (calls_of_own pt ?_ _ _ _ (moves k)) le_rfl fun _ _ _ => trivial)
  rintro (y | y) h <;> first | rfl | cases h
theorem tables : Tables := by
  intro p κ K ids g M links wide x s hx
  cases x
  case hash y => exact ⟨.ret (g y), trivial, rfl⟩
  all_goals cases hx
theorem each_same {T T' : Records.Typed.Adversary p (primitives p κ K)} (u : ∀ k, Quantum.Same (T k) (T' k)) (NG N L : ℕ) :
    let π := primitives p κ K; let W := World.plain H E; let C X := client enc (mat E) (suiteOf wide) H E NG N X
    (∀ i, π.sig.euf Env.closed (Records.forger p.C (C T) i) = π.sig.euf Env.closed (Records.forger p.C (C T') i)) ∧
    (∀ i l, π.kem.cca Env.closed (distinguisher p.C (C T) i l) = π.kem.cca Env.closed (distinguisher p.C (C T') i l)) ∧
    (∀ g, W.euf65 true L (Band.toStock _ L (banded enc (mat E) H E g N T)) = W.euf65 true L (Band.toStock _ L (banded enc (mat E) H E g N T'))) ∧
    (∀ g, W.euf65 true L (Online.toStock _ L (online enc (mat E) H E g N T)) = W.euf65 true L (Online.toStock _ L (online enc (mat E) H E g N T'))) ∧
    ∀ g τ, W.mlwe65 (Online.toMlwe _ false L (online enc (mat E) H E g N T) τ) = W.mlwe65 (Online.toMlwe _ false L (online enc (mat E) H E g N T') τ) := by
  have cl (k) : Prog.Same (client enc (mat E) (suiteOf wide) H E NG N T k) (client enc (mat E) (suiteOf wide) H E NG N T' k) :=
    Quantum.Same.bind (Quantum.Same.aside _ (Quantum.Same.serve (u k) _ _)) fun _ => Quantum.Same.refl _
  have lay {I Q α J G β : Type} {R : Q → Type} {RG : G → Type} (L : Layer I R α J RG β) {P P' : I → Prog Q R α} (e : ∀ i, Quantum.Same (P i) (P' i)) (j) :
      Quantum.Same (L.run P j) (L.run P' j) := Same.aside L.ν (Prog.Same.right _ fun _ => Prog.Same.left (Prog.Same.serve (e _) _ _) _)
  have sim (z Γ) : Prog.Same (simulator z enc (mat E) Γ H E T) (simulator z enc (mat E) Γ H E T') :=
    Prog.Same.map (Same.aside _ (Prog.Same.serve (u _) _ _)) _
  have on (g k) : Prog.Same (online enc (mat E) H E g N T k) (online enc (mat E) H E g N T' k) := Prog.Same.right _ fun z =>
    Prog.Same.map (Prog.Same.right _ fun ω => Prog.Same.map (Same.aside _ (Prog.Same.serve (sim z _) _ _)) _) _
  have bd (g k) : Prog.Same (banded enc (mat E) H E g N T k) (banded enc (mat E) H E g N T' k) := Prog.Same.right _ fun z =>
    Prog.Same.map (Prog.Same.right _ fun ω => Prog.Same.map (Same.aside _ (Prog.Same.serve (sim z _) _ _)) _) _
  refine ⟨fun _ => euf_same _ _ fun _ => Prog.Same.right _ fun _ => Prog.Same.left (Prog.Same.serve (cl _) _ _) _,
    fun _ _ => cca_same _ _ fun _ => Prog.Same.right _ fun _ => Prog.Same.right _ fun _ => Prog.Same.map (Prog.Same.serve (cl _) _ _) _,
    fun g => euf_same ((World.plain H E).mldsa true Stock.key L 55) _ fun k => Prog.Same.via (bd g k) _,
    fun g => euf_same ((World.plain H E).mldsa true Stock.key L 55) _ fun k => Prog.Same.via (on g k) _, fun g τ => mlwe_same _ _ fun x y => ?_⟩
  have := lay (mlweLayer H E L false τ) (on g) (x, y)
  rwa [run_mlwe, run_mlwe] at this
theorem terms_same {T T' : Records.Typed.Adversary p (primitives p κ K)} (u : ∀ k, Quantum.Same (T k) (T' k)) (NG N L : ℕ) :
    linkTerms κ K H E wide T NG N = linkTerms κ K H E wide T' NG N ∧ keyTerms κ K H E wide T NG N L = keyTerms κ K H E wide T' NG N L := by
  obtain ⟨e₁, e₂, k₁, k₂, k₃⟩ := each_same (wide := wide) (H := H) (E := E) u NG N L
  exact ⟨by simp only [linkTerms, Records.linkTerms, e₁, e₂], by simp only [keyTerms, k₁, k₂, k₃]⟩
theorem joins : Joins := fun wide p κ K H E Ends A NG N L a F G q d h g y caps hs =>
  terms_same (fun k => ((staysQuantum wide p κ K H E Ends A a F G q d h g y caps hs).2 k).1) NG N L
theorem byCircuits_of (hS : Records.Typed.Lifted.Joins) (hW : Band.Records.Lifted.Joins) : ByCircuits := by
  intro wide p κ K H E Ends A NG N L a F G q d h g y caps hs π W a' h' n m B 𝒯 C cl
  obtain ⟨cB, st⟩ := staysQuantum wide p κ K H E Ends A a F G q d h g y caps hs
  obtain ⟨e₁, e₂, k₁, k₂, k₃⟩ := each_same (wide := wide) (H := H) (E := E) (fun k => (st k).1) NG N L
  cases wide
  · obtain ⟨j₁, j₂, j₃, j₄⟩ := hS p π enc (mat E) H E B NG N L a' q d h' cB fun k => (st k).2
    exact ⟨fun i => ⟨(e₁ i).trans (j₃ i).1, (j₃ i).2⟩, fun i l => ⟨(e₂ i l).trans (j₄ i l).1, (j₄ i l).2⟩,
      fun j => ⟨⟨(k₂ j).trans (j₁ j).1, (j₁ j).2⟩, fun τ => ⟨(k₃ j τ).trans (j₂ j τ).1, (j₂ j τ).2⟩⟩⟩
  · obtain ⟨j₁, j₃, j₄⟩ := hW p π enc (mat E) H E B NG N L a' q d h' cB fun k => (st k).2
    exact ⟨fun i => ⟨(e₁ i).trans (j₃ i).1, (j₃ i).2⟩, fun i l => ⟨(e₂ i l).trans (j₄ i l).1, (j₄ i l).2⟩, fun j => ⟨(k₁ j).trans (j₁ j).1, (j₁ j).2⟩⟩
end Gyre.Party.Many.Lifted
