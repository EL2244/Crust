import Flurry.Proof.BaseVia
import Flurry.Proof.PathsFactorBase
import Common.Hops.Main
/-! # The rules on oracles pass through a program that runs the adversary once and has no private oracle -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {I Q α I' Q' α' σ β : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

/-- A program, as code of a layer. -/
def inLayer (p : Prog Q' R' β) : Prog (Q' ⊕ Empty) (Two R' Nothing) β := p.via fun x => call (Sum.inl x)
theorem calls_inLayer {p : Prog Q' R' β} {n : ℕ} (h : Law.Calls o' p n) : Law.Calls (onBelow o') (inLayer p) n :=
  calls_via (o := o') (o' := onBelow o') (fun x => call (Sum.inl x)) (fun _ => And.intro le_rfl fun _ => trivial) h
variable (first : I' → Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (last : α → σ → Prog Q' R' α')
def around' (A : I → Prog Q R α) (i : I') : Prog Q' R' α' :=
  first i >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2
def layerOf : Layer I R α I' R' α' :=
  ⟨σ, Empty, Nothing, fun _ => .pure (), fun i => inLayer (first i), fun x s => inLayer (host x s), fun a s => inLayer (last a s)⟩
theorem run_layerOf (A : I → Prog Q R α) : (layerOf first host last).run A = around' first host last A := by
  funext i
  have : (layerOf first host last).run A i = aside (fun _ => .pure ()) (inLayer (around' first host last A i)) := by
    simp only [Layer.run, layerOf, around', inLayer, via_bind, via_serve]; rfl
  rw [this, aside, inLayer, Paths.keeps_left, Functor.map_map]; exact id_map _
variable {first host last}
theorem bounds_through [Nonempty σ] {r : Rules} {A : I → Prog Q R α} {a b c N : ℕ}
    (fwd : ∀ x s, o x → ∃ (y : Q') (e : R' y → R x), o' y ∧ host x s = (fun v => (e v, s)) <$> call y)
    (h1 : ∀ i, Law.Calls o' (first i) a) (h2 : ∀ x s, ¬ o x → Law.Calls o' (host x s) b) (h3 : ∀ x s, Law.Calls o' (last x s) c)
    (hs : Common.Sends o A N) (h : r.Bounds o A) {n : ℕ} (l : a + b * N + c ≤ n) :
    (r.under id n).Bounds o' (around' first host last A) := by
  rw [← run_layerOf]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (layerOf first host last) o o' id (fun x s hx => ?_) ‹_› A r n ?_ h
  · obtain ⟨y, e, hy, E⟩ := fwd x s hx
    exact ⟨.ask (.inl y) fun v => .ret (e v), by show inLayer _ = _; rw [E]; rfl, fun k => ⟨hy, le_rfl, fun _ => trivial⟩⟩
  · refine (Hop.owns _ _ _ _ _ _ _ _ _ o _ A N hs).2.1 (fun _ m => b * m + c) n ⟨fun i => ?_, fun x s m hx => ?_, fun x s m => ?_⟩
    · exact Law.spends_of_calls (calls_inLayer (h1 i)) (by omega) fun _ _ _ => by omega
    · exact Law.spends_of_calls (calls_inLayer (h2 x s hx)) (by rw [Nat.mul_succ]; omega) fun _ _ _ => by
        rw [Nat.mul_succ] at *; omega
    · exact Law.calls_mono (calls_inLayer (h3 x s)) (by omega)
end Flurry
