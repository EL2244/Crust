import Gyre.Records.Quantum.Proof.Point
import Gyre.Records.Quantum.Proof.Format
import Gyre.Records.Late.Proof.ChainThrough
import Gyre.Late.Proof.Mirror
import Gyre.Engine.Proof.GyreGood
/-! # The chance of luck under the simulator -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (gyreGood law_aside tableHost)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

abbrev Up (p : Setup) (π : Primitives) := Late.Chain.Up (kinds p π)
def fixSide (g : (x : Side p π) → x.Out) : (x : (Late.In (kinds p π) ⊕ Late.Move (kinds p π)) ⊕ Side p π) →
    Up p π (Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out x) | .inl a => call a | .inr y => pure (g y)
theorem via_count {o : Late.In (kinds p π) ⊕ Late.Move (kinds p π) → Bool} (g) {c : Outer p π α} {n}
    (h : c.Calls (Sum.elim o fun _ => false) n) : (c.via (fixSide g)).Calls o n := by
  simpa using Calls.via (k := 1) (g := fixSide g) (by rintro (x | x); exacts [by simpa using .call _, trivial]) h
theorem via_plain (g) {c : Tabs p π α} {n} (h : Law.Plain (fun _ => true) c n) : Law.Plain Late.oracles ((lift c).via (fixSide g)) n := by
  induction c generalizing n with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩
    · have := Gyre.Late.Chain.plain_bind (ih _ (h.2.2 (g x))) (f := pure) (n := 0) (fun _ => trivial) (Nat.sub_le n 1)
      rw [bind_pure] at this; exact this
instance countableSide (x : Side p π) : Countable x.Out := by
  rcases x with x | x | x
  · cases x <;> infer_instance
  · cases x <;> infer_instance
  · infer_instance
/-- For any good suite. -/
theorem passes_any [Inhabited π.kem.EK] (hK : Late.Keeps) {Γ : Suite} (G : Γ.Good) (enc mat H E) (𝒜 : Adversary p π) (a : ℕ) (hp : p.N ≤ 2 ^ 20)
    (ha : ∀ k, Law.Calls Sum.isRight (𝒜 k) a) (e : ℝ) (he : 0 ≤ e) (rule : ∀ k, HashChain.Resists Sum.isLeft hashes (𝒜 k)
      (Late.sizes (kinds p π) Γ 7 (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4)) (chained p π * a) (parted p * a) e) (z : Seeds p.N π) :
    Late.luckChance (format mat z.public) Γ H E (simulator z enc mat Γ H E 𝒜) ≤ e := by
  obtain ⟨names, ok⟩ := formats p π mat z.public hp
  let ans (ω : Late.Draws (kinds p π)) := Late.answer (format mat z.public) Γ H E Late.plainHook ω
  let K ω := under (tableHost Late.In.law) (ans ω)
  let X := (𝒜 z.public).serve (respond z enc mat Γ H E) .empty
  let φ (ω : Late.Draws (kinds p π)) (s : Late.State (kinds p π)) := Common.ind (Function.Injective ω.2 ∧ Late.Luck Γ H E s)
  have form {γ : Type} (ω) (c : Up p π γ) : (mean (Env.closed.law (aside Late.In.law (c.serve (ans ω) (.empty, ())))) fun y => φ ω y.2.1) =
      mean (lawWith (K ω) c ((.empty, ()), fun _ => none)) fun r => φ ω r.2.1.1 := by
    rw [law_aside, mean_map, mean_lawWith_serve]
  have one : (mean (unif (Late.Draws (kinds p π))) fun ω =>
      mean (lawWith (K ω) (aside Side.law X) ((.empty, ()), fun _ => none)) fun r => φ ω r.2.1.1) ≤ .ofReal e := by
    have := Gyre.Late.averaged' Side.law (sample (unif (Late.Draws (kinds p π))) >>= fun ω =>
        (ω, ·) <$> X.serve (Gyre.Late.drawing (K ω)) ((.empty, ()), fun _ => none)) (pure ()) (fun r => φ r.1 r.2.2.1.1) (fun _ => .ofReal e) fun g => ?_
    · refine le_trans (le_of_eq ?_) (this.trans (by simp))
      refine Eq.trans (mean_congr _ fun ω _ => ?_) (mean_bind _ _ _).symm
      rw [Gyre.Late.aside_lazy, Gyre.Late.Chain.lazy_ro, Gyre.Late.Chain.lazy_ro, mean_map, mean_map]
      symm; erw [mean_lawWith_map]
    have b := Late.Chain.chained_through H E G hK ok Sum.isLeft hashes (𝒜 z.public)
      (fun x m => (respond z enc mat Γ H E x m).via (fixSide g)) .empty a _ _ (3 * busy p) e ?_ ?_
      (by convert ha z.public using 2 with x; cases x <;> rfl) le_rfl le_rfl (rule z.public)
    · refine le_trans (le_of_eq ?_) ((ENNReal.le_ofReal_iff_toReal_le (mean_ne_top _ fun _ => mean_ind_le_one _ _) he).2 b |>.trans (by simp))
      refine (mean_bind _ _ _).trans (mean_congr _ fun ω _ => ?_)
      refine (congrArg (mean · _) (Gyre.Late.Chain.fixed_map g (ω, ·) _)).trans ?_
      rw [mean_map, Gyre.Late.fixed_drawing, Gyre.Late.fixedly_via g _ _ _ (fixSide g) (fun _ => rfl) fun _ => rfl, via_serve]
      exact (form ω _).symm
    · rintro (x | mv) m hx
      swap; · cases hx
      exact ⟨_, via_map .., ⟨_, via_plain g (Point.look z 0 False False True m x).1⟩,
        (via_count g (Cost.lift (Point.look z 0 False False True m x).2).2).law⟩
    · rintro (x | mv) m hx
      · cases hx
      exact ⟨via_count g (Cost.mimic ..).1, via_count g (Cost.mimic ..).2⟩
  refine Env.pr_le_ofReal _ he ?_
  rw [← mean_ind_true, Env.law_map, mean_map, Late.play, Env.law_sample_seq, mean_bind]
  refine le_trans (le_of_eq (mean_congr _ fun ω _ => ?_)) one
  rw [Env.law_map, mean_map]
  refine (form ω _).trans ?_
  rw [simulator]
  exact mean_lawWith_map ..
theorem passes_of (hK : Late.Keeps) : Passes := fun _ _ _ enc mat _ _ H E 𝒜 _ _ a hp ha e he rule =>
  passes_any hK gyreGood enc mat H E 𝒜 a hp.1 ha e he rule
end Gyre.Records.Typed.Lifted
