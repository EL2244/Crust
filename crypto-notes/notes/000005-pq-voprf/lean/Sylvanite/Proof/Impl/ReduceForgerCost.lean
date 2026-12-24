import Sylvanite.Proof.Impl.ReduceForgerRun
import Sylvanite.Proof.Impl.ReduceForgerBase
import Sylvanite.Proof.Math.Final.Played
import Sylvanite.Proof.Math.Final.Guess
/-! The cost of the forger layer from bounds on the steps of its code. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Final.Model Cost Scheme Comp
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} (K : ClientCode cx S L X E ε) (u : U128) {α : Type}

/-- By kind of step: events, strings hashed and their bytes; and events for each byte of the call. -/
structure Nums where
  (s h b : ℕ → ℕ)
  per : ℕ

/-- Bounds, by kind of step, on the events, the hashed strings and their bytes of each step from a well-formed state,
with events also charged per byte of the call. The hashed strings number at most `Env.fuel`, each is shorter than 2^31
bytes, and only unrouted steps may hash bytes in proportion to the call. -/
def StepBounds (n : Nums) : Prop := (∀ k, n.h k ≤ Env.fuel) ∧
  ∀ c s op m ws O, c < 2 ^ 111 → Wf K u c s → In op m ws s →
  let r := (forgerProgram cx u).code s op m ws O
  r.steps ≤ n.s (kind op s) + n.per * load m s true ∧ r.asked.length ≤ n.h (kind op s) ∧
    (r.asked.map List.length).sum ≤ n.b (kind op s) + (if isRouted s then 0 else load m s true) ∧
    ∀ b ∈ r.asked, b.length < 2 ^ 31

variable {K u} {n : Nums} (hS : StepBounds K u n)

include hS in
theorem StepBounds.few : Few K u := fun c s op m w O hc h h' => (hS.2 c s op m w O hc h h').2.1.trans (hS.1 _)

theorem with_cost {Q β} {R : Q → Type} {w w' : Q → ℕ} {c : Comp Q R β} {k k' P} (h : c.Bound w k P)
    (h' : c.Cost w' k') : c.Bound w' k' P := by
  induction c generalizing k k' with
  | pure a => exact h
  | query q f ih => exact ⟨h'.of_query.1, fun r => ih r (h.2 r) (h'.of_query.2 r)⟩
  | sample p f ih => exact fun b => ih b (h b) (h'.of_sample b)

theorem sum_affine (l : List Bytes) (x y : ℕ) :
    (l.map fun b => x + y * b.length).sum = x * l.length + y * (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The weight of a step of kind `k`, when an event weighs `a` and a hash of `l` bytes `v₀ + v₁ l`.
Routing a string takes `d` events, and the private table the rest. -/
def Nums.weight (n : Nums) (d a v₀ v₁ k : ℕ) : ℕ :=
  a * (n.s k + if k = 17 ∨ k = 19 ∨ k = 22 then (d + 8267) * n.h k + 697 * n.b k else 0) +
    v₀ * n.h k + v₁ * n.b k

variable (hK : ∀ s op, Keeps K u s op) {d : ℕ} (hR : (forgerProgram cx u).Routes notCoins d)
  {w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ} {a v₀ v₁ : ℕ} (ha : ∀ k : ℕ, w (.inl (.inl k)) ≤ a * k)
  (hv : ∀ b : Bytes, b.length < 2 ^ 31 → w (.inl (.inr b)) ≤ v₀ + v₁ * b.length)
include hS hK hR ha hv

theorem runs : Runs K u w (n.weight d a v₀ v₁) (a * n.per + v₁) := by
  intro c s op m ws hc wf hi
  have hf := fine hS.few (hK s op) hc wf hi
  have hQ : ∀ O, ∃ o, ((forgerProgram cx u).code s op m ws O).val = some o ∧
      Wf K u (c + bump op s) o.1 ∧ Next u op m s o := fun O => by
    obtain ⟨o, e, h⟩ := WP.spec_imp_exists (hK s op c m ws O hc wf hi)
    exact ⟨o, code_val e, h⟩
  have hb := fun O => hS.2 c s op m ws O hc wf hi
  have hh : ∀ O, (((forgerProgram cx u).code s op m ws O).asked.map fun b => w (.inl (.inr b))).sum ≤
      v₀ * n.h (kind op s) + v₁ * (n.b (kind op s) + load m s true) := fun O => by
    refine (List.sum_le_sum fun b h => hv b ((hb O).2.2.2 b h)).trans ?_
    rw [sum_affine]
    exact add_le_add (Nat.mul_le_mul_left _ (hb O).2.1)
      (Nat.mul_le_mul_left _ ((hb O).2.2.1.trans (by split <;> omega)))
  cases hs : isRouted s
  · refine run_bound _ _ ha (fun _ => le_rfl) hf (fun O => ?_) hQ
    refine (add_le_add (Nat.mul_le_mul_left a (hb O).1) (hh O)).trans ?_
    simp only [Nums.weight, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega
  · have k : kind op s = 17 ∨ kind op s = 19 ∨ kind op s = 22 := by
      cases s <;> simp_all [isRouted, kind]
    have t := routed_ticks srvBelow hR (w := Sum.elim (Sum.elim id fun _ => 0) fun _ => 0) (fun _ => le_rfl)
      (fun _ => Nat.zero_le _) hf
      (Q := fun r => ∃ o, r = some o ∧ Wf K u (c + bump op s) o.1 ∧ Next u op m s o) (W := n.s (kind op s) + n.per * load m s true +
        ((d + 8267) * n.h (kind op s) + 697 * n.b (kind op s))) (fun O => by
        have e : (fun b : Bytes => d + opCost (.priv b)) = fun b => (d + 8267) + 697 * b.length :=
          funext fun b => by simp only [opCost]; omega
        obtain ⟨h1, h2, h3, -⟩ := hb O
        rw [if_pos hs] at h3
        rw [e, sum_affine]
        exact add_le_add h1 (add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h3))) hQ
    have t' := routed_hashes srvBelow hR (w := Sum.elim (Sum.elim (fun _ => 0) fun b => w (.inl (.inr b)))
      fun _ => 0) (fun _ => rfl) (fun _ => le_rfl) hf hh
    have quiet : ((layerEnv (forgerProgram cx u) srvBelow).run true
        ((forgerProgram cx u).code s op m ws)).Cost (Sum.elim (fun _ => 0) fun q => w (.inr q)) 0 :=
      routed_hashes srvBelow hR (v := fun _ => 0) (fun _ => rfl) (fun _ => le_rfl) hf (by simp)
    refine with_cost t (((((t.cost.smul a).add t').add quiet).mono_weight ?_).mono (le_of_eq ?_))
    · rintro ((k | b) | q)
      · exact ha k
      · exact Nat.le_add_left _ _
      · simp
    · simp only [Nums.weight, if_pos k]; ring

end Sylvanite.Impl.Forger
