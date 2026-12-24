import Model.Lighter.GaSmpA
/-! The records of one block against the simulated records. -/
namespace Lighter.Layer
open Skel Skel.Dist Sig E2E Classical
open Sig.Assemble (coef toq)
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int}
attribute [local irreducible] unifNat prodF sumTo
theorem smp_dom (hK : K.Fit) {F : Rat} (hF : 1 ≤ F) (hA : K.FlatAt A F) {R : Row} (hR : R ∈ K.rows) {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63)
    (xa : Nat → Nat → Int) (void : Nat → Bool) :
    Dom (F ^ 32) (K.realSmp sb A s R f xa void) (K.records sb A (K.abar A s) (R.rej s f) R f xa void) := by
  have h0 : (0 : Rat) ≤ F := Rat.le_trans (by decide) hF
  have hd := Dom.mix R.blockLaw (Rat.pow_nonneg (n := (List.range 32).length) h0) fun x _ =>
    prodF_dom (fun _ => Rec.done) h0 (fun a => entry_dom (sb := sb) (s := s) hF (hK.1 R hR)
      (hA R hR f h1 h2 (R.nonce x a) (xa a)) (void a)) (List.range 32)
  rw [List.length_range] at hd
  refine hd.congr (Eqv.refl _) fun g => ?_
  simp only [records, Row.rej, draws, E_bind]
  rw [E_comm]
  refine E_congr _ fun x => ?_
  rw [prodF_bind _ _ (fun _ => []) _ List.nodup_range]
  simp only [E_bind]
  refine E_congr _ fun ys => ?_
  rw [prodF_bind _ _ (fun _ => ((0, 0), none)) _ List.nodup_range]
  simp only [E_bind]
theorem pair_ok {R : Row} (hL : R.toLevel = K.toLevel) (ys : List Y) : R.Good (K.pairOf sb ys) ∨ K.pairOf sb ys = (0, 0) := by
  unfold pairOf
  cases h : K.select sb ys with
  | none => exact .inr rfl
  | some c => exact .inl (by rw [hL]; exact K.select_good sb h)
theorem domBad_of {α : Type} {F δ : Rat} {P Q S : Dist α} (hF : 0 ≤ F) (h : Dom F P Q) (h' : Close δ Q S) : DomBad F (F * δ) P S := fun g hg => by
  have a := h g fun x => (hg x).1
  have b := Rat.mul_le_mul_of_nonneg_left (h' g hg) hF
  rw [Rat.mul_add] at b
  exact Rat.le_trans a b
theorem smp_cut {H : Ana} (hK : K.Fit) (hH : H.Holds K) (hA : H.bad A = false) (hs : K.Short s) (hk : ∀ R ∈ K.rows, R.KeyTest s)
    {R : Row} (hR : R ∈ K.rows) {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (xa : Nat → Nat → Int) (void : Nat → Bool) :
    ∃ C, Close (H.F ^ 32 * H.δ) (K.realSmp sb A s R f xa void) C ∧
      RenyiLe H.b C ((K.simLaws sb A H.toSims (K.abar A s)).smp R f xa void) ((H.F ^ 32) ^ (H.b + 1) * H.ρ) := by
  obtain ⟨_, hδ, hρ, hF, _⟩ := hH.pos
  have hL := hK.1 R hR
  have h0 : (0 : Rat) ≤ H.F ^ 32 := Rat.pow_nonneg (Rat.le_trans (by decide) hF)
  have hb : ∀ ys : Nat → List Y, ∃ cut, Close H.δ (R.rej s f fun a => K.pairOf sb (ys a)) cut ∧ RenyiLe H.b cut (H.sim R f) H.ρ :=
    fun ys => hH.block R hR s (by rw [hL]; exact hs) (hk R hR) f h1 h2 _ fun a _ => pair_ok hL (ys a)
  obtain ⟨cut, hcut⟩ := Classical.axiomOfChoice hb
  let pa : (Nat → List Y) → (Nat → Row.Out) → Dist (Nat → Rec) := fun ys o =>
    prodF (fun a => if void a then .pure .done else K.post sb A (K.abar A s) R f (xa a) (ys a) (o a)) (fun _ => .done) (List.range 32)
  have c1 : Close H.δ (K.records sb A (K.abar A s) (R.rej s f) R f xa void) ((draws ysLaw [] 32).bind fun ys => (cut ys).bind (pa ys)) :=
    Close.mix _ hδ fun ys _ => (hcut ys).1.kernel _
  have c2 : RenyiLe H.b ((draws ysLaw [] 32).bind fun ys => (cut ys).bind (pa ys))
      ((K.simLaws sb A H.toSims (K.abar A s)).smp R f xa void) H.ρ :=
    RenyiLe.mix _ (Rat.le_trans (by decide) hρ) fun ys => (hcut ys).2.kernel _
  obtain ⟨C, hC1, hC2⟩ := domBad_split h0 (domBad_of h0
    (smp_dom hK hF (fun R hR f h1 h2 x xa => hH.smooth R hR A hA f h1 h2 x xa) hR h1 h2 xa void) c1)
  exact ⟨C, hC1, RenyiLe.dom_left hC2 c2 h0⟩
end Lighter.Layer
