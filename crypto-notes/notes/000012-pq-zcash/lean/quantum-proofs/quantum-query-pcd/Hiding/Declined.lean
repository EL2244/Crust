import Hiding.Worlds
/-! Requests that are tested first, and declined if the test fails. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
section att
variable {F Cu Y C Pt R Pf M Z : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype Pf]
  [Fintype M] [Fintype Z] {π : Pic F Cu Y C Pt}
/-- the step that reads f on J and T, and writes h beside the memory -/
def Att.read (h : M → F → Z) (J : M → Finset Pt) (T : M → Finset Cu) (k : ℕ)
    (loc : ∀ x f g, g ∈ π.van (J x) → (∀ p ∈ T x, π.r g p = 0) → h x (f + g) = h x f) (wt : ∀ x, π.weight some {none} (J x) (T x) ≤ k)
    (P : Att π some none R Pf (M × Z)) : Att π some none R Pf M :=
  .step (fun f => Matrix.of fun x' x => if x' = (x, h x f) then 1 else 0) J T (fun x => J x.1) (fun x => T x.1) k
    ⟨fun f g x' x a b => by simp only [of_apply, loc x f g a b], fun f x' x n => by
      obtain rfl : x' = (x, h x f) := by_contra fun c => n (if_neg c)
      exact ⟨rfl, rfl⟩⟩
    (fun f => by
      ext x y
      simp only [mul_apply, conjTranspose_apply, of_apply, one_apply]
      rw [sum_eq_single (x, h x f) (fun _ _ n => by simp [n]) (by simp)]
      by_cases e : x = y <;> simp [e]) wt P
lemma weight_some (J : Finset Pt) (T : Finset Cu) : π.weight some {none} J T = π.iota * #J + #T := by
  rw [Pic.weight, sdiff_eq_self_of_disjoint (by simp), card_image_of_injective _ (Option.some_injective _)]
/-- the call at one cube point that the memory names -/
def Att.call (p : M → Cu) (P : Att π some none R Pf (M × Y)) : Att π some none R Pf M :=
  .read (fun x f => π.r f (p x)) (fun _ => ∅) (fun x => {p x}) 1 (fun x f g _ b => by simp [b (p x) (mem_singleton_self _)])
    (fun _ => by simp [weight_some]) P
/-- If every good request has a gate at a point whose slot holds the digest of a value of f, then no attacker of weight below the number
of digests makes only tested requests. -/
theorem Att.chain_untested {Dig : Type} [Fintype Dig] (τ : Y → Dig) (onto : Function.Surjective τ) (slot : Cu → Dig) (good : R → F → Prop)
    (chain : ∀ r f, good r f → ∃ p w y, slot w = τ (π.r f p) ∧ ∀ g, π.r g = Pi.single w y → ¬ good r (f + g)) {k0 : ℕ}
    (few : k0 < Fintype.card Dig) (room : k0 ≤ π.n0) (P : Att π some none R Pf M) (hw : P.wsum ≤ k0) (ha : P.asks ≠ 0) {G}
    (hG : ∃ L : Finset Cu, #L ≤ k0 ∧ ∀ f, ∃ x, G x f ∧ ∀ w ∉ L, ∀ y, ∃ g, π.r g = Pi.single w y ∧ G x (f + g)) : ¬ P.Tested good G := by
  induction P with
  | done E => exact absurd rfl ha
  | step O J T J' T' k rd iso wt P ih =>
    obtain ⟨_, _, h⟩ := hG
    obtain ⟨x, -⟩ := h 0
    have w := wt x
    rw [weight_some] at w
    have e : k + P.wsum ≤ k0 := hw
    have i := Nat.le_mul_of_pos_left (#(J x)) π.iota_pos
    have b := π.few (J x) 0 π.c0 π.c0 π.uses0 (by omega) fun _ _ _ => rfl
    rw [π.B0, sdiff_empty] at b
    refine ih (by omega) ha ⟨π.Bp (J x) π.c0 ∪ T x, (card_union_le _ _).trans (by omega), fun f => ?_⟩
    obtain ⟨x', n⟩ : ∃ x', O f x' x ≠ 0 := by
      by_contra! c
      have := congrFun (congrFun (iso f) x) x
      simp [mul_apply, c] at this
    refine ⟨x', ⟨x, n⟩, fun w hw y => ?_⟩
    obtain ⟨g, v, r, -⟩ := π.loc (J x) π.c0 π.c0 (fun _ _ _ => rfl) w (fun c => hw (mem_union_left _ c)) y
    refine ⟨g, r, x, ?_⟩
    rwa [rd.inv f g x' x v fun p c => by rw [r, Pi.single_eq_of_ne fun e : p = w => hw (mem_union_right _ (e ▸ c))]]
  | ask rq P ih =>
    obtain ⟨L, l, h⟩ := hG
    obtain ⟨d, hd⟩ : ∃ d, d ∉ L.image slot := by
      by_contra! c
      have := (card_le_card fun d (_ : d ∈ univ) => c d).trans card_image_le
      rw [card_univ] at this; omega
    obtain ⟨y0, rfl⟩ := onto d
    obtain ⟨f, hf⟩ := π.onto fun _ => y0
    obtain ⟨x, a, b⟩ := h f
    intro t
    obtain ⟨p, w, y, s, c⟩ := chain _ f (t.1 x f a)
    rw [hf] at s
    obtain ⟨g, r, e⟩ := b w (fun i => hd (s ▸ mem_image_of_mem slot i)) y
    exact c g r (t.1 x _ e)
end att
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
/-- The prover Q run against the fixed function f0 in place of the oracle. -/
def frozen (Q : Prov K Φ Y D Co Zt Ω1 Ω2 Ω0 m) (f0 : Φ →ₗ[K] Y) : Prov K Φ Y D Co Zt Ω1 Ω2 Ω0 m :=
  { Q with
    dat := fun k ρ a b _ => Q.dat k ρ a b f0
    causal := fun k ρ ρ' a b _ h => Q.causal k ρ ρ' a b f0 h
    dat_meas := fun _ _ _ _ _ _ _ => rfl
    S0 := fun ρ z _ s => Q.S0 ρ z (f0 (Q.ev z)) s }
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
/-- S with one more statement, none, which stands for a declined request. It is answered by the prover of a fixed request r0, run
against a fixed function f0 under which r0 is good. -/
def declining (r0 : X × Θ) (f0 : Φ →ₗ[K] Y) (h0 : S.good r0 f0) : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 (Option X) Θ Cu C Pt m ζ0 ζ1 η :=
  { S with
    prover := fun r => r.1.elim (frozen (S.prover r0) f0) fun x => S.prover (x, r.2)
    S0 := fun o => o.elim (fun ρ z _ s => S.S0 r0.1 ρ z (f0 (S.ev (S.zp z))) s) S.S0
    same := fun
      | (none, _) => ⟨(S.same r0).1, by funext ρ z y s; simp [frozen, (S.same r0).1, (S.same r0).2]⟩
      | (some x, θ) => S.same (x, θ)
    good := fun r f => ∀ x, r.1 = some x → S.good (x, r.2) f
    h4 := fun
      | (none, _), f => by
        have h := S.h4 r0 f0
        rw [if_pos h0] at h
        rw [if_pos (by simp)]
        exact ⟨h.view, h.point, h.salt, h.salt2⟩
      | (some x, θ), f => by simpa using S.h4 (x, θ) f
    J := fun r => S.J (r.1.elim r0 fun x => (x, r.2))
    J_card := fun _ => S.J_card _
    J_mono := fun _ => S.J_mono _
    J_early := fun _ => S.J_early _
    dat_early := fun
      | (none, _) => fun k ρ ρ' a b _ _ h _ => S.dat_early r0 k ρ ρ' a b f0 f0 h fun _ _ => rfl
      | (some x, θ) => S.dat_early (x, θ)
    Z_mem := fun
      | (none, _) => S.Z_mem r0
      | (some x, θ) => S.Z_mem (x, θ) }
/-- Whether a trace is good depends on f only at the points J and the cube points T that the request names, of weight at most k. -/
structure Test where
  J : X × Θ → Finset Pt
  T : X × Θ → Finset Cu
  k : ℕ
  loc : ∀ r f g, g ∈ S.π.van (J r) → (∀ p ∈ T r, S.π.r g p = 0) → (S.good r (f + g) ↔ S.good r f)
  wt : ∀ r, S.π.weight some {none} (J r) (T r) ≤ k
variable {S} (t : S.Test)
/-- The request rq is tested in one step. It is made if the test passes, and declined if not. -/
def Test.ask (rq : M → X × Θ) (P : Att S.π some none (Option X × Θ) (Pf Y D Dig Non m) ((M × Bool) × Pf Y D Dig Non m)) :
    Att S.π some none (Option X × Θ) (Pf Y D Dig Non m) M :=
  .read (fun x f => decide (S.good (rq x) f)) (fun x => t.J (rq x)) (fun x => t.T (rq x)) t.k
    (fun x f g a b => decide_eq_decide.2 (t.loc _ f g a b)) (fun _ => t.wt _)
    (.ask (fun x => (bif x.2 then some (rq x.1).1 else none, (rq x.1).2)) P)
/-- An attacker that makes any steps, and any requests through the test. -/
inductive Test.Guards (t : S.Test) : {M : Type} → [Fintype M] → Att S.π some none (Option X × Θ) (Pf Y D Dig Non m) M → Prop
  | done {M : Type} {_ : Fintype M} (E : M → Prop) : Guards t (.done E)
  | step {M M' : Type} {_ : Fintype M} {_ : Fintype M'} (O : (Φ →ₗ[K] Y) → Matrix M' M ℂ) (J T J' T' k rd iso wt) {P} :
      Guards t P → Guards t (.step O J T J' T' k rd iso wt P)
  | ask {M : Type} {_ : Fintype M} (rq : M → X × Θ) {P} : Guards t P → Guards t (t.ask rq P)
theorem Test.Guards.tested {t : S.Test} {r0 f0} (h0 : S.good r0 f0) {P : Att S.π some none (Option X × Θ) (Pf Y D Dig Non m) M} (h : t.Guards P) (G) :
    P.Tested (S.declining r0 f0 h0).good G := by
  induction h with
  | done E => trivial
  | step O J T J' T' k rd iso wt _ ih => exact ih _
  | ask rq _ ih =>
    refine And.intro (fun x' f ⟨x, n⟩ a e => ?_) (ih _)
    obtain rfl : x' = (x, decide (S.good (rq x) f)) := by_contra fun c => n (if_neg c)
    by_cases g : S.good (rq x) f
    · obtain rfl : (rq x).1 = a := by simpa [g] using e
      exact g
    · simp [g] at e
variable (S) in
/-- S with fewer good traces -/
def narrow (good : X × Θ → (Φ →ₗ[K] Y) → Prop) (h : ∀ r f, S.good r f) (z : ζ0 ≤ 1) :
    Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η :=
  { S with
    good := good
    h4 := fun r f => by
      have a := S.h4 r f
      rw [if_pos (h r f)] at a
      exact ⟨fun G b => (a.view G b).trans (add_le_add le_rfl (by split_ifs; exacts [le_rfl, z])), a.point, a.salt, a.salt2⟩ }
end Zk
end QueryPcd
