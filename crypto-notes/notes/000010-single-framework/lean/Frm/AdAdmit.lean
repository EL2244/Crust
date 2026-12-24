import Frm.AdExtTop
import Frm.AdMutRun
import Frm.AdWallAllInst
namespace Frm.Ad.Eng
open Skel.Dist Classical Lean.Grind
open Frm.Key (Maps HP.All HP.map)
set_option linter.unusedSectionVars false

section
variable {K Pt Pb In Sl X O HX HY : Type} [Field K] [Mod K X] [Mod K O]
/-- The layer admits the echo, and every map that the program opens on a slot with records below m. -/
def Admits (K : Type) [Field K] [Mod K X] [Mod K O] (Γ : Prg Pt Pb In Sl X O HX HY) (d m : Nat) (V : O → Prop) (x0 : X) : Prop :=
  (fieldBox (Pt := Pt) K d m V x0).adm [] (fun _ => Γ.o0) ∧
    Maps Γ fun G φ => (∀ g ∈ G, g < m) → (fieldBox (Pt := Pt) K d m V x0).adm G φ
theorem admits_of {Γ : Prg Pt Pb In Sl X O HX HY} {V : O → Prop} (h0 : Γ.o0 = 0) (v0 : V 0)
    (h : Maps Γ fun G φ => Lin K G φ ∧ ∀ v, V (φ v)) (d m : Nat) (x0 : X) : Admits K Γ d m V x0 :=
  ⟨by rw [h0]; exact ⟨⟨⟨fun _ _ r => (add_s0 r 0).symm, fun _ _ _ => rfl⟩, fun _ h => nomatch h⟩, fun _ => v0⟩,
    fun a p n vs => Ext.all_mono (fun _ k φ e b => ⟨⟨(k φ e).1, b⟩, (k φ e).2⟩) _ (h a p n vs)⟩
theorem admits_lin {Γ : Prg Pt Pb In Sl X O HX HY} (h0 : Γ.o0 = 0) (h : Maps Γ (Lin K)) (d m : Nat) (x0 : X) :
    Admits K Γ d m (fun _ => True) x0 :=
  admits_of h0 trivial (fun a p n vs => Ext.all_mono (fun _ k φ e => ⟨k φ e, fun _ => trivial⟩) _ (h a p n vs)) d m x0
theorem mix (a a' b b' : X) (r c : K) : a + r ⋆ a' + c ⋆ (b + r ⋆ b') = a + c ⋆ b + r ⋆ (a' + c ⋆ b') := by
  rw [Mod.smul_add, Mod.smul_add, ← Mod.mul_smul, ← Mod.mul_smul, show c * r = r * c by grind, ← Mod.add_assoc (K := K),
    ← Mod.add_assoc (K := K), swap K a]
end

section
variable {K Pt X Y In HX HY : Type} [Field K] [Mod K X] [Mod K Y]
open Frm.Sig

/-- **The layer of seeded admits the program.** -/
theorem seeded_admitted (S : Sigma K X Y In HX HY) (d m : Nat) : Admits K (seeded (Pt := Pt) S) d m (·.1 = 0) 0 :=
  admits_of (Γ := seeded S) (V := (·.1 = 0)) rfl rfl (fun a p n vs => by
    simp only [seeded]; split
    · intro _ e; cases e; exact ⟨lin_seed a, fun _ => rfl⟩
    · intro y _ e; cases e
      refine ⟨⟨fun u w r => Prod.ext (add_s0 r 0).symm ?_, fun u w h => by rw [h 0 (by simp), h (2 * a + 1) (by simp), h (2 * a + 2) (by simp)]⟩,
        fun _ => rfl⟩
      have := mix (u (2 * a + 1)) (w (2 * a + 1)) (u (2 * a + 2)) (w (2 * a + 2)) r 1
      simp only [Mod.one_smul] at this
      exact (congrArg (· + _) this).trans (mix ..)
    · intro _ e; cases e) d m 0
end

section
open Frm.Ad.Ext Arith Frm.Lss
variable {K F I Pt Pb In Sl X O HX HY : Type} [Field K] [Field F] [FinT I] [Mod K X] [Mod K O] (B : Basis K F I)
theorem lin_sum {G} {φ : (Nat → X) → O} (h : Lin K G φ) (a : Nat → X) (c : I → K) (b : I → Nat → X) : ∀ l : List I,
    φ (fun g => a g + msum K l fun j => c j ⋆ b j g) = φ a + msum K l fun j => c j ⋆ φ (b j)
  | [] => by simp only [msum, List.foldr, Key.add_zero K]
  | j :: l => by
    simp only [msum_cons, ← Mod.add_assoc (K := K)]
    rw [lin_sum h (fun g => a g + c j ⋆ b j g) c b l, h.lin]
/-- A map that is linear over K extends to a map that is linear over F. -/
theorem up_lin {G} {φ : (Nat → X) → O} (h : Lin K G φ) : Lin F G ((B.lift X O).up φ) :=
  ⟨fun a b r => funext fun k => lin_sum h (a · k) (B.c r k) (fun j g => b g j) _,
    fun a b e => funext fun k => h.reads _ _ fun g hg => by rw [e g hg]⟩
theorem all_map {α β : Type} {p : β → Prop} (f : α → β) : ∀ t : HP HX HY α, HP.All (fun a => p (f a)) t → HP.All p (HP.map f t)
  | .ret _, h => h
  | .ask _ c, h => fun y => all_map f (c y) (h y)
theorem lift_admitted {Γ : Prg Pt Pb In Sl X O HX HY} (h0 : Γ.o0 = 0) (h : Maps Γ (Lin K)) (d m : Nat) (x0 : Over B X) :
    Admits F ((B.lift X O).prg Γ) d m (fun _ => True) x0 :=
  admits_lin (Γ := (B.lift X O).prg Γ) ((congrArg (Ext.emb K B) h0).trans (funext fun k => by unfold Ext.emb; split <;> rfl))
    (fun a p n vs => all_map _ _ (all_mono (fun o k φ e => by
      obtain ⟨ψ, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact up_lin B (k ψ e')) _ (h a p n _))) d m x0
end

section
open Frm.Ad.Ext Arith Frm.Key

variable {K F I Key Pk Sa Vn U V J Pt In : Type} [Field K] [Field F] [FinT I] [Mod K U] [Mod K V] [FinT Vn] [FinT U]
  [FinT J] [Mod K Sa] [Mod K Key] {S : Oil K Key Pk Sa Vn U V J}
/-- **The layer of oil_ext admits the program.** -/
theorem oil_ext_admitted (B : Basis K F I) (hS : S.Ok) (col) (d m : Nat) :
    let E := B.lift (MX Sa (J → V) V Key) (Sa × V)
    Admits F (E.prg ((S.mayo col).prog K (Pt := Pt) (In := In))) d m (fun _ => True) (E.ι (Mod.toZero K).zero) :=
  lift_admitted B rfl ((S.mayo col).prog_lin K (Oil.mayo_ok hS col)) d m _
end

section
open Arith Frm.Sig

variable {K : Type} [Field K] [FinT K]
/-- **The premises hold together** in every finite field, with the nonzero elements as parties: Setup for one value and for pairs,
Coords, and Fit for Schnorr signatures in any module with p = 1 / |K|. -/
theorem setup_witness {Y In HY : Type} [Mod K Y] {g : Y} (hg : g ≠ 0) (chal : HY → K) :
    Setup K (Pt := {x : K // x ≠ 0}) (·.1) (·.1⁻¹) (univ K) [1] ∧
    Setup K (Pt := {x : K // x ≠ 0}) (·.1) (·.1⁻¹) (univ (K × K)) [(1, 0), (0, 1)] ∧ Coords K [fun x : K => x] (fun _ => True) ∧
    (schnorr (In := In) (unif (univ K)) (univ K) chal g fun y r m => (y, r, m)).Fit ((univ K).length : Rat)⁻¹ := by
  have u : ∀ i : {x : K // x ≠ 0}, i.1⁻¹ * i.1 = 1 := fun i => by have := i.2; grind
  have d : ∀ i j : {x : K // x ≠ 0}, i ≠ j → ∃ u, u * (i.1 - j.1) = 1 := fun i j n =>
    ⟨(i.1 - j.1)⁻¹, by have : i.1 - j.1 ≠ 0 := fun e => n (Subtype.ext (by grind))
                       grind⟩
  refine ⟨⟨u, d, nodup_univ, mem_univ, fun x => ⟨fun _ => x, ?_⟩⟩, ⟨u, d, nodup_univ, mem_univ, fun x => ⟨fun b => x.1 * b.1 + x.2 * b.2, ?_⟩⟩,
    ⟨fun c hc _ _ _ => by cases List.mem_singleton.1 hc; rfl, fun _ _ _ _ k => k _ List.mem_cons_self⟩,
    fit_all _ nodup_univ mem_univ (fun _ _ => All.smul_inj hg) fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
  · show x = x * 1 + 0; grind
  · refine Prod.ext ?_ ?_
    · show x.1 = (x.1 * 1 + x.2 * 0) * 1 + ((x.1 * 0 + x.2 * 1) * 0 + 0); grind
    · show x.2 = (x.1 * 1 + x.2 * 0) * 0 + ((x.1 * 0 + x.2 * 1) * 1 + 0); grind
end
end Frm.Ad.Eng

namespace Frm.Ad
open Skel Skel.Prog Skel.Dist Classical
section
variable {Pt In Sl HX A : Type}
/-- **What the budget of the adversary counts**: h for a call of H at either interface, a for an activation, nothing for a
corruption, an approval or a call of the layer. -/
theorem tCost_counts (h a : Nat) (x : HX) (y : Pt × Act Sl In) (i : Pt) (p : Appr Pt In) (q : A) :
    let c := tCost (Pt := Pt) (In := In) (Sl := Sl) (HX := HX) (A' := A) h a
    c (.inl (.inl (.hash x))) = h ∧ c (.inr (.inr (.inr x))) = h ∧ c (.inr (.inl (.inl y))) = a ∧ c (.inl (.inr i)) = 0 ∧
      c (.inl (.inl (.approve p))) = 0 ∧ c (.inl (.inl (.key i))) = 0 ∧ c (.inr (.inl (.inr i))) = 0 ∧ c (.inr (.inr (.inl q))) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- **What the budget of the reduction counts**: h for a call of H at either interface, and o for an opening. -/
theorem sCost_counts (h o : Nat) (x : HX) (a : Sl) (m : In) :
    let c := sCost (Pt := Pt) (In := In) (Sl := Sl) (HX := HX) (A := A) h o
    c (.inl (.hash x)) = h ∧ c (.inr (.inr (.inr x))) = h ∧ c (.inr (.inl (.opn a m))) = o := ⟨rfl, rfl, rfl⟩
end

section
variable {K Pb : Type}
/-- A signer that gives away its key, and the verifier that accepts a preimage of the public key. -/
def leaky (μ : Dist K) (φ : K → Pb) : Alg K Pb Bool K Unit Unit := ⟨μ, φ, fun k _ => .ret k⟩
/-- Ask for a signature on false, and output it as a signature on m. -/
def replay (k0 : K) (m : Bool) (_ : Pb) : Prog (Unit ⊕ Bool) (Unit ⊕ K) (Bool × K) :=
  .ask (.inr false) fun a => .ret (m, match a with | .inr k => k | _ => k0)
/-- **EUF-CMA is won** on a message that was not asked for, lost on the message that was, and without the call of the signer won only
by a guess. -/
theorem cma_pins (μ : Dist K) (φ : K → Pb) (k0 : K) :
    let vf : Pb → Bool → K → Prog Unit Unit Bool := fun p _ k => .ret (decide (φ k = p))
    cma (leaky μ φ) vf [()] (replay k0 true) = μ.mass ∧ cma (leaky μ φ) vf [()] (replay k0 false) = 0 ∧
      cma (leaky μ φ) vf [()] (fun _ => .ret (true, k0)) = μ.Pr fun k => decide (φ k0 = φ k) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [cma, leaky, replay, via, Pr, mass, E_zero, Prog.out, Prog.run, Prog.map, Prog.bind, Dist.map]
  rfl
end
end Frm.Ad
