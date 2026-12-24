import Frm.AdPadSum
import Frm.AdMutPad
namespace Frm.Ad.Pad
open Skel Comp Classical Lean.Grind Arith Unif
open Frm.Mod (smul)
open Frm.Lss (msum msum_congr)
open Frm.Ad.Sum (ofMod)
open Frm.Ad.Eng (poly read0)
open Frm.Ad.Mut (held Spread)
variable {K Pt L X O : Type} [Field K] [Mod K X] [Mod K O] {m g : Nat} {B : BoxPar Pt X O} {pt : Pt → K} (h : Degree K pt B m g)

/-- More than g shares give the value of every request. -/
theorem shamir_read (l : Rq L B) {c : List Pt} (hn : c.Nodup) (hc : g < c.length) (ω x) (o : Unit) :
    letI := ofMod K X; letI := ofMod K O
    msum K c (fun j => smul (lag pt c j 0) (l.1.fn (ext K fun a => ((shamir L Unit h).sh ω j + (shamir L Unit h).base j x) a o))) =
      (shamir L Unit h).φ l x o := by
  refine Eq.trans (msum_congr fun i _ => ?_) (read0 (d := g) (lag_pow h.inj hn) hc _ fun j => l.1.fn (ext K fun a => ext K (ω a o) j))
  refine congrArg _ ((fn_add (h.maps _ _ l.2.2) (fun a => poly pt g (ext K (ω a o)) i) (x · o)).trans ?_)
  rw [fn_poly (h.maps _ _ l.2.2), Mod.add_comm (K := K)]; rfl
theorem lprod_ne {ι : Type} {f : ι → K} : ∀ {l : List ι}, (∀ a ∈ l, f a ≠ 0) → lprod l f ≠ 0
  | [], _ => by rw [lprod_nil]; grind
  | a :: l, k => by
    have := k a List.mem_cons_self
    have := lprod_ne fun b hb => k b (List.mem_cons_of_mem _ hb)
    rw [lprod_cons]; grind

variable [FinT Pt] [FinT X] [FinT O] {μ : Dist (Fin m → Unit → X)} {δ ε : Rat} {l : Rq L B} {f : Nat}
/-- **The bound f ≤ g is needed**: with g + 1 corruptions at degree g every simulator for sums under pads errs by 1 − ε, where ε bounds
the probability of each value of the map. -/
theorem degree_needed (mμ : μ.mass = 1) (hε : Spread μ (fun x => l.1.fn (ext K (x · ()))) ε) {c : List Pt} (hn : c.Nodup)
    (hc : c.length = g + 1) (σ) :
    letI := ofMod K X; letI := ofMod K O
    Realizes δ (engine (shamir L Unit h) (·.length ≤ g + 1) (unifT _) (univ _) (held (shamir L Unit h) μ)) σ
      (sums (shamir L Unit h) (·.length ≤ g + 1) (held (shamir L Unit h) μ)) → 1 - ε ≤ δ := fun k => by
  letI := ofMod K X; letI := ofMod K O
  refine Mut.unqualified_needed (l := l) (c := c) (unifT_mass _ (h := ⟨0⟩)) mμ ⟨hε.1, fun y => Rat.le_trans (le_of_eq' ?_) (hε.2 (y ()))⟩
    (fun p _ a => hc ▸ a) (fun (e : Pt → Fin m → Unit → X) o => msum K c fun j => smul (lag pt c j 0) (l.1.fn (ext K (e j · o)))) (fun ω x e a => funext fun o => ?_) k
  · exact Dist.E_congr _ fun x => congrArg ind (decide_eq_decide.2 ⟨fun e => congrFun e (), fun e => funext fun _ => e⟩)
  · exact (msum_congr fun j hj => by rw [a j hj]).trans (shamir_read h l hn (by omega) ω x o)
omit [FinT Pt] [FinT O] in
/-- **The pads are needed** on shares of degree g for a set with g + 2 or more members: without them every simulator errs by 1 − ε,
with no party corrupted. -/
theorem pads_needed_shamir (mμ : μ.mass = 1) (hε : Spread μ (fun x => l.1.fn (ext K (x · ()))) ε) (hW : g + 2 ≤ l.1.W.length) (σ) :
    letI := ofMod K X; letI := ofMod K O
    Realizes δ (engine (shamir L Unit h) (·.length ≤ f) (unifT _) [fun _ _ => 0] (held (shamir L Unit h) μ)) σ
      (sums (shamir L Unit h) (·.length ≤ f) (held (shamir L Unit h) μ)) → 1 - ε ≤ δ := fun k => by
  letI := ofMod K X; letI := ofMod K O
  have nd := (h.sets _ l.2.1).1
  obtain ⟨i, V, e⟩ := List.exists_cons_of_length_pos (l := l.1.W) (by omega)
  have nd' := e ▸ nd
  have len : g < V.length := by rw [e] at hW; simp only [List.length_cons] at hW; omega
  have sub : V ⊆ l.1.W := fun _ a => e ▸ List.mem_cons_of_mem _ a
  refine Mut.pads_needed (l := l) (V := V) (i := i) (unifT_mass _ (h := ⟨0⟩)) mμ
    ⟨hε.1, fun y => Rat.le_trans (le_of_eq' ?_) (hε.2 (y ()))⟩ sub (by show i ∈ l.1.W; rw [e]; exact List.mem_cons_self)
    (List.nodup_cons.1 nd').1 (fun (e : Pt → Unit → O) o => msum K V fun j => smul (lag pt V j 0 * (lag pt l.1.W j 0)⁻¹) (e j o))
    (fun ω x e a => funext fun o => ?_) k
  · exact Dist.E_congr _ fun x => congrArg ind (decide_eq_decide.2 ⟨fun e => congrFun e (), fun e => funext fun _ => e⟩)
  · refine (msum_congr fun j hj => ?_).trans (shamir_read h l (List.nodup_cons.1 nd').2 len ω x o)
    have nz : lag pt l.1.W j 0 ≠ 0 := lprod_ne fun a ha => by
      have n : pt j ≠ pt a := fun e => by simpa [h.inj _ _ e] using (List.mem_filter.1 ha).2
      have := h.nz a
      grind
    rw [a j hj]
    show smul _ (smul (lag pt l.1.W j 0) _) = _
    rw [← Mod.mul_smul, show lag pt V j 0 * (lag pt l.1.W j 0)⁻¹ * lag pt l.1.W j 0 = lag pt V j 0 by grind]
end Frm.Ad.Pad
