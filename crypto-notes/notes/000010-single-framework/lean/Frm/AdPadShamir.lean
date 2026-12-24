import Base.Meets
import Frm.AdPadKey
namespace Frm.Ad.Pad
open Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Lss (ksum msum coef coef_spec vanish_mem msum_congr ksum_smul)
open Frm.Ad.Sum (Par Safe ofMod)
open Frm.Ad.Eng (poly read0)
variable {K Pt L I X O : Type} [Field K] [Mod K X] [Mod K O] {m g : Nat} {B : BoxPar Pt X O} {pt : Pt → K}

/-- Distinct nonzero points, sets with more than g members, and linear maps on records below m. -/
structure Degree (K : Type) [Field K] [Mod K X] [Mod K O] (pt : Pt → K) (B : BoxPar Pt X O) (m g : Nat) : Prop where
  nz : ∀ i, pt i ≠ 0
  inj : ∀ i j, pt i = pt j → i = j
  sets : ∀ W, B.Q W → W.Nodup ∧ g < W.length
  maps : Below K B m
theorem lag_pow (inj : ∀ i j, pt i = pt j → i = j) {W : List Pt} (hW : W.Nodup) (n : Nat) (h : n < W.length) :
    ksum W (fun b => Arith.lag pt W b 0 * pt b ^ n) = 0 ^ n :=
  (Lss.ksum_lsum _ _).trans (Arith.interp_poly (Arith.nodup_map_of_injOn pt hW fun a _ b _ => inj a b) (Arith.IsPoly.pow n) h 0)
theorem fn_add {G φ} (h : Lin K G (φ : (Nat → X) → O) ∧ ∀ g ∈ G, g < m) (a b : Fin m → X) :
    φ (ext K fun g => a g + b g) = φ (ext K a) + φ (ext K b) := by
  rw [← Mod.one_smul (K := K) (φ (ext K b)), ← h.1.lin]
  exact h.1.reads _ _ fun g hg => by simp only [ext, h.2 g hg, dite_true, Mod.one_smul]
theorem fn_poly {G φ} (h : Lin K G (φ : (Nat → X) → O) ∧ ∀ g ∈ G, g < m) (ρ : Fin m → Nat → X) (i : Pt) :
    φ (ext K fun a => poly pt g (ρ a) i) = poly pt g (fun j => φ (ext K (ρ · j))) i := by
  rw [poly, ← h.1.msum]
  exact h.1.reads _ _ fun a ha => by simp only [ext, h.2 a ha, dite_true, poly]
theorem foldr_at (W : List Pt) (f : Pt → I → O) (o : I) :
    letI := ofMod K O
    (W.foldr (fun i a => f i + a) (0 : I → O)) o = msum K W (f · o) := by
  induction W with
  | nil => rfl
  | cons j W ih => exact congrArg (f j o + ·) ih

/-- **Shamir sharing of degree g** of each record and each component. A member weights the image of its share by its Lagrange
coefficient in the set of the request. -/
noncomputable def shamir (L I : Type) (h : Degree K pt B m g) :
    letI := ofMod K X; letI := ofMod K O
    Par Pt (Rq L B) (Fin m → I → Fin g → X) (Fin m → I → X) (I → O) :=
  letI := ofMod K X; letI := ofMod K O
  { W := fun l => l.1.W
    z := fun l => l.1.W.head (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt (h.sets _ l.2.1).2))
    φ := fun l x o => l.1.fn (ext K (x · o))
    ψ := fun l i s o => smul (Arith.lag pt l.1.W i 0) (l.1.fn (ext K (s · o)))
    base := fun _ x => x
    sh := fun ω i a o => poly pt g (ext K (ω a o)) i
    nodup := fun l => (h.sets _ l.2.1).1
    mem := fun _ => List.head_mem _
    add := fun l _ a b => funext fun o =>
      (congrArg _ (fn_add (h.maps _ _ l.2.2) (a · o) (b · o))).trans (Mod.smul_add _ _ _)
    shAdd := fun a b i => funext fun x => funext fun o => by
      refine Eq.trans (msum_congr fun j hj => ?_) (Lss.msum_add _ _ _)
      simp only [ext, List.mem_range.1 hj, dite_true]; exact Mod.smul_add _ _ _
    recover := fun l ω x => funext fun o => by
      refine (foldr_at (K := K) _ _ o).trans (Eq.trans (msum_congr fun i _ => ?_) (read0 (d := g) (lag_pow h.inj (h.sets _ l.2.1).1)
        (h.sets _ l.2.1).2 _ fun j => l.1.fn (ext K fun a => ext K (ω a o) j)))
      refine congrArg _ ((fn_add (h.maps _ _ l.2.2) (fun a => poly pt g (ext K (ω a o)) i) (x · o)).trans ?_)
      rw [fn_poly (h.maps _ _ l.2.2), Mod.add_comm (K := K)] }

/-- Up to g parties are unqualified, and each set keeps an honest member. -/
theorem shamir_safe (h : Degree K pt B m g) {c : List Pt} (hc : c.length ≤ g) :
    letI := ofMod K X; letI := ofMod K O
    Safe (shamir L I h) c := by
  refine ⟨fun x => ⟨fun a o j => smul (coef (fun i => (pt i)⁻¹) c j) (x a o), fun j hj => funext fun a => funext fun o => ?_⟩, fun l => ?_⟩
  · have e := (coef_spec (fun i => (pt i)⁻¹) c (pt j) g hc).2
    rw [vanish_mem hj (by have := h.nz j; grind)] at e
    show poly pt g (ext K fun k : Fin g => smul (coef (fun i => (pt i)⁻¹) c k) (x a o)) j + x a o = 0
    rw [poly, msum_congr (g := fun k => smul (pt j ^ (k + 1) * coef (fun i => (pt i)⁻¹) c k) (x a o)) fun k hk => by
      simp only [ext, List.mem_range.1 hk, dite_true, Mod.mul_smul], ← ksum_smul]
    conv => lhs; arg 2; rw [← Mod.one_smul (K := K) (x a o)]
    rw [← Mod.add_smul, show ksum (List.range g) (fun k => pt j ^ (k + 1) * coef (fun i => (pt i)⁻¹) c k) + 1 = 0 by grind, Mod.zero_smul]
  · refine Classical.byContradiction fun n => ?_
    have := Late.len_le (h.sets _ l.2.1).1 fun j a => (Classical.byContradiction fun b => n ⟨j, a, b⟩ : j ∈ c)
    have := (h.sets _ l.2.1).2
    omega

open Arith in
/-- The functions that are e outside the list l. -/
noncomputable def funs {ι α : Type} (u : List α) (e : ι → α) : List ι → List (ι → α)
  | [] => [e]
  | i :: l => (pairs u (funs u e l)).map fun p => put p.2 i p.1
theorem funs_spec {ι α : Type} {u : List α} (hn : u.Nodup) (hu : ∀ a, a ∈ u) (e : ι → α) : ∀ {l : List ι}, l.Nodup →
    (funs u e l).Nodup ∧ ∀ f, f ∈ funs u e l ↔ ∀ i, i ∉ l → f i = e i
  | [], _ => ⟨by simp [funs], fun f => by simp [funs, funext_iff]⟩
  | i :: l, h => by
    have hi := (List.nodup_cons.1 h).1
    have ih := funs_spec hn hu e (List.nodup_cons.1 h).2
    refine ⟨Arith.nodup_map_of_injOn _ (Arith.nodup_pairs hn ih.1) fun p hp q hq x => Prod.ext ?_ (funext fun j => ?_), fun f => ⟨fun hf j hj => ?_, fun hf => ?_⟩⟩
    · simpa only [put_self] using congrFun x i
    · by_cases c : j = i
      · rw [c, (ih.2 _).1 (Arith.mem_pairs.1 hp).2 i hi, (ih.2 _).1 (Arith.mem_pairs.1 hq).2 i hi]
      · simpa only [put_ne _ _ c] using congrFun x j
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
      rw [List.mem_cons, _root_.not_or] at hj
      rw [put_ne _ _ hj.1]; exact (ih.2 _).1 (Arith.mem_pairs.1 hp).2 j hj.2
    · refine List.mem_map.2 ⟨(f i, put f i (e i)), Arith.mem_pairs.2 ⟨hu _, (ih.2 _).2 fun j hj => ?_⟩, funext fun j => ?_⟩
      · dsimp only; by_cases c : j = i
        · rw [c, put_self]
        · rw [put_ne _ _ c]; exact hf j (by simp [c, hj])
      · by_cases c : j = i
        · rw [c, put_self]
        · rw [put_ne _ _ c]; exact put_ne _ _ c
open Arith in
noncomputable instance finFun {ι α : Type} [FinT ι] [FinT α] : FinT (ι → α) :=
  if h : Nonempty (ι → α) then
    ⟨funs (univ α) (choice h) (univ ι), (funs_spec nodup_univ mem_univ _ nodup_univ).1,
      fun f => ((funs_spec nodup_univ mem_univ _ nodup_univ).2 f).2 fun i n => absurd (mem_univ i) n⟩
  else ⟨[], List.nodup_nil, fun f => absurd ⟨f⟩ h⟩
open Arith in
instance finOpt {α : Type} [FinT α] : FinT (Option α) :=
  ⟨none :: (univ α).map some, List.nodup_cons.2 ⟨by simp, nodup_map_of_injOn _ nodup_univ fun _ _ _ _ => Option.some.inj⟩,
    fun a => by cases a <;> simp [mem_univ]⟩
/-- The uniform distribution on a finite group does not change under translations. -/
theorem unifT_add {N : Type} [IntModule N] [Arith.FinT N] (δ : N) (G : N → Rat) :
    (Unif.unifT N).E (fun ω => G (ω + δ)) = (Unif.unifT N).E G := by
  have p : ((Arith.univ N).map (· + δ)).Perm (Arith.univ N) :=
    (List.perm_ext_iff_of_nodup (Arith.nodup_map_of_injOn _ Arith.nodup_univ fun a _ b _ e => by grind) Arith.nodup_univ).2
      fun y => ⟨fun _ => Arith.mem_univ y, fun _ => List.mem_map.2 ⟨y - δ, Arith.mem_univ _, by grind⟩⟩
  simp only [Unif.unifT, E_unif]
  rw [← Unif.lsum_perm' p (g := G), Skel.lsum_map]

end Frm.Ad.Pad
