import Frm.GatMain
import Frm.LssInst
namespace Frm.Sum
open Skel Skel.Dist Classical Lean.Grind Frm.Lss
variable {Pt R K L X O : Type} [CommRing K] [Mod K O]

/-- The uniform distribution on a finite module is flat. -/
theorem flat_unif (u : List O) (hn : u.Nodup) (all : ∀ x, x ∈ u) : Flat K (unif u) := by
  refine ⟨mass_unif (List.ne_nil_of_mem (all 0)), fun y G => ?_⟩
  have inj : ∀ a b : O, y + a = y + b → a = b := fun a b e =>
    add_cancel (K := K) (c := y) (by rw [Mod.add_comm (K := K) a, Mod.add_comm (K := K) b]; exact e)
  have p : (u.map (y + ·)).Perm u := (List.perm_ext_iff_of_nodup
    (List.pairwise_map.2 (hn.imp fun h e => h (inj _ _ e))) hn).2 fun z => ⟨fun _ => all z, fun _ => List.mem_map.2
      ⟨z + Mod.smul (-1 : K) y, all _, by
        rw [Mod.add_comm (K := K) z, ← Mod.add_assoc (K := K), add_neg, Mod.zero_add (K := K)]⟩⟩
  rw [E_unif, E_unif, ← Unif.lsum_perm' p G, lsum_map]
/-- Public coefficients for each set that has some. -/
noncomputable def coOf (S : Par Pt R K) (W : List Pt) : Pt × R → K :=
  if h : ∃ a c, (∀ j ∈ W, S.com j = c) ∧ S.Recovers c (allRows S W) a then choose h else fun _ => 0
/-- Shamir sharing: sums among any deg + 1 members of a committee, of whom deg may be corrupt. -/
theorem shamir_sums {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K} {bad : Nat → List Pt}
    (hu : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {Q' : GReq Pt L X O → Prop}
    (h : ∀ x, Q' x → x.gate = false ∧ x.r.W.Nodup ∧ ∃ c, (∀ j ∈ x.r.W, com j = c) ∧ deg c + 1 ≤ x.r.W.length) :
    SumSets (shamir com deg pt inv bad) (coOf (shamir com deg pt inv bad)) Q' := fun x q => by
  obtain ⟨g, n, c, h1, h2⟩ := h x q
  obtain ⟨a, ha⟩ := shamir_recovers (com := com) (inv := inv) (bad := bad) c n
    (fun i hi j hj e => hu i j e ((h1 i hi).trans (h1 j hj).symm)) h2
  have e : allRows (shamir com deg pt inv bad) x.r.W = x.r.W.map fun i => (i, i) := by
    simp only [allRows, shamir, List.map_cons, List.map_nil]; exact List.map_eq_flatMap.symm
  have ex : ∃ a c, (∀ j ∈ x.r.W, (shamir com deg pt inv bad).com j = c) ∧
      (shamir com deg pt inv bad).Recovers c (allRows (shamir com deg pt inv bad) x.r.W) a := ⟨a, c, h1, e ▸ ha⟩
  refine ⟨g, n, ?_⟩
  rw [coOf, dif_pos ex]; exact choose_spec ex

end Frm.Sum
