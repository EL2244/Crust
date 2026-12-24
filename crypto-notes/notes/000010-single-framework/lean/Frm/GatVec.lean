import Frm.GatFin
import Frm.DlLayers
namespace Frm.Sum
open Skel Skel.Dist Comp Lean.Grind Frm.Lss Frm.Dl
variable {K X : Type} [Field K] {l N k : Nat}

/-- All coordinates of all errors. -/
def flat (e : List (Fin l → K)) : List K := e.flatMap fun y => (List.finRange l).map y
theorem flat_map {ι : Type} (c : List ι) (E : ι → Fin l → K) :
    flat (c.map E) = (Arith.pairs c (List.finRange l)).map fun p => E p.1 p.2 := by
  simp only [flat, Arith.pairs, List.flatMap_map, List.map_flatMap, List.map_map]; rfl
theorem flat_length (e : List (Fin l → K)) : (flat e).length = e.length * l := by
  have := flat_map e id
  rw [List.map_id] at this
  rw [this, List.length_map, Arith.length_pairs, List.length_finRange]
theorem flat_coord {D : Dist (Fin l → Covers K N k)} (hD : Flat K D) (c : Fin l) : Flat K (D.map (· c)) :=
  ⟨(Unif.map_mass _ _).trans hD.mass, fun y G => by rw [E_map, E_map]; exact hD.shift (fun _ => y) fun u => G (u c)⟩
/-- **Masks for vectors**: for each of N records, one field element for each pair of a coordinate of the value and one of k
coordinates of the claims. -/
noncomputable def vecCover {D : Dist (Fin l → Covers K N k)} (hD : Flat K D) (d : Dist (Fin l → K)) :
    Cover K (Fin l → Covers K N k) (Fin l → Fin k → K) D d where
  cov u g c t := covAt (u c) g t
  mul a e c := dot (ext (a c)) (flat e)
  m0 := fun _ _ => 0
  zero a e h := funext fun c => dot_zero _ _ fun y m => by
    obtain ⟨z, hz, m⟩ := List.mem_flatMap.1 m
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 m
    rw [h z hz]; rfl
  fit g e := g < N ∧ e.length * l ≤ k
  sh g e δ u := (Mod.toAdd (K := K)).add (fun c => bump g (flat e) (δ c)) u
  pres g e δ G := hD.shift (fun c => bump g (flat e) (δ c)) G
  own g e δ u f ne := funext fun c => by
    obtain ⟨y, m, ne⟩ := ne
    obtain ⟨t, ht⟩ : ∃ t, y t ≠ 0 := Classical.byContradiction fun no =>
      ne (funext fun t => Classical.byContradiction fun z => no ⟨t, z⟩)
    exact (finCover (flat_coord hD c) (.pure 0)).own g (flat e) (δ c) (u c) ⟨f.1, by rw [flat_length]; exact f.2⟩
      ⟨y t, List.mem_flatMap.2 ⟨y, m, List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩⟩, ht⟩
  keep g e δ u g' ne := funext fun c => (finCover (flat_coord hD c) (.pure 0)).keep g (flat e) (δ c) (u c) g' ne
/-- The product of these masks and the errors is bilinear. -/
theorem vecCover_bilinear [Mod K X] {D : Dist (Fin l → Covers K N k)} (hD : Flat K D) (d : Dist (Fin l → K)) :
    Bilinear (X := X) (vecCover hD d) :=
  ⟨fun e a b r => funext fun c => (finCover_bilinear (X := K) (flat_coord hD c) (.pure 0)).1 (flat e) (a c) (b c) r,
   fun cl a E E' r => funext fun c => by
    show dot (ext (a c)) (flat (cl.map _)) = dot (ext (a c)) (flat (cl.map E)) + r * dot (ext (a c)) (flat (cl.map E'))
    rw [flat_map, flat_map, flat_map]
    exact dot_right r (fun p : Claim X (Fin l → K) × Fin l => E p.1 p.2) (fun p => E' p.1 p.2) _ _⟩

variable {Pt Pb L A C : Type} [Mod K X]
/-- Sets of 2f + 1 parties. A conditional request names the record γ x of its masks, one of N, has at most n claims, and its set is
the one that belongs to this record. -/
def VecSets (f N n : Nat) (γ : GReq Pt L X (Fin l → K) → Nat) (Wof : Nat → List Pt) (x : GReq Pt L X (Fin l → K)) : Prop :=
  Big (2 * f + 1) x.r.W ∧ (x.gate = true → γ x ∈ x.r.G ∧ γ x < N ∧ x.chk.length ≤ n ∧ x.r.W = Wof (γ x))
theorem vec_covered {f n : Nat} {D : Dist (Fin l → Covers K N (n * l))} (hD : Flat K D) (d : Dist (Fin l → K))
    (γ : GReq Pt L X (Fin l → K) → Nat) (Wof : Nat → List Pt) : Covered (vecCover hD d) γ (VecSets f N n γ Wof) :=
  fun x q g => let ⟨a, b, c, e⟩ := q.2 g
    ⟨a, fun _ => ⟨b, by simp only [errs, List.length_map]; exact Nat.mul_le_mul_right _ c⟩,
      fun y q' g' e' => by rw [(q'.2 g').2.2.2, e', e]⟩
variable {f n : Nat} {pt inv : Pt → K} {bad : List Pt} {D : Dist (Fin l → Covers K N (n * l))} (hD : Flat K D) {d : Dist (Fin l → K)}
  (hd : Flat K d) (γ : GReq Pt L X (Fin l → K) → Nat) (Wof : Nat → List Pt) (B : BoxPar Pt X (Fin l → K))
  (h : Few f pt inv bad B.cor) (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B)
include hd h hQ hL
/-- **Conditional sums of vectors under claims on vectors**, among 2f + 1 parties, on any source of shares that realizes the dealt
values and masks. -/
theorem vec_gate_of {δ : Rat} {A' C' : Type} {Z : Src Pt Pb X A C} {Y : Src Pt Pb (Pt → X × (Fin l → Fin (n * l) → K)) A' C'} {τ}
    (hY : Realizes δ Y τ ((deal (sham f pt inv bad) B.cor (B.x0, (vecCover hD d).m0)).on (covered (vecCover hD d) Z))) :
    Realizes δ (gateEngineAll (vecCover hD d) γ (sham f pt inv []) (coM (sham f pt inv [])) B (VecSets f N n γ Wof) Y)
      ((((τ.left _ _).right _ _).right _ _).comp (gateSimAll (vecCover hD d) γ (sham f pt inv bad) (coM (sham f pt inv [])) B.cor A C))
      ((gbox B (VecSets f N n γ Wof)).on Z) :=
  gateAll_of (vecCover hD d) γ (sham f pt inv bad) (coM (sham f pt inv bad)) B _ hD.mass hd hQ hL h.hides (vecCover_bilinear hD d)
    (vec_covered hD d γ Wof) (shamir_mult (fun i j e _ => h.dif i j e) fun _ q => ⟨q.1.1, 0, fun _ _ => rfl, q.1.2⟩) hY
/-- **The same on the ordinary dealer** of values and masks. -/
theorem vec_gate_ordinary {w : List (X × (Fin l → Fin (n * l) → K))} (hn : w.Nodup) (hm : ∀ x, x ∈ w) {Y : Src Pt Pb X A C}
    (Z : Born Y.init Y.hon Y.adv) :
    Realizes 0 (gateEngineAll (vecCover hD d) γ (sham f pt inv []) (coM (sham f pt inv [])) B (VecSets f N n γ Wof)
        (ordinary f pt inv B.cor w (Y := covered (vecCover hD d) Y) (maskBorn Y Z D fun a g x => (x, (vecCover hD d).cov a g))))
      (((((simO K f B.cor w Z.born).left _ _).right _ _).right _ _).comp
        (gateSimAll (vecCover hD d) γ (sham f pt inv bad) (coM (sham f pt inv [])) B.cor A C))
      ((gbox B (VecSets f N n γ Wof)).on Y) :=
  vec_gate_of hD hd γ Wof B h hQ hL
    (ordinary_realizes hn hm (Y := covered (vecCover hD d) Y) (maskBorn Y Z D fun a g x => (x, (vecCover hD d).cov a g)) h _)
end Frm.Sum
