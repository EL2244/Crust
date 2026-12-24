import LedgerRules.QuadHistorySlot
import LedgerRules.FactHomomorphism
/-! hQuad commutes with homomorphisms, part by part. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A')
  (P : Par) (two cv : Bool) (d : Nat)
include h
theorem Row.w_hom (r : Row W N B) (i) : f.w (r.w A i) = (r.map f).w A' i := by
  unfold Row.w; exact h.z ▸ (getD_hom f.w r.ws i A.z).symm
theorem Row.b_hom (r : Row W N B) (i) : f.b (r.b A i) = (r.map f).b A' i := by
  unfold Row.b; exact h.cB false ▸ (getD_hom f.b r.bs i _).symm
theorem Row.n_hom (r : Row W N B) (i) : f.n (r.n A i) = (r.map f).n A' i := by
  unfold Row.n; exact h.cN 0 ▸ (getD_hom f.n r.ns i _).symm
theorem anyB_hom (l : List B) : f.b (anyB A l) = anyB A' (l.map f.b) := by
  induction l with
  | nil => exact h.cB _
  | cons a l ih => exact (h.or ..).trans (congrArg _ ih)
theorem rowQuad_hom (c) (r : Row W N B) : rowQuad A' P cv d (f.w c) (r.map f) = mapC f (rowQuad A P cv d c r) := by
  have s (l) : f.b (r.pass A d l) = (r.map f).pass A' d l := by
    unfold Row.pass; split; exact h.cB _; exact Row.b_hom h ..
  have g (k j) : f.w (finOf A P cv k j) = finOf A' P cv (f.w k) (f.n j) := by unfold finOf; split <;> hom h [nfOf]
  simp only [rowQuad, mapC_app]; congr 1
  · hom h [Row.w_hom h, Row.b_hom h, Row.n_hom h, g, linkQuad, Row.q, Row.gap, Row.ka]
  · refine Eq.trans (congrArg (List.flatMap _) (List.map_id _).symm) (mapC_flat (fun l => ?_) _)
    hom h [Row.w_hom h, Row.b_hom h, s, Row.q, Row.pick, id]
theorem runsQuad_hom (hr) (rs : List (Row W N B)) : ∀ lv pv k, runsQuad A' P cv d (f.w hr) (f.b lv) (f.w pv) (f.w k) (rs.map (Row.map f)) =
    mapC f (runsQuad A P cv d hr lv pv k rs) := by
  induction rs with
  | nil => exact fun _ _ _ => rfl
  | cons r rs ih =>
    intro lv pv k
    simp only [List.map_cons, runsQuad, mapC_app, ← rowQuad_hom h, ← ih]
    hom h [Row.w_hom h, Row.b_hom h, Row.ka, Row.go]
theorem innerQuad_hom (hr) (ports rs : List (Row W N B)) :
    innerQuad A' P cv d (f.w hr) (ports.map (Row.map f)) (rs.map (Row.map f)) = mapC f (innerQuad A P cv d hr ports rs) := by
  simp only [innerQuad, mapC_app, ← runsQuad_hom h, h.z, h.cB, List.zipIdx_map]; congr 1
  · congr 1; exact mapC_flat (fun r => by hom h [Row.n_hom h, widQuad]) _
  refine mapC_flat (fun y => ?_) _
  show _ :: _ = _ :: mapC f _
  congr 1
  · hom h [Row.b_hom h, anyB_hom h, Row.ex, List.map_map, Function.comp_def, Prod.map, id]
  · exact mapC_flat (fun r => by hom h [Row.w_hom h, Row.b_hom h, Row.n_hom h, Row.ex, Row.ka, Prod.map, id]) _
theorem outerQuad_hom (x) (ports : List (Row W N B)) (ps) : outerQuad A' two cv (f.n x) (ports.map (Row.map f))
    (ps.map (Prod.map (mapH f) (Row.map f))) = mapC f (outerQuad A two cv x ports ps) := by
  have k (mk) : f.w (kaOf A cv mk) = kaOf A' cv (f.w mk) := by unfold kaOf; split <;> hom h []
  have l : f.n (lo0 A two x) = lo0 A' two (f.n x) := by unfold lo0; split <;> hom h []
  simp only [outerQuad, List.zipIdx_map]
  refine mapC_flat (fun p => ?_) _
  show _ :: _ = _ :: mapC f _
  congr 1
  · hom h [Row.b_hom h, anyB_hom h, l, List.map_map, Function.comp_def, Prod.map, id, mapH]
  · exact mapC_flat (fun r => by hom h [Row.w_hom h, Row.b_hom h, Row.n_hom h, k, Prod.map, id, mapH]) _
omit h in
theorem hQuad_nat (m R : Nat) : (hQuad P two cv d m R).Nat where
  nf h mk j := by hom h [hQuad, nfOf]
  chk h hr e ps rs := by
    simp only [hQuad, chkQuad, mapC_app, ← outerQuad_hom h, ← innerQuad_hom h, List.map_take, List.map_drop, ← List.zip_map]
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.hQuad_nat
