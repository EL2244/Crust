import LedgerRules.LeafRelations
import LedgerRules.QuadSlotNaturality
/-! V with its history behind a port. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits
def fill (w : VWit W N B) (rs : List (Row W N B)) : VWit W N B := { w with hist := w.hist ++ rs }
/-- a cut of the slot Hs: V at the slot out shows the words port; the child owes inn on them -/
structure Cut (P : Par) (Hs : Hist) where
  out : Hist
  port : {W N B : Type} → Alg W N B → VIn W N B → List W
  inn : LedgerRules.Ops W4 → List W4 → List (Row W4 UInt64 Bool) → Prop
variable {P : Par} {Hs : Hist} (c : Cut P Hs)
def Cut.inp (v : Vars W N B) : VIn W N B := Tr.vin.ofVars (.blank P c.out) v
def Cut.R : Rel Ck := ⟨(vR P c.out).cks, (vR P c.out).out, fun A v => c.port A (c.inp v)⟩
structure Cut.Ok (o : LedgerRules.Ops W4) : Prop where
  nat : HN P c.out
  hom : ∀ {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ i, (c.port A i).map f.w = c.port A' (Tr.vin.map f i)
  join : ∀ Au (i : VIn W4 UInt64 Bool) rs, i.shape P c.out = true → P.ok (V (val o) P c.out i.1 i.2) = true → c.inn o (c.port (val o) i) rs →
    LedgerRules.ChainCircuits.R o P Hs Au (.v i.1) (.v [] (fill i.2 rs)) = some []
theorem Cut.Ok.natural {c : Cut P Hs} {o} (h : c.Ok o) : c.R.Natural := fun {_ _ _ _ _ _ f _ A'} k v => have a := v_nat P h.nat k v
  ⟨a.1, a.2.1, ((h.hom k _).trans (congrArg (c.port A') (Tr.vin.map_ofVars _ v f))).symm⟩
/-- hQuad: the port is hr, then (ka, (lo, be, 0, 0)) a port row -/
def wordsQuad (A : Alg W N B) (hr : W) (ports : List (Row W N B)) : List W := hr :: ports.flatMap fun r => [r.w A 0, A.n2 (r.n A 0) (A.bits [r.b A 0])]
def cutQuad (P : Par) (two cv : Bool) (d m R : Nat) : Cut P (hQuad P two cv d m R) where
  out := { hQuad P two cv d m 0 with chk := fun A _ x ps rs => outerQuad A two cv x (rs.take m) (ps.zip (rs.drop m)) }
  port A i := wordsQuad A i.2.hr (i.2.hist.take m)
  inn o q rs := rs.map Row.shape = .replicate R (4 * d + 10, 3, 3 * d + 6 + m, 0) ∧ ∀ hr ports, ports.length = m → q = wordsQuad (val o) hr ports → P.ok (innerQuad (val o) P cv d hr ports rs) = true
theorem cutQuad_ok {two cv d m R o} (h : P.vt.Nat) : (cutQuad P two cv d m R).Ok o where
  nat := ⟨⟨(hQuad_nat P two cv d m 0).nf, fun k _ _ _ _ => by simp only [cutQuad, ← outerQuad_hom k, List.map_take, List.map_drop, ← List.zip_map]⟩, h⟩
  hom {_ _ _ _ _ _ f _ A'} k i := by
    show _ = wordsQuad A' (f.w i.2.hr) ((i.2.hist.map (Row.map f)).take m)
    simp only [cutQuad, wordsQuad, List.map_cons, List.map_flatMap, ← List.map_take, List.flatMap_map, List.map_nil, Row.w_hom k, k.n2, k.bits, Row.n_hom k, Row.b_hom k]
  join Au i rs s a b := by
    simp only [VIn.shape, VWit.shape, cutQuad, hQuad, Bool.and_eq_true, beq_iff_eq, List.replicate_zero, List.append_nil] at s
    have l : i.2.hist.length = m + P.C := by simpa using congrArg List.length s.2.2
    have e : V (val o) P (hQuad P two cv d m R) i.1 (fill i.2 rs) = V (val o) P (cutQuad P two cv d m R).out i.1 i.2 ++ innerQuad (val o) P cv d i.2.hr (i.2.hist.take m) rs := by
      show _ ++ chkQuad _ P two cv d m _ _ _ (i.2.hist ++ rs) = _
      rw [chkQuad, ← l, List.drop_left, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), ← List.append_nil (List.map _ _),
        List.zip_append (by simp [VPub.on, fill, s.1, s.2.1.1, l]), List.zip_nil_left, List.append_nil, ← List.append_assoc]; rfl
    rw [R_v, e, ok_app, a, b.2 _ _ (by simp [l]) rfl]
    simp only [VIn.shape, VWit.shape, fill, hQuad, List.map_append, s.1, s.2.1.1, s.2.1.2, s.2.2, b.1, List.append_assoc, BEq.rfl, Bool.and_self, ite_true]
end CompiledCircuits
