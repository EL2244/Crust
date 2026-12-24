import LedgerRules.AssignmentsLedger
/-! An assignment of a checked file is a true unit: one leaf, or a V leaf (true) and an S leaf (false). -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum
variable {I : Inst} {P : Par} {Hs : Hist} {Au : Auth} {G : Stm} {p : Prog} {L : Lay} {gs : List (Prog × Lay)} {y : W4}
variable (P Hs Au L) in
def unit1 (w : Nat → K) : Un W4 := let i := LeafIn.ofVars P Hs Au (wit L decW w); .inl ⟨i, [], i.x.anc⟩
variable (P Hs L) in
def unitV (w : Nat → K) : Fact W4 × Wit W4 := let i := Tr.vin.ofVars (.blank P Hs) (wit L decW w); (.v i.1, .v [] i.2)
variable (P Au L) in
/-- uv = the reading of the V file -/
def unit2 (uv : (Nat → K) → Fact W4 × Wit W4) (w : Bool × (Nat → K)) : Fact W4 × Wit W4 :=
  if w.1 then uv w.2 else let i := Tr.sin.ofVars (.blank P Au) (wit L decW w.2); (.s i.1, .s i.2)
variable (I P Hs Au y) in
/-- u is a true V fact with item y -/
def VOk (u : Fact W4 × Wit W4) : Prop := ∃ x w, u = (.v x, w) ∧ itemV (val I.o) x = y ∧ R I.o P Hs Au (.v x) w = some []
theorem Rel.exact {ν} {R : Rel ν} {cv ex n pc} (k : R.check cv ex n pc p L = true) : exact ex = true := by simp only [Rel.check, Bool.and_eq_true] at k; exact k.1.1
theorem unit1_ok {v c a w} (hP : P.Ok) (hH : HN P Hs) (hA : Au.Nat) (k : (leafR P Hs Au).checkG I.cv G a.ex 8192 p L gs = true) (z : (leafOf v c a).Cell (encW y) w) :
    UOk I P Hs Au G false y (unit1 P Hs Au L w) (sigs gs w) :=
  have ⟨e, b, _, d, f⟩ := leaf_ok hH hA k ((cell_bytes (Rel.exact (Bool.and_eq_true_iff.1 k).1)).1 z)
  ⟨rfl, e, List.forall_mem_cons.2 ⟨⟨Option.isSome_of_eq_some b, nofun⟩, List.forall_mem_singleton.2 (true_s (hP.on _) d f)⟩⟩
theorem unitV_ok {v c a w} (hH : HN P Hs) (k : (vR P Hs).check I.cv a.ex 8192 [] p L = true) (z : (leafOf v c a).Cell (encW y) w) : VOk I P Hs Au y (unitV P Hs L w) :=
  ⟨_, _, rfl, v_ok hH k ((cell_bytes (Rel.exact k)).1 z)⟩
theorem unit2_ok {v c : Bool → ByteArray} {a : Bool → AdF} {uv} (hP : P.Ok) (hA : Au.Nat) (k : (sR P Au).checkG I.cv G (a false).ex 8192 p L gs = true) :
    ∀ {w : Bool × (Nat → K)}, (leafOf (v w.1) (c w.1) (a w.1)).Cell (encW y) w.2 → (w.1 = true → VOk I P Hs Au y (uv w.2)) → UOk I P Hs Au G true y (.inr (unit2 P Au L uv w)) (sigs gs w.2) := by
  rintro ⟨_ | _, w⟩ z u
  · have z : (leafOf (v false) (c false) (a false)).Cell (encW y) w := z
    have ⟨e, _, b, d⟩ := s_ok (Hs := Hs) hA k ((cell_bytes (Rel.exact (Bool.and_eq_true_iff.1 k).1)).1 z)
    exact ⟨rfl, e, true_s (hP.on _) b d, nofun⟩
  · obtain ⟨_, _, b, d, f⟩ := u rfl
    rw [show unit2 P Au L uv (true, w) = _ from b]; exact ⟨rfl, d, ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
#print axioms unit1_ok
#print axioms unit2_ok
end CompiledCircuits
