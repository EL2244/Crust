import LedgerRules.TrueUnits
import LedgerRules.CompletenessEnd
import LedgerRules.HistoryBehindPort
/-! V verifies a hidden child (text H) on the port's words. What the child's proof system owes is the hypothesis Kid. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum
variable {I : Inst} {P : Par} {Hs : Hist} {u : Cut P Hs} {Au : Auth} {H : Stm} {p : Prog} {L : Lay} {gh : Prog × Lay}
def limbsW (q : List W4) : List K := q.flatMap fun y => (encW y).l
variable (I u H) in
/-- if the proof σ passes H on the words q, the rows rs decoded from it meet the child's relation on q -/
def Kid (σ : Nat → K) (rs : List (Row W4 UInt64 Bool)) : Prop := ∀ q, H.Met realC (limbsW q) σ → u.inn I.o q rs
variable (u L) in
def unitP (rs : (Nat → K) → List (Row W4 UInt64 Bool)) (w : Nat → K) : Fact W4 × Wit W4 := let i := u.inp (wit L decW w); (.v i.1, .v [] (fill i.2 (rs w)))
variable (o : u.Ok I.o)
include o
/-- rows => item, outer checks, and the child's proof passes H on the port's words -/
theorem p_out {ex n id y w} (k : u.R.checkL I.cv [H] ex n p L [gh] = true) (t : OnTab (table (parse ex) n) (parse ex).NB id y w) : let i := u.inp (wit L decW w)
    itemV (val I.o) i.1 = decW y ∧ P.ok (V (val I.o) P u.out i.1 i.2) = true ∧ H.Met realC (limbsW (u.port (val I.o) i)) fun i => ev w (gh.2.var i) := by
  obtain ⟨_, ⟨a, b, rfl⟩, c, d⟩ := relL_sound o.natural real_graph I.real k t.one t.bk t.rows
  exact ⟨t.pub ▸ b, (live_ok P).1 a, by rwa [List.take_of_length_le (List.drop_eq_nil_iff.1 d)] at c⟩
theorem unitP_ok {v c a w y rs} (k : u.R.checkL I.cv [H] a.ex 8192 p L [gh] = true) (kid : Kid I u H (fun i => ev w (gh.2.var i)) (rs w)) (z : (leafOf v c a).Cell (encW y) w) :
    VOk I P Hs Au y (unitP u L rs w) :=
  have ⟨x, t, m⟩ := p_out o k ((cell_bytes (Rel.exact (Bool.and_eq_true_iff.1 k).1)).1 z)
  ⟨_, _, rfl, x, o.join _ _ _ ((VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _)) t (kid _ m)⟩
/-- complete: outer checks true and a child proof that passes H fill the file -/
theorem p_fills {ex n a q} (k : u.R.fullL I.cv ex n p [(H, q)] a = true) (i : VIn W4 UInt64 Bool) (s : i.shape P u.out = true) (t : P.ok (V (val I.o) P u.out i.1 i.2) = true)
    {σ} (m : H.Met realC (limbsW (u.port (val I.o) i)) σ) (id X) : ∃ w, Fills ex n id (encW (itemV (val I.o) i.1)) X w := by
  have e : u.inp ((Tr.vin.flat i).fn .z 0 false) = i := Tr.vin.ofVars_flat i ((VIn.shape_iff P _ i).1 s) ..
  have l := congrArg List.length m.2; rw [List.length_map] at l
  exact rel_fills o.natural I.real k (v := (Tr.vin.flat i).fn .z 0 false) ⟨(live_ok P).2 ((congrArg (fun j : VIn _ _ _ => P.ok (V (val I.o) P u.out j.1 j.2)) e).trans t),
    congrArg (fun j : VIn _ _ _ => itemV (val I.o) j.1) e, congrArg (u.port (val I.o)) e⟩ (.inr ⟨[σ], (List.take_of_length_le l.ge).symm ▸ m, List.drop_of_length_le l.ge⟩) id X
#print axioms unitP_ok
#print axioms p_fills
end CompiledCircuits
