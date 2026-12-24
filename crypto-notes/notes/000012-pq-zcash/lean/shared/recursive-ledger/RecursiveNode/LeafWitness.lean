import RecursiveNode.LinkedLeaves
import RecursiveNode.JoinedDerivation
import RecursiveNode.SpreadQuorumSound
import LedgerRules.ClosedEndStatements
/-! The linked-leaf variant: rl's text is natural and gives the step; each signed-on leaf has L's witness. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
theorem g_hom {W N B W' N' B' f} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') : ∀ l, gE A' (l.map f.w) = f.w (gE A l)
  | _ :: _ :: _ :: _ :: _ => by simp only [map_cons, gE, h.H, h.z, map_nil]
  | [] | [_] | [_, _] | [_, _, _] => h.z.symm
theorem u_hom {W N B W' N' B' f} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') : ∀ l, uE A' (l.map f.w) = (uE A l).map f.w
  | _ :: _ :: l => by simp only [map_cons, uE, h.H, map_nil, u_hom h l]
  | [] | [_] => rfl
theorem x_nat (P r d) : (xR P r d).Natural := relOf_nat P fun h i => ⟨OIn.cksX_hom h P r d i, h.z, OIn.blocks_hom h i⟩
theorem he_nat (P r d n) : (heR P r d n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  have j : jnE P (CompiledCircuits.after f v) r d n = (jnE P v r d n).map f.b := by simp only [jnE, map_map]; rfl
  have e := fun k => x_nat P r d h (sh v k)
  have s : ∀ k, sh (CompiledCircuits.after f v) k = CompiledCircuits.after f (sh v k) := fun _ => rfl
  have g : ∀ b (c : Chk _ _ _), (c.map f).gate A' (f.b b) = (c.gate A b).map f := fun b c => by cases c <;> simp only [Chk.map, Chk.gate, h.and]
  have u : ∀ i, outE A' P (CompiledCircuits.after f v) r d i = f.w (outE A P v r d i) := fun i => by
    simp only [outE, blE, s, (e _).2.2, ← map_drop, g_hom h, u_hom h, apply_ite f.w, h.sel, h.H, map_cons, map_nil]; rfl
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    simp only [heR, rlE, kid_hom P h, slot_hom h, s, (e _).1, mapC, map_append, map_flatMap, map_cons, map_map, Function.comp_def, ← g]
    simp only [Chk.map, h.tt, ← tree_hom h, j, map_map]; rfl
  · simp only [heR, map_cons, map_nil, h.H, ← tree_hom h, j, map_map, funext u]; rfl
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (v : Vars W U Bool) (r d : Nat) {lk : W → W → Bool}
def gC (x : SPub W U) : Safe.Call W := (205, [x.A, zero o, (val o).n x.k, x.Ap])
def cC (i : OIn W U Bool) : Safe.Call W := (1071, i.2.2.tail.map fun y => o.H 202 [y.al (val o), y.tk (val o)])
omit [DecidableEq W] in
theorem u_prs {α} (a e : α → W) : ∀ l : List α, uE (val o) (pairs (l.map fun y => (a y, e y))) = l.map fun y => o.H 202 [a y, e y]
  | [] => rfl | _ :: l => congrArg (_ :: ·) (u_prs a e l)
/-- L(g, cc) on the witness i -/
def Link (i : OIn W U Bool) (f k : W) : Prop := Tr.oin.map ChainCircuits.unit i = OIn.blankX P r d ∧ P.ok (i.cksX (val o) P r d) = true ∧ f = hc o (gC o i.1) ∧ k = hc o (cC o i)
def inE (i : Nat) : OIn W U Bool := Tr.oin.ofVars (.blankX P r d) (sh v (lfE P r d i + 2))
def leW (i : Nat) : Le W := ⟨v.w (lfE P r d i), gE (val o) (blE (val o) P v r d i), o.H 1071 (uE (val o) ((blE (val o) P v r d i).drop 4)), v.b (lfE P r d i), i = 0 && v.b 0⟩
def reW (n : Nat) : Re W := ⟨⟨v.w 1, v.w 2, v.w 3, v.w 4, v.w 1, v.w 1, v.n 0, [kidW P v 5], [], false, false, false, [], [], []⟩, v.w 5, v.w 1, slW v (P.lgE + 9), (range n).map (leW o P v r d), jnE P v r d n⟩
variable {o P v r d}
theorem he_ok {n y q} (h : (heR P r d n).Holds o v y q) : let k := o.H DomainTagNumber.it [v.w 5, v.w 6]
    ((∀ i < n, ∀ f k, Link o P r d (inE P v r d i) f k → lk f k) → (reW o P v r d n).ok o P lk k) ∧ q = [(StStep.e k (reW o P v r d n)).root o, k] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [heR, rlE, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap, forall_mem_map] at h
  obtain ⟨h0, ⟨h1, h2⟩, h5⟩ := h
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Re.ok, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, beq_self_eq_true _⟩, sl_ok h2⟩, ?_⟩, all_eq_true.2 (forall_mem_map.2 fun i m => ?_)⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok h1 rfl rfl, rfl⟩⟩, rfl⟩
    · simp only [Re.inn, reW, length_map, length_range, map_map, ← tree_val]; exact h0
    · have k := h5 i m
      cases e : v.b (lfE P r d i) <;> simp only [leW, e]
      · rfl
      · refine s i (mem_range.1 m) _ _ ⟨Tr.oin.unit_ofVars _ _, (live_ok P).1 fun c z => ?_, rfl, congrArg (o.H 1071) (u_prs o ..)⟩
        have := k c z; rw [e] at this; revert this; cases c.2 <;> exact id
  · simp only [heR, StStep.root, Re.out, reW, length_map, length_range, map_map, ← tree_val]
    rw [show outE (val o) P v r d = (fun x => Le.out o x) ∘ leW o P v r d from funext fun i => by cases i <;> rfl]; rfl
end
open CompiledCircuits.FrameRows Leaf in
/-- rl of the linked-leaf variant on its rows -/
theorem he_app2 {Lg : Leaf.Calls} {I : Inst} {P Hs sg lk rr d alg r e m} {x : Ob} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (s : x.Sat Lg) {ns} (k : Frm x ns) (b : x.1.pub) {p L}
    (n : x.1.g.kids = 1) (c : (heR P r e m).checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true) (g : ∀ i < m, ∀ f k, Link I.o P r e (inE P (wit L decW x.2) r e i) f k → lk f k) :
    ∃ z, App2 I P Hs sg lk rr d alg x [.e z (reW I.o P (wit L decW x.2) r e m)] := by
  obtain ⟨o, e⟩ := he_ok (lk := lk) (relC_sound hL I.real s.1 s.2.1 s.2.2 (he_nat P r e m) c)
  rw [List.map_take, k.2.2, FrameRows.Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e
  exact ⟨_, one e1 fun _ h => Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 (e2 ▸ h b 1000 (by rw [FrameRows.Cfg.ks, n]; exact .head _)), o g⟩⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.he_app2
