import LedgerRules.CompletenessAssignment
import LedgerRules.CompletenessConverse
import LedgerRules.LeafTableOneString
import LedgerRules.LeafRelations
/-! COMPLETENESS, end statements: a witness of the relation extends to the cell statement on the same bytes. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits TowerProofs.SliceQuantum
open Leaf (Dg RealLg)
theorem graph_real : graph realC = RealLg := by
  funext t lf k p q lo hi; exact propext ⟨fun e => ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩, fun e => Prod.ext e.1.symm e.2.symm⟩
/-- the glue rows hold with item y; words 174, 175 of block 0 are X; every block meets NL's four plane layers -/
def Fills (ex : ByteArray) (n id : Nat) (y : Dg) (X : Nat → K) (w : Nat → K) : Prop :=
  OnTab (table (parse ex) n) (parse ex).NB id y w ∧ w 174 = X 174 ∧ w 175 = X 175 ∧ ∀ b, ∃ z U, (∀ j < 256, z j = w (256 * b + j)) ∧ BlockPlanes.Rows z U
theorem Fills.cell {v c a y X w} (e : exact a.ex = true) (h : Fills a.ex 8192 (a.sh.getD 7 0) y X w) : (leafOf v c a).Cell y w := (cell_bytes e).2 h.1
theorem rel_fills {ν W : Type} [DecidableEq W] {R : Rel ν} {o : LedgerRules.Ops W} {cv dec enc} (hN : R.Natural) (h : RealOn o realC cv dec enc) {ex n p gs a} (k : R.fullL cv ex n p gs a = true) {v y q} (t : R.Holds o v y q)
    (m : gs = [] ∨ ∃ σ, Mets realC (gs.map (·.1)) (q.flatMap fun x => (enc x).l) σ) (id X) : ∃ w, Fills ex n id (enc y) X w := by
  obtain ⟨w, a, b, c, d, e⟩ := rel_full hN h k t m off0 fun j => if j = 173 then .ofNat 64 id else X j
  have i : Io (fun x => BlockPlanes.zK (RowChecker.blk w (x / 256)) (x % 256)) w := fun x l => (BlockPlanes.zK_hi l).trans (congrArg w (Nat.div_add_mod ..))
  exact ⟨fun x => BlockPlanes.zK (RowChecker.blk w (x / 256)) (x % 256), ⟨a, fun b _ => graph_real ▸ (good_congr (fun j _ _ => i _ (by omega)) (d b)).1, e _ i, b, c 173 (by omega) (by omega)⟩, c 174 (by omega) (by omega), c 175 (by omega) (by omega),
    fun b => ⟨_, _, fun j l => by dsimp only; rw [show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega], (d b).rows⟩⟩
variable {I : Inst} {P : Par} {Hs : Hist} {Au : Auth} {G : Stm} (hH : HN P Hs) (hA : Au.Nat) {ex : ByteArray} {n : Nat} {p : Prog} {gs : List Prog} {a : Adv}
/-- one copy of G for each (key, message), and a signature that passes it -/
def Sigs (G : Stm) (gs : List Prog) (l : List (W4 × W4)) : Prop := gs.length = l.length ∧ ∀ x ∈ l, ∃ σ, G.Met realC ((encW x.1).l ++ (encW x.2).l) σ
theorem relOf_fills {F} {t : Tr F} {s} {cks : {W N B : Type} → Alg W N B → F W N B → Cks W N B} {out : {W N B : Type} → Alg W N B → F W N B → W} {port : {W N B : Type} → Alg W N B → F W N B → List (W × W)}
    (hN : (relOf P t s @cks @out @port).Natural) (k : (relOf P t s @cks @out @port).full I.cv G ex n p gs a = true) (i) (u : t.map unit i = s)
    (c : P.ok (cks (val I.o) i) = true) (g : Sigs G gs (port (val I.o) i)) (id X) : ∃ w, Fills ex n id (encW (out (val I.o) i)) X w := by
  have e := t.ofVars_flat i u (decW Leaf.Z) 0 false
  refine rel_fills hN I.real k (v := (t.flat i).fn (decW Leaf.Z) 0 false) ⟨(live_ok P).2 (by rw [e]; exact c), congrArg (out _) e, congrArg (fun x => pairs (port _ x)) e⟩ (.inr (mets_pairs _ _ g.1 g.2)) id X
include hH hA
/-- V AND S => ROWS, for the leaf and for each lane -/
theorem leaf_fills (k : (leafR P Hs Au).full I.cv G ex n p gs a = true) (i : LeafIn W4 UInt64 Bool) (s : i.shape P Hs Au) (c : P.ok (i.cks (val I.o) P Hs Au) = true)
    (g : Sigs G gs (i.ports (val I.o) P Au)) (id X) : ∃ w, Fills ex n id (encW (i.item (val I.o))) X w :=
  relOf_fills (leaf_nat P hH hA) k i ((i.shape_iff P Hs Au).1 s) c g id X
omit hA in
theorem v_fills (k : (vR P Hs).full I.cv G ex n p [] a = true) {x u} (r : R I.o P Hs Au (.v x) (.v [] u) = some []) (id X) :
    ∃ w, Fills ex n id (encW (itemV (val I.o) x)) X w := by
  rw [R_v] at r; split at r; swap; cases r
  have c := Bool.and_eq_true_iff.1 ‹_›
  exact relOf_fills (v_nat P hH) k (x, u) ((VIn.shape_iff P Hs _).1 c.1) c.2 ⟨rfl, nofun⟩ id X
omit hH in
theorem s_fills (k : (sR P Au).full I.cv G ex n p gs a = true) {x u l} (r : R I.o P Hs Au (.s x) (.s u) = some l) (on : P.off .sSig = false) (g : Sigs G gs l) (id X) :
    ∃ w, Fills ex n id (encW (itemS (val I.o) x)) X w := by
  rw [R_s, on] at r; split at r; swap; cases r
  have c := Bool.and_eq_true_iff.1 ‹_›
  cases r; exact relOf_fills (s_nat P hA) k (x, u) ((SIn.shape_iff P Au _).1 c.1) c.2 g id X
#print axioms Fills.cell
#print axioms leaf_fills
#print axioms v_fills
#print axioms s_fills
end CompiledCircuits
