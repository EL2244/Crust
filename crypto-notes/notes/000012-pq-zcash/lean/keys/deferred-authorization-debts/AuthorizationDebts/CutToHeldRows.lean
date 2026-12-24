import AuthorizationDebts.ForgeryAndSupply
/-! X may be cut down to the rows of the derivation. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.PrunedWindows List Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W}
variable (o) in
/-- the hash rows (0), links (1) and R rows (2) of a step -/
def St.uses : St W → List (Nat × W × W)
  | .g w .. => w.rs.map fun z => (0, z.2.1.key (val o), z.2.2) | .r _ w _ => [(0, w.z.2.1.key (val o), w.z.2.2)] | .l u => u.map (1, ·) | .a u => u.map (2, ·.1) | _ => []
def Box.cut (X : Box W) (L : List (Nat × W × W)) : Box W := { X with sg a b := X.sg a b && L.contains (0, a, b), lrel a b := X.lrel a b && L.contains (1, a, b), rr a b := X.rr a b && L.contains (2, a, b) }
/-- so every theorem may be read with sg, lrel, rr true only on rows that the derivation holds -/
theorem valid_cut {L} : ∀ l : List (St W), (∀ s ∈ l, s.uses o ⊆ L) → valid o P Hs d alg X l → valid o P Hs d alg (X.cut L) l
  | [], _, k => k
  | s :: l, m, k' => by
    have k := Bool.and_eq_true_iff.1 k'; refine Bool.and_eq_true_iff.2 ⟨?_, valid_cut l (fun s n => m s (.tail _ n)) k.2⟩
    have k := k.1; have m := m s (.head _); clear k'
    cases s with
    | baseStep s => cases s <;> exact k
    | j | p | q => exact k
    | g => simp only [St.ok, Box.cut, Bool.and_eq_true, all_eq_true, contains_iff_mem] at k ⊢; exact ⟨k.1, fun z n => ⟨⟨(k.2 z n).1, m (mem_map_of_mem n)⟩, (k.2 z n).2⟩⟩
    | l | a => simp only [St.ok, ck, Box.cut, Bool.and_eq_true, Bool.or_eq_true, all_eq_true, contains_iff_mem] at k ⊢; exact fun z n => (k z n).imp_right (⟨·, m (mem_map_of_mem n)⟩)
    | r _ w =>
      have e : L.contains (0, w.z.2.1.key (val o), w.z.2.2) = true := contains_iff_mem.2 (m (.head _))
      have : RecursiveSoundness.core o (X.cut L).sg d alg w.gw = RecursiveSoundness.core o X.sg d alg w.gw := by
        have : ∀ a b n l, rows o (X.cut L).sg d a b w.gw.rs n l = rows o X.sg d a b w.gw.rs n l := fun _ _ _ _ => by simp only [Rl.gw, rows, Box.cut, e, Bool.and_true]
        simp only [RecursiveSoundness.core, this]
      simp only [St.ok, Rl.ok, this] at k ⊢; exact k
end
/-- Main theorem, safety part, cut form: each row, link and Ver row in the conclusion is one that a derivation holds or a stamp shows -/
theorem whole_cut {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {X : Box W4} {vr Ln ch} {s : ChainCircuits.St W4 (Win W4 × Ch W4)} {B} (hB : Tg B) {hon : HonC W4} (ho : (hon.h (opsQuadK net chid pk Kp)).Ok a (famQ net chid pk Kp a k))
    (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s) {c} {L : List (Nat × Pack W4 × Ev W4)} (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ L)
    (lg : hon.Logs (opsQuadK net chid pk Kp) P) (ha : a < 64) (hf : X.fr = false) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ (hon.h o).calls a F J); let Y := unitsC L
    let Z := X.cut (L.flatMap (·.2.2.l.flatMap (·.uses o)))
    (NC o.H (zero o) (C ++ Y.flatMap (cl1 a F)) → Fresh ch) →
    (∀ q ∈ L, q.2.2.Ok o (F.at' q.1) (upH ((v 0).h P) (F.h q.1)) a 1 X vr c q.2.1 ∧ stps o (F.at' q.1) q.2.2.l = []) →
    (∃ q ∈ L, OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (q.2.2.own o (F.at' q.1) c q.2.1 ++ hon.more o P a) q.2.2.l (·.calls o (F.at' q.1) a 1) False) ∨
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) Y (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C Y (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Z (fun t k => Z.rr t k ∨ vr t k ∧ ∃ q ∈ L, ∃ y ∈ q.2.1, q.2.2.row y.1 = some (t, k)) J ch)) := fun f g =>
  whole_debts k hB ho h cv lg ha hf f fun q m => let ⟨⟨g1, g2, g3, g4, g5⟩, g6⟩ := g q m
    ⟨⟨valid_cut _ (fun s i _ j => mem_flatMap.2 ⟨q, m, mem_flatMap.2 ⟨s, i, j⟩⟩) g1, g2, g3, g4, fun y u x z => ⟨g5 y u x z, q, m, y, u, z⟩⟩, g6⟩
end LedgerRules.RecursiveRows.WideDebts
#print axioms LedgerRules.RecursiveRows.WideDebts.valid_cut
#print axioms LedgerRules.RecursiveRows.WideDebts.whole_cut
