import LedgerRules.RelationSound
import LedgerRules.LeafTableOneString
/-! Leaf accepted => RELATION. p = verifier program, c = circuit bytes, a.ex = expanded circuit: one byte string for the leaf tests and for this check. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits TowerProofs.SliceQuantum
theorem real_graph (t lf k p q lo hi) (h : RealLg t lf k p q lo hi) : realC t lf k p q = (lo, hi) := Prod.ext h.1.symm h.2.symm
variable {ν W : Type} [DecidableEq W] {R : Rel ν} (hN : R.Natural) {o : LedgerRules.Ops W} {cv : Nat → Dg} {dec : Dg → W} {enc : W → Dg} (hR : RealOn o realC cv dec enc)
include hN hR
theorem rel_tab {ex n pc P L i y w} (k : R.check cv ex n pc P L = true) (t : OnTab (table (parse ex) n) (parse ex).NB i y w) :
    R.Holds o (wit L dec w) (dec y) ((grp (pc.map w)).map dec) := t.pub ▸ rel_sound hN real_graph hR k t.one t.bk t.rows
/-- the cell statement on the parsed bytes gives the relation -/
theorem rel_cell {p c a pc P L y w} (k : R.check cv a.ex 8192 pc P L = true) (t : (leafOf p c a).Cell y w) :
    R.Holds o (wit L dec w) (dec y) ((grp (pc.map w)).map dec) :=
  rel_tab hN hR k ((cell_bytes (by simp only [Rel.check, Bool.and_eq_true] at k; exact k.1.1)).1 t)
/-- Keccak-f ideal, Q calls: but for b1, every record that the check on bytes accepts decodes to a witness of R, over real BLAKE3, whose public word is the record's item. -/
theorem leaf_rel {τ ρ p c a} {d : AdL τ ρ} (h : okF p c a d = true) {pc P L} (k : R.check cv a.ex 8192 pc P L = true)
    {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : TowerProofs.OP (TowerProofs.FamilyFormats.St ⊕ TowerProofs.FamilyFormats.St) (TowerProofs.FamilyFormats.St × TowerProofs.FamilyFormats.Cell (leafOf p c a).κ) β) (hQ : ∀ ω, (A.calls ((leafOf p c a).I.ans ω)).length ≤ Q) :
    (leafOf p c a).I.Pr (fun ω => ¬ KnowF (okF_ok h).2 (fun y w => R.Holds o (wit L dec w) (dec y) ((grp (pc.map w)).map dec)) ((leafOf p c a).I.log ω A ∅)) ≤ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) 1 Q :=
  step0F (okF_ok h).1 _ (fun _ _ t => rel_tab hN hR k t) q0 A hQ
#print axioms rel_cell
#print axioms leaf_rel
end CompiledCircuits
