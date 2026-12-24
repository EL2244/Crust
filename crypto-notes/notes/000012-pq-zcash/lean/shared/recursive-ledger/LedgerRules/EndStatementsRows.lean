import LedgerRules.LeafAcceptedRelation
import LedgerRules.LeafRelations
/-! End statements on bytes: the rows of the checked file give the model's R for both facts of the item. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits TowerProofs.SliceQuantum
open Leaf (Dg)
variable (I : Inst) (P : Par) (Hs : Hist) (Au : Auth) (G : Stm)
/-- the signatures, read off the assignment by the layouts of the copies -/
def sigs (gs : List (Prog × Lay)) (w : Nat → K) : List (Nat → K) := gs.map fun g i => ev w (g.2.var i)
/-- each (key, message) has a signature in sg that passes the verifier text G, over real BLAKE3 -/
def Signed (sg : List (Nat → K)) (l : List (W4 × W4)) : Prop := ∀ x ∈ l, ∃ σ ∈ sg, G.Met realC ((encW x.1).l ++ (encW x.2).l) σ
/-- V and S hold for (x, k, m) on the witness in i, and the signatures that R reports are in sg -/
def Facts (x : VPub W4 UInt64 Bool) (k : UInt64) (m : W4) (i : LeafIn W4 UInt64 Bool) (sg : List (Nat → K)) : Prop := let o := I.o
  R o P Hs Au (.v x) (.v [] (leafV (val o) i.au i.w)) = some [] ∧
  ∃ l, R o P Hs Au (.s ⟨x.A, k, m, x.Ap⟩) (.s (leafS (val o) P x i.w i.au i.lo i.hi i.auth)) = some l ∧ Signed G sg l
def LeafOk (L : Lay) (gs : List (Prog × Lay)) (y : Dg) (w : Nat → K) : Prop := let i := LeafIn.ofVars P Hs Au (wit L decW w)
  i.item (val I.o) = decW y ∧ Facts I P Hs Au G i.x i.k i.m i (sigs gs w)
variable {I P Hs Au G} (hH : HN P Hs) (hA : Au.Nat) {ex : ByteArray} {n id : Nat} {p : Prog} {L : Lay} {gs : List (Prog × Lay)} {y : Dg} {w : Nat → K}
theorem signed {Rl : Rel Ck} (hN : Rl.Natural) (k : Rl.checkG I.cv G ex n p L gs = true) (t : OnTab (table (parse ex) n) (parse ex).NB id y w) :
    ∃ q, Rl.Holds I.o (wit L decW w) (decW y) q ∧ ∀ l, pairs l = q → ∀ b : Bool, Signed G (sigs gs w) (if b then [] else l) :=
  have ⟨q, a, b⟩ := relG_sound hN real_graph I.real k t.one t.bk t.rows
  ⟨q, t.pub ▸ a, fun l e c => by cases c; exacts [fun x m => have ⟨_, u, z⟩ := b l e x m; ⟨_, List.mem_map_of_mem u, z⟩, nofun]⟩
include hH hA
theorem leaf_ok (k : (leafR P Hs Au).checkG I.cv G ex n p L gs = true) (t : OnTab (table (parse ex) n) (parse ex).NB id y w) :
    LeafOk I P Hs Au G L gs y w :=
  have ⟨_, a, b⟩ := signed (leaf_nat P hH hA) k t; have r := leaf_R P _ _ (LeafIn.shape_ofVars P Hs Au _) ((live_ok P).1 a.1)
  ⟨a.2.1, r.1, _, r.2, b _ a.2.2 _⟩
omit hA in
theorem v_ok (k : (vR P Hs).check I.cv ex n [] p L = true) (t : OnTab (table (parse ex) n) (parse ex).NB id y w) :
    let i := Tr.vin.ofVars (.blank P Hs) (wit L decW w); itemV (val I.o) i.1 = decW y ∧ R I.o P Hs Au (.v i.1) (.v [] i.2) = some [] :=
  have a := rel_tab (v_nat P hH) I.real k t
  ⟨a.2.1, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P Hs _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 a.1⟩))⟩
omit hH in
theorem s_ok (k : (sR P Au).checkG I.cv G ex n p L gs = true) (t : OnTab (table (parse ex) n) (parse ex).NB id y w) :
    let i := Tr.sin.ofVars (.blank P Au) (wit L decW w); itemS (val I.o) i.1 = decW y ∧ ∃ l, R I.o P Hs Au (.s i.1) (.s i.2) = some l ∧ Signed G (sigs gs w) l :=
  have ⟨_, a, b⟩ := signed (s_nat P hA) k t
  ⟨a.2.1, _, (R_s P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P Au _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 a.1⟩)), b _ a.2.2 _⟩
omit hH hA in
/-- if y is the item that a validator computes from (x, k, m), the facts hold for (x, k, m), or the two openings collide -/
theorem LeafOk.native {x : VPub W4 UInt64 Bool} {k m} (h : LeafOk I P Hs Au G L gs y w) (s : x.g.length ≤ 61) (e : item (val I.o) x k m = decW y) :
    let o := I.o; let i := LeafIn.ofVars P Hs Au (wit L decW w); Facts I P Hs Au G x k m i (sigs gs w) ∨ Coll o LedgerRules.ChainCircuits.DomainTagNumber.D (m :: x.words (val o) k) (i.m :: i.x.words (val o) i.k) ∨
    Coll o LedgerRules.ChainCircuits.DomainTagNumber.it [o.H LedgerRules.ChainCircuits.DomainTagNumber.D (m :: x.words (val o) k), x.anc] [o.H LedgerRules.ChainCircuits.DomainTagNumber.D (i.m :: i.x.words (val o) i.k), i.x.anc] :=
  (item_bind I.num s (e.trans h.1.symm)).imp_left fun ⟨a, b, c⟩ => by subst a b c; exact h.2
/-- Leaf accepted => V AND S. v = verifier program, c = circuit file, a.ex = expanded circuit. Keccak-f ideal, Q calls. -/
theorem leaf_end {τ ρ v c a} {d : AdL τ ρ} (h : okF v c a d = true) (k : (leafR P Hs Au).checkG I.cv G a.ex 8192 p L gs = true)
    {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : TowerProofs.OP (TowerProofs.FamilyFormats.St ⊕ TowerProofs.FamilyFormats.St) (TowerProofs.FamilyFormats.St × TowerProofs.FamilyFormats.Cell (leafOf v c a).κ) β) (hQ : ∀ ω, (A.calls ((leafOf v c a).I.ans ω)).length ≤ Q) :
    (leafOf v c a).I.Pr (fun ω => ¬ KnowF (okF_ok h).2 (LeafOk I P Hs Au G L gs) ((leafOf v c a).I.log ω A ∅)) ≤ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) 1 Q :=
  step0F (okF_ok h).1 _ (fun _ _ t => leaf_ok hH hA k t) q0 A hQ
/-- the same on the rows of the verifier program, where the batch and seal steps end (Bt.Know) -/
theorem leaf_row {v c a} (h : (leafOf v c a).Ok) (k : (leafR P Hs Au).checkG I.cv G a.ex 8192 p L gs = true) {D} (n : Lf.Know h D) {B ln}
    (b : B = TowerProofs.FamilyFormats.prim (leafOf v c a).κ (· ∈ D)) (r : (leafOf v c a).Row B y ln) : ∃ w, Lf.Dec h D w ∧ LeafOk I P Hs Au G L gs y w :=
  (n y ln (b ▸ r)).imp fun _ z => ⟨z.1, leaf_ok hH hA k ((cell_bytes (by simp only [Rel.checkG, Rel.check, Bool.and_eq_true] at k; exact k.1.1.1)).1 z.2)⟩
#print axioms leaf_row
#print axioms v_ok
#print axioms s_ok
#print axioms LeafOk.native
#print axioms leaf_end
end CompiledCircuits
