import Model.Cons
import Model.SR.SimR
namespace E2E.SKC
open Lean.Grind MM Fields Classical Skel E2E E2E.RO E2E.SR

abbrev TK := Rid × List FP
abbrev TP := Y × List FP × Nat
abbrev Lb := Nat → Option Y
def enc (y : Y) : Rid := ⟨⟨.keygen, 0, 0, [], 0, none, 0, 0⟩, .nil, fun j => (y (Fin.ofNat 64 j.val)).val⟩
def isR {Q R : Type} : Q ⊕ R → Nat | .inl _ => 0 | .inr _ => 1
noncomputable def ext {σ Q A R B : Type} [DecidableEq R] (u : List B) (st : Step σ Q A) : Step (σ × Table R B) (Q ⊕ R) (A ⊕ B)
  | s, .inl q => (st s.1 q).map fun r => (.inl r.1, (r.2, s.2))
  | s, .inr p => (lazy u s.2 p).map fun r => (.inr r.1, (s.1, r.2))

def Fixed (s : World) (n : Nat) : Prop :=
  ∃ P ∈ s.procs, ∃ ns cs, P.run = some (n, ns) ∧ P.hd.kind = .keygen ∧ P.cs = some cs ∧ 23 ≤ cs.length
def label (lb : Lb) (n : Nat) (y : Y) : Lb := if lb n = none then upd lb n (some y) else lb
noncomputable def ctrlB (U : Setup) (cap : Caps) (E : Env) (s : World × Lb) : Cmd ⊕ Nat × Y → Prog VQ VA (Ans × (World × Lb))
  | .inl q => (ctrl U cap E false s.1 q).map fun r => (r.1, (r.2, s.2))
  | .inr e => if Fixed s.1 e.1 then Prog.fail else .ret (.out .quiet, (s.1, label s.2 e.1 e.2))
noncomputable def ctrlL (U : Setup) (cap : Caps) (E : Env) (s : (World × Lb) × TieTab) :
    (Cmd ⊕ Nat × Y) ⊕ TK → Prog VQ VA ((Ans ⊕ VB) × ((World × Lb) × TieTab))
  | .inl q => (ctrlB U cap E s.1 q).map fun r => (.inl r.1, (r.2, s.2))
  | .inr c => .coin (lazy (univ VB) s.2 c) fun r => .ret (.inr r.1, (s.1, r.2))
noncomputable def sdAt (U : Setup) (P : Proc) (cs : List Common) : List FP := (valV (U.par P.hd).S (cs.getD 23 .nil).ents (12, 0)).p
def Tied (U : Setup) (s : World) (lb : Lb) (tab : TieTab) : Prop :=
  ∀ P ∈ s.procs, ∀ n ns cs, P.run = some (n, ns) → P.hd.kind = .keygen → P.cs = some cs → 24 ≤ cs.length →
    ∃ y V, lb n = some y ∧ look tab (enc y, sdAt U P cs) = some V ∧ (cs.getD 23 .nil).word = .tie (VB.rows V)
abbrev AdvL := Env → Prog ((Cmd ⊕ Nat × Y) ⊕ TK) (Ans ⊕ VB) Unit
noncomputable def failL (U : Setup) (cap : Caps) (A : AdvL) (S : Sys EngQ RunOut) : Rat :=
  envLaw.E fun E => ((((A E).via (ctrlL U cap E) (({}, fun _ => none), [])).via (vault E) .init).out (low S cap.run)).Pr fun r =>
    decide (Tied U r.1.2.1.1 r.1.2.1.2 r.1.2.2 ∧ ¬ Consistent U E r.1.2.1.1 r.2)
def StmtL : Prop := ∀ (U : Setup) (cap : Caps) (A : AdvL) (q : Nat), (∀ E, Prog.Budget isR (A E) q) →
  failL U cap A eng ≤ cap.run * (1 / 2 ^ 249) + cap.kg * (1 / 2 ^ 147 + q / 2 ^ 407)

def Rows (tb : Table TP Big) (tab : TieTab) : Prop := ∀ y sd, (∀ l, l < 49 → (look tb (y, sd, l)).isSome) →
  ∃ V, look tab (enc y, sd) = some V ∧ ∀ (l : Fin 49) z, look tb (y, sd, l.val) = some z → ∀ n : Fin 2048, (V l n).val = z.byte n
def StmtRows : Prop := ∀ (Q A α : Type) (T : Prog (Q ⊕ TP) (A ⊕ Big) α) (n : Nat), Prog.Budget isR T n →
  ∃ T' : Prog (Q ⊕ TK) (A ⊕ VB) α, Prog.Budget isR T' n ∧ ∀ (σ : Type) (st : Step σ Q A) (s : σ) (f : α × σ × Table TP Big → Rat)
    (g : α × σ × TieTab → Rat), (∀ a t tb tb', (∀ p z, look tb p = some z → look tb' p = some z) → f (a, t, tb) ≤ f (a, t, tb')) →
    (∀ a t tb tab, Rows tb tab → f (a, t, tb) ≤ g (a, t, tab)) → (∀ r, 0 ≤ f r) →
    (T.run (ext (univ Big) st) (s, [])).E f ≤ (T'.run (ext (univ VB) st) (s, [])).E g

variable {K : Kem1}
def Sync (x : SB K) (tb : Table TP Big) : Prop := ∀ p : TP, look x.1.ro (.pub (.tie p.1 p.2.1 p.2.2)) = look tb p
def Lift {α : Type} (T : M K α) (n : Nat) : Prop :=
  ∃ T' : SB K → Prog (SQ K ⊕ TP) (SA K ⊕ Big) (α × SB K), (∀ x, Prog.Budget isR (T' x) n) ∧
    ∀ (σ : Type) (st : Step σ (SQ K) (SA K)) (x : SB K) (s : σ) (tb : Table TP Big) (f : (α × SB K) × σ → Rat)
      (g : (α × SB K) × σ × Table TP Big → Rat), Sync x tb → (∀ a y t tb', Sync y tb' → f ((a, y), t) ≤ g ((a, y), t, tb')) →
      (∀ r, 0 ≤ g r) → ((T x).run st s).E f ≤ ((T' x).run (ext (univ Big) st) (s, tb)).E g
def StmtLift (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool) (σ : Sh K)
  (q : RCmd K), Lift (sctrl cd U cap E np nk cm named σ q) (q.isRo + 49 * q.isMsg)

end E2E.SKC
