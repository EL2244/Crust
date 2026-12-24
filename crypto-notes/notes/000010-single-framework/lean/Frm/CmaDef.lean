import Frm.Game
namespace Frm.Ev
open Skel Skel.Prog Comp Classical
variable {Pt Pb In HX HY Out : Type}

abbrev TQ (Pt In HX : Type) := SH Pt In HX ⊕ FA Pt In HX
abbrev TA (Pt Pb In Out HY : Type) := SB Pb HY ⊕ FC Pt Pb In Out HY
/-- One call of T, with the approvals and the parties that have the key. -/
noncomputable def toImpl (p : Pb) (t : List (Appr Pt In) × List Pt) :
    TQ Pt In HX → Prog (HX ⊕ In) (HY ⊕ Out) (TA Pt Pb In Out HY × (List (Appr Pt In) × List Pt))
  | .inl (.hash x) => (inL (call x)).map fun y => (.inl (.y y), t)
  | .inl (.approve a) => .ret (.inl .unit, (a :: t.1, t.2))
  | .inl (.key i) => .ret (.inl (.key (if i ∈ t.2 then some p else none)), t)
  | .inr (.hash x) => (inL (call x)).map fun y => (.inr (.y y), t)
  | .inr .appr => .ret (.inr (.appr t.1), t)
  | .inr .pub => .ret (.inr (.pub p), t)
  | .inr (.give i) => .ret (.inr .unit, (t.1, i :: t.2))
  | .inr (.eval m) => (inR (call m)).map fun o => (.inr (.out o), t)
/-- **The EUF-CMA adversary**: it runs T once and passes calls of H and of the algorithm on. -/
noncomputable def toCma (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) (Pt × In × Out)) (p : Pb) :
    Prog (HX ⊕ In) (HY ⊕ Out) (In × Out) := (T.via (toImpl p) ([], [])).map fun r => r.1.2

variable (P : Pol Pt) (once : Bool)
def tHash : TQ Pt In HX → Nat | .inl (.hash _) => 1 | .inr (.hash _) => 1 | _ => 0
def tEval : TQ Pt In HX → Nat | .inr (.eval _) => 1 | _ => 0
/-- The adversary calls H and the signer no more often than T calls H and the algorithm. -/
theorem toCma_budget {T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) (Pt × In × Out)} {qH qS : Nat} (h1 : Budget tHash T qH)
    (h2 : Budget tEval T qS) (p : Pb) : Budget (Sum.elim (fun _ => 1) fun _ => 0) (toCma T p) qH ∧
      Budget (Sum.elim (fun _ => 0) fun _ => 1) (toCma T p) qS := by
  have a : ∀ (c : HX ⊕ In → Nat) (x : HX), Budget c (inL (call x) : Prog (HX ⊕ In) (HY ⊕ Out) HY) (c (.inl x)) :=
    fun c x => budget_inL (budget_call (fun q => c (.inl q)) x)
  have b : ∀ (c : HX ⊕ In → Nat) (m : In), Budget c (inR (call m) : Prog (HX ⊕ In) (HY ⊕ Out) Out) (c (.inr m)) :=
    fun c m => budget_inR (budget_call (fun q => c (.inr q)) m)
  refine ⟨budget_map (Prog.Budget.via (fun t q => ?_) h1 _) _, budget_map (Prog.Budget.via (fun t q => ?_) h2 _) _⟩ <;>
    rcases q with (x | a | i) | (x | _ | _ | i | m) <;>
    first | exact budget_map (a _ _) _ | exact budget_map (b _ _) _ | exact True.intro

/-- Reusable slots: an accepted message has one honest approval (TS-UF-0). -/
theorem signed_free {l : List (Appr Pt In)} {m} (h : P.Signed false l m) : ∃ i o, P.cor i = false ∧ (i, m, o) ∈ l := by
  obtain ⟨W, _, i, _, c, a⟩ := h
  exact a.elim (fun a => ⟨i, _, c, a⟩) fun a => ⟨i, _, c, a⟩
theorem not_signed (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (m : In) : ¬ P.Signed once [] m := by
  rintro ⟨W, o, g⟩
  cases once
  · obtain ⟨i, _, _, a⟩ := g; rcases a with a | a <;> cases a
  · obtain ⟨i, a, b⟩ := hP W o; rcases g i a b with a | a <;> cases a

end Frm.Ev
