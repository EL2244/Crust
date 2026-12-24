import Sylvanite.Proof.Math.Quantum.ChainOnline
import Sylvanite.Proof.Math.Quantum.ExtFine
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Nizk.Adapter
import Sylvanite.Spec.Math.Quantum.ChainExt
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Quantum.ChainExt
/-!
Cost and termination lemmas for the online extractor as a quantum program (`algX`, `xstep`), and the bounds
`Iop.toSys_fine` and `Iop.toSys_qext` on online extraction.
-/
open ENNReal Kronecker
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum
open Sylvanite.Comp hiding pure

section Alg
variable {Q Q₂ Y β τ α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₂]
  [∀ q, Nonempty (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂}

theorem ends_algX {c : GameX R M β α} {E : α → Prop} (h : c.Ends E) (L) :
    (algX (R₂ := R₂) (D₂ := D₂) (RY := RY) c L).Ends fun o => ∀ a, o = some a → E a.1 := by
  induction h generalizing L with
  | pure a ha => exact .pure _ (by rintro _ ⟨⟩; exact ha)
  | sample p k _ ih => exact .sample _ _ fun b => ih b L
  | query x k _ ih =>
    rw [algX_query]
    refine Ends.bind' _ fun o => ?_
    cases o
    · exact .pure _ (by simp)
    · exact ih ..

theorem cost_algX (c : GameX R M β α) (L) (w : Y → ℕ) :
    (algX (R₂ := R₂) (D₂ := D₂) (RY := RY) c L).Cost (weight 1 w) 0 := by
  have hc : ∀ (x : CX R M β) L, (compile (R₂ := R₂) (D₂ := D₂) (RY := RY) (.inl x) L).run.Cost
      (weight 1 w) 0 := by
    have p : ∀ {γ : Type} [Fintype γ] (K : γ → Lin (M.withDb R D₂).W) h,
        (perform (R₂ := R₂) (RY := RY) K h).Cost (weight 1 w) 0 := fun K h =>
      .query' (n := 0) (fun _ => .pure _ _) le_rfl
    rintro (((I | q) | (q | ⟨q, r⟩)) | e) L
    · simp only [compile, CProg.run, subst_map, cop, subst_ask]; exact (p _ _).map _
    · simp only [compile, CProg.run, subst_map, Mixed.compile, Mixed.ofQuery, implies_true, if_true,
        subst_bind, cop, subst_ask]
      exact Cost.map (Cost.bind (n := 0) (m := 0) (p _ _) fun _ =>
        Cost.bind (n := 0) (m := 0) (p _ _) fun _ => p _ _) _
    · simp only [compile, AP.compile, CProg.run]
      split
      · exact .pure _ _
      · rw [subst_map]
        refine Cost.map ?_ _
        split
        · simp only [cop, subst_ask]; exact p _ _
        · rw [subst_map]; exact (Cost.coin _ _).map _
    · exact .pure _ _
    · simp only [compile, CProg.run, subst_map, cop, subst_ask]; exact ((p _ _).map _).map _
  induction c generalizing L with
  | pure a => exact .pure _ _
  | sample p k ih => exact .sample _ _ _ fun b => ih b L
  | query x k ih =>
    rw [algX_query]
    refine Cost.bind (n := 0) (m := 0) (hc x L) fun o => ?_
    cases o
    · exact .pure _ _
    · exact ih ..

end Alg

variable {St Ctx Tab Wit Mask Coins Msg Part Leaf X D Lk Q₂ Y α σ : Type} {R₂ : Q₂ → Type}
  {RY : Y → Type} [Fintype X] [Nonempty X] [Fintype D] [Inhabited D] [DecidableEq D]
  [Fintype Lk] [DecidableEq Lk] [Inhabited Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  {M : Reg (Q St Msg Leaf D ⊕ Q₂)}

section One
variable {P : Iop St Tab Coins Msg Part Leaf X} {Rel : St → Tab → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}
  (r : Rbr P Rel ε a) (K : Rules St Tab Leaf D) (wit : St → Tab → Wit)

variable [DecidableEq (Q St Msg Leaf D)] {H : ∀ q, R₂ q} {k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)}
  {hash : ∀ q, Comp (Q₂ ⊕ Y) (SumR R₂ RY) (R₂ q)} {g : ∀ y, σ → PMF (SumR R₂ RY y × σ)}

omit [DecidableEq (Q St Msg Leaf D)] in
theorem cost_xstep (o : Op (SumR (Ans St Msg Leaf D X) R₂) M) (t w) :
    (xstep (Lk := Lk) (RY := RY) r K wit (.inl o) t).Cost (weight 1 w)
      (weight 1 (fun _ : Empty => 0) (Sum.inl o : _ ⊕ Empty)) := by
  have p : ∀ {γ : Type} [Fintype γ] (K : γ → Lin _) h,
      (perform (R₂ := R₂) (RY := SumR R₂ RY) (M := (linkReg Lk M.left).withDb
        (AL St Msg Leaf D X Lk) M.D.toRight) K h).Cost (weight 1 w) 0 := fun K h =>
    .query' (n := 0) (fun _ => .pure _ _) le_rfl
  cases o with
  | act I => exact (Cost.ask _).map _
  | query q =>
    refine Cost.map ?_ _
    simp only [CProg.run, Mixed.compile, Mixed.ofQuery, implies_true, if_true, subst_bind, cop,
      subst_ask]
    refine Cost.bind (n := 1) (m := 0) (Cost.bind' (n := 0) (m := 1) (p _ _) (fun _ => ?_) le_rfl)
      fun _ => Cost.bind (n := 0) (m := 0)
        (Cost.bind (n := 0) (m := 0) (p _ _) fun _ => Cost.bind (n := 0) (m := 0) (p _ _) fun _ => p _ _)
        fun _ => Cost.bind (n := 0) (m := 0) (p _ _) fun _ =>
          Cost.bind (n := 0) (m := 0) (p _ _) fun _ => p _ _
    split <;> simp only [subst_bind, subst_ask]
    · exact (Cost.bind (n := 0) (m := 0) (p _ _) fun _ => p _ _).mono zero_le_one
    · exact Cost.bind (n := 1) (m := 0) (Cost.ask _) fun _ => p _ _

omit [DecidableEq (Q St Msg Leaf D)] in
theorem ends_xstep (v t) :
    (xstep (M := M) (R₂ := R₂) (Lk := Lk) (RY := RY) r K wit (.inr (.inr (.inl v))) t).Ends
    fun o => ∀ w, o.1 = some w → ∃ W, K.test v.1 W ∧ w = wit v.1 W := by
  have : (verX (M := linkReg Lk M.left) r K v).Ends fun o => ∀ W, o.2 = some W → K.test v.1 W := by
    refine Ends.bind' _ fun o => ?_
    split
    · refine Ends.bind' _ fun W => .pure _ fun W' e => ?_
      dsimp only at e
      split_ifs at e with h
      cases e; exact h
    · exact .pure _ (by simp)
  refine (ends_algX this t.1).bind fun o ho => .pure _ fun w e => ?_
  rcases o with _ | o
  · cases e
  · obtain ⟨W, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨W, ho _ rfl W e', rfl⟩

end One

section Sys
variable {ε : ℕ → ℝ≥0∞} {a : ℕ} [DecidableEq (QL St Msg Leaf D D)] [Fintype Coins] [Nonempty Coins] {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X}
  {Rel : St × Ctx → Tab → Prop} {tab : St → Ctx → Wit → Mask → Tab}

theorem Iop.toSys_fine {l g εm} (r : Rbr P Rel ε a) (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) (pn pl)
    {wit : St → Ctx → Tab → Wit} {test : St → Ctx → Wit → Bool}
    (hw : ∀ st ctx W, Rel (st, ctx) W → test st ctx (wit st ctx W)) :
    (r.qext (D := D) tab pn pl wit test R₂ Y RY).Fine hot (2 * P.n + 1)
      (dlAt D D εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3))
      (cmOf D (2 * P.n + l * (P.logN + 1) + 3)) := by
  intro ctx M α σ A N T n hN hT hn k s L E
  classical
  let _ : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  have _ : ∀ q, Nonempty (SumR (Ans St Msg Leaf D X) R₂ q) := fun q => by
    cases q <;> infer_instance
  have key := online_two (Lk := D) (r.comap fun s => (s, ctx s))
    ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩ (fun st => wit st (ctx st))
    hp hε hq (fun st W h => hw _ _ _ h) A
    (hT.mono_weight fun x => by rcases x with (_ | _) | (_ | _) | _ | _ <;> exact le_rfl)
    (hn.mono_weight fun x => by rcases x with (_ | _) | (_ | _) | _ | _ <;> exact le_rfl)
    (hN.mono_weight fun x => by rcases x with (_ | _) | (_ | _) | _ | _ <;> exact le_rfl)
    k (ProofSys.serve₂ k) (fun _ _ => rfl) (fun _ _ => rfl) s L
    (v := fun a => if E a then 1 else 0) fun a => by split_ifs <;> simp
  have e₁ : (P.toSys D tab).serveV ctx k = serveTwo (ver (P.comap fun s => (s, ctx s))) k := by
    funext x s; rcases x with _ | _ | _ <;> rfl
  have e₂ : (fun x t => ((P.toSys D tab).verdict x).sim
      ((r.qext (D := D) tab pn pl wit test R₂ Y RY).step ctx (M := M)) t) = fun x t =>
      (fun o => (toVerdict x o.1, o.2)) <$>
        (r.qext (D := D) tab pn pl wit test R₂ Y RY).step ctx (M := M) x t := by
    funext x t
    rcases x with _ | _ | _ | _ <;> simp only [ProofSys.verdict, sim_ask, sim_map]
    all_goals first | rfl | exact (bind_pure' _).symm
  rw [pr_eq_ex, pr_eq_ex, sim_subst, e₁, e₂]
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · congr
  · congr 3
    refine congrArg (Ex _) (funext fun o => ?_)
    by_cases h : o.1.1.2.2 <;> simp [h, Rbr.qext]

theorem Iop.toSys_qext {l g εm} (r : Rbr P Rel ε a) (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) (pn pl)
    {wit : St → Ctx → Tab → Wit} {RelW : St → Ctx → Wit → Prop} {test : St → Ctx → Wit → Bool}
    (ht : ∀ st ctx w, test st ctx w → RelW st ctx w)
    (hw : ∀ st ctx W, Rel (st, ctx) W → test st ctx (wit st ctx W)) :
    (r.qext (D := D) tab pn pl wit test R₂ Y RY).Sound RelW
      (dlOf D D εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3))
      (cmOf D (2 * P.n + l * (P.logN + 1) + 3)) where
  wit ctx M v t := (ends_xstep (RY := RY) (r.comap fun s => (s, ctx s))
    ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩ (fun st => wit st (ctx st)) v t).mono fun o h w e => by
    obtain ⟨W, h, rfl⟩ := h w e
    exact ht _ _ _ h
  hash _ _ _ _ := rfl
  pass _ _ _ _ := rfl
  op ctx _ o t w := cost_xstep (r.comap fun s => (s, ctx s))
    ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩ (fun st => wit st (ctx st)) o t w
  own _ _ _ _ w := (cost_algX _ _ w).map _
  ver _ _ _ _ w := (cost_algX _ _ w).map _
  bound ctx M α σ A T n hT hn k s L E :=
    Iop.toSys_fine r hp hε hq pn pl hw ctx M A _ T n
      (((hT.smul 4).add (hn.smul (2 * P.n + 1))).mono_weight fun x => by
        rcases x with (_ | _) | (q | _) | _ | _ <;>
          simp [weight, ProofSys.wHot, ProofSys.wH, ProofSys.wVer]
        exact (hot_le q).trans (by omega)) hT hn k s L E

end Sys
end Sylvanite.Nizk
