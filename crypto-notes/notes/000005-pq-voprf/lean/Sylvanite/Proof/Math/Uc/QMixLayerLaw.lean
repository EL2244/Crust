import Sylvanite.Proof.Math.Uc.QMixLayerDefs
import Sylvanite.Proof.Math.Uc.QMixHop
import Sylvanite.Proof.Math.Quantum.Keyed
/-! The two oracles of the engine are random functions. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp Final Privacy
variable {Q Q₁ Q₂ P α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RP : P → Type}

/-- A `Local` placed beside a further oracle that is passed on. -/
def Local.beside (S : Local R R₁ R₂) (RP : P → Type) : Local (SumR R RP) (SumR R₁ RP) R₂ where
  Φ H T := joinH (S.Φ (fun q => H (.inl q)) T) fun p => H (.inr p)
  link
    | .inl q => (S.link q).subst fun
      | .inl x => ask (Q := (Q₁ ⊕ P) ⊕ Q₂) (R := SumR (SumR R₁ RP) R₂) (.inl (.inl x))
      | .inr y => ask (Q := (Q₁ ⊕ P) ⊕ Q₂) (R := SumR (SumR R₁ RP) R₂) (.inr y)
    | .inr p => ask (Q := (Q₁ ⊕ P) ⊕ Q₂) (R := SumR (SumR R₁ RP) R₂) (.inl (.inr p))
  link_eval H T
    | .inl q => (eval_subst_of (joinH (fun q => H (.inl q)) T) _ _ (by rintro (x | y) <;> rfl) _).trans
        (S.link_eval _ _ q)
    | .inr _ => rfl
  link_cost
    | .inl q => Cost.subst (by rintro (x | y) <;> exact Cost.ask _) (S.link_cost q)
    | .inr _ => Cost.ask _
  src := Sum.elim (fun q => (S.src q).map .inl) fun p => some (.inr p)
  side := Sum.elim S.side fun _ => ∅
  dep
    | .inl q, _, _, _, _, h, h' => S.dep q _ _ _ _ (fun x e => h _ (by simp [e])) h'
    | .inr _, _, _, _, _, h, _ => h _ rfl

variable [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] [∀ q, Fintype (R₂ q)]
  [∀ q, Nonempty (R₂ q)] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
attribute [local instance] sumFin sumNe

omit [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] [∀ q, Fintype (R₂ q)]
  [∀ q, Nonempty (R₂ q)] in
theorem joinH_eta' (G : ∀ x, SumR R₁ R₂ x) : joinH (fun x => G (.inl x)) (fun x => G (.inr x)) = G := by
  funext x; cases x <;> rfl

theorem out_sum (c : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) α) : Sylvanite.out (unif (SumR R₁ R₂)) c [] =
    (c.run (prodH (ro (unif R₁)) (ro (unif R₂))) ([], [])).map Prod.fst := by
  have := congrArg (PMF.map Prod.fst) (run_ro_split (unif (SumR R₁ R₂)) c [])
  rw [PMF.map_comp] at this
  exact this

theorem mean_prod (c : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun T => Ex (Sylvanite.out (unif R₁) (c.subst (Local.fixR' T)) []) g)
      (Ex ((c.run (prodH (ro (unif R₁)) (ro (unif R₂))) ([], [])).map Prod.fst) g) := by
  have e : (c.run (prodH (ro (unif R₁)) (ro (unif R₂))) ([], [])).map Prod.fst =
      Sylvanite.out (unif R₂) (Prod.fst <$> c.sim (keepR (ro (unif R₁))) []) [] := by
    rw [Sylvanite.out, run_map, run_keepR, PMF.map_comp, PMF.map_comp]; rfl
  rw [e]
  refine (mean_out _ hg []).congr fun T => congrArg (Ex · g) ?_
  rw [Log.overlay_nil, eval_map, eval_sim, Sylvanite.out, run_subst]
  congr 2; funext q L
  rcases q with q | q <;> simp [keepR, Local.fixR', PMF.pure_map]

theorem mean_right (c : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun T => Ex (Sylvanite.out (unif R₁) (c.subst (Local.fixR' T)) []) g)
      (Ex (Sylvanite.out (unif (SumR R₁ R₂)) c []) g) := out_sum c ▸ mean_prod c hg

theorem Local.Law.beside {S : Local R R₁ R₂} (h : S.Law) : (S.beside RP).Law := fun α c => by
  let ι : (y : (Q₁ ⊕ P) ⊕ Q₂) → Σ x, SumR (SumR R₁ R₂) RP x ≃ SumR (SumR R₁ RP) R₂ y := fun
    | .inl (.inl q) => ⟨.inl (.inl q), .refl _⟩
    | .inl (.inr p) => ⟨.inr p, .refl _⟩
    | .inr q => ⟨.inl (.inr q), .refl _⟩
  have hι : Function.Injective fun y => (ι y).1 := by
    rintro ((a | a) | a) ((b | b) | b) ⟨⟩ <;> rfl
  rw [← out_sum, out_reindex hι fun y => (ι y).2]
  refine pmf_ext_ex fun g hg => (mean_right _ hg).unique ((mean_right c hg).congr fun ω => congrArg (Ex · g) ?_)
  rw [← h, ← out_sum]
  refine out_congr_eval fun G => ?_
  rw [Log.overlay_nil, Local.eval_fixR', ← joinH_eta' G, eval_subst_of _ _ _ (S.link_eval _ _), Local.eval_fixR',
    eval_subst_of (H := joinH (joinH (fun q => G (.inl q)) ω) fun q => G (.inr q)) _ _
      (by rintro ((a | a) | a) <;> simp [ι, joinH]),
    eval_subst_of _ _ _ ((S.beside RP).link_eval _ _)]
  rfl

end Sylvanite.Quantum

namespace Sylvanite.Final.Uc.QF
open Quantum Bridge Foreign Wrap Nizk
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (β : Bridge Bytes Block (C.seeding (Nz C c k)).Q (C.seeding (Nz C c k)).R)
attribute [local instance] sumFin sumNe

/-- The strings of keyed hashes. -/
def keyedBridge : Bridge Bytes Block {q : KH C c k // QPrf.keyed q} fun q => KR C c k q.1 where
  I q := β.I (.inl (.inl q.1))
  Rest q := β.Rest (.inl (.inl q.1))
  enc x := β.enc ⟨_, x.2⟩
  enc_inj := by rintro ⟨⟨q, _⟩, i⟩ ⟨⟨q', _⟩, i'⟩ e; cases β.enc_inj e; rfl
  split q := β.split _

theorem keyed_dec (b : Bytes) : ((keyedBridge β).dec b).map (fun x => ⟨x.1.1, x.2⟩) = keyedOf β b := by
  cases e : (keyedBridge β).dec b with
  | some x =>
    obtain rfl := (keyedBridge β).dec_eq_some e
    simp only [keyedOf, keyedBridge, β.dec_enc, x.1.2, if_true]; rfl
  | none =>
    unfold keyedOf
    split
    · rename_i q i h
      split_ifs with hq
      · have := (keyedBridge β).dec_enc ⟨⟨q, hq⟩, i⟩
        rw [show (keyedBridge β).enc _ = b from β.dec_eq_some h, e] at this
        cases this
      · rfl
    · rfl

theorem joint_law [DecidableEq (C.seeding (Nz C c k)).Q] : (joint β).Law := fun α p => by
  let _ : DecidableEq {q : KH C c k // QPrf.keyed q} := Classical.decEq _
  let β' := keyedBridge β
  let ι : (y : ({q : KH C c k // QPrf.keyed q} ⊕ Q₂' C c k) ⊕ ({q : KH C c k // QPrf.keyed q} ⊕ Bytes)) →
      Σ x, SumR (RZZ C c k) β.SideR x ≃ SumR (SumR (fun q => KR C c k q.1) (R₂' C c k)) β'.SideR y := fun
    | .inl (.inl q) => ⟨.inl (.inl (.inl q.1)), .refl _⟩
    | .inl (.inr q) => ⟨.inl (outer C c k q).1, (outer C c k q).2⟩
    | .inr (.inl q) => ⟨.inr (.inl (.inl (.inl q.1))), .refl _⟩
    | .inr (.inr b) => ⟨.inr (.inr b), .refl _⟩
  have hι : Function.Injective fun y => (ι y).1 := by
    have o : ∀ q, (outer C c k (.inl q)).1 = if QPrf.keyed q then .inr q else .inl (.inl q) := fun q => by
      simp only [outer]; split <;> rfl
    rintro ((⟨a, ha⟩ | a | a) | ⟨a, ha⟩ | a) ((⟨b, hb⟩ | b | b) | ⟨b, hb⟩ | b) e <;>
      simp only [ι, o] at e <;> (try split_ifs at e) <;> first | (cases e; first | rfl | contradiction) | simp_all [outer]
  rw [← (β'.toLocal_law.beside (RP := R₂' C c k)) α p, ← out_sum, ← out_sum, out_reindex hι fun y => (ι y).2]
  refine out_congr_eval fun G => ?_
  rw [Log.overlay_nil, ← joinH_eta' G, eval_subst_of _ _ _ ((joint β).link_eval _ _),
    eval_subst_of (H := joinH (fun y => (ι (.inl y)).2 (G _)) fun y => (ι (.inr y)).2 (G _)) _ _
      (by rw [joinH_eta']; rintro (a | a) <;> simp [joinH, PMF.pure_map]),
    eval_subst_of _ _ _ ((β'.toLocal.beside _).link_eval _ _)]
  congr 1; funext x
  rcases x with b | q
  · simp only [joint, Local.beside, joinH, toLocal, ← keyed_dec]
    cases β'.dec b <;> rfl
  · rfl

end Sylvanite.Final.Uc.QF
