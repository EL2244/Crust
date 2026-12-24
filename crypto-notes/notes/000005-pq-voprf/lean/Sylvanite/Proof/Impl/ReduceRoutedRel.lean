import Sylvanite.Proof.Impl.ReduceRouted
import Sylvanite.Proof.Math.Cost.LayerKit
/-! A routed step against a program whose value is related to that of the code. -/
open ENNReal Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Model _root_.Sylvanite.Comp Privacy Impl
variable {G' α β : Type} {RG' : G' → Type} {H : Bytes → Block}

theorem out_lift {p : Comp Bytes (fun _ => Block) α} {p' : Comp Bytes (fun _ => Block) β}
    {Ψ : α → β → Prop} (h : ∀ F, ∃ a b, p.eval F = PMF.pure a ∧ p'.eval F = PMF.pure b ∧ Ψ a b) :
    Lift Ψ 0 (out (unif _) p []) (out (unif _) p' []) := by
  let c : Comp Bytes (fun _ => Block) (α × β) := p >>= fun a => (a, ·) <$> p'
  have ec : ∀ F, ∃ a b, c.eval F = PMF.pure (a, b) ∧ p.eval F = PMF.pure a ∧ p'.eval F = PMF.pure b ∧
      Ψ a b := fun F => by
    obtain ⟨a, b, e, e', x⟩ := h F
    exact ⟨a, b, by simp [c, e, e', PMF.pure_map], e, e', x⟩
  have m : ∀ {γ} (f : α × β → γ), out (unif _) (f <$> c) [] = (out (unif _) c []).map f := fun f => by
    simp [out, PMF.map_comp, Function.comp_def]
  have e1 : out (unif _) p [] = (out (unif _) c []).map Prod.fst :=
    (ro_eq_of_eval _ fun F _ => by
      obtain ⟨a, b, e, e', -⟩ := ec F; rw [eval_map, e, e', PMF.pure_map]).trans (m _)
  have e2 : out (unif _) p' [] = (out (unif _) c []).map Prod.snd :=
    (ro_eq_of_eval _ fun F _ => by
      obtain ⟨a, b, e, -, e', -⟩ := ec F; rw [eval_map, e, e', PMF.pure_map]).trans (m _)
  rw [e1, e2]
  refine Lift.of_coupling _ _ _ ((ro_le_of_eval _ (c' := (.pure () : Comp Bytes (fun _ => Block) Unit))
    (E' := fun _ => False) fun F _ => ?_).trans (by simp [Pr_false]))
  obtain ⟨a, b, e, -, -, x⟩ := ec F
  rw [e, Pr_false]; exact (pr_eq_zero (by simpa using x)).le

variable {P : Program} (D : Below G' RG') {pub : Bytes → Bool} {d : ℕ}

theorem go_routed_rel (hr : P.Routes pub d) {n s op m ws m' w} (hm : toMsg m = some m')
    (hw : toVec (u64s ws) = some w) (hf : (P.code s op m' w).Fine Env.fuel)
    {p : Comp Bytes (fun _ => Block) β} {Ψ : β → P.σ × act.Act → Prop}
    (hp : ∀ F, ∃ o x, P.step (blend pub H F) s op m' w = .ok o ∧ p.eval F = PMF.pure x ∧ Ψ x o) :
    ∃ q : PMF (Option (P.σ × act.Act)), Lift (fun x o => ∃ y, o = some y ∧ Ψ x y) 0 (out (unif _) p []) q ∧
      Eqv (fix H ((layerEnv P D).go P (n + 1) s true (op, m) ws)) (coin q >>= next P D H n) := by
  let t : Comp Bytes (fun _ => Block) _ := ((P.code s op m' w).tree Env.fuel []).subst fun
    | .inl _ => .pure ()
    | .inr b => if pub b then .pure (H b) else Comp.ask b
  have et : ∀ F, t.eval F = PMF.pure (P.code s op m' w (blend pub H F)).val := fun F =>
    (eval_subst_of (untick (blend pub H F)) F _ (by
      rintro (_ | b)
      · rfl
      · by_cases hb : pub b <;> simp [untick, blend, hb]) _).trans (tree_eval hf.seq hf.total (hf.few _))
  refine ⟨_, out_lift fun F => ?_, go_of P D hm hw (run_routed D hr hf et)⟩
  obtain ⟨o, x, e, e', y⟩ := hp F
  exact ⟨x, _, e', et F, o, code_val e, y⟩

end Sylvanite.Cost
