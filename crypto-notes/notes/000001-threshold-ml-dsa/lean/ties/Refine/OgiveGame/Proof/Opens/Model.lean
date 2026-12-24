import Refine.OgiveGame.Proof.Holds
/-! # Open and Take in the model, on a table -/
noncomputable section
namespace Refine.Ogive.Play.Opens
open Classical Finset Function Common
open Common.Hop
open _root_.Ogive (Setting Point Keyed Ora Hash Key Salt Code H F below sdOf padsOf orElse up takeBlock)
variable {f : Shape} {Γ : Setting} {X Z α σ : Type} (g : (z : Ora f Γ) → z.Ans)

theorem eval_H (x : Point f Γ) : eval (α := no_index x.Ans) g (H x) = g (.inr (.inl x)) := rfl
theorem eval_F (x : Keyed Γ) : eval (α := no_index x.Ans) g (F x) = g (.inr (.inr x)) := rfl
theorem eval_up (p : Code f Γ α) : eval g (up p).run = some (eval g p) := eval_optionLift g p
theorem eval_orElse (s : σ) (p : _root_.Ogive.Step f Γ (α × σ)) :
    eval g (orElse s p) = (eval g p.run).elim (none, s) fun r => (some r.1, r.2) := eval_map ..
theorem eval_need (o : Option α) : eval g (_root_.Ogive.need o : _root_.Ogive.Step f Γ α).run = o := rfl
theorem eval_test (p : Prop) : eval g (Ogive.test p : _root_.Ogive.Step f Γ Unit).run = if p then some () else none := rfl
theorem eval_ite (c : Prop) (p q : Code f Γ α) : eval g (if c then p else q) = if c then eval g p else eval g q := by split <;> rfl
/-- n steps in turn pass exactly if each passes. -/
theorem eval_each_some {n : ℕ} (p : Fin n → _root_.Ogive.Step f Γ α) (v : Fin n → α) :
    eval g (each n p).run = some v ↔ ∀ i, eval g (p i).run = some (v i) := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => congrArg some (funext fun i => i.elim0)⟩
  | succ n ih =>
    simp only [each, eval_optionBind, eval_optionPure, Option.bind_eq_some_iff, Option.some.injEq, Fin.forall_fin_succ]
    refine ⟨fun ⟨a, ha, w, hw, e⟩ => e ▸ ⟨ha, (ih _ w).1 hw⟩, fun ⟨a, b⟩ => ⟨_, a, _, (ih _ _).2 b, Fin.cons_self_tail v⟩⟩

variable (i : Γ.Party) (k : _root_.Ogive.Keeper f Γ X Z) (pid : Hash) (a c : ℕ) {P : _root_.Ogive.Pool f Γ X}
/-- The gate that l gives under the key with m, for partners. -/
def gateAt (p l : Fin f.places) (x y : Γ.Party) (ct : Hash) : Salt := if f.Partners p l then g (.inr (.inr (.gate x y ct))) else 0
theorem eval_open (hP : k.pools pid = some P) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) :
    eval g (Ogive.open i k pid a c cm sum) =
      let sd := eval g (sdOf (f := f) i pid a c); let ct : Hash := g (.inr (.inl (.content pid P.S a c cm sum)))
      if k.blocks (pid, a) = some (.committed c) ∧ sum = below c sum ∧ cm P.p = (g (.inr (.inl (.commit pid a c i sd)))).1 then
        (some (sd + ∑ l, gateAt g P.p l (P.S l) i ct, fun l => gateAt g P.p l i (P.S l) ct), k.setBlock (pid, a) (some (.opened c cm sum ct)))
      else (none, k.setBlock (pid, a) none) := by
  unfold Ogive.open
  simp only [eval_orElse, eval_optionBind, eval_need, hP, Option.bind_some, eval_up, eval_test, eval_H, eval_each, eval_ite, eval_F, eval_pure,
    eval_optionPure]
  split <;> rfl
/-- The test of Take at the place l, and its pads. -/
def padAt (S : Ogive.Seats f Γ) (cm : Fin f.places → Hash) (sd : Fin f.places → Salt) (l : Fin f.places) :
    Option (Fin 64 → Γ.ρ.Half) :=
  let x := g (.inr (.inl (.commit pid a c (S l) (sd l)))); if x.1 = cm l then padsOf c x.2 else none
theorem eval_take (hP : k.pools pid = some P) {cm sum ct} (hb : k.blocks (pid, a) = some (.opened c cm sum ct)) (sd : Fin f.places → Salt) :
    eval g (takeBlock k pid a c sd) = if ∀ l, (padAt g pid a c P.S cm sd l).isSome then
      (some (), (k.setBlock (pid, a) none).release (((List.finRange 64).filter (·.val < c)).map fun t : Fin 64 =>
        ⟨pid, a + t, P.toss, Γ.ρ.opened (sum t - f.add fun l => (padAt g pid a c P.S cm sd l).getD 0 t), ct⟩))
      else (none, k.setBlock (pid, a) none) := by
  have step (l) : eval g (do
      let x ← up (H (.commit pid a c (P.S l) (sd l))); Ogive.test (x.1 = cm l); _root_.Ogive.need (padsOf c x.2) :
        _root_.Ogive.Step f Γ _).run = padAt g pid a c P.S cm sd l := by
    simp only [eval_optionBind, eval_up, eval_H, Option.bind_some, eval_test, eval_need, padAt]
    split <;> rfl
  unfold takeBlock
  simp only [eval_orElse, eval_optionBind, eval_need, hP, Option.bind_some, hb, eval_test, if_true, eval_optionPure]
  split
  · rename_i h
    rw [(eval_each_some g _ fun l => (padAt g pid a c P.S cm sd l).getD 0).2 fun l => by
      rw [step]; obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (h l); rw [e]; rfl]
    rfl
  · rename_i h
    generalize e : Hop.eval g (OptionT.run (each f.places _)) = o
    cases o with
    | none => rfl
    | some v => exact absurd (fun l => by rw [← step, (eval_each_some g _ v).1 e l]; rfl) h
end Refine.Ogive.Play.Opens
