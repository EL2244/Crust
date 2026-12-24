import Gyre.Party.Many.Proof.SeedDefs
/-! # The game with drawn secrets, with one uniform draw for each move -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Function Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply opened Clash)
open scoped ENNReal
variable {p : Setup} {α β : Type}

/-- The program has the law of `f` on a uniform draw. -/
def Gives (c : Prog Empty (fun _ => Unit) α) (f : Draw p → α) : Prop :=
  ∀ φ, mean (Env.closed.law c) φ = mean (unif (Seed × Draw p)) fun w => φ (f w.2)
theorem Gives.pure (a : α) : Gives (pure a) fun _ : Draw p => a := fun φ => by rw [Env.law_pure, mean_pure, mean_const]
theorem Gives.ite {c : Prop} {i i' : Decidable c} {a b} {f f' : Draw p → α} (h : Gives a f) (h' : Gives b f') :
    Gives (@ite _ c i a b) fun e => @ite _ c i' (f e) (f' e) := by
  by_cases k : c
  · simpa only [if_pos k] using h
  · simpa only [if_neg k] using h'
theorem Gives.elim (o : Option β) {a k} {f : Draw p → α} {f' : β → Draw p → α} (h : Gives a f) (h' : ∀ y, Gives (k y) (f' y)) :
    Gives (o.elim a k) fun e => o.elim (f e) (f' · e) := by cases o; exacts [h, h' _]
theorem Gives.signs (f : (Seed → Seed32) → α) : Gives (f <$> sample (unif (Seed → Seed32))) fun e : Draw p => f fun y => e (.sign y) := fun φ => by
  rw [Env.law_map, Env.law_sample, mean_map]
  exact ((mean_draw fun _ _ _ _ _ R _ => φ (f R)).trans (by simp only [mean_const])).symm
theorem Gives.joins (f : Seed → Seed → (Seed → Seed32) → α) :
    Gives (do let a ← sample (unif Seed); let b ← sample (unif Seed); let R ← sample (unif (Seed → Seed32)); Pure.pure (f a b R)) fun e : Draw p =>
      f (glue (e (.spare false)) (e (.spare true))) (glue (e (.nonce false)) (e (.nonce true))) fun y => e (.sign y) := fun φ => by
  simp only [Env.law_sample_seq, Env.law_pure, mean_bind, mean_pure]
  exact ((mean_draw fun a b _ _ _ R _ => φ (f a b R)).trans (by simp only [mean_const])).symm
theorem Gives.deals (x : Member) (w : Wallet p) (f : Wallet p → (Seed → Seed32) → α) :
    Gives (do
      let w ← match x.phase with
        | .hello _ => do Pure.pure { w with keys := ← sample (unif _), coins := ← sample (unif _), seed := ← sample (unif _) }
        | _ => Pure.pure w
      let R ← sample (unif (Seed → Seed32)); Pure.pure (f w R)) fun e : Draw p =>
      f (if Waits x then { w with keys := fun l => e (.key l), coins := fun l => e (.coin l), seed := e .session } else w) fun y => e (.sign y) := fun φ => by
  split
  · next t e =>
    simp only [if_pos (show Waits x from ⟨t, e⟩), LawfulMonad.bind_assoc, pure_bind, Env.law_sample_seq, Env.law_pure, mean_bind, mean_pure]
    exact ((mean_draw fun _ _ c d e R _ => φ (f { w with keys := c, coins := d, seed := e } R)).trans (by simp only [mean_const])).symm
  · next e =>
    simp only [if_neg (show ¬ Waits x from fun ⟨t, k⟩ => e t k), pure_bind, Env.law_sample_seq, Env.law_pure, mean_bind, mean_pure]
    exact ((mean_draw fun _ _ _ _ _ R _ => φ (f w R)).trans (by simp only [mean_const])).symm
variable (κ : Fixed) (K : ℕ) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool)
  (ids : Fin p.N → Seed) (v : Vault K)
/-- The host that draws once for each move. -/
def once := both (σ := Drawn.State p) (fun x u => .pure (reply κ ids g u x, u)) fun x u =>
  (unif (Seed × Draw p)).map fun w => apply κ K g H E Ends dec wide ids v x u w.2
theorem law_answer (x : Move p) (s : Drawn.State p) :
    Env.closed.law (Drawn.answer κ K ids g H E Ends dec wide v x s) = once κ K g H E Ends dec wide ids v x s := by
  have of {c} {f : Draw p → Except Abort Bytes × Drawn.State p} (h : Gives c f) :
      Env.closed.law c = (unif (Seed × Draw p)).map fun w => f w.2 := ext_mean fun φ => (h φ).trans (mean_map ..).symm
  cases x with
  | hash x => exact Env.law_pure ..
  | link j c old => exact of (.ite (.signs _) (.pure _))
  | join j c job => exact of (.elim _ (.pure _) fun a => .ite (.joins _) (.pure _))
  | deliver n b => exact of (.ite (.pure _) (.elim _ (.pure _) fun x => .deals _ _ _))
  | approve n c m => exact of (.pure _)
  | endorse => exact of (.ite (.pure _) (.signs _))
  | receive j c old next b => exact of (.elim _ (.pure _) fun a => .ite (.signs _) (.pure _))
  | erase n c => exact of (.pure _)
end Gyre.Party.Many.Seeds
