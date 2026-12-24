import Glaze.Finer.Game.Proof.Streams.Feed
import Glaze.Finer.Game.Proof.Streams.Keyed
import Glaze.Finer.Game.Proof.Argument.Honest
-- A copy of `Glaze.Game.Proof.Streams.FeedArgue` for cells of 11 bits and more signers.
/-! # The argument with its coins, salts and start fed in -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.Hop Classical Function Argument Argument.Honest
variable {Γ : Setting} {α β : Type} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Opening} {s : Kept × Option Opening}
attribute [local irreducible] HashTree.grow HashTree.climb each NoDraw Takes work

theorem noDraw_proving {p : Code₃ Γ α} (h : NoDraw p) : NoDraw (proving p) := noDraw_via h fun _ => noDraw_call _
theorem Takes.proving {l : PMF β} {p : Code₃ Γ α} {n} (h : Takes l p n) : Takes l (proving p) n := h.via fun _ => .call _ _
/-- The calls whose answer draws nothing. -/
def Drawless : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Prop | .inr (.commit ..) | .inr (.prove ..) => False | _ => True
theorem noDraw_argue {y} (h : Drawless y) : NoDraw (Game.argue i os y s) := by
  rcases y with (x | z) | y
  · exact noDraw_map _ (noDraw_call _)
  · exact noDraw_map _ (noDraw_call _)
  cases y with
  | take id S B => exact noDraw_map _ (noDraw_call _)
  | verify r c =>
    rw [Game.argue]
    cases os r.2.1
    · exact noDraw_pure _
    · exact noDraw_map _ (noDraw_proving (noDraw_opening ..))
  | commit | prove => exact h.elim
  | _ => exact noDraw_pure _
theorem feed_argue {y} (h : Drawless y) (v : ℕ → β) (m : ℕ) : feed v (Game.argue i os y s) m = Game.argue i os y s :=
  feed_noDraw v m (noDraw_argue h)

/-! ## Prove -/
theorem takes_prove (r c radius) : Takes (Common.unif (Fin (2 ^ 63))) (Game.argue i os (.inr (.prove r c radius)) s) 1 := by
  rw [Game.argue]
  refine .map ?_
  cases s.1.2 r.1 with
  | none => exact .pure ..
  | some m =>
    refine .proving ?_
    rw [Made.prove]
    split
    · cases m.block (c.n / Γ.ρ.K) with
      | none => exact .pure ..
      | some z =>
        refine .bind (m := 0) ?_ fun _ => .pure ..
        rw [Sealed.prove]
        exact .noDraw_bind (noDraw_ora _) fun _ => .noDraw_bind (noDraw_ora _) fun _ => .bind (m := 0) (.sample _) fun _ =>
          .noDraw_bind (noDraw_work ..) fun _ => .pure ..
    · exact .pure ..
theorem prove_same (r c radius) : (sample (Common.unif (Fin (2 ^ 63))) >>= fun a =>
    feed (fun _ => a) (Game.argue i os (.inr (.prove r c radius)) s) 0).Same (Game.argue i os (.inr (.prove r c radius)) s) :=
  feed_one (takes_prove r c radius)

/-! ## Commit -/
theorem takes_pool {l : PMF β} {a b : ℕ} {κ} (h : Takes l (sample (sealing κ) : Code₃ Γ _) a) (h' : Takes l (sample (Common.unif B24) : Code₃ Γ _) b)
    (id B) {e : ℕ → Leaf} (q : (e 0).1.κ = κ) : Takes l (commitPool id i B e) (B * a + B * Γ.ρ.K * b) := by
  rw [commitPool, q]
  exact .bind (.each fun _ => .bind (m := 0) h fun _ => .map (.of_noDraw (noDraw_commit ..) _)) fun _ =>
    .bind (m := 0) (.each fun _ => .bind (m := 0) h' fun _ => .map (.of_noDraw (noDraw_ora _) _)) fun _ =>
      .noDraw_bind (noDraw_grow noDraw_tree ..) fun _ => .pure ..
variable {id : B32} {e : ℕ → Option Leaf} {B : ℕ}
theorem takes_coins (hB : s.1.1 id = B) : Takes (sealing ((e 0).elim 0 (·.1.κ))) (Game.argue i os (.inr (.commit id e)) s) B := by
  rw [Game.argue, hB]
  exact .map (.proving ((takes_pool (.sample _) (.other sealed_ne _ 0) id B (by cases e 0 <;> rfl)).mono (by omega)))
theorem takes_salts (hB : s.1.1 id = B) : Takes (Common.unif B24) (Game.argue i os (.inr (.commit id e)) s) (B * Γ.ρ.K) := by
  rw [Game.argue, hB]
  exact .map (.proving ((takes_pool (.other sealed_ne.symm _ 0) (.sample _) id B rfl).mono (by omega)))
theorem commit_same (hB : s.1.1 id = B) [Fintype (Fin (B * Γ.ρ.K) → B24)] : (sample (each B fun _ => sealing 0) >>= fun x =>
    sample (Common.unif (Fin (B * Γ.ρ.K) → B24)) >>= fun c => feed (along c) (feed
      (fun b => if h : b < B then (x ⟨b, h⟩).keyed ((e 0).elim 0 (·.1.κ)) else (⟨0, 0, 0, 0⟩ : Sealed))
      (Game.argue i os (.inr (.commit id e)) s) 0) 0).Same (Game.argue i os (.inr (.commit id e)) s) := by
  rw [unif_each]
  refine (Prog.Same.right _ fun x => feed_same ((takes_salts hB).feed ..)).trans ?_
  refine .trans ?_ (feed_same' (takes_coins hB) (f := fun y b => if h : b < B then y ⟨b, h⟩ else ⟨0, 0, 0, 0⟩) fun _ j => dif_pos j.2)
  rw [← each_keyed B ((e 0).elim 0 (·.1.κ))]
  exact .symm (.trans (Prog.Same.sample_map _ _ _) (.refl _))

end Glaze.Game.Streams
