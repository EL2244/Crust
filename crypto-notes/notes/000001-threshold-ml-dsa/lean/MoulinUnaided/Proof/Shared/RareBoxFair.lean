import Moulin.Proof.Majority.Roster.LoneChainLaw
import MoulinUnaided.Proof.Shared.RareBoxCount
import MoulinUnaided.Proof.Shared.RareWorld
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_ret val_draw val_ask)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore.Chain (avg_congr)
open MoulinUnaided.Whole.CrsLayer.Chain (Tame tame_empty)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ τ : Type} {D : Finset (Fin 256)}

inductive Guard : Asking F D β → Prop
  | ret a : Guard (.ret a)
  | draw {δ : Type} (q : PMF δ) {k} : (∀ b, Guard (k b)) → Guard (.draw q k)
  | look {k} : (∀ l : List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo), (∀ y ∈ l, y.1 ∉ G.C) → Guard (k l)) → Guard (.ask (.inl (.move .look)) k)
  | ask (x : Land.Call F D) {k} : (∀ r, Guard (k r)) → Guard (.ask (.inl x) k)
  | opening (o : Opening G) {k} : o.Fair → (∀ r, Guard (k r)) → Guard (.ask (.inr o) k)
theorem Guard.bind {p : Asking F D β} {f : β → Asking F D γ} (h : Guard p) (hf : ∀ b, Guard (f b)) : Guard (p >>= f) := by
  induction h with
  | ret a => exact hf a
  | draw q _ ih => exact .draw q ih
  | look _ ih => exact .look ih
  | ask x _ ih => exact .ask x ih
  | opening o ho _ ih => exact .opening o ho ih
theorem guard_map {p : Asking F D β} (f : β → γ) (h : Guard p) : Guard (f <$> p) := h.bind fun _ => .ret _
theorem guard_tell (x : Land.Call F D) : Guard (tell x) := .ask x fun _ => .ret _
theorem guard_opens (c : ℕ) (u : Book G (Slot G)) : Guard (opens (F := F) (D := D) c u) := by
  refine .look fun s hs => ?_
  show Guard (match s[c]? with | some (j, d, some e) => _ | _ => _)
  have fin {p : Prop} {i : Decidable p} (d l) : Guard (if p then tell (F := F) (D := D) (Tell.last d l) else pure () : Asking F D Unit) := by
    split
    exacts [guard_tell _, .ret _]
  split
  swap
  · exact .ret _
  next j d e hc =>
  dsimp only
  split
  · exact .ret _
  next hj =>
  split
  swap
  · exact .ret _
  split
  · split
    · exact (guard_tell _).bind fun _ => guard_map _ (fin ..)
    split
    · next h4 =>
      subst h4
      exact .opening _ (mem_sdiff.2 ⟨not_not.1 (not_or.1 hj).1, hs _ (List.mem_of_getElem? hc)⟩) fun _ => guard_map _ (fin ..)
    · exact guard_map _ (fin ..)
  · exact guard_map _ (fin ..)
variable {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ} {μ : Drawing}
theorem guard_layer (x : Moulin.Engine.Act (upper F)) (u : Book G (Slot G)) : Guard (layer D name gate nb μ x u) := by
  rcases x with ((y | s) | ⟨j, t⟩ | n | ⟨e, d⟩ | ⟨n, v⟩ | ⟨n, r, held, off⟩ | _) | p
  · exact guard_map _ (guard_tell (.move (.base (y, none))))
  · exact guard_map _ (guard_tell (.block s))
  · simp only [layer]
    split
    · exact .ret _
    split
    swap
    · exact .ret _
    refine (guard_tell _).bind fun s => (guard_tell (.start ..)).bind fun y => ?_
    cases y
    · exact .ret _
    exact (guard_tell _).bind fun _ => (guard_tell _).bind fun _ => .draw _ fun _ => .ret _
  · exact guard_map _ (guard_tell (.move (.audit n)))
  · exact .ret _
  · refine (guard_tell _).bind fun s => ?_
    split
    · split
      · exact (guard_tell (.move (.pass ..))).bind fun _ => .ret _
      · exact .ret _
    · exact .ret _
  · have go (u : Book G (Slot G)) : Guard (tell (F := F) (D := D) (Tell.move (.reply n r held off)) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G (Slot G))) <$> opens n u) :=
      (guard_tell (.move (.reply n r held off))).bind fun _ => guard_map _ (guard_opens n u)
    refine (guard_tell _).bind fun s => ?_
    repeat' split
    all_goals first
      | exact guard_map _ (guard_tell (.move (.audit n)))
      | exact go _
      | exact (guard_tell (.ask _)).bind fun _ => (guard_tell (.fix ..)).bind fun _ => go _
  · exact guard_map _ (guard_tell _)
  · exact guard_map _ (guard_tell (.ask p))
theorem guard_serve (B : Prog (Moulin.Engine.Act (upper F)) Reply α) (u : Book G (Slot G)) : Guard (B.serve (layer D name gate nb μ) u) := by
  induction B generalizing u with
  | ret a => exact .ret _
  | draw q k ih => exact .draw q fun b => ih b u
  | ask x k ih => exact (guard_layer x u).bind fun a => ih a.1 a.2
variable (K : Taking F α) (ρ : Moulin.Engine.Rules G) (k : Supply D G) (π : Moulin.Engine.Trapdoor (naming D G).N)
theorem Guard.val_eq {S S' : Coiner G τ} (ha : S.ask = S'.ask) (ho : ∀ o, o.Fair → S.opening o = S'.opening o) {p : Asking F D β}
    (g : Guard p) (f : β → Base K × τ → ℝ≥0∞) (z) (h : Tame ρ z.1.1.1) :
    val (host name K ρ k π S) f p z = val (host name K ρ k π S') f p z := by
  have e (x : Land.Call F D) (z) : host name K ρ k π S (.inl x) z = host name K ρ k π S' (.inl x) z := by
    rcases x with y | _ | p | _ | _ | s | _ | m <;> simp only [host, ha]
  induction g generalizing z with
  | ret a => rw [val_ret, val_ret]
  | draw q _ ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b z h)
  | look _ ih =>
    rw [val_ask, val_ask, ← e, host_look, avg_pure, avg_pure]
    refine ih _ (fun y hy => ?_) z h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact (mem_sdiff.1 (h.sane.seat b hb).2).2
  | ask x _ ih => rw [val_ask, val_ask, ← e]; exact avg_congr fun r hr => ih r.1 r.2 ((host_goes hr).tame h)
  | opening o f' _ ih =>
    rw [val_ask, val_ask, show host name K ρ k π S' (.inr o) z = host name K ρ k π S (.inr o) z by simp only [host, ho o f']]
    exact avg_congr fun r hr => ih r.1 r.2 ((host_goes hr).tame h)
theorem played_congr (hρ : ρ.Ok) {S S' : Coiner G τ} (ha : S.ask = S'.ask) (ho : ∀ o, o.Fair → S.opening o = S'.opening o) (A E t) :
    played name gate K ρ k π A S μ E t = played name gate K ρ k π A S' μ E t :=
  congrArg (start K) (funext fun _ => funext fun _ => funext fun _ => (guard_serve _ _).val_eq K ρ k π ha ho _ _ (tame_empty hρ))
end MoulinUnaided.Whole.CrsLayer.Fourth
