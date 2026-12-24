import Rime.Proof.Identity.Carry
import Rime.Proof.Identity.Form
import Rime.Proof.Identity.Game.AwaySpec
open Rime.Identity
noncomputable section
namespace Rime.Model.OtherGroups.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Identity
variable {ρ : Row} {W : World ρ.n} {α β : Type}

abbrev Re (p : Low W α) : Prop := Alike p (p.via (Identity.beside (V := Nothing) (hedge (T := signer ρ W))))
theorem re_pure (a : α) : Re (W := W) (pure a) := Alike.refl _
theorem re_bind {p : Low W α} {f : α → Low W β} (h : Re p) (h' : ∀ a, Re (f a)) : Re (p >>= f) := by
  unfold Re; rw [Hop.via_bind]; exact Alike.bind h h'
theorem re_map (f : α → β) {p : Low W α} (h : Re p) : Re (f <$> p) := re_bind h fun _ => re_pure _
theorem re_kept {p : Low W α} (h : Keygen.Asks (fun y => Identity.beside (V := Nothing) (hedge (T := signer ρ W)) y = call y) p) : Re p :=
  alike_of_eq (via_kept h).symm
theorem re_own (p : X (signer ρ W) β) : Re (own (W := W) p) :=
  re_kept (Keygen.asks_via (c := fun y => Identity.beside (V := Nothing) (hedge (T := signer ρ W)) y = call y) (r := fun z => ask (.ora z))
    (fun _ => show _ ∧ _ from ⟨rfl, fun _ => trivial⟩) p)
theorem re_obind {p : OptionT (Low W) α} {f : α → OptionT (Low W) β} (h : Re p.run) (h' : ∀ a, Re (f a).run) : Re (p >>= f).run :=
  re_bind (p := p.run) h fun | some a => h' a | none => re_pure _
theorem re_mac (j : Fin ρ.n) (p : Description (setting ρ W)) (V pub : Dig) (i : ℕ) (secret : Bytes) : Re (macR j p V pub i secret) :=
  alike_again _ _
theorem re_opened (j : Fin ρ.n) (p : Description (setting ρ W)) (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) : Re (openedR j p i r).run := by
  unfold openedR
  refine re_obind (re_own _) fun g => re_obind (re_own _) fun pub => re_obind (re_kept ⟨rfl, fun _ => trivial⟩) fun pad =>
    re_obind (re_mac ..) fun mac => ?_
  split_ifs
  · exact re_obind (re_own _) fun _ => re_pure _
  · exact re_pure _
def Kept : (Ora (signer ρ W) ⊕ Send ρ W) ⊕ _root_.Empty → Prop
  | .inl (.inr s) => hedge (T := signer ρ W) s.call = call s.call
  | _ => True
theorem re_passed {p : Below ρ W (Ora.Ans (T := signer ρ W)) β} (h : Keygen.Asks Kept p) : Re (passed p) := by
  refine re_kept (asks_route (fun z hz => ?_) h)
  rcases z with (z | s) | e
  · exact show _ ∧ _ from ⟨rfl, fun _ => trivial⟩
  · refine show _ ∧ _ from ⟨?_, fun _ => trivial⟩
    show (hedge (T := signer ρ W) s.call).via _ = _
    rw [show hedge (T := signer ρ W) s.call = call s.call from hz]; rfl
  · exact e.elim
theorem kept_relay (y : Move ρ W) (l : Links) (hy : ∀ i gid, y ≠ .ack i gid) :
    Keygen.Asks Kept (relay (Rep := fun z : Ora (signer ρ W) => z.Ans) y l) := by
  have tac : ∀ y : Move ρ W, (∀ i gid, y ≠ .ack i gid) → (∀ m, ∀ q : Masked.Req ρ W, y ≠ .request m q) →
      Keygen.Asks Kept (relay (Rep := fun z : Ora (signer ρ W) => z.Ans) y l) := by
    intro y hy hq
    cases y with
    | ack i gid => exact (hy i gid rfl).elim
    | request m q => exact (hq m q rfl).elim
    | _ =>
      simp only [relay, send]
      repeat' first
        | exact show _ ∧ _ from ⟨rfl, fun _ => trivial⟩
        | trivial
        | apply asks_map
        | apply asks_bind
        | (intro _)
        | split
  cases y with
  | ack i gid => exact (hy i gid rfl).elim
  | request m q =>
    cases q <;> simp only [relay, fresh, send] <;>
    repeat' first
      | exact show _ ∧ _ from ⟨rfl, fun _ => trivial⟩
      | trivial
      | apply asks_map
      | apply asks_bind
      | (intro _)
      | split
  | _ => exact tac _ hy fun _ _ => nofun
theorem re_relay (y : Move ρ W) (l : Links) : Re (passed (relay (Rep := fun z : Ora (signer ρ W) => z.Ans) y l)) := by
  by_cases h : ∃ i gid, y = .ack i gid
  · obtain ⟨i, gid, rfl⟩ := h
    exact alike_again _ _
  · exact re_passed (kept_relay y l fun i gid e => h ⟨i, gid, e⟩)
theorem re_recover (u : Desk W) (j : Fin ρ.n) (p : Description (setting ρ W)) (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) :
    Re (if Takes u.vk u.named j p i then (fun o => (o.isSome, { u with side := u.side.add o })) <$> (openedR j p i r).run
      else pure (false, u)) := by
  split_ifs
  · exact re_map _ (re_opened ..)
  · exact re_pure _
theorem hedges : Hedges := fun ρ W A vk => by
  refine carry (homeR W) call hedge (fun _ => .refl _) (fun x u => ?_) (fun _ _ => .refl _) (fun i => alike_of_eq (via_id _).symm) vk
  rw [show (call x : Prog _ _ _).serve (homeR W).host u = (homeR W).host x u from bind_pure ((homeR W).host x u)]
  rcases x with z | y | ⟨j, p, i, r⟩ | ⟨m, y⟩
  · exact Alike.refl _
  · exact re_map _ (re_relay y u.links)
  · exact re_recover u j p i r
  · exact re_map _ (re_own _)
end Rime.Model.OtherGroups.Identity
