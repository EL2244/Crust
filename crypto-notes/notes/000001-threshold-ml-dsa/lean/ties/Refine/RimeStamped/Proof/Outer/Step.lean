import Refine.RimeStamped.Proof.Outer.Plan
import Rime.Mldsa87.Proof.Game.SessBase
/-! # The steps of the stamped form at a table -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Finset Shared.Games Shared.GamesRime Common Common.Hop MaskedForm.Model.Sess
open Stamped (Z Token Batch Link Req step offer own fips)
variable {ρ : Row} {W : World ρ.n}

abbrev Answers (ρ : Row) (W : World ρ.n) := (x : Ask (setting ρ W) (Stamped.Point ρ W)) → Ask.Reply Stamped.Point.Ans x
abbrev full : Room := ⟨true, true, fun _ => true⟩
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem still_hash (x : Stamped.Point ρ W) : Still (Stamped.H x) := still_call _
theorem still_key (u : Use) : Still (own u : Z ρ W _) := still_call _
theorem still_stock (y : Bytes) : Still (fips y : Z ρ W _) := still_call _
theorem still_share (b X k u c) : Still (Stamped.share a b X k u c) :=
  still_bind (still_hash _) fun _ => still_bind (still_key _) fun _ => still_ite (still_bind (still_hash _) fun _ => still_bind
    (still_bind (still_each fun _ => still_ite (still_map _ (still_call _)) (still_pure _)) fun _ => still_pure _) fun _ => still_pure _) (still_pure _)
theorem still_answers (b total D mu ct u) : Still (Stamped.answers g a b total D mu ct u) :=
  still_bind (still_each fun _ => still_bind (still_hash _) fun _ => still_bind (still_map _ (still_stock _)) fun _ =>
      still_bind (still_stock _) fun _ => still_pure _) fun _ =>
    still_bind (still_hash _) fun _ => still_bind (still_each fun _ => still_elim (still_pure _) fun _ => still_share ..) fun _ => still_pure _
theorem still_sign (room u sd ctr ctx M l) : Still (step g a room (.sign u sd ctr ctx M) l) := by
  simp only [step]; split
  · exact still_ite (still_bind (still_each fun _ => still_ite (still_hash _) (still_pure _)) fun _ => still_ite
      (still_bind (still_hash _) fun _ => still_bind (still_bind (still_stock _) fun _ => still_bind (still_stock _) fun _ => still_pure _) fun _ =>
        still_bind (still_hash _) fun _ => still_ite (still_bind (still_each fun _ => still_hash _) fun _ => still_ite
          (still_bind (still_key _) fun _ => still_ite (still_pure _) (still_bind (still_answers ..) fun _ => still_pure _))
          (still_pure _)) (still_pure _)) (still_pure _)) (still_pure _)
  · exact still_pure _

variable (γ : Answers ρ W)
def offers : PMF Dig := fixed γ offer
theorem fixed_offer {α : Type} (f : Dig → α) : fixed γ (offer >>= fun o => (pure (f o) : Z ρ W α)) = (offers γ).map f :=
  fixed_bind ..
theorem step_offer {room : Room} (h : room.offer) : fixed γ (step g a room .offer ⟨none, none⟩) =
    (offers γ).map fun o => (some o, ⟨some o, none⟩, [.offer]) := by
  simp only [step, h, if_true]; exact fixed_offer ..
theorem commit_none (room u salt S) : fixed γ (step g a room (.commit u salt S) ⟨none, none⟩) = .pure (none, ⟨none, none⟩, []) := by
  simp only [step, reduceCtorEq, false_and, if_false]; rfl
theorem commit_out (room) {u salt} {S : SignerSet (setting ρ W)} (h : a.i ∉ S.1) :
    fixed γ (step g a room (.commit u salt S) ⟨some u, none⟩) = .pure (none, ⟨some u, none⟩, []) := by
  simp only [step, h, false_and, and_false, if_false]; rfl
/-- A Commit that passes its tests draws the next offer, or fails at its draws, whatever the room. -/
theorem commit_in {u salt} {S : SignerSet (setting ρ W)} (h : a.i ∈ S.1) :
    (∃ (y : Dig × Wh ρ) (k : Token ρ W), ∀ room : Room, room.offer → room.commit →
      fixed γ (step g a room (.commit u salt S) ⟨some u, none⟩) = (offers γ).map fun o =>
        (some (y.1, y.2, o), ⟨some o, some (k, none)⟩, [.offer, .commit])) ∨
    ∀ room : Room, room.offer → room.commit →
      fixed γ (step g a room (.commit u salt S) ⟨some u, none⟩) = .pure (none, ⟨none, none⟩, [.commit]) := by
  have one {α β : Type} {p : Z ρ W α} (s : Still p) (f : α → Z ρ W β) : fixed γ (p >>= f) = fixed γ (f (eval γ p)) := by
    rw [fixed_bind, fixed_eval γ s.out, PMF.pure_bind]
  let tau := eval γ (Stamped.H (W := W) (.token g.gid a.i u salt S))
  let draws : Z ρ W _ := each ρ.slots fun j => Stamped.H (.nonce tau j) >>= fun lab => ρ.draw j <$> own (.nonce lab)
  have sd : Still draws := still_each fun _ => still_bind (still_hash _) fun _ => still_map _ (still_key _)
  cases e : Body.of (eval γ draws) with
  | some b =>
    let x := eval γ (own (.seed tau) : Z ρ W _)
    let o := eval γ (Stamped.H (W := W) (.commit g.gid a.i x))
    refine .inl ⟨(o.1, shown g.A b), ⟨u, S, tau, x, o.1, b⟩, fun room r1 r2 => ?_⟩
    simp only [step, h, r1, r2, and_self, if_true]
    rw [one (still_hash _), one sd, e]
    dsimp only
    rw [one (still_key _), one (still_hash _)]
    exact fixed_offer ..
  | none =>
    refine .inr fun room r1 r2 => ?_
    simp only [step, h, r1, r2, and_self, if_true]
    rw [one (still_hash _), one sd, e]; rfl
/-- Bind reads neither the room nor the offer. -/
theorem bind_cases (u cms total) (k : Option (Token ρ W)) :
    (∃ k' : Option (Token ρ W), ∀ room o, fixed γ (step g a room (.bind u cms total) ⟨o, k.map (·, none)⟩) =
      .pure (none, ⟨o, k'.map (·, none)⟩, [])) ∨
    ∃ y k' c, ∀ (room : Room) o, fixed γ (step g a room (.bind u cms total) ⟨o, k.map (·, none)⟩) =
      .pure (some y, ⟨o, some (k', some c)⟩, []) := by
  obtain _ | k := k
  · exact .inl ⟨none, fun _ _ => rfl⟩
  simp only [step, Option.map_some]
  split_ifs
  exacts [.inr ⟨_, _, _, fun _ _ => rfl⟩, .inl ⟨none, fun _ _ => rfl⟩, .inl ⟨some k, fun _ _ => rfl⟩]
attribute [local irreducible] eval narrow low Stamped.answers in
/-- Sign does not read the offer, and reads of the room only that it takes a session. -/
theorem sign_cases (u sd ctr ctx M) (k : Option (Token ρ W × Batch ρ)) : ∃ (y : _) (k' : Option (Token ρ W × Batch ρ)) (n : _),
    ∀ (room : Room) o, (∀ ct, room.bind ct) → fixed γ (step g a room (.sign u sd ctr ctx M) ⟨o, k.map fun z => (z.1, some z.2)⟩) =
      .pure (y, ⟨o, k'.map fun z => (z.1, some z.2)⟩, n) := by
  have same (room : Room) (r : ∀ ct, room.bind ct) (l) : step g a room (.sign u sd ctr ctx M) l = step g a full (.sign u sd ctr ctx M) l := by
    simp only [step, r]
  suffices h : ∃ (y : _) (k' : Option (Token ρ W × Batch ρ)) (n : _), ∀ o, fixed γ (step g a full (.sign u sd ctr ctx M)
      ⟨o, k.map fun z => (z.1, some z.2)⟩) = .pure (y, ⟨o, k'.map fun z => (z.1, some z.2)⟩, n) from
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h room o r => same room r _ ▸ h o
  simp only [fixed_eval γ (still_sign ..).out]
  obtain _ | k := k
  · exact ⟨none, none, [], fun _ => congrArg _ (eval_pure ..)⟩
  simp only [step, Option.map_some, eval_bind, apply_ite (eval γ), eval_pure]
  split_ifs
  exacts [⟨_, none, _, fun _ => rfl⟩, ⟨_, none, _, fun _ => rfl⟩, ⟨_, none, _, fun _ => rfl⟩, ⟨_, none, _, fun _ => rfl⟩,
    ⟨_, none, _, fun _ => rfl⟩, ⟨_, some k, _, fun _ => rfl⟩]
end Rime.Mldsa87.StampedTie.Model
