import Rime.OpenForm.Proof.Plan
import Rime.Proof.Game.SessBase
/-! # The steps of the open form at a table -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Shared.Games Shared.GamesRime Common Common.Hop Rime.Open Rime.Model.Sess
open Function (update)
variable {ℓ : Line} {W : World ℓ.n}

abbrev Answers (ℓ : Line) (W : World ℓ.n) := (x : Ask (setting ℓ W) (Open.Point ℓ W)) → Ask.Reply Open.Point.Ans x
abbrev full : Room := ⟨true, true, fun _ => true⟩
variable (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem still_hash (x : Open.Point ℓ W) : Still (Open.H x) := still_call _
theorem still_key (u : Use) : Still (own u : Z ℓ W _) := still_call _
theorem still_stock (y : Bytes) : Still (fips y : Z ℓ W _) := still_call _
theorem still_values (k) : Still (values g a k) :=
  still_bind (still_bind (still_hash _) fun _ => still_bind (still_key _) fun _ => still_pure _) fun _ =>
    still_bind (still_each fun _ => still_bind (still_hash _) fun _ => still_bind (still_hash _) fun _ => still_pure _) fun _ =>
    still_bind (still_hash _) fun _ => still_bind (still_each fun _ => still_hash _) fun _ => still_bind (still_key _) fun _ =>
    still_bind (still_key _) fun _ => still_bind (still_hash _) fun _ => still_pure _
theorem still_mu (k msg) : Still (digest (fips : _ → Z ℓ W _) k msg) :=
  still_bind (still_stock _) fun _ => still_bind (still_stock _) fun _ => still_pure _
theorem still_picks (c pad) : Still (picks g (fips : _ → Z ℓ W _) c pad) :=
  still_each fun _ => still_bind (still_each fun _ => still_map _ (still_stock _)) fun _ =>
    still_bind (still_each fun _ => still_map _ (still_stock _)) fun _ => still_pure _
theorem still_reveal (room u pick cms padded ctx M l) : Still (step g a room (.reveal u pick cms padded ctx M) l) := by
  simp only [step]; split
  · exact still_ite (still_bind (still_values ..) fun _ => still_ite (still_bind (still_mu ..) fun _ => still_bind (still_hash _) fun _ =>
      still_ite (still_bind (still_key _) fun _ => still_pure _) (still_pure _)) (still_pure _)) (still_pure _)
  · exact still_pure _
theorem still_sign (room u sd sig l) : Still (step g a room (.sign u sd sig) l) := by
  simp only [step]; split
  · exact still_ite (still_bind (still_each fun _ => still_ite (still_hash _) (still_pure _)) fun _ => still_ite
      (still_bind (still_picks ..) fun _ => still_bind (still_values ..) fun _ => still_bind (still_key _) fun _ =>
        still_bind (still_each fun _ => still_elim (still_pure _) fun _ => still_bind (still_hash _) fun _ => still_pure _) fun _ =>
          still_pure _) (still_pure _)) (still_pure _)
  · exact still_pure _

variable (γ : Answers ℓ W)
def offers : PMF (Seed × Dig) := fixed γ (offer g a)
theorem fixed_offer {α : Type} (f : Seed × Dig → α) : fixed γ (offer g a >>= fun o => (pure (f o) : Z ℓ W α)) = (offers g a γ).map f :=
  fixed_bind ..
theorem step_offer {room : Room} (h : room.offer) : fixed γ (step g a room .offer ⟨none, none⟩) =
    (offers g a γ).map fun o => (some o.2, ⟨some o, none⟩, [.offer]) := by
  simp only [step, h, and_self, if_true]; exact fixed_offer ..
theorem commit_none (room u salt S) : fixed γ (step g a room (.commit u salt S) ⟨none, none⟩) = .pure (none, ⟨none, none⟩, []) := rfl
theorem commit_out (room) {u salt f} {S : SignerSet (setting ℓ W)} (h : a.i ∉ S.1) :
    fixed γ (step g a room (.commit u salt S) ⟨some (f, u), none⟩) = .pure (none, ⟨some (f, u), none⟩, []) := by
  simp only [step, h, false_and, and_false, if_false]; rfl
/-- A Commit that passes its tests draws the next offer, or fails at its nonces, whatever the room. -/
theorem commit_in {u salt f} {S : SignerSet (setting ℓ W)} (h : a.i ∈ S.1) :
    (∃ y : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ, ∀ room : Room, room.offer → room.commit →
      fixed γ (step g a room (.commit u salt S) ⟨some (f, u), none⟩) = (offers g a γ).map fun o =>
        (some (y.1, y.2.1, y.2.2, o.2), ⟨some o, some (⟨f, u, salt, S⟩, none)⟩, [.offer, .commit])) ∨
    ∀ room : Room, room.offer → room.commit →
      fixed γ (step g a room (.commit u salt S) ⟨some (f, u), none⟩) = .pure (none, ⟨none, none⟩, [.commit]) := by
  let v := eval γ (values g a ⟨f, u, salt, S⟩)
  by_cases c : (∀ k, (v.nonce k).isSome) ∧ v.dv.isSome
  · refine .inl ⟨(v.cm, fun k => (v.high g.A k).wrap + v.pad k, digests v.cell), fun room r1 r2 => ?_⟩
    simp only [step, h, r1, r2, and_self, if_true]
    rw [fixed_bind, fixed_eval γ (still_values ..).out, PMF.pure_bind, if_pos c]; exact fixed_offer ..
  · refine .inr fun room r1 r2 => ?_
    simp only [step, h, r1, r2, and_self, if_true]
    rw [fixed_bind, fixed_eval γ (still_values ..).out, PMF.pure_bind, if_neg c]; rfl
/-- Reveal gives nothing and keeps or drops its state, or binds a session, for which it needs room. -/
theorem reveal_cases (u pick cms padded ctx M) (k : Option (Token ℓ W)) :
    (∃ k' : Option (Token ℓ W), ∀ room o, fixed γ (step g a room (.reveal u pick cms padded ctx M) ⟨o, k.map (·, none)⟩) =
      .pure (none, ⟨o, k'.map (·, none)⟩, [])) ∨
    ∃ y k' c S ct msg, ∀ (room : Room) o, room.bind ct → fixed γ (step g a room (.reveal u pick cms padded ctx M) ⟨o, k.map (·, none)⟩) =
      .pure (some y, ⟨o, some (k', some c)⟩, [.bind S ct msg]) := by
  simp only [fixed_eval γ (still_reveal ..).out]
  obtain _ | k := k
  · exact .inl ⟨none, fun _ _ => rfl⟩
  simp only [step, Option.map_some, eval_bind, apply_ite (eval γ), eval_pure]
  split_ifs
  · generalize W.identity.sign _ _ _ _ = sig
    cases sig
    · exact .inl ⟨none, fun _ _ => by simp only [Option.elim_none, ite_self]; rfl⟩
    · exact .inr ⟨_, _, _, _, _, _, fun _ _ r => by rw [if_pos r]; rfl⟩
  · exact .inl ⟨none, fun _ _ => rfl⟩
  · exact .inl ⟨some k, fun _ _ => rfl⟩
/-- Sign reads neither the room nor the offer. -/
theorem sign_cases (u sd sig) (k : Option (Token ℓ W × Content ℓ)) : ∃ (y : _) (k' : Option (Token ℓ W × Content ℓ)) (n : _), ∀ room o,
    fixed γ (step g a room (.sign u sd sig) ⟨o, k.map fun z => (z.1, some z.2)⟩) = .pure (y, ⟨o, k'.map fun z => (z.1, some z.2)⟩, n) := by
  simp only [fixed_eval γ (still_sign ..).out]
  obtain _ | k := k
  · exact ⟨none, none, [], fun _ _ => rfl⟩
  simp only [step, Option.map_some, eval_bind, apply_ite (eval γ), eval_pure]
  split_ifs
  exacts [⟨_, none, _, fun _ _ => rfl⟩, ⟨_, none, _, fun _ _ => rfl⟩, ⟨_, none, _, fun _ _ => rfl⟩, ⟨_, some k, _, fun _ _ => rfl⟩]
end Rime.Tie.OpenTie.Outer
