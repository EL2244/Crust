import Rime.OpenForm.Proof.Rare
import Rime.OpenForm.Proof.Same
import Rime.Proof.Game.Relay
import Rime.Proof.Game.Top
/-! # The bound at the party h -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop Rime.Bound Rime.Keygen Rime.Encoding
open Rime.Open (setting signer)
open Model (Links both)
open Model.Small (calls_run bounds_run chance_rename map_same)
variable {ℓ : Line} {W : World ℓ.n} {O : Type} {Rep : O → Type}

theorem renamed (C : Whole.Coding (signer ℓ W)) (c B) :
    (below (both C) c).chance B = (Wide.both C (Rime.game _ c).last).chance ((toBoth C).run B) := by
  have twice {β : Type} (p : X (signer ℓ W) β) :
      p.via (both C).text = raise (lower ((raise (lower (p.via C.text))).via (Wide.bytes C))) := by
    rw [raise_lower, raise_lower, Model.Small.via_via]; rfl
  unfold below toBoth
  refine chance_rename (Wide.both C (Rime.game (signer ℓ W) c).last) _ _ ?_ ?_ ?_ B
  · exact twice _
  · rintro ((z | z) | y) s
    · rfl
    · rfl
    · exact (twice _).trans (map_same _).symm
  · exact fun _ _ => twice _
theorem relay_calls (c : O ⊕ Send ℓ W → Bool) (w : ℕ) (h : ∀ y, 2 * (c (.inr y)).toNat ≤ w) (h' : ∀ y y', c (.inr y) = c (.inr y'))
    (y : Move ℓ W) (s : Links) : Law.Calls (onBelow c) (relay (Rep := Rep) y s) w := by
  have one (y : Send ℓ W) : (c (.inr y)).toNat ≤ w := by have := h y; omega
  have two (y y' : Send ℓ W) : (c (.inr y')).toNat ≤ w - (c (.inr y)).toNat := by have := h y; rw [h' y' y]; omega
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩ | _ <;> unfold relay
  · dsimp only; split_ifs
    · exact ⟨one _, fun _ => trivial⟩
    · trivial
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact fun _ _ => ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · dsimp only; split
    · exact ⟨one _, fun | some _ => ⟨two _ _, fun _ => trivial⟩ | none => trivial⟩
    · trivial
  · dsimp only; split
    exacts [⟨one _, fun _ => trivial⟩, trivial]
  · dsimp only; split
    exacts [⟨one _, fun _ => trivial⟩, trivial]
  · trivial
theorem renames (C : Whole.Coding (signer ℓ W)) (B) (v : Gains) (N) :
    (v.Bounds Sum.isLeft B → v.Bounds (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run B)) ∧
      (Sends Sum.isLeft B N → Sends (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run B) N) := by
  unfold toBoth
  refine (Model.relayed ⟨0, ℓ.n, .uniform, 0, 0, 0, 0, 0, 0, 0, 0⟩ W).2 _ _ _ _ _ _ _ _ Sum.isLeft
    (Wide.Ask.isOra Whole.Ask.isOra) ?_ _ v N
  rintro ((z | z) | y) <;> rfl
theorem pass_sends (C : Whole.Coding (signer ℓ W)) (A : Player (both C) (Forgery (setting ℓ W))) {N} (n : Sends Sum.isLeft A N) :
    Sends (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run ((down ℓ W _).run A)) (2 * N) := by
  refine (renames C _ (.counted 0) _).2 (calls_run (down ℓ W _) _ _ 2 (fun _ => trivial) ?_ (fun _ _ => trivial) n)
  rintro (o | y) s
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y s
theorem pass (C : Whole.Coding (signer ℓ W)) (A : Player (both C) (Forgery (setting ℓ W))) {v : Gains} {N}
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    v.Bounds (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run ((down ℓ W _).run A)) ∧
      Sends (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run ((down ℓ W _).run A)) (2 * N) := by
  refine ⟨(renames C _ v 0).1 (bounds_run (down ℓ W _) first _ _ ?_ (fun _ => trivial) ?_ (fun _ _ => trivial) b), pass_sends C A n⟩
  · rintro (o | y) s hx
    · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    · cases hx
  · rintro (o | y) s hx
    · exact absurd rfl hx
    · exact relay_calls _ 0 (fun _ => le_rfl) (fun _ _ => rfl) y s
theorem le_party (hℓ : ℓ ∈ lines) {U : PieceSet (setting ℓ W)} {i y} (f : Fit U i) (oy : Choice.Ok y) {k c} {v : Gains} {N} (u : Covers W k)
    {w} (hw : Whole.Wired w "rime/open-65/") (A : Adversary w) (p : Pos v) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance (shakes w) k False c A ≤ atParty U i y c A v N := by
  obtain ⟨b', n'⟩ := pass _ A b n
  refine (rare ℓ hℓ W w hw k False c A v N b n).trans ((add_comm ..).trans_le (add_le_add le_rfl ?_))
  exact (same ℓ W _ k c A (steady w) f.sound u).trans ((renamed ..).trans_le
    (((Wide.claims.2.1.1 ℓ hℓ W U i y f oy).2 w _ v _ hw ⟨p, b'⟩ n').1 c))
end Rime.Tie.OpenTie.Outer
