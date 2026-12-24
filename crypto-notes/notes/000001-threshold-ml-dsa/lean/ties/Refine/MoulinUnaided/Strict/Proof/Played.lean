import Refine.MoulinUnaided.Strict.Proof.Game
/-! # The relay and the forger name messages that fit a slice -/
set_option maxRecDepth 8000
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools closed)
open OneKey.Played
variable {T : Tools G₃} {α β : Type}

def tooLong : Move (Real (closed caps T limits 4) T.suite) → Bool
  | .step _ _ x => decide ¬ Brief (x.map id (·.1)) | _ => false
theorem brief_of {i n x} (h : tooLong (T := T) (.step i n x) = false) : Brief (x.map id (·.1)) := not_not.1 (of_decide_eq_false h)
abbrev Fair (p : Net T α) : Prop := Never tooLong p.run
theorem Fair.bind {p : Net T α} {f : α → Net T β} (e : Fair p) (e' : ∀ a, Fair (f a)) : Fair (p >>= f) :=
  Never.bind (p := p.run) e fun | none => .pure _ | some a => e' a
theorem Fair.pure (a : α) : Fair (T := T) (pure a) := Never.pure _
theorem fair_need (x : Option α) : Fair (T := T) (need x) := Never.pure _
theorem fair_lift {p : Moves T α} (e : Never tooLong p) : Fair (OptionT.lift p) := e.bind fun _ => .pure _
theorem never_oracle (z) : Never tooLong (oracle (T := T) z) := .ask rfl fun _ => .pure _
theorem never_resource (y) : Never tooLong (resource (T := T) y) := .ask rfl fun _ => .pure _
theorem never_engine {p : Prog _ (EngineWire.Asking _ T.engine) α} : Never tooLong (p.via inEngine) :=
  (Never.none p).via fun y _ => (never_resource _).bind fun r => by
    cases r.join
    exacts [⟨fun _ => trivial⟩, .pure _]
theorem fair_go (i n x e) (h : Brief x) : Fair (go (T := T) i n x e) :=
  Never.map _ (.ask (decide_eq_false (not_not.2 (by cases x; exacts [h, trivial]))) fun _ => .pure _)
theorem fair_round (n x e own) (h : Brief x) : Fair (round (T := T) n x e own) :=
  (fair_go _ _ _ _ h).bind fun _ => (fair_go _ _ _ _ h).bind fun _ => (fair_need _).bind fun _ => (fair_need _).bind fun _ => .pure _
theorem fair_both (n x e) : Fair (both (T := T) n x e) :=
  (fair_go _ _ (.inr x) _ trivial).bind fun _ => (fair_go _ _ (.inr x) _ trivial).bind fun _ => .pure _
theorem fair_vow (n x v own) : Fair (vow (T := T) n x v own) :=
  (fair_go _ _ (.inr x) _ trivial).bind fun _ => (fair_go _ _ (.inr x) _ trivial).bind fun _ => (fair_need _).bind fun _ => (fair_need _).bind fun _ =>
    Fair.bind (never_resource _) fun _ => (fair_go _ _ (.inr .committed) _ trivial).bind fun _ => (fair_go _ _ (.inr .committed) _ trivial).bind fun _ =>
    (fair_need _).bind fun _ => (fair_need _).bind fun _ => .pure _
theorem fair_keygen (sid me) : Fair (keygen (T := T) sid me) :=
  (fair_round _ (.inl (.keygen ..)) _ _ trivial).bind fun ⟨_, _, _⟩ => (fair_round _ (.inr _) _ _ trivial).bind fun ⟨_, _, _⟩ =>
    (fair_vow ..).bind fun ⟨_, _⟩ => (fair_lift (never_oracle _)).bind fun _ => (fair_lift (never_oracle _)).bind fun _ =>
    (fair_round _ (.inr _) _ _ trivial).bind fun ⟨_, _, _⟩ => (fair_vow ..).bind fun ⟨_, _⟩ => (fair_need _).bind fun _ => (fair_need _).bind fun _ =>
    (fair_both ..).bind fun _ => .pure _
theorem fair_sign (key old sid pub msg) (h : Short msg) : Fair (sign (T := T) key old sid pub msg) :=
  (fair_round _ (.inl (.other _)) _ _ trivial).bind fun ⟨_, _, _⟩ => (fair_vow ..).bind fun ⟨_, _⟩ => (fair_both ..).bind fun _ =>
    (fair_round _ (.inl (.sign (request key sid msg))) _ _ h).bind fun ⟨_, _, _⟩ => (fair_round _ (.inr _) _ _ trivial).bind fun ⟨_, _, _⟩ =>
    (fair_round _ (.inr _) _ _ trivial).bind fun ⟨_, _, _⟩ => (fair_round _ (.inr _) _ _ trivial).bind fun ⟨_, _, _⟩ =>
    (fair_go _ _ (.inl (.coordinate (request key sid msg))) _ h).bind fun _ => (fair_go _ _ (.inr _) _ trivial).bind fun _ => .pure _
theorem fair_opening (num) : Fair (opening T num) :=
  Fair.bind (never_resource _) fun _ => (fair_lift never_engine).bind fun ⟨_, _, _, _⟩ => (fair_need _).bind fun _ =>
    (fair_keygen ..).bind fun _ => .pure _
theorem fair_signing (num msg) (h : Short msg) : Fair (signing T num msg) :=
  (fair_opening num).bind fun ⟨_, _, _⟩ => (fair_lift never_engine).bind fun ⟨_, _, _, _⟩ => (fair_need _).bind fun _ => (fair_need _).bind fun _ =>
    (fair_sign _ _ _ _ _ h).bind fun _ => .pure _
theorem never_forger (num msg) : Never tooLong (forger T num msg) :=
  Never.bind (fair_opening num) fun _ => (never_oracle _).bind fun _ => ((Never.none _).via fun _ _ => never_oracle _).bind fun _ =>
    (never_oracle _).bind fun _ => .pure _
theorem slices_handing {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} (a b) {p : Moves T α} (e : Never tooLong p) :
    Slices (κ := κ) (σ := σ) (X := X) (Played.handing a b p) := fun _ => Never.calls <|
  .ask rfl fun _ => .ask rfl fun _ => .ask rfl fun _ => .ask rfl fun _ => e.via fun x hx => .ask (by
    rcases x with _ | ⟨_, _, (_ | _ | r | r | _) | _⟩ | _ | _ <;>
      first | rfl | exact decide_eq_false (not_lt.2 (brief_of hx))) fun _ => .pure _
theorem playable : Playable := fun S T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b h h₁ h₂ h₃ h₄ => by
  have x := slices_handing (κ := κ) (X := X) a b (p := relay T num msg) (Never.map _ (fair_signing num msg h))
  have y := slices_handing (κ := κ) (X := X) a b (never_forger (T := T) num msg)
  refine ⟨x, y, ?_⟩
  unfold Active.forgery
  rw [sameGame S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ _ x, sameGame S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ _ y]
  exact (active_passes T num msg K₀ X κ σ party F₀ Ψ a b h₁ h₂ h₃ h₄).imp_right fun h =>
    h.trans_le (by apply Refused.Active.larger.1)
end Refine.MoulinUnaided.Strict
