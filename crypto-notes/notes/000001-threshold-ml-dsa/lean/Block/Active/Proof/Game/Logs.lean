import Block.Active.Proof.Game.Plan
import Block.Refused.Proof
/-! # Two logs that differ in refused requests alone give one verdict -/
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
set_option linter.unusedSectionVars false
variable [p : Params]
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits}

/-- The log of the scheme's game is the log over the board less the steps that parties refused. -/
structure Logs (b : Book Q T L n) (w : Log (scheme Q)) : Prop where
  corrupt : ∀ i, b.1.Corrupt i ↔ w.Corrupt i
  up : ∀ i k x o l, .step i k x o l ∈ w.events → .step i k x o l ∈ b.1.events ∧ k ∈ b.2 i
  down : ∀ i k x o l, .step i k x o l ∈ b.1.events → .step i k x o l ∈ w.events ∨ l = [] ∧ ∀ t, x = .inl t → ∃ r, t = .sign r
  runs : ∀ i k, k ∈ b.2 i → ∃ t, w.Started i k t
  once : ∀ i k t t', b.1.Started i k t → b.1.Started i k t' → t = t'
variable {b : Book Q T L n} {w : Log (scheme Q)} (h : Logs b w)
include h
theorem Logs.noted (i k y) : b.1.Noted i k y ↔ w.Noted i k y :=
  ⟨fun ⟨x, o, l, e, m⟩ => (h.down i k x o l e).elim (fun e => ⟨x, o, l, e, m⟩) fun e => (by rw [e.1] at m; cases m),
    fun ⟨x, o, l, e, m⟩ => ⟨x, o, l, (h.up i k x o l e).1, m⟩⟩
theorem Logs.started_up {i k t} : w.Started i k t → b.1.Started i k t := fun ⟨o, l, e⟩ => ⟨o, l, (h.up _ _ _ o l e).1⟩
theorem Logs.started (i k) {t} (ht : ∀ r, t ≠ .sign r) : b.1.Started i k t ↔ w.Started i k t :=
  ⟨fun ⟨o, l, e⟩ => (h.down _ _ _ o l e).elim (fun e => ⟨o, l, e⟩) fun e => let ⟨r, e⟩ := e.2 t rfl; absurd e (ht r), h.started_up⟩
theorem Logs.both (i k t y) : b.1.Started i k t ∧ b.1.Noted i k y ↔ w.Started i k t ∧ w.Noted i k y := by
  refine ⟨fun ⟨s, m⟩ => ?_, fun ⟨s, m⟩ => ⟨h.started_up s, (h.noted ..).2 m⟩⟩
  obtain ⟨x, o, l, e, m⟩ := (h.noted ..).1 m
  obtain ⟨t', s'⟩ := h.runs i k (h.up _ _ _ _ _ e).2
  exact ⟨h.once _ _ _ _ (h.started_up s') s ▸ s', x, o, l, e, m⟩
theorem Logs.honest : (board Q T L n).Honest b.1 = (model Q).Honest w := by
  funext x c; simp only [Model.Honest, Log.Party, h.corrupt, h.noted]; rfl
theorem Logs.enough : (board Q T L n).Enough b.1 = (model Q).Enough w := by
  funext x P; simp only [Model.Enough, h.honest]
theorem Logs.agreed : (board Q T L n).Agreed b.1 = (model Q).Agreed w := by
  funext s x c; simp only [Model.Agreed, Log.Party, h.enough, fun i k a => h.started i k (t := .reshare x c a) nofun]
theorem Logs.reach {s x y} : (board Q T L n).Reach b.1 s x y ↔ (model Q).Reach w s x y :=
  ⟨fun r => by induction r with | first => exact .first | next _ a ih => exact .next ih (h.agreed ▸ a),
    fun r => by induction r with | first => exact .first | next _ a ih => exact .next ih (h.agreed ▸ a)⟩
theorem Logs.line {s x y} (r : (model Q).Line w s x y) : (board Q T L n).Line b.1 s x y := by
  induction r with
  | first => exact .first
  | next _ a c p ih => exact .next ih (h.agreed ▸ a) c (by simpa only [Log.Party, h.both] using p)
theorem Logs.answered : b.1.Answered = w.Answered := by
  funext c r; simp only [Log.Answered, Log.Released, Log.Party, h.both]
theorem Logs.wins (f : Forgery τ) (w' : (board Q T L n).bearing.Protects b.1 (strictAt 4) f.origin ∧ (board Q T L n).bearing.New b.1 b.1.Answered true 4 f) :
    (model Q).bearing.Protects w (strictAt 4) f.origin ∧ (model Q).bearing.New w w.Answered true 4 f := by
  refine ⟨⟨by simpa only [Log.Born, Log.Party, h.both] using w'.1.1, fun _ _ => trivial⟩,
    Threshold.Refused.Proof.new_bearing.2 fun x l t => Threshold.Refused.Proof.new_bearing.1 w'.2 x (h.line l) ?_⟩
  · obtain ⟨r, t1, t2, t3, t4⟩ := t
    exact ⟨r, t1, h.enough ▸ h.answered ▸ t2, h.honest ▸ h.answered ▸ t3, fun e c c1 c2 =>
      ⟨(t4 e c (h.honest ▸ c1) (h.answered ▸ c2)).1, nofun⟩⟩
theorem Logs.quiet {i k x} (hs : x.isLeft → ∀ t, ¬ b.1.Started i k t) (hx : ∀ t, x = .inl t → ∃ r, t = .sign r) :
    Logs (b.1.add (.step i k x none []), b.2) w := by
  refine ⟨fun j => by simpa [Log.Corrupt, Log.add] using h.corrupt j, fun j k' x' o l e => ⟨.tail _ (h.up _ _ _ _ _ e).1, (h.up _ _ _ _ _ e).2⟩,
    fun j k' x' o l e => ?_, h.runs, fun j k' t t' ⟨o, l, e⟩ ⟨o', l', e'⟩ => ?_⟩
  · rcases List.mem_cons.1 e with e | e
    · cases e; exact .inr ⟨rfl, hx⟩
    · exact h.down _ _ _ _ _ e
  · replace e := List.mem_cons.1 e; replace e' := List.mem_cons.1 e'
    rcases e with e | e <;> rcases e' with e' | e'
    · cases e; cases e'; rfl
    · cases e; exact absurd ⟨_, _, e'⟩ (hs rfl _)
    · cases e'; exact absurd ⟨_, _, e⟩ (hs rfl _)
    · exact h.once _ _ _ _ ⟨_, _, e⟩ ⟨_, _, e'⟩
theorem Logs.step {i k x o l} (hs : x.isLeft → ∀ t, ¬ b.1.Started i k t) (hk : ¬ (x.isRight ∧ k ∉ b.2 i)) :
    Logs (b.1.add (.step i k x o l), update b.2 i (insert k (b.2 i))) (w.add (.step i k x o l)) := by
  have grow {j k'} (e : k' ∈ b.2 j) : k' ∈ update b.2 i (insert k (b.2 i)) j := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact .inr e
    · rwa [update_of_ne c]
  refine ⟨fun j => by simpa [Log.Corrupt, Log.add] using h.corrupt j, fun j k' x' o l e => ?_, fun j k' x' o l e => ?_,
    fun j k' e => ?_, fun j k' t t' ⟨o, l, e⟩ ⟨o', l', e'⟩ => ?_⟩
  · rcases List.mem_cons.1 e with e | e
    · cases e; exact ⟨.head _, by dsimp only; rw [update_self]; exact .inl rfl⟩
    · exact ⟨.tail _ (h.up _ _ _ _ _ e).1, grow (h.up _ _ _ _ _ e).2⟩
  · rcases List.mem_cons.1 e with e | e
    · cases e; exact .inl (.head _)
    · exact (h.down _ _ _ _ _ e).imp_left (.tail _)
  · have old {j k'} (e : k' ∈ b.2 j) : ∃ t, (w.add (.step i k x o l)).Started j k' t :=
      let ⟨t, o, l, e⟩ := h.runs _ _ e; ⟨t, o, l, .tail _ e⟩
    dsimp only at e
    by_cases c : j = i
    · subst c; rw [update_self] at e
      rcases e with rfl | e
      · rcases x with t | x
        exacts [⟨t, o, l, .head _⟩, old (not_not.1 fun c => hk ⟨rfl, c⟩)]
      · exact old e
    · exact old (by rwa [update_of_ne c] at e)
  · replace e := List.mem_cons.1 e; replace e' := List.mem_cons.1 e'
    rcases e with e | e <;> rcases e' with e' | e'
    · cases e; cases e'; rfl
    · cases e; exact absurd ⟨_, _, e'⟩ (hs rfl _)
    · cases e'; exact absurd ⟨_, _, e⟩ (hs rfl _)
    · exact h.once _ _ _ _ ⟨_, _, e⟩ ⟨_, _, e'⟩
end MoulinBlock.Active
