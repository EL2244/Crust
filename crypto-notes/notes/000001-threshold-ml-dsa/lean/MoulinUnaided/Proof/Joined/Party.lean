import MoulinUnaided.Proof.Joined.Parts
/-! # Each step of an honest party runs in lockstep -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
variable {Q : Left} [Laws Q] {X : Frame} {i n : ℕ} {m m' : Machine}

/-! ## Programs on the hash alone -/
section
variable {o : (IdealSigner.Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool} (ho : ∀ x, o (.inl (.inl x)) = false)
include ho
theorem calls_ora (x) : (ora x).Calls o 0 := ⟨by rw [ho]; rfl, fun _ => trivial⟩
theorem calls_digest (pk msg) : (digest (ora <| .hash ·) pk msg).Calls o 0 := Prog.Calls.digest (k := 0) (fun _ => calls_ora ho _) pk msg
theorem calls_pick (A mu w) : (pick (ora <| .hash ·) A mu w).Calls o 0 :=
  Prog.Calls.bind (a := 16 * 0) (b := 0) (.each fun _ => .map (calls_ora ho _)) fun _ =>
    Prog.Calls.bind (a := 16 * 0) (b := 0) (.each fun _ => .map (calls_ora ho _)) fun _ => trivial
theorem calls_openV (x : Attempt) (first ρ d A mu W) : (x.openV first (ora <| .hash ·) ρ d A mu W).Calls o 0 :=
  Prog.Calls.bind (a := 0) (b := 0) (calls_pick ho ..) fun _ => trivial
theorem calls_assemble (pk msg p W pub y Z) : (assemble (ora <| .hash ·) pk msg p W pub y Z).Calls o 0 :=
  Prog.Calls.bind (a := 4 * 0) (b := 0) (Prog.Calls.accepts (k := 0) (fun _ => calls_ora ho _) _ _ _ _) fun _ => trivial
end

/-- The same output and notes, and related machines. -/
abbrev Step (Q : Left) (X : Frame) (i : ℕ) (p p' : Machine.Result) : Prop :=
  Both Q X i (fun r r' => r'.1 = r.1 ∧ MRel X i r.2 r'.2) p p'
theorem MRel.quiet (h : MRel X i m m') : Step Q X i m.quiet m'.quiet := .pure ⟨rfl, h⟩
theorem MRel.given (h : MRel X i m m') {x : Party Prop} (hx : Both Q X i Eq x x) {k k'} (hk : Step Q X i k k') :
    Step Q X i (m.given x k) (m'.given x k') := hx.same fun c => by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact hk
  · rw [if_neg hc, if_neg hc]; exact h.quiet
theorem Step.ite {c : Prop} [Decidable c] {p p' k k'} (hp : Step Q X i p p') (hk : Step Q X i k k') :
    Step Q X i (if c then p else k) (if c then p' else k') := by split_ifs; exacts [hp, hk]
variable (hi : i ∉ X.C) (h : MRel X i m m')
include hi
theorem Step.sent {a x x' k k'} (e : x' = x) (hx : x .dw = 0) (hk : Step Q X i k k') :
    Step Q X i (act (.send a x) >>= fun _ => k) (act (.send a x') >>= fun _ => k') :=
  (Both.send hi (e.trans (clear_eq hx).symm) fun _ => hx).bind fun _ _ _ => hk
theorem Step.vowed {a δ δ' k k'} (e : δ' = δ) (hk : Step Q X i k k') :
    Step Q X i (act (.commit a δ) >>= fun _ => k) (act (.commit a δ') >>= fun _ => k') :=
  e ▸ (Both.other hi fun _ _ e => by cases e).same fun _ => hk
theorem Both.release (a) : Both Q X i Eq (act (.release a)) (act (.release a)) := .other hi fun _ _ e => by cases e
theorem Both.passes (a) : Both Q X i Eq (act (.passes a)) (act (.passes a)) := .other hi fun _ _ e => by cases e
theorem Both.follow (a) : Both Q X i Eq (act (.follow a)) (act (.follow a)) := .other hi fun _ _ e => by cases e
include h

theorem step_keying {sid t} (e : X.task sid = some t) (hS : i ∈ t.S) (L) : Step Q X i (m.keying i n sid t L) (m'.keying i n sid t L) := by
  have g : m'.got sid false = trim t (X.live sid) (Receives t i) (m.got sid false) := by rw [h.got, Frame.cut, e]; rfl
  have next := h.set n (r := some (.keying sid t L)) fun _ c => Option.some.inj c ▸ ⟨e, hS⟩
  unfold Machine.keying
  dsimp only
  generalize hg : (t matches .keygen _ : Bool) = gen
  split <;> subst hg
  · exact Step.sent hi (by rw [g, h.sh]; exact trim_first ..) (first_dw ..) next.quiet
  · exact Step.sent hi (by rw [g, trim_seed]) (of_dw (by decide) _) next.quiet
  · exact Step.vowed hi (by rw [g]; exact trim_seedCheck ..) next.quiet
  · exact h.given (.release hi _) next.quiet
  · refine h.given (.passes hi _) ((Both.ora _).same fun w => (Both.ora _).same fun A =>
      Step.sent hi (congrArg (· + _) (by rw [g]; exact trim_opened ..)) ?_ (.pure ⟨?_, next⟩))
    · rw [Pi.add_apply, KeyingShare.opened, of_dw (by decide), zero_add]
      by_cases f : t.first i = true
      · rw [if_pos f]; exact of_dw (by decide) _
      · rw [if_neg f]; rfl
    · cases t with
      | keygen c => rw [h.dealt e ⟨c, rfl, hS⟩]
      | _ => simp only [Bool.false_eq_true, if_false]
  · exact (Both.ora _).same fun w => (Both.ora _).same fun A => Step.vowed hi (by rw [g]; exact trim_openedCheck ..) next.quiet
  · split
    · exact h.given (.passes hi _) ((Both.ora _).same fun w => Step.ite (.pure ⟨rfl, h.store n e ⟨_, rfl, hS⟩ _⟩) h.quiet)
    · exact h.given (.passes hi _) (h.set n (r := none) nofun).quiet
  · exact h.quiet
theorem step_join {sid t hd} {listed : Bool} (e : listed → X.task sid = some t ∧ Receives t i) (L) :
    Step Q X i (m.join n sid t hd listed L) (m'.join n sid t hd listed L) := by
  unfold Machine.join
  split
  · refine h.given (.passes hi _) ((Both.fetch hi h sid t true).bind ?_)
    rintro _ _ (⟨rfl, rfl⟩ | ⟨m₁, m₁', rfl, rfl, h₁, e₁, r, -⟩)
    · exact h.quiet
    · refine (Both.ora _).same fun w => .pure ⟨by rw [h₁.dealt e₁ r], h₁.set n fun _ c => Option.some.inj c ▸ fun _ => ⟨e₁, r⟩⟩
  · exact h.given (.passes hi _) ((Both.ora _).same fun w => Step.ite (.pure ⟨rfl, h.store n (e (by simp_all)).1 (e (by simp_all)).2 _⟩) h.quiet)
  · exact h.quiet
theorem step_batch {sid t old hd} (e : X.task sid ≠ none) (L) :
    Step Q X i (m.batch i n sid t old hd L) (m'.batch i n sid t old hd L) := by
  have next := h.set n (r := some (.batch sid t old hd L)) fun _ c => Option.some.inj c ▸ e
  unfold Machine.batch
  split
  · exact (Both.ora _).same fun A => (Both.send hi (by rw [h.got, h.sh]; exact cut_first e ..) fun c => absurd c e).bind
      fun _ _ _ => next.quiet
  · exact Step.vowed hi (by rw [h.got, cut_check]) next.quiet
  · exact h.given (.release hi _) next.quiet
  · exact h.given (.passes hi _) (h.load ..).quiet
  · exact h.quiet
theorem step_online {sid a} (e : X.live sid a) (msg c L) :
    Step Q X i (m.online i n sid a msg c L) (m'.online i n sid a msg c L) := by
  have next (c) := h.set n (r := some (.online sid a msg c L)) fun _ c => Option.some.inj c ▸ e
  have stop := h.set n (r := none) nofun
  have att (f k A) : (m'.got sid false).attempt f k A a = (m.got sid false).attempt f k A a := by rw [h.got, cut_attempt e]
  unfold Machine.online
  rw [show m'.loaded = m.loaded by rw [h.eq]]
  cases m.loaded sid with
  | none => exact h.quiet
  | some b =>
    refine (Both.ora _).same fun A => ?_
    dsimp only
    rw [att, h.sq, show (m'.got sid false).pads.2 = (m.got sid false).pads.2 by rw [h.got, cut_pads]]
    split
    · exact (Both.follow hi _).same fun _ => Step.sent hi rfl (of_dw (by decide) _) (.pure ⟨rfl, next none⟩)
    · refine (Both.oracles (calls_digest (fun _ => rfl) ..)).same fun mu =>
        (Both.oracles (calls_openV (fun _ => rfl) ..)).same fun r => ?_
      split
      exacts [Step.sent hi rfl (of_dw (by decide) _) (next _).quiet, stop.quiet]
    · exact Step.sent hi rfl (of_dw (by decide) _) (next _).quiet
    · exact Step.sent hi rfl (of_dw (by decide) _) stop.quiet
    · exact h.quiet
omit hi in
theorem step_gather (key msg k pub W Z) : Step Q X i (m.gather n key msg k pub W Z) (m'.gather n key msg k pub W Z) := by
  refine (Both.ora _).same fun A => (Both.oracles (calls_digest (fun _ => rfl) ..)).same fun mu =>
    (Both.oracles (calls_pick (fun _ => rfl) ..)).same fun r => ?_
  split
  · exact (Both.oracles (calls_assemble (fun _ => rfl) ..)).same fun σ => .pure ⟨rfl, h.set n nofun⟩
  · exact h.quiet
end MoulinUnaided.Joined
