import RobustTables.Witness.BothLimits
import RobustTables.Proof.Joined.Game.Defs

/-! # Joined accounts beside the run: the records of a run are short, and hold a message of round 1

The claims of this file hold whatever answers the oracles, the service for signatures and the steps of accounts. -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open RobustTables.Knitting (Records first)
open Recording (lv_bind lv_seq lv_any lv_map lv_mono lv_via lv_serve lv_stays running_leaves one_round)
open Limits (Begun)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Noting
open Firm.Course (Sight Track Turn running)
variable {Q : Type} {A : Q → Type} (U : Sets p.Party p.f) (w : (J.R.words C).Table) (t : (J.R.tallying C).Table) (N : ℕ) (key : Key)
theorem lv_and {α : Type} {P P' : α → Prop} {c : Prog Q A α} (h : Leaves P c) (h' : Leaves P' c) : Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem inside_turn (x : J.R.Turn C) (s : J.Inside C) :
    Leaves (fun r => Recording.Grows (J := J.toJoint) s.1.2.1 r.2.1.2.1 ∧ Recording.Sent (J := J.toJoint) s.1.2.1 r.2.1.2.1 x r.1) (inside U w t N key (.inr (.inr x)) s) := by
  rw [inside, Knitting.uncut_eq]
  refine lv_map (lv_via (lv_serve (P := fun r : x.Reply × X.State × J.R.Track × Prop => Recording.Grows (J := J.toJoint) s.1.2.1 r.2.2.1 ∧ Recording.Sent (J := J.toJoint) s.1.2.1 r.2.2.1 x r.1) ?_ _ _) _)
  refine lv_bind (running_leaves U _ _ _ x) ?_
  rintro ⟨r, T, _ | y⟩ h
  exacts [h, lv_any _ fun _ => h]
theorem inside_move (x : X.Move) (s : J.Inside C) : Leaves (fun r => r.2.1.2.1 = s.1.2.1) (inside U w t N key (.inr (.inl x)) s) := by
  rw [inside, Knitting.uncut_eq]
  exact lv_map (lv_via (lv_serve (P := fun r : x.Reply × X.State × J.R.Track × Prop => r.2.2.1 = s.1.2.1) (lv_any _ fun _ => rfl) _ _) _)

theorem recorded_short (E : Ports J C Q A) (B : J.Board) {T T' : J.R.Track} (h : Recording.Short (J := J.toJoint) T B.records) (x : J.R.Turn C) (r : x.Reply) (g : Recording.Grows (J := J.toJoint) T T') (s : Recording.Sent (J := J.toJoint) T T' x r) :
    Leaves (Recording.Short (J := J.toJoint) T') (Knit.recorded E B x r) := by
  have h' := h.grows g
  cases x with
  | start j b x =>
    obtain _ | m := r
    · exact h'
    refine lv_any _ ?_
    rintro (_ | d)
    · exact h'
    · obtain ⟨⟨u, y⟩, e⟩ := Option.ne_none_iff_exists'.1 s
      exact h'.put ⟨u, y, e, by simp, one_round b⟩
  | reply j b y =>
    obtain _ | m := r
    · exact h'
    rw [Knit.recorded]; dsimp only
    cases e : B.records j b with
    | none => exact h'
    | some v =>
      refine lv_any _ ?_
      rintro (_ | a)
      · exact h'
      refine h'.put ?_
      obtain m | d := m
      · obtain ⟨u, x, u', x', k, k', l, l'⟩ := s
        obtain ⟨u₀, x₀, k₀, n, -⟩ := h j b v e
        rw [k] at k₀; cases k₀
        exact ⟨u', x', k', by simp; omega, by simp; omega⟩
      · simpa using h' j b v e
  | root j b ρ =>
    obtain _ | m := r
    · exact h'
    rw [Knit.recorded]; dsimp only
    cases e : B.records j b with
    | none => exact h'
    | some v => refine h'.put ?_; exact h' j b v e
  | _ => exact h'
attribute [local irreducible] Knit.inside in
/-- A call of the adversary is a step of a run, or leaves runs and records as they are. -/
theorem host_leaves {P : J.R.Track → Records J → Prop} (x : Bytes ⊕ J.Deed C) (s : J.Inside C × Records J × J.Oath C) (same : P s.1.1.2.1 s.2.1)
    (turn : ∀ y, x = .inr (.move (.inr y)) → ∀ (B : J.Board) T r, B.records = s.2.1 → Recording.Grows (J := J.toJoint) s.1.1.2.1 T → Recording.Sent (J := J.toJoint) s.1.1.2.1 T y r →
      Leaves (P T) (Knit.recorded (truePorts w t key s.1) B y r)) : Leaves (fun r => P r.2.1.1.2.1 r.2.2.1) (host U w t N key x s) := by
  obtain ⟨s, K, O⟩ := s
  have move (y) : Leaves (fun r => P r.2.1.2.1 K) (inside U w t N key (.inr (.inl y)) s) := lv_mono (inside_move U w t N key y s) fun _ e => e ▸ same
  rcases x with z | x
  · exact lv_any _ fun _ => same
  cases x with
  | move x =>
    refine lv_map (lv_via (lv_via ?_ _) _)
    rcases x with x | x
    · cases x
      case name y m n => exact lv_map (move _)
      all_goals
        rw [Knit.moving]
        · split_ifs
          exacts [same, lv_map (move _)]
        all_goals nofun
    · exact lv_bind (inside_turn U w t N key x s) fun r h => lv_bind (turn x rfl _ _ _ rfl h.1 h.2) fun _ k => k
  | _ => exact lv_any _ fun _ => same
theorem recorded_begun (E : Ports J C Q A) (B : J.Board) (h : Begun (J := J.toJoint) B.records) (x : J.R.Turn C) (r : x.Reply) :
    Leaves (Begun (J := J.toJoint)) (Knit.recorded E B x r) := by
  cases x with
  | start j b x =>
    obtain _ | m := r
    · exact h
    refine lv_any _ ?_
    rintro (_ | d)
    exacts [h, h.put ⟨_, List.mem_singleton_self _, rfl⟩]
  | reply j b y =>
    obtain _ | m := r
    · exact h
    rw [Knit.recorded]; dsimp only
    cases e : B.records j b with
    | none => exact h
    | some v =>
      refine lv_any _ ?_
      rintro (_ | a)
      exacts [h, h.put (let ⟨y, k, n⟩ := h j b v e; ⟨y, List.mem_append_left _ k, n⟩)]
  | root j b ρ =>
    obtain _ | m := r
    · exact h
    rw [Knit.recorded]; dsimp only
    cases e : B.records j b with
    | none => exact h
    | some v => refine h.put ?_; exact h j b v e
  | _ => exact h
end Noting
open Noting

variable (U : Sets p.Party p.f) (w : (J.R.words C).Table) (t : (J.R.tallying C).Table) (N : ℕ) (key : Key)
/-- **A record holds no more messages than its run has rounds, and one of them is the message of round 1.** This holds at each end of each adversary that starts from the first
state, whatever answers the oracles, the service for signatures and the steps of accounts. -/
theorem records_short {α : Type} (A : J.Player C α) :
    Leaves (fun y => ∀ j b r, y.2.2.1 j b = some r → r.said.length ≤ Course.Sight.rounds J.R b ∧ ∃ z ∈ r.said, z.1.said = [])
      (A.serve (host U w t N key) (first J C, fun _ _ => none, {})) :=
  lv_mono (lv_stays (B := fun s => Recording.Short (J := J.toJoint) s.1.1.2.1 s.2.1 ∧ Begun (J := J.toJoint) s.2.1)
    (fun x s h => host_leaves U w t N key (P := fun T K => Recording.Short (J := J.toJoint) T K ∧ Begun (J := J.toJoint) K) x s h fun y _ B _ r e g k =>
      lv_and (recorded_short _ B (e ▸ h.1) y r g k) (recorded_begun _ B (e ▸ h.2) y r)) A ⟨nofun, nofun⟩)
    fun _ h j b r e => let ⟨_, _, _, _, l⟩ := h.1 j b r e; ⟨l, h.2 j b r e⟩

end RobustTables.Witness.Knitted
