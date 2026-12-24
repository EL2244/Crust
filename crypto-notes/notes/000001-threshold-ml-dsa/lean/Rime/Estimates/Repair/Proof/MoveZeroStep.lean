import Rime.Estimates.Repair.Proof.MoveZeroCalls
import Rime.Estimates.Repair.Proof.MoveZeroGive
import Rime.Estimates.Repair.Proof.MoveZeroTake
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind)
open Rime.Estimates.Repair.Moves.Lidded (Fix Wd Tb hostL hostR KL mix sdOf Calm unit val_bind val_pure val_map val_bl adopt_eq adopted adds_adopted)
open Rime.Estimates.Keygen (leaves_fmap leaves_mono)
open Rime.Estimates.Repair.Still.Keygen (answer₁)
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

theorem Link.grewExtend {s : Over G} {t t' : Still.State T} {a : Group G × Held G} (h : Link s t) (e : Grew t t' [a]) :
    Link { s with count := s.count + 1 } t' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  have := h.extend a
  exact ⟨e2.trans this.params, e3.trans this.vk, by rw [e4]; exact this.away, by rw [e1]; exact this.count,
    by rw [e1]; exact this.signers, by rw [e1]; exact this.sent, this.nodup, this.small⟩
omit M in
theorem cover_nojoin (lv : ℕ) (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) : Asks NoJoin (cover' (T := T) lv s k gid q n) := by
  unfold cover'
  simp only [shut]
  repeat' first
    | exact trivial
    | (refine asks_bind ?_ fun _ => ?_)
    | (refine ⟨trivial, fun _ => ?_⟩)
    | (split)
    | (intro)
theorem cover_same (lv : ℕ) (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) (hl : lv < 7) :
    Leaves (fun a => Same s a.2) (cover' (T := T) lv s k gid q n) := by
  unfold cover'
  rw [if_neg (by omega)]
  refine leaves_bind (leaves_true _) fun x _ => ?_
  simp only [shut, LawfulMonad.bind_assoc, pure_bind]
  refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
theorem step_take (k : ℕ) (r : RecoveryData G) (q : Party G) (l : List (Party G × Parcel G)) : Step (T := T) (.take k r q l) :=
  fun g s t U U' F F' n h => by
  unfold act; dsimp only
  by_cases hq : k < M.devices ∧ Honest q
  swap; · rw [if_neg hq, if_neg hq, val_pure, val_pure]; exact n.tied _ _ _ _ _ h
  rw [if_pos hq, if_pos hq, checked_congr (lv := 4) (lv' := 5) (by decide)]
  unfold checked
  rw [val_bind, val_bind]
  refine follow_le (by cases s.params <;> first | exact trivial | exact asks_text _ _) (follow_check g s r t) h.2.off
    fun o t' X X' ⟨e, eo⟩ c => ?_
  subst t'
  have h₀ : Tied s t X X' := h.same c ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  rcases o with _ | c'
  · dsimp only; rw [val_pure, val_pure]; exact n.tied _ _ _ _ _ h₀
  obtain ⟨p, hp, hc⟩ := eo c' rfl
  dsimp only
  by_cases lost : 1 ≤ 5 ∧ (c'.gid ∈ s.far ∨ ∃ y ∈ s.near, y.1 = c'.gid ∧ y.2 ≠ r.publicValues)
  · rw [if_pos lost, if_pos lost, val_pure, val_pure]
    exact n.tied _ _ _ _ _ (h₀.move ⟨h₀.2.off, fun _ _ => ⟨rfl, rfl⟩⟩ h₀.1.lose ⟨[], by simp⟩ rfl)
  rw [if_neg lost, if_neg lost]
  have h₁ : Tied { s with near := (c'.gid, r.publicValues) :: s.near } t X X' :=
    h₀.move ⟨h₀.2.off, fun _ _ => ⟨rfl, rfl⟩⟩ (h₀.1.near _ _) ⟨[], by simp⟩ rfl
  by_cases room : l.length ≤ G.n ∧ s.takes < M.restores
  swap; · rw [if_neg room]; dsimp only; rw [val_pure, val_pure]; exact n.tied _ _ _ _ _ h₁
  rw [if_pos room]
  rcases ha : addPair s.pairs (k, c'.gid, q) with _ | cc
  · dsimp only; rw [val_pure, val_pure]; exact n.tied _ _ _ _ _ h₁
  dsimp only
  rw [val_bind, val_bind]
  refine follow_le (asks_pairOf ..) (follow_stays g (by unfold pairOf; exact asks_map _ ⟨trivial, fun _ => trivial⟩) t t
    ⟨rfl, rfl, rfl, rfl⟩) h₁.2.off
    fun e t₁ Y Y' ke cy => ?_
  have h₂ := h₁.same (s' := { s with near := (c'.gid, r.publicValues) :: s.near, pairs := cc, takes := s.takes + 1 }) cy ke
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  rw [val_bind, val_bind]
  refine mapM_le g k c'.gid q e.2 _ h₂ fun xs xs' t₂ Z Z' ke' ag cz => ?_
  rw [val_bind, val_bind, val_bl, val_bl]
  have hp₂ : t₂.description = some p := ke'.2.1.trans (ke.2.1.trans (h.1.params.trans hp))
  have ad4 : hostL g (.adopt r q xs.flatten) t₂ = PMF.pure (adopted g t₂ c' r q xs.flatten) := by
    rw [hostL, openHost_other (x := .adopt ..) nofun]; exact adopt_eq hp₂ hq.2 hc _
  have ad5 : hostL g (.adopt r q xs'.flatten) t₂ = PMF.pure (adopted g t₂ c' r q xs'.flatten) := by
    rw [hostL, openHost_other (x := .adopt ..) nofun]; exact adopt_eq hp₂ hq.2 hc _
  rw [ad4, ad5, avg_pure, avg_pure, adopted_congr g t₂ c' r q ((agrees_keeps ke').2 ag)]
  have ad := adds_adopted (g := g) (t := t₂) c' r q xs'.flatten
  generalize adopted g t₂ c' r q xs'.flatten = z at ad ⊢
  obtain ⟨⟨ok, w⟩, t₃⟩ := z
  obtain ⟨a1, a2, a3, l₃, e1, e2⟩ := ad
  have gr (m : List (Group G × Held G)) (hm : l₃ = m) : Grew t₁ t₃ m :=
    ⟨by rw [e1, ke'.1, hm], a1.trans ke'.2.1, a2.trans ke'.2.2.1, a3.trans ke'.2.2.2⟩
  dsimp only
  cases ok
  · simp only [Bool.false_eq_true, if_false, val_pure]
    have l0 : l₃ = [] := List.length_eq_zero_iff.1 e2
    exact n.tied _ _ _ _ _ (h₂.move cz (h₂.1.grew (gr [] l0)) ⟨[], by rw [e1, ke'.1, l0]⟩ rfl)
  · simp only [if_true]
    rw [cover_congr (lv := 4) (lv' := 5) (by decide) (by decide)]
    obtain ⟨a0, rfl⟩ := List.length_eq_one_iff.1 e2
    have h₃ : Tied { s with near := (c'.gid, r.publicValues) :: s.near, pairs := cc, takes := s.takes + 1, count := s.count + 1 } t₃ Z Z' :=
      h₂.move cz (h₂.1.grewExtend (gr [a0] rfl)) ⟨[a0], by rw [e1, ke'.1]⟩ rfl
    rw [val_map, val_map]
    refine follow_le (asks_cover ..) (follow_and (follow_stays g (cover_nojoin ..) t₃ t₃ ⟨rfl, rfl, rfl, rfl⟩)
      (cover_same 5 _ _ _ _ _ (by decide))) h₃.2.off fun a t' W W' ⟨kw, sw⟩ cw => ?_
    exact (n.tied _ a.2 t' W W' (h₃.same cw kw sw)).trans (by rw [rest, rest, sw.2.2.2.1])
theorem step_all (wide : G.t < G.n) : ∀ x : Call T, Step x
  | .ora z => step_plain _ trivial | .name p => step_name p | .start i => step_plain _ trivial
  | .step i r => step_plain _ trivial | .recover i r => step_recover i r | .request a l x => step_plain _ trivial
  | .away i x => step_away i x | .publish k r q => step_plain _ trivial | .give a q ek => step_give wide a q ek
  | .take k r q l => step_take k r q l | .reload k r q b => step_reload k r q b | .other o w x => step_plain _ trivial
  | .bare k x => step_plain _ trivial
omit M in
theorem refused_quiet (x : Call T) : Asks Quiet (refused x) ∧ Asks NoJoin (refused x) := by
  cases x <;> first | exact ⟨trivial, trivial⟩ | exact ⟨⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩⟩
end Rime.Estimates.Repair.Moves.Zeroed
