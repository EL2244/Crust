import Rime.Witness.InnerControls.SignBase
import Rime.Witness.Live.All
open Common
noncomputable section
namespace Rime.Live.Sign.M
open Classical Function Common Finset Rime.Ctl Rime.Masked
open Shared.Games Shared.GamesRime
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept pointOf verdict
variable {ρ : Row} {c : ℕ} (hl : Rowed ρ) (y : Case ρ.n ρ.t c) {Qs : ℕ}
abbrev g1 (Qs : ℕ) : Group (setting ρ (Wd y.C y.h Qs)) := group fun _ => none
abbrev a1 (Qs : ℕ) := Sign.share (G := setting ρ (Wd y.C y.h Qs))
abbrev S0 (Qs : ℕ) : SignerSet (setting ρ (Wd y.C y.h Qs)) := ⟨y.S, y.quorum⟩
abbrev L0 (Qs : ℕ) : Fin ρ.n → Link ρ (Wd y.C y.h Qs) := fun _ => ⟨none, none⟩
abbrev R (Qs : ℕ) (w : Switch) (r : Room) :=
  Runs (T := signer ρ (Wd y.C y.h Qs)) (fun g a => Ctl.M.stepWith g a w) r hand (g1 y Qs) (a1 y Qs)
abbrev Has (Qs : ℕ) (w : Switch) := Control (signer ρ (Wd y.C y.h Qs)) fun g a => Ctl.M.stepWith g a w
def u (f : Seed) : Dig := B.take 64 f
abbrev vals (Qs : ℕ) := val hand (g1 y Qs) (a1 y Qs y.h) (u 0) 0
abbrev cont (Qs : ℕ) (cms b) := content hand (g1 y Qs) (S0 y Qs) cms 0 (msgOf b)
theorem mem0 : y.h ∈ y.S := ((y.mem _).1 y.first).1
variable {w : Switch} {r : Room} {L L' : Fin ρ.n → Link ρ (Wd y.C y.h Qs)} {l : List (Move (signer ρ (Wd y.C y.h Qs)))}
theorem real (t : R y Qs .all r L l L') : Runs (signer ρ (Wd y.C y.h Qs)).step r hand (g1 y Qs) (a1 y Qs) L l L' :=
  (funext fun g => funext fun a => same.2 ρ _ g a : (fun g a => Ctl.M.stepWith g a .all) = (signer ρ (Wd y.C y.h Qs)).step) ▸ t
theorem copy (w) (_ : R y Qs .all r L l L') : R y Qs w r L' [] L' := .nil _
theorem runO (hr : r.offer) (e : L y.h = ⟨none, none⟩) (t : R y Qs w r (update L y.h ⟨some (u 0), none⟩) l L') :
    R y Qs w r L (⟨y.h, .offer, some (u 0), [.offer]⟩ :: l) L' :=
  Runs.step (T := signer ρ (Wd y.C y.h Qs)) (st := fun g a => Ctl.M.stepWith g a w) y.h e
    (offers hand (g1 y Qs) (a1 y Qs y.h) w r hr none none 0) (Nat.le_succ 1) t
include hl in
theorem runC {o} (hr : r.offer ∧ r.commit) (e : L y.h = ⟨some (u 0), o⟩)
    (t : R y Qs w r (update L y.h ⟨if w.offer then some (u 1) else some (u 0), some ((u 0, 0), none)⟩) l L') :
    R y Qs w r L (⟨y.h, .commit (u 0) 0, some ((vals y Qs).commit, fun k => (cellOf (Common.image 0 (((vals y Qs).nonce k).getD 0))).wrap +
      (vals y Qs).pad k, u 1), [.offer, .commit]⟩ :: l) L' :=
  Runs.step (T := signer ρ (Wd y.C y.h Qs)) (st := fun g a => Ctl.M.stepWith g a w) y.h e
    (commits hand (g1 y Qs) (a1 y Qs y.h) w r hr (u 0) 0 o 1 fun j => (congrArg Option.isSome (val_nonce _ _ _ _ hl.width j)).trans rfl)
    (Nat.le_refl 2) t
theorem runR (cms b) {o s} (e : L y.h = ⟨o, some ((u 0, 0), s)⟩) (hs : w.once → s = none) (hm : w.listed → cms y.h = 0)
    (hr : w.cap → ∀ ct, r.bind ct) (t : R y Qs w r (update L y.h ⟨o, some ((u 0, 0), some (cont y Qs cms b))⟩) l L') :
    R y Qs w r L (⟨y.h, .reveal (u 0) (S0 y Qs) cms 0 [] (msgOf b), some (vals y Qs).sd, [.bind (S0 y Qs) 0 (format [] (msgOf b))]⟩ :: l) L' :=
  Runs.step (T := signer ρ (Wd y.C y.h Qs)) (st := fun g a => Ctl.M.stepWith g a w) y.h e
    (reveals hand (g1 y Qs) (a1 y Qs y.h) w r (u 0) 0 o s (S0 y Qs) cms 0 (msgOf b) hs (mem0 y)
      (fun x => (hm x).trans (val_cm (g1 y Qs) (a1 y Qs y.h) (u 0) 0).symm) hr) (Nat.le_succ 1) t
theorem pads_eq (cms b sd j) : (pads hand (g1 y Qs) (cont y Qs cms b) sd j).1 = if j ∈ y.S then B.take 64 (sd j) else cms j := by
  by_cases e : j ∈ y.S
  · rw [if_pos e]; unfold pads; rw [if_pos (show j ∈ (cont y Qs cms b).S.1 from e)]; rfl
  · rw [if_neg e]; unfold pads; rw [if_neg (show j ∉ (cont y Qs cms b).S.1 from e)]; rfl
theorem unanswered {vs} (n : ∀ m ∈ l, m.x matches .sign .. → m.r.isSome = false) {i u sd m ct pts} :
    ¬ Ctl.M.Answered (play vs l) i u sd m ct pts := fun ⟨_, _, _, e, _⟩ => absurd (n _ (move_of e).1 rfl) (by simp)
theorem handles_play {vs} : Ctl.M.handles (play vs l) = Ctl.M.handles (l.map Move.dealt) := by
  simp [Ctl.M.handles, play, setup, loads, List.filterMap_append, List.filterMap_map, comp_def]
theorem once {vs tb ct pts} (f : Single pts) (n : ∀ m ∈ l, m.x matches .sign .. → m.r.isSome → m.n = [.answer ct pts]) :
    ¬ Ctl.M.Twice tb (play vs l) := by
  rintro ⟨-, _, -, _, _, _, _, _, _, _, _, _, _, _, -, ⟨_, _, _, a, -⟩, ⟨_, _, _, b, -⟩, x, x', ne⟩
  cases n _ (move_of a).1 rfl rfl; cases n _ (move_of b).1 rfl rfl
  exact ne (congrArg _ (f _ _ _ x x'))
theorem u_ne : u 1 ≠ u 0 := take_ne
include hl
theorem runS (cms b sd) : ∃ z pts, ((z ⟨0, hl.pos⟩).isSome ∧ Single pts ∧ ∃ x, (0, List.replicate 64 (byte b) ++ w1Encode x) ∈ pts) ∧
    ∀ (w : Switch) {o L l L'}, (w.seeds → ∀ j, B.take 64 (sd j) = cms j) → L y.h = ⟨o, some ((u 0, 0), some (cont y 99 cms b))⟩ →
      R y 99 w free (update L y.h ⟨o, if w.spent then none else some ((u 0, 0), none)⟩) l L' →
      R y 99 w free L (⟨y.h, .sign (u 0) sd, some z, [.answer 0 pts]⟩ :: l) L' := by
  obtain ⟨z, pts, q, a, x, f⟩ := sign_fun (g1 y 99) (a1 y 99 y.h) (u 0) 0 hl.mem hl.width rfl (cont y 99 cms b) b
    (ev_mu _ _ (fun _ => rfl) _ _) sd ⟨0, hl.pos⟩
  refine ⟨z, pts, ⟨a, f, x⟩, fun w o L l L' h₁ e t => Runs.step (T := signer ρ (Wd y.C y.h 99))
    (st := fun g a => Ctl.M.stepWith g a w) y.h e (q w free o fun t j => ?_) (Nat.le_succ 1) t⟩
  rw [pads_eq]; split
  · exact h₁ t j
  · rfl
theorem ctl_offer : Has y 99 { Switch.all with offer := false } .equal fun tb l _ => Ctl.M.Twice tb l := by
  obtain ⟨r₁, p₁, ⟨a₁, f₁, x₁, b₁⟩, s₁⟩ := runS hl y 0 false 0
  obtain ⟨r₂, p₂, ⟨a₂, -, x₂, b₂⟩, s₂⟩ := runS hl y 0 true 0
  have h := runO y (w := .all) (r := free) (L := L0 y 99) rfl rfl (.nil _)
  have h₁ := h.next (runC hl y ⟨rfl, rfl⟩ (update_self ..) (runR y 0 false (update_self ..) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (s₁ _ (fun _ _ => take_zero ..) (update_self ..) (.nil _))))
  have h₁' := (copy y { Switch.all with offer := false } h).next (runC hl y ⟨rfl, rfl⟩ (update_self ..) (runR y 0 false (update_self ..)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (s₁ _ (fun _ _ => take_zero ..) (update_self ..) (.nil _))))
  have h₂ := h₁'.next (runC hl y ⟨rfl, rfl⟩ (update_self ..) (runR y 0 true (update_self ..) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (s₂ _ (fun _ _ => take_zero ..) (update_self ..) (.nil _))))
  refine control_free ⟨rfl, rfl, rfl⟩ ⟨y.C', y.part⟩ y.sub (hl.zero _) (fun _ _ => rfl) sess_support _ (real y h) (real y h₁) h₁' h₂ rfl (by simp) (by simp)
    (by simpa [Honest] using y.honest) (by simp) (.cons (update_self ..) (no_commit hand (g1 y 99) (a1 y 99 y.h) free _ _ _ _ u_ne) (.cons (update_self ..)
      (no_reveal hand (g1 y 99) (a1 y 99 y.h) free _ _ _ _ _ _ _ none fun _ e => by cases e) (.cons (update_self ..) (no_state hand (g1 y 99) (a1 y 99 y.h) free _ _ _) (.nil _))))
    ⟨alone y.h (by simp), 0, fun _ _ _ _ _ _ m => ?_, _, u 0, _, _, ⟨0, hl.pos⟩, _, _, _, _, _, _, ?_,
      ⟨_, _, _, (h.at h₁' h₂ (fun _ => none) 3 rfl :), a₁⟩, ⟨_, _, _, (h.at h₁' h₂ (fun _ => none) 6 rfl :), a₂⟩, b₁, b₂, ?_⟩ (once y (ct := 0) f₁ (by simp [Move.no]))
  · have := List.mem_map_of_mem (f := (·.x)) (move_of m).1; simp at this; exact this.2
  · rw [handles_play]; show List.count (u 0) [u 0, u 1, u 1] = 1; simp [u_ne]
  · rw [challenge_eq fun _ => rfl, challenge_eq fun _ => rfl]; exact chal_ne
theorem ctl_spent : Has y 99 { Switch.all with spent := false } .equal fun tb l _ => Ctl.M.Twice tb l := by
  obtain ⟨r₁, p₁, ⟨a₁, f₁, x₁, b₁⟩, s₁⟩ := runS hl y 0 false 0
  obtain ⟨r₂, p₂, ⟨a₂, -, x₂, b₂⟩, s₂⟩ := runS hl y 0 true 0
  have h := runO y (w := .all) (r := free) (L := L0 y 99) rfl rfl (runC hl y ⟨rfl, rfl⟩ (update_self ..)
    (runR y 0 false (update_self ..) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (.nil _)))
  have h₁ := h.next (s₁ _ (fun _ _ => take_zero ..) (update_self ..) (.nil _))
  have h₁' := (copy y { Switch.all with spent := false } h).next (s₁ _ (fun _ _ => take_zero ..) (update_self ..) (.nil _))
  have h₂ := h₁'.next (runR y 0 true (update_self ..) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (s₂ _ (fun _ _ => take_zero ..) (update_self ..) (.nil _)))
  refine control_free ⟨rfl, rfl, rfl⟩ ⟨y.C', y.part⟩ y.sub (hl.zero _) (fun _ _ => rfl) sess_support _ (real y h) (real y h₁) h₁' h₂ rfl (by simp) (by simp)
    (by simpa [Honest] using y.honest) (by simp) (.cons (update_self ..)
      (no_reveal hand (g1 y 99) (a1 y 99 y.h) free _ _ _ _ _ _ _ none fun _ e => by cases e) (.cons (update_self ..) (no_state hand (g1 y 99) (a1 y 99 y.h) free _ _ _) (.nil _)))
    ⟨alone y.h (by simp), 0, fun _ _ _ _ _ _ m => ?_, _, u 0, _, _, ⟨0, hl.pos⟩, _, _, _, _, _, _, ?_,
      ⟨_, _, _, (h.at h₁' h₂ (fun _ => none) 3 rfl :), a₁⟩, ⟨_, _, _, (h.at h₁' h₂ (fun _ => none) 5 rfl :), a₂⟩, b₁, b₂, ?_⟩ (once y (ct := 0) f₁ (by simp [Move.no]))
  · have := List.mem_map_of_mem (f := (·.x)) (move_of m).1; simp at this; exact this.2
  · rw [handles_play]; show List.count (u 0) [u 0, u 1] = 1; simp [u_ne]
  · rw [challenge_eq fun _ => rfl, challenge_eq fun _ => rfl]; exact chal_ne
theorem ctl_once : Has y 99 { Switch.all with once := false } .empty fun _ l log => Ctl.M.Rebound l log := by
  have h := runO y (w := .all) (r := free) (L := L0 y 99) rfl rfl (runC hl y ⟨rfl, rfl⟩ (update_self ..)
    (runR y 0 false (update_self ..) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (.nil _)))
  have h₁' := copy y { Switch.all with once := false } h
  have h₂ := h₁'.next (runR y 0 true (update_self ..) (fun e => by cases e) (fun _ => rfl) (fun _ _ => rfl) (.nil _))
  refine control_free ⟨rfl, rfl, rfl⟩ ⟨y.C', y.part⟩ y.sub (hl.zero _) (fun _ _ => rfl) sess_support _ (real y h) (.nil _) h₁' h₂ ⟨rfl, rfl⟩ (by simp) (by simp)
    (by simpa [Honest] using y.honest) (by simp) (.cons (update_self ..)
      (no_reveal hand (g1 y 99) (a1 y 99 y.h) free _ _ _ _ _ _ _ (some (_, some _)) fun _ e => by cases e) (.nil _))
    ⟨by simp [play, setup, loads, Move.dealt, List.countP_map, comp_def], _, _, _, _, _, _, _, _, rfl, by decide⟩ ?_
  rintro ⟨-, _, _, _, _, _, _, _, _, e, -⟩; simp [logOf] at e
theorem ctl_seeds : Has y 99 { Switch.all with seeds := false } .empty Ctl.M.Swapped := by
  obtain ⟨r₂, p₂, ⟨a₂, -⟩, s₂⟩ := runS hl y 0 false 1
  have h := runO y (w := .all) (r := free) (L := L0 y 99) rfl rfl (runC hl y ⟨rfl, rfl⟩ (update_self ..)
    (runR y 0 false (update_self ..) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (.nil _)))
  have h₁' := copy y { Switch.all with seeds := false } h
  have h₂ := h₁'.next (s₂ _ (fun e => by cases e) (update_self ..) (.nil _))
  refine control_free ⟨rfl, rfl, rfl⟩ ⟨y.C', y.part⟩ y.sub (hl.zero _) (fun _ _ => rfl) sess_support _ (real y h) (.nil _) h₁' h₂ ⟨rfl, rfl⟩ (by simp) (by simp)
    (by simpa [Honest] using y.honest) (by simp) (.cons (update_self ..) (no_sign hand (g1 y 99) (a1 y 99 y.h) free (u 0, 0) _ _ _ fun e => take_ne ?_) (.nil _))
    ⟨_, _, _, _, _, _, y.h, _, _, _, S0 y 99, _, _, _, _, _, format [] (msgOf false), ⟨_, _, _, (h.at h₁' h₂ (fun _ => none) 3 rfl :), a₂⟩,
      (h.at h₁' h₂ (fun _ => none) 2 rfl :), by simp [logOf], fun _ => ?_⟩
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, _⟩ => unanswered y (by simp [Move.no]) a
  · have := e y.h
    rw [pads_eq, if_pos (mem0 y)] at this
    exact this.trans (take_zero ..).symm
  · simpa [tableOf, hand, sess, val_sd] using take_ne
theorem ctl_listed : Has y 99 { Switch.all with listed := false } .empty Ctl.M.Swapped := by
  obtain ⟨r₂, p₂, ⟨a₂, -⟩, s₂⟩ := runS hl y (fun _ => B.take 64 (1 : Seed)) false 1
  have h := runO y (w := .all) (r := free) (L := L0 y 99) rfl rfl (runC hl y ⟨rfl, rfl⟩ (update_self ..) (.nil _))
  have h₁' := copy y { Switch.all with listed := false } h
  have h₂ := h₁'.next (runR y (fun _ => B.take 64 (1 : Seed)) false (update_self ..) (fun _ => rfl) (fun e => by cases e)
    (fun _ _ => rfl) (s₂ _ (fun _ _ => rfl) (update_self ..) (.nil _)))
  refine control_free ⟨rfl, rfl, rfl⟩ ⟨y.C', y.part⟩ y.sub (hl.zero _) (fun _ _ => rfl) sess_support _ (real y h) (.nil _) h₁' h₂ ⟨rfl, rfl⟩ (by simp) (by simp)
    (by simpa [Honest] using y.honest) (by simp) (.cons (update_self ..) (no_listed hand (g1 y 99) (a1 y 99 y.h) free (u 0) 0 (S0 y 99)
      (fun _ => B.take 64 (1 : Seed)) 0 (msgOf false) (some (u 1)) (mem0 y) (.inl fun e => take_ne
        ((e.trans (val_cm (g1 y 99) (a1 y 99 y.h) (u 0) 0)).trans (take_zero 64 48).symm)))
      (.cons (update_self ..) (no_state hand (g1 y 99) (a1 y 99 y.h) free _ _ _) (.nil _)))
    ⟨_, _, _, _, _, _, y.h, _, _, _, S0 y 99, _, _, _, _, _, format [] (msgOf false), ⟨_, _, _, (h.at h₁' h₂ (fun _ => none) 3 rfl :), a₂⟩,
      (h.at h₁' h₂ (fun _ => none) 2 rfl :), by simp [logOf], fun _ => ?_⟩
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, _⟩ => unanswered y (by simp [Move.no]) a
  simpa [tableOf, hand, sess, val_sd] using take_ne
theorem ctl_cap : Has y 0 { Switch.all with cap := false } .empty Over := by
  have h := runO y (w := .all) (r := shut) (L := L0 y 0) rfl rfl (runC hl y ⟨rfl, rfl⟩ (update_self ..) (.nil _))
  have h₁' := copy y { Switch.all with cap := false } h
  have h₂ := h₁'.next (runR y 0 false (update_self ..) (fun _ => rfl) (fun _ => rfl) (fun e => by cases e) (.nil _))
  have room (n : List (Move (signer ρ (Wd y.C y.h 0)))) (m m') (e : m.n = [.offer] ∧ m'.n = [.offer, .commit]) (p : n <+: [m, m']) :
      room ((logOf n).map (0, ·)) 0 = shut := by
    refine room_shut rfl rfl rfl _ ?_ ?_ <;> simp only [List.prefix_cons_iff, List.prefix_nil] at p <;>
      rcases p with rfl | ⟨_, rfl, rfl | ⟨_, rfl, rfl⟩⟩ <;> simp [logOf, e.1, e.2, sessionIds]
  exact control_of ⟨y.C', y.part⟩ y.sub (hl.zero _) (fun _ _ => rfl) sess_support _ (real y h) (.nil _) h₁' h₂ ⟨rfl, rfl⟩
    (by simp) (by simp) (by simpa [Honest] using y.honest) (fun n p => room n _ _ ⟨rfl, rfl⟩ p)
    (fun n p q => room n _ _ ⟨rfl, rfl⟩ ((List.prefix_concat_iff.1 p).resolve_left q))
    (.cons (update_self ..) (no_listed hand (g1 y 0) (a1 y 0 y.h) shut (u 0) 0 (S0 y 0) 0 0 (msgOf false) (some (u 1)) (mem0 y)
      (.inr fun _ => rfl)) (.nil _)) (by simp [Over, logOf, sessionIds]) (by simp [Over, logOf, sessionIds])
end Rime.Live.Sign.M
