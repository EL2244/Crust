import MoulinUnaided.Proof.Shared.NetBase
import MoulinUnaided.Proof.Shared.NetBook
import MoulinUnaided.Proof.Whole.Channels.LateRingBook
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded.Ring
open Classical Finset Function MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.Ring
open MoulinUnaided.Whole.DigestLayer.Ring (tasks see Ties quiet heard sent_step went_step tie_step)
open _root_.Common (Tab)
open _root_.Common (Game Nothing)
open MoulinUnaided.Whole.BaseView (Can)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {S : Says G It} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {view : Λ.σ → View G It} {Tie : List (Moulin.Engine.Task G) → Λ.σ → Prop}
  {b : Book G It} {v v' : View G It} {s : Λ.σ}

variable (I A S nb B view Tie) in
def eye : Eye (net (I := I) A S B) (Book G It × Λ.σ) where
  Good z := ¬ z.1.1.Lost A B ∧ z.1.1.Sound A nb B ∧ Ring.Sent z.1.1 ∧ Tie (tasks z.1.1) z.2
  lost z := z.1.1.Lost A B
  see z := see Pad Share Long z.1.1
  aim z x := aim A B S z.1 (view z.2) x
  head d := d.1
theorem aimed_at (hG : G.Ok) (hs : b.1.Sound A nb B) (hl : ¬ b.1.Lost A B) {x a} (ha : aim A B S b (view s) x = some a) :
    Aimed (T := chained G It Pad Share Long) (·.1) (see Pad Share Long b.1) a := by
  have h := aimed (I := I) (Good := fun _ => True) (Has := fun _ _ _ => True) (T := fun _ => none) hG hs hl ha
  refine ⟨h.born, fun d y e r hr => ?_⟩
  have : b.1.root d = some (a.task, r) := (h.test _ d y e r hr).1
  unfold Book.root at this
  split_ifs at this
  exact (Prod.mk.inj (Option.some.inj this)).2.symm
theorem went_aim {x done m m'} (h : Went m (b.1.aim A B v x.bare) done m') : Went m (aim A B S b v x) done m' := by
  rcases aim_cases (A := A) (S := S) (b := b) (v := v) x with e | ⟨r, j, y, st, st', -, e, e', h1, h2, -⟩
  · rw [e]; exact h
  rw [e']
  rw [e] at h
  generalize ha : some (Aim.mk y.1 j y.2.1.task st) = a at h
  cases h with
  | still k1 k2 => exact .still k1 k2 fun _ e _ _ q => by cases e; cases q; exact h2.elim
  | started q | first q | gated q => cases ha; cases q; exact h1.elim
variable {o N x n off y}
theorem note_gates : (note A B S b v v' o N x).2.1.gates = (b.1.note A B v v' o N x.bare).2.gates := by
  cases x with
  | net r j x =>
    simp only [note, Book.note, Turn.bare]
    rcases o with _ | o; · rfl
    rcases b.1.through v r j with _ | y; · rfl
    simp only [Option.bind_some]
    split_ifs
    any_goals rfl
    cases later y.2.1.task j (v'.items r j).length <;> rfl
  | relay r j l g last x =>
    simp only [note, Book.note, Turn.bare]
    rcases b.1.through v r j with _ | y; · rfl
    simp only [Option.elim_some]
    split_ifs <;> rfl
  | _ => rfl
theorem pass_step (hG : G.Ok) (hT : Ties B view Tie) {T r} (hr : r ∈ (passing A S nb view x off ((b, s), T)).support)
    (hg : (eye I A S nb B view Tie).Good (b, s)) : r.2.1.1.1.Lost A B ∨ (eye I A S nb B view Tie).Good r.2.1 ∧
      Went (see Pad Share Long b.1) (aim A B S b (view s) x) r.1.2 (see Pad Share Long r.2.1.1.1) := by
  refine (Classical.em _).imp_right fun hl => ?_
  rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, ho, N, rfl⟩
  · exact ⟨hg, quiet _ _⟩
  have tie : Tie (tasks (note A B S b (view s) (view o.2.1) o.1 N x).2.1) o.2.1 := by
    rw [tasks, note_gates]; exact tie_step hT hg.2.2.2 hd ho
  have le := note_le (A := A) (S := S) (b := b) (v := view s) (v' := view o.2.1) o.1 N x
  dsimp only [eye] at hl ⊢
  rcases note_cases (A := A) (S := S) (b := b) (v := view s) (v' := view o.2.1) o.1 N x with e | h
  · have hn := noting (A := A) (B := B) (b := b.1) (v := view s) (v' := view o.2.1) o.1 N x.bare
    rw [e] at hl tie ⊢
    exact ⟨⟨hl, hn.sound hg.2.1 hd, sent_step hg.2.2.1 hn, tie⟩, went_aim (went_step hG hg.2.1 hd hn hl)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, e, -, ha, hp, -⟩ := h.echoes hd
  rw [show (note A B S b (view s) (view o.2.1) o.1 N x).2.1 = _ from congrArg Prod.snd e] at hl tie le ⊢
  rw [show (note A B S b (view s) (view o.2.1) o.1 N x).1 = _ from (congrArg Prod.fst e :)]
  exact ⟨⟨hl, hg.2.1.same le rfl rfl rfl, List.forall_mem_cons.2 ⟨nofun, hg.2.2.1⟩, tie⟩,
    went_aim (.still nofun nofun fun a ha' _ _ e => by cases ha.symm.trans ha'; cases e; exact hp.elim)⟩
end MoulinUnaided.Whole.DigestLayer.Seeded.Ring
