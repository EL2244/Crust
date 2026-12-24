import OutsideTables.Proof.Wire.Ties.Facts
import OutsideTables.Proof.Wire.Gates.Shape

/-! # The last board: its first messages, and what a post keeps -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (leaves_bind leaves_all)
open Screens (Done Next mem_note)
open Gates (leaves_ite leaves_map)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {B : Board R} {j : p.Holder}

theorem leaves_mono {Q α : Type} {A : Q → Type} {P P' : α → Prop} {q : Prog Q A α} (h : Leaves P q) (m : ∀ a, P a → P' a) : Leaves P' q := by
  have := leaves_bind (f := pure) (P' := P') h m
  rwa [bind_pure] at this
theorem lock_send {l : Label R} (hj : j ∉ B.who l) (g : Prop) : (lockForm C Cs g).send j l B =
    sample (unif (Seeds p)) >>= fun e₀ => sample (unif l.Msg) >>= lockBy C Cs j l B e₀ := by
  cases l <;> (simp only [lockForm, fake_eq, if_neg hj, bind_assoc]; rfl)
theorem lock_again {l : Label R} (hj : j ∈ B.who l) (g : Prop) :
    Leaves (fun r => ∃ s, r.2 = { B with settled := s }) ((lockForm C Cs g).send j l B) := by
  cases l <;> (simp only [lockForm, fake_eq, if_pos hj, pure_bind]; exact fun _ => ⟨_, rfl⟩)

/-- The notes keep who has sent, and what. -/
def Still (M M' : Notes R) : Prop := M'.who = M.who ∧ M'.sent = M.sent
theorem Still.fold {ι : Type} {M M' : Notes R} (k : Still M M') {z : ι → Oracle R} (v : (t : ι) → (z t).Val) (L : List ι) :
    Still M (L.foldl (fun M t => M.put (z t) (v t)) M') := by
  induction L generalizing M' with
  | nil => exact k
  | cons a L ih => exact ih k
theorem closing_still {σ : Type} (W : Desk R) (M : Notes R) (l i c v v' e u) (f : σ → Option (Vec 5 Fq) × σ) (s : σ) :
    Leaves (fun r => Still M r.2.1) (closing C Cs W M l i c v v' e u (fun s => pure (f s)) s : Work R _) := by
  refine leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => ?_
  refine leaves_ite ⟨rfl, rfl⟩ (leaves_ite ⟨rfl, rfl⟩ ?_)
  rw [pure_bind]
  refine leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => ?_
  dsimp only
  split
  · refine leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => ?_
    exact Still.fold (M := M) ⟨rfl, rfl⟩ _ _
  · exact Still.fold (M := M) ⟨rfl, rfl⟩ _ _
theorem fakeWith_still {σ : Type} (W : Desk R) (M : Notes R) (l : Label R) (e v) (f : σ → Option (Vec 5 Fq) × σ) (s : σ) (u) :
    Leaves (fun r => r.2.1.who = update M.who l (insert j (M.who l)) ∧ r.2.1.sent = update M.sent l (update (M.sent l) j r.1))
      (fakeWith C Cs W M j l e v (fun s => pure (f s)) s u : Work R _) := by
  unfold fakeWith
  dsimp only
  split_ifs
  swap
  · exact ⟨rfl, rfl⟩
  refine leaves_bind (P := fun r => Still M r.2.1) (leaves_map ?_) fun r k => ⟨by rw [← k.1], by rw [← k.2]⟩
  cases l with
  | list l => exact leaves_bind (leaves_all _) fun _ _ => Still.fold (M := M) ⟨rfl, rfl⟩ _ _
  | mask => exact leaves_bind (leaves_all _) fun _ _ => ⟨rfl, rfl⟩
  | «open» => exact ⟨rfl, rfl⟩
  | answer l i c v' y => exact closing_still W M l i c v v' y u f s
  | respond => exact leaves_bind (leaves_all _) fun _ _ => ⟨rfl, rfl⟩
/-- The board after a first message. -/
def Noted (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (B : Board R) (j : p.Holder) (l : Label R) (B' : Board R) : Prop :=
  Tidy C Cs cap B' ∧ Next B B' ∧ ∃ m, Next (B.note j l m) B'
theorem lockBy_noted {l : Label R} (t : Tidy C Cs cap B) (a : B.Allows C Cs cap (.send j l)) (hj : j ∉ B.who l) (e₀ u) :
    Leaves (fun r => Noted C Cs cap B j l r.2) (lockBy C Cs j l B e₀ u) := by
  refine leaves_bind (fakeWith_still (f := fun s => (_, _)) ..) fun r k => ?_
  have := fun s => (t.note a r.1).congr (B' := { B with toNotes := r.2.1, released := r.2.2, settled := s }) k.1 k.2 rfl rfl rfl subset_rfl
  exact ⟨(this _).1, next_trans (Screens.next_note hj _) (this _).2, _, (this _).2⟩
theorem hear_still (M : Notes R) (z : Oracle R) (v) : Still M (M.hear z v) := by cases z <;> exact ⟨rfl, rfl⟩
theorem lock_tidy (t : Tidy C Cs cap B) (x : Post R) : Leaves (fun r => Tidy C Cs cap r.2 ∧ Next B r.2) (lock C Cs cap x B) := by
  have same : Tidy C Cs cap B ∧ Next B B := ⟨t, .refl B⟩
  have notes {M : Notes R} (k : Still B.toNotes M) : Tidy C Cs cap { B with toNotes := M } ∧ Next B { B with toNotes := M } :=
    t.congr k.1 k.2 rfl rfl rfl subset_rfl
  unfold lock board
  split_ifs with a
  swap
  · exact same
  cases x with
  | oracle z => exact leaves_bind (leaves_all _) fun _ _ => notes (hear_still ..)
  | mac | enrol | «show» => exact leaves_bind (leaves_all _) fun _ _ => same
  | key K =>
    have n : Next B { B with key := some K } := ⟨fun h => (h a).elim, fun _ _ => id, subset_rfl, fun _ => subset_rfl, fun _ _ _ => rfl⟩
    exact ⟨t.same n rfl ⟨fun b J h => ⟨(t.inv.jobs.fine b J h).1, nofun⟩, t.inv.jobs.count⟩, n⟩
  | seeds j l e =>
    refine leaves_map (leaves_map (leaves_mono (leaves_all _) fun c _ => notes ?_))
    generalize List.finRange _ = L
    suffices ∀ M, Still B.toNotes M → Still B.toNotes (L.foldl (fun M t => M.hear (.commit l.coin (p.keeper (.coin l.coin) t) (e t)) (c t)) M) from
      this _ ⟨rfl, rfl⟩
    induction L with
    | nil => exact fun _ k => k
    | cons a L ih => exact fun M k => ih _ k
  | hand b n J =>
    have n₁ := Screens.next_job B n J
    have w : (B.withJob n J).who = B.who := by unfold Board.withJob; split_ifs <;> rfl
    have t₁ := t.same n₁ w (t.inv.jobs.job a)
    refine leaves_map (leaves_map ?_)
    refine leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ =>
      leaves_bind (leaves_all _) fun _ _ => ?_
    refine And.imp_right (next_trans n₁) (t₁.congr ?_ ?_ ?_ ?_ ?_ ?_)
    exacts [rfl, rfl, rfl, rfl, rfl, Set.subset_insert _ _]
  | send j l =>
    by_cases hj : j ∈ B.who l
    · refine leaves_mono (lock_again hj False) fun r ⟨s, k⟩ => ?_
      rw [k]; exact t.congr rfl rfl rfl rfl rfl subset_rfl
    · show Leaves _ ((lockForm C Cs False).send j l B)
      rw [lock_send hj]
      refine fun e₀ u => ?_
      exact leaves_mono (lockBy_noted t a hj e₀ u) fun r k => ⟨k.1, k.2.1⟩

end OutsideTables.Wire.Ties
