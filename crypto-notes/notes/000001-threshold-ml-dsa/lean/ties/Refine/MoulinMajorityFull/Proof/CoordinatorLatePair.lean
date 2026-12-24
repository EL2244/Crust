import Refine.MoulinMajorityFull.Proof.CoordinatorLateMain
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Committed
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {γ δ : Type} {t : MoulinMajority.Task G} {i : Party G} {w : Prop} {E : Option γ → δ → Prop} {e : ℕ}
  (ne : t.parties.Nonempty) (hi : i ∈ t.parties)
include ne hi

theorem pair_list {x step} {k : (ℕ → Vals) → PostCommit G γ} {k' : (ℕ → Vals) → PostCommit G δ} (he : e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 18)
    (gv : e = 3 → ∃ y, step = .testValue y) (h : ∀ c, Pair t w E (e + 1) (k c) (k' c)) :
    Pair t w E e (.send (listFlight t i x step) fun _ l => (fit G.point t.parties t.f l).elim .fail k)
      (.send (listFlight t i x step) fun _ l => (fit G.point t.parties t.f l).elim .fail k') := by
  refine .send (by omega) ne.ne_empty ⟨nofun, by omega⟩ (by omega) gv fun _ l u => ?_
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (u (decide_eq_true hi))
  rw [hc]; exact h c
theorem pair_opened {x step} {k : Vals → PostCommit G γ} {k' : Vals → PostCommit G δ} (he : e = 3 ∨ e = 4) (gv : e = 3 → ∃ y, step = .testValue y)
    (h : ∀ v, Pair t w E (e + 1) (k v) (k' v)) : Pair t w E e (openChecked t i x step >>= k) (openChecked t i x step >>= k') := by
  simp only [opened_bind]
  exact pair_list ne hi (by omega) gv fun c => h _
theorem pair_spread {n x step} {k : Vals × Vals → PostCommit G γ} {k' : Vals × Vals → PostCommit G δ} (he : e = 1 ∨ e = 17)
    (h : ∀ v, Pair t w E (e + 2) (k v) (k' v)) : Pair t w E e (openBatched t i n x 0 step >>= k) (openBatched t i n x 0 step >>= k') := by
  simp only [spread_bind]
  refine .send (by omega) ne.ne_empty ⟨fun _ => he, fun _ => rfl⟩ (by omega) (by omega) fun _ l u => ?_
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (u rfl)
  rw [hc]
  exact pair_list ne hi (by omega) (by omega) fun c => h _
theorem pair_load (key word) {told : ℕ → Option (ℕ → Moulin.Fp)} (few : ∀ τ, told τ ≠ none → τ < 32) :
    Pair t False (fun o p => o = some p ∧ ∀ τ, p.image τ ≠ none → τ < 32) 17 (openMaskedKey t i key word told) (openMaskedKey t i key word told) := by
  rw [loading_eq]
  refine pair_spread ne hi (.inr rfl) fun _ => .ask fun _ => .done (by omega) (by omega) ⟨rfl, fun τ h => few τ fun z => h ?_⟩
  simp only [z, Option.map_none]
omit ne hi in
def hereRest (t : MoulinMajority.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) : PostCommit G Bool :=
  openBatched t i (0, 1536 * ts.length) (signW p.A ts) 0 (.w p.A (p.on ts)) >>= fun z =>
    .ask (.offsets t.row p.A mu (tildes p ts z.1)) fun pick =>
      let c (τ : ℕ) : Option Shared.Gauss.Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
      if live = [] then .done false else openChecked t i (gvPoints t p.maskedKey c live) (.testValue c) >>= fun v =>
        openChecked t i (accPoints t live (gvOf live v)) (.accept (gvOf live v)) >>= fun acc =>
          let taken := live.filter fun τ => (acc (live.idxOf τ)).1 = 1
          if taken = [] then .done false else
            .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (signZ c o τ)) } } fun _ _ => .fail
omit ne hi in
theorem signingHere_eq (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : signingHere t i p ts m = .ask (.spend p.key p.A m) fun mu =>
    .send { echo := t.parties } fun _ _ => hereRest t i p ts mu := rfl
theorem pair_online (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) : Pair t True (fun _ _ => True) 1
    (openBatched t i (0, 1536 * ts.length) (signW p.A ts) 0 (.w p.A (p.on ts)) >>= signGv t i p ts mu) (hereRest t i p ts mu) := by
  refine pair_spread ne hi (.inl rfl) fun z => .ask fun pick => ?_
  show Pair t True _ 3 (require _ >>= fun _ => openChecked t i _ _ >>= signAcc t i _ _) _
  rw [st_require_bind]
  dsimp only
  generalize List.filter _ ts = live
  by_cases a : live = []
  · rw [if_neg (not_not.2 a), if_pos a]; exact .fail (by omega) (by omega) trivial
  rw [if_pos a, if_neg a]
  refine pair_opened ne hi (.inl rfl) (fun _ => ⟨_, rfl⟩) fun v => pair_opened ne hi (.inr rfl) nofun fun acc => ?_
  show Pair t True _ 5 (require _ >>= fun _ => .send _ _) _
  rw [st_require_bind]
  generalize List.filter _ live = taken
  by_cases b : taken = []
  · rw [if_neg (not_not.2 b), if_pos b]; exact .fail (by omega) (by omega) trivial
  · rw [if_pos b, if_neg b]; exact .last trivial rfl
end Refine.MoulinMajorityFull.Coordinator.Committed
