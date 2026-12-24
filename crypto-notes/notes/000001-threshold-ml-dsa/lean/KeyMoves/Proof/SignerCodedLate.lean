import KeyMoves.Proof.SignerCodedSeen

/-! # The late games of all books are one late game -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Common.Ladder Function Classical MoulinTables
open MoulinCores (Chal bits)
open Nat (pair unpair)
open scoped ENNReal
variable {p : Profile} {rank : Mat → Moulin.Digits → Fin 16 → Fin 8192}

theorem mean_two {α β γ : Type} (l : PMF α) {f : α → β} {g : α → γ} {φ ψ} (h : ∀ a, φ (f a) ≤ ψ (g a)) : mean (f <$> l) φ ≤ mean (g <$> l) ψ := by
  rw [mean_map', mean_map']; exact mean_mono _ fun a _ => h a
theorem Holds.answer {b : Slot p rank} {t : Seen₃ p} {S : Whole rank} (h : Holds b t S) {Q} {x : Use₃ p} (al : t.Rules Q x) (ball) (key : Key)
    (φ : x.Shown × Option (Seen₃ p) → ℝ≥0∞) (ψ : (b.send x).Shown × Option (Whole rank) → ℝ≥0∞) (lost : ∀ y, φ (y, none) = 0)
    (next : ∀ r w o, φ ((r, w), some (t.note x r o)) ≤ ψ ((b.forth x r, w), some (S.note (b.send x) (b.forth x r) o))) :
    mean (lateAnswer ball key.pub (keyed _ key.2) x t) φ ≤ mean (lateAnswer ball key.pub (keyed mixed key.2) (b.send x) S) ψ := by
  cases x with
  | key | coin | commit | mask => exact mean_two _ fun _ => next _ _ _
  | nonce | kit => simp only [lateAnswer, Slot.send, Functor.map_map]; exact mean_two _ fun _ => next _ _ _
  | plus κ l i =>
    have e : S.plus κ (b.list l) i = t.plus κ l i := congrArg (Option.elim · _ _) (h.shifts (κ, l, i))
    simp only [lateAnswer, Slot.send, e]; exact mean_two _ fun _ => next _ _ _
  | complete l =>
    have e (κ) : S.Guessed κ (b.list l) ↔ t.Guessed κ l := exists_congr fun i => (h.shifts (κ, l, i)).congr_left.not
    simp only [lateAnswer, Slot.send, e]
    refine (mean_bind' ..).trans_le (le_trans (mean_mono _ fun κ _ => ?_) (mean_bind' ..).ge)
    split_ifs
    · rw [mean_pure', lost]; exact zero_le
    · rw [show (b.list l).positions = l.positions.map (place b.c) from rfl, b.openAll_eq]
      exact mean_two _ fun _ => next _ _ _
  | verdict a κ c D =>
    obtain ⟨-, e, ⟨w, -⟩, -⟩ := al
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 (h.homed κ (by rw [w]; nofun))
    have e₁ : S.face (pair b.c κ) = ⟨b.size, t.face κ⟩ := by rw [Seen.face, Seen.face, h.faces, hf]; rfl
    have e₂ : fit b.size (S.cover (pair b.c a)) = t.cover a := by
      rw [Seen.cover, Seen.cover, h.covers]
      cases t.covers a
      exacts [fit_least _, fit_same ..]
    have e₃ : S.commit (pair b.c a) = t.commit a := by rw [Seen.commit, Seen.commit, h.commits]
    have e₄ (z) : S.finish key.pub (pair b.c a) c z = t.finish key.pub a c z := by cases z <;> simp only [Seen.finish, e₃]
    simp only [lateAnswer, Slot.send, e₁, keyed_mixed, e₂, e₃, e₄]
    exact mean_two _ fun _ => next _ _ _

variable {ι : Type} {s : ι → KeyMoves.Crew} (N : Counts) (ball : Seed → Out) (key : Key)
abbrev lates (s : ι → KeyMoves.Crew) := joint fun i => through (late (p := (s i).p) N ball key.pub (keyed _ key.2))
theorem lates_lost (D : Viewer s) {z : (i : ι) → Option (Seen₃ (s i).p)} {i} (e : z i = none) : worth (lates N ball key s) (fun z => ∀ i, z i ≠ none) D z = 0 := by
  refine le_zero_iff.1 (mean_le _ fun r hr => (ind_neg fun w => w.2 i ?_).le)
  refine lawWith_inv (Inv := fun z => z i = none) (fun x z e r hr => ?_) D e r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  by_cases n : i = x.1
  · subst n
    rw [e] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rw [(PMF.mem_support_pure_iff ..).1 hw]; simp only [update_self]
  · exact (update_of_ne n ..).trans e

variable (b : (i : ι) → Slot (s i).p rank) {T : Set ι} (inj : ∀ i ∈ T, ∀ j ∈ T, (b i).c = (b j).c → i = j)
include inj in
theorem lates_le (D : Viewer s) (z : (i : ι) → Option (Seen₃ (s i).p)) (S : Whole rank) (K : Set Name) (a n : ℕ) (only : Only (·.1 ∈ T) D)
    (ha : Law.Calls (commits s) D a) (hn : Law.Calls (fun _ => true) D n) (tries : S.tries + a ≤ N.tries) (calls : S.calls + n ≤ N.calls)
    (holds : ∀ i ∈ T, ∀ t, z i = some t → Holds (b i) t S) (own : Owned S) (made : ∀ κ, S.faces κ ≠ none → κ ∈ K) :
    worth (lates N ball key s) (fun z => ∀ i, z i ≠ none) D z ≤ worth (late N ball key.pub (keyed mixed key.2)) (· ≠ none) (coded b D K) (some S) := by
  induction D generalizing z S K a n with
  | ret w => rw [coded, worth_ret, worth_ret]; exact ind_mono fun e => ⟨e.1, nofun⟩
  | draw q k ih =>
    rw [coded, worth_draw, worth_draw]
    exact mean_mono _ fun y hy => ih y z S K a n (only y hy) (ha y hy) (hn y hy) tries calls holds own made
  | ask x k ih =>
    obtain ⟨i, x⟩ := x
    cases e : z i with
    | none => rw [lates_lost N ball key _ e]; exact zero_le
    | some t =>
      have h := holds i only.1 t e
      rw [worth_ask]
      simp only [joint, through, mean_map', e, late, guarded]
      split_ifs with al
      swap
      · rw [mean_pure', lates_lost N ball key _ (update_self ..)]; exact zero_le
      have one : 1 ≤ n := hn.1
      have al' : S.Allows N ((b i).send x.use) := ⟨h.rules own al.1 fun ⟨_, _, w⟩ => by
        have : 1 ≤ a := by have := ha.1; cases x <;> first | exact this | cases w
        omega, by omega⟩
      have ready : Ready K ((b i).send x.use) := by
        have := al'.1
        cases x <;> first | trivial | exact fun y hy => made _ (this.2.2.2.2 y hy).2.1
      rw [coded, if_pos ready, worth_ask, guarded, if_pos al']
      refine h.answer al.1 ball key _ _ (fun y => lates_lost N ball key _ (update_self ..)) fun r w o => ?_
      rw [Slot.back_forth]
      refine ih _ _ _ _ _ _ (only.2 _) (ha.2 _) (hn.2 _) ?_ ?_ (fun j hj u w => ?_) (own.note _ _ _) ?_
      · have := ha.1
        cases x <;> first | exact tries | (show S.tries + 1 + (a - 1) ≤ _; have : 1 ≤ a := this; omega)
      · show S.calls + 1 + (n - 1) ≤ _; omega
      · by_cases c : j = i
        · subst c
          rw [update_self] at w; cases w
          exact h.note al.1 r o
        · rw [update_of_ne c] at w
          exact (holds j hj u w).apart (fun z => c (inj j hj i only.1 z)) (h.out ..)
      · intro κ w
        cases x
        case kit κ' v =>
          by_cases c : κ = pair (b i).c κ'
          exacts [.inl c, .inr (made κ fun z => w ((update_of_ne c ..).trans z))]
        all_goals exact made κ w

end ManyBooks
