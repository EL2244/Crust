-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatPackLe`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatParts
import MoulinHelped.Adaptive.Static.Proof.Check.Sized
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckMix
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSemFour
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSolveAll
import MoulinHelped.Adaptive.Static.Proof.Packed.StopRun
open Cost MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G}

theorem after_zero (h : t.slots = 0) : t.afterCommit = t := by
  rcases t with _ | ⟨S, key, K, _ | _, w, T⟩ | _ <;> first | rfl | cases h
theorem after_batch (h : ¬ t.slots = 0) : ∃ S key K, t = .batch S key K ∧ t.afterCommit = .batch t.holders key ⟨t.attempts, 0, 0, signerPoints t⟩ := by
  rcases t with _ | ⟨S, key, K, _ | _, w, T⟩ | _ <;> first | exact absurd rfl h | exact ⟨_, _, _, rfl, rfl⟩
theorem after_old (t : Task G) : t.afterCommit.parties = t.holders := by rcases t with _ | ⟨S, key, K, _ | _, w, T⟩ | _ <;> rfl
theorem after_new (t : Task G) : t.afterCommit.receivers = t.receivers := by rcases t with _ | ⟨S, key, K, _ | _, w, T⟩ | _ <;> rfl
theorem after_home (t : Task G) : t.afterCommit.committee = t.committee := by rcases t with _ | ⟨S, key, K, _ | _, w, T⟩ | _ <;> rfl
theorem after_k (t : Task G) : t.afterCommit.slots = 0 := by rcases t with _ | ⟨S, key, K, _ | _, w, T⟩ | _ <;> rfl
theorem after_f (t : Task G) : t.afterCommit.f = t.f := by rw [Task.f, after_home, Task.f]
theorem new_of_packed (h : ¬ t.slots = 0) : t.receivers = ∅ := by obtain ⟨_, _, _, rfl, -⟩ := after_batch h; rfl
theorem packSeats_sub {x : Bool} {j : Party G} (h : j ∈ dealtTo t x) : j ∈ t.parties := by
  unfold dealtTo at h; rw [mem_sort] at h; split_ifs at h; exacts [holders_sub t h, h]
theorem opened_sub {x : Bool} {g : ℕ} {j : Party G} (h : j ∈ openParties t x g) : j ∈ dealtTo t x :=
  List.mem_rotate.1 (List.mem_of_mem_take h)
theorem opened_nodup (t : Task G) (x : Bool) (g : ℕ) : (openParties t x g).Nodup :=
  (List.nodup_rotate.2 (sort_nodup ..)).sublist (List.take_sublist ..)
theorem told_sub {x : Bool} {g : ℕ} {i j : Party G} (h : j ∈ toldParties t x i g) : j ∈ openParties t x g := by
  unfold toldParties at h; dsimp only at h; split_ifs at h; exacts [List.mem_of_mem_erase h, List.mem_of_mem_tail h, h]
variable [Fair G]
theorem after_ok (h : t.Ok) : t.afterCommit.Ok := by
  by_cases e : t.slots = 0
  · rwa [after_zero e]
  have u := card_holders h; have := pack_cases h; have m := holders_many h; rw [if_neg e] at u
  have g : t.holders ⊆ G.members t.committee := (holders_sub t).trans h.1
  have hold := signers_hold t
  obtain ⟨S, key, K, rfl, e'⟩ := after_batch e
  rw [e']
  refine ⟨g, card_pos.1 (by change 0 < #(Task.holders _); omega), ⟨by change G.minBatch (Task.committee (.batch S key K)) ≤ #(Task.holders _); omega,
    h.2.2.1.2.1, fun x q => ?_⟩, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨j, a, rfl⟩ := mem_image.1 (h.2.2.1.2.2 q)
  exact mem_image_of_mem _ (hold (mem_signers.2 ⟨a, q⟩))
theorem after_keyed (h : keyed t) : keyed t.afterCommit := by rcases t with _ | ⟨S, key, K, _ | _, w, T⟩ | _ <;> exact h
theorem length_packSeats (h : t.Ok) (x : Bool) : (dealtTo t x).length ≤ 128 := by
  have := card_old h; have := card_le_card (holders_sub t); unfold dealtTo; rw [length_sort]; split_ifs <;> omega

omit [Fair G] in
theorem mul_per (x y : ℕ) : y * ceilDiv x y ≤ x + y - 1 := Nat.mul_div_le ..
theorem audits_le (h : t.Ok) : t.audits ≤ 32 := by have := tries_le h; unfold Task.audits; split_ifs <;> omega
theorem cands_le (h : t.Ok) : t.candidates ≤ 64 := by have := tries_le h; have := audits_le h; unfold Task.candidates; omega
theorem cands_packed (h : t.Ok) (e : ¬ t.slots = 0) : t.audits ≤ 8 ∧ t.candidates ≤ 40 := by
  have := tries_le h; unfold Task.candidates Task.audits; rw [if_neg e]; omega
namespace Pk
open MoulinHelped.Adaptive.Packed
theorem packed_cap (e : ¬ t.slots = 0) : t.cap.1 = 1 := by rcases t with _ | ⟨S, key, K, _ | _, w, T⟩ | _ <;> first | rfl | exact absurd rfl e
theorem d_le (h : t.Ok) : deg t ≤ 63 := by have := pack_cases h; have := card_old h; have := task_f h; unfold deg; omega
theorem degree_le (h : t.Ok) (x : Bool) : degree t x ≤ 63 := by have := d_le h; have := task_f h; unfold degree; split_ifs <;> omega
theorem width_le (h : t.Ok) (c : t.cap.1 ≠ 2) : 2 ≤ Packed.width t ∧ 2 * t.slots ≤ Packed.width t ∧ Packed.width t ≤ 127 := by
  have := pack_cases h; have := card_old h; have := task_f h; have := this.2.2.2 c; unfold Packed.width; omega
theorem width_most (h : t.Ok) : Packed.width t ≤ 127 := by have := card_old h; have := task_f h; unfold Packed.width; omega
omit [Fair G] in
theorem per_zero (y : ℕ) : ceilDiv 0 y = 0 := by unfold ceilDiv; rcases y with _ | y <;> simp
omit [Fair G] in
theorem hand_zero (e : t.cap.1 = 2) : mixing t = 0 ∧ tied t = 0 ∧ polysPerUnit t = 0 ∧ attemptGroups t = 0 ∧ polysPerVector t = 0 := by
  rcases t with _ | _ | _ <;> first | cases e | skip
  simp [mixing, tied, polysPerUnit, attemptGroups, polysPerVector, Task.slots, Task.attempts, per_zero, show ceilDiv 256 0 = 0 from rfl]
omit [Fair G] in
theorem per_half {x y : ℕ} (h : y = 0 ∨ 2 ≤ y) : ceilDiv x y ≤ (x + 1) / 2 := by
  rcases h with rfl | h
  · simp [ceilDiv]
  · have := mul_per x y
    rcases Nat.eq_zero_or_pos (ceilDiv x y) with e | e
    · omega
    · obtain ⟨p, e'⟩ : ∃ p, ceilDiv x y = p + 1 := ⟨_, (Nat.succ_pred_eq_of_pos e).symm⟩
      have := Nat.mul_le_mul_right p h
      have g := mul_per x y; rw [e', Nat.mul_succ] at g; omega
theorem c_le (h : t.Ok) : polysPerUnit t ≤ 128 ∧ t.slots * polysPerUnit t ≤ 318 := by
  have := pack_cases h; have := slots_le h; have := mul_per 256 t.slots; have := per_half (x := 256) (y := t.slots) (by omega); unfold polysPerUnit; omega
theorem T_le (h : t.Ok) : attemptGroups t ≤ 16 ∧ t.slots * attemptGroups t ≤ 94 := by
  have := pack_cases h; have := slots_le h; have := mul_per t.attempts t.slots; have := per_half (x := t.attempts) (y := t.slots) (by omega)
  have := tries_le h; unfold attemptGroups; omega
theorem B_le (h : t.Ok) : polysPerVector t ≤ 45056 ∧ t.slots * polysPerVector t ≤ 111936 := by
  have := Nat.mul_le_mul (c_le h).1 (tries_le h); have := Nat.mul_le_mul (c_le h).2 (tries_le h)
  have e : t.slots * polysPerVector t = 11 * (t.slots * polysPerUnit t * t.attempts) := by unfold polysPerVector; ring
  rw [e, polysPerVector, Nat.mul_assoc]; omega
theorem roots_le (h : t.Ok) : roots t ≤ 1003456 := by have := B_le h; have := T_le h; unfold roots; omega
theorem ties_le (h : t.Ok) : 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t ≤ 60192 ∧ t.slots * (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) ≤ 162668 := by
  have e : t.slots * (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) = 11 * (t.slots * polysPerUnit t * t.candidates) + 242 * (t.slots * attemptGroups t) := by ring
  have := T_le h
  by_cases u : t.slots = 0
  · have : polysPerUnit t = 0 := by simp [polysPerUnit, u, ceilDiv]
    simp only [this, u]; omega
  · have := Nat.mul_le_mul (c_le h).1 (cands_packed h u).2; have := Nat.mul_le_mul (c_le h).2 (cands_packed h u).2
    rw [e, Nat.mul_assoc]; omega
theorem mixing_le (h : t.Ok) : Packed.width t * mixing t ≤ 61184 ∧ mixing t ≤ 30592 := by
  by_cases c : t.cap.1 = 2
  · simp [(hand_zero c).1]
  have := mul_per (11 * t.attempts) (Packed.width t); have := tries_le h; have u := width_le h c
  have := Nat.mul_le_mul (c_le h).1 (show Packed.width t * ceilDiv (11 * t.attempts) (Packed.width t) ≤ 478 by omega)
  have e : Packed.width t * mixing t = polysPerUnit t * (Packed.width t * ceilDiv (11 * t.attempts) (Packed.width t)) := by unfold mixing; ring
  have := Nat.mul_le_mul_right (mixing t) u.1; omega
theorem tied_le (h : t.Ok) : Packed.width t * tied t ≤ 60318 ∧ tied t ≤ 30159 ∧ Packed.width t * (t.slots * tied t) ≤ 170606 := by
  by_cases c : t.cap.1 = 2
  · simp [(hand_zero c).2.1]
  have g := mul_per (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (Packed.width t); have := ties_le h; have u := width_le h c
  have := Nat.mul_le_mul_right (tied t) u.1; have := slots_le h
  have := Nat.mul_le_mul_left t.slots (show Packed.width t * tied t ≤ 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t + 126 by unfold tied; omega)
  rw [Nat.mul_left_comm (Packed.width t)]; rw [Nat.mul_add t.slots _ 126] at this; unfold tied at *; omega
theorem rest_le (h : t.Ok) (x : Bool) : rest t x ≤ (if x then 170606 else 61184) := by
  have := mixing_le h; have := tied_le h; unfold rest; split_ifs <;> omega
omit [Fair G]
def rows (n : ℕ) : ℕ := if n = 5 then 320 else if n = 6 then 352 else if n = 7 then 373 else if n = 8 then 75 else if n = 9 then 30
  else if n = 10 then 15 else if n = 11 then 2 else 0
def before (n : ℕ) : ℕ := if n ≤ 5 then 0 else if n = 6 then 320 else if n = 7 then 672 else if n = 8 then 1045 else if n = 9 then 1120
  else if n = 10 then 1150 else if n = 11 then 1165 else 1167
theorem zeroed_eq (t : Task G) (n : ℕ) : zeroed t n = if n ≤ 3 then roots t else if n = 4 then 3 * polysPerVector t + 764 * attemptGroups t else rows n * attemptGroups t := by
  rcases lt_or_ge n 12 with e | e
  · interval_cases n <;> simp [zeroed, rows]
  · rw [zeroed, List.getD_eq_default _ _ (by simp; omega), rows]; split_ifs <;> omega
theorem start_eq (t : Task G) (n : ℕ) :
    start t n = if n ≤ 3 then 0 else if n = 4 then roots t else roots t + (3 * polysPerVector t + (764 + before n) * attemptGroups t) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rcases lt_or_ge n 3 with e | e
    · rw [start, Ico_eq_empty (by omega), if_pos (by omega), sum_empty]
    · rw [start, sum_Ico_succ_top e, ← start, ih, zeroed_eq]
      rcases lt_or_ge n 12 with g | g
      · interval_cases n <;> simp [rows, before] <;> omega
      · have g₁ : rows n = 0 := by unfold rows; split_ifs <;> omega
        have g₂ {n} (g : 12 ≤ n) : before n = 1167 := by unfold before; split_ifs <;> omega
        rw [g₁, g₂ g, g₂ (g.trans n.le_succ)]; split_ifs <;> omega
theorem place_eq (t : Task G) (x : Bool) (n : ℕ) : Packed.place t x n = if n ≤ 2 then 0 else (count t x).1 +
    if x then (if n ≤ 6 then 0 else t.slots * polysPerVector t) else if n = 3 then 0 else roots t + start t (min n 11) + if n ≤ 5 then 0 else polysPerVector t := by
  induction n with
  | zero => simp [Packed.place]
  | succ n ih =>
    rw [Packed.place, sum_range_succ, ← Packed.place, ih, gives, start_eq, start_eq, zeroed_eq]
    simp only [mem_Icc]
    rcases lt_or_ge n 11 with e | e
    · interval_cases n <;> cases x <;> simp [rows, before] <;> omega
    · rw [min_eq_right e, min_eq_right (by omega)]; cases x <;> simp <;> split_ifs <;> omega
variable [Fair G]
theorem zeroed_le (h : t.Ok) (n : ℕ) : zeroed t n ≤ 1003456 := by
  have := roots_le h; have := B_le h; have := T_le h; rw [zeroed_eq, rows]; split_ifs <;> omega
theorem start_le (h : t.Ok) (n : ℕ) : start t n ≤ 1169520 := by
  have := B_le h; have := T_le h; rw [start_eq, before, roots]; split_ifs <;> omega
theorem ahead_le (h : t.Ok) (n : ℕ) : ahead t n ≤ 45056 := by have := B_le h; unfold ahead; split_ifs <;> omega
theorem shown_le (h : t.Ok) (n : ℕ) : openedIn t n ≤ 1003456 := by
  have := roots_le h; have := B_le h; have := T_le h; rw [openedIn, ahead, zeroed_eq, rows]; split_ifs <;> omega
theorem clear_le (h : t.Ok) : t.slots * openedIn t 11 ≤ 22936 := by
  have := T_le h; have e : t.slots * openedIn t 11 = 244 * (t.slots * attemptGroups t) := by simp [openedIn, ahead, zeroed_eq, rows]; ring
  omega
theorem coverings_le (h : t.Ok) : Packed.width t * coverDealings t ≤ 1291148 ∧ coverDealings t ≤ 645574 ∧ t.slots * coverDealings t ≤ 645574 := by
  by_cases c : t.cap.1 = 2
  · have g := hand_zero c
    simp [coverDealings, start_eq, roots, g.1, g.2.1, g.2.2.2.1, g.2.2.2.2, per_zero]
  have := mul_per (start t 12) (Packed.width t); have := start_le h 12; have := mixing_le h; have := tied_le h; have u := width_le h c
  have := Nat.mul_le_mul_right (coverDealings t) u.1; have := Nat.mul_le_mul_right (coverDealings t) u.2.1
  have e : Packed.width t * coverDealings t = Packed.width t * mixing t + Packed.width t * tied t + Packed.width t * ceilDiv (start t 12) (Packed.width t) := by unfold coverDealings; ring
  rw [Nat.mul_assoc] at this; omega
theorem told_le (h : t.Ok) : (t.slots - 1) * coverDealings t ≤ 645574 := (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans (coverings_le h).2.2
theorem products_le (h : t.Ok) : (plan t).products ≤ 3750033 := by
  have := B_le h; have := T_le h; have := c_le h; have := tries_le h; change max _ _ ≤ _; omega
theorem lengths_le (h : t.Ok) : (plan t).k1 + (plan t).k2 ≤ 3880 ∧ (plan t).k1 ≤ 2048 ∧ (plan t).k2 ≤ 2049 := by
  have := products_le h
  obtain ⟨j, hj, e, hl⟩ := (plan t).k1_least
  have h11 : 2 ^ j + ceilDiv (plan t).products (2 ^ j) ≤ 2048 + ((plan t).products + 2048 - 1) / 2048 := hl 11 (by omega)
  have h10 : 2 ^ j + ceilDiv (plan t).products (2 ^ j) ≤ 1024 + ((plan t).products + 1024 - 1) / 1024 := hl 10 (by omega)
  have hn := hl (j + 1)
  rw [Plan.k2, e]
  generalize (plan t).products = p at *
  unfold ceilDiv at *
  interval_cases j <;> norm_num at * <;> omega
theorem guards_le (h : t.Ok) : t.macCount.1 ≤ 41092 ∧ t.macCount.2 ≤ 34560 := guards_most h
theorem count_le (h : t.Ok) (x : Bool) : (count t x).1 ≤ (if x then 284826 else 1230728) ∧ (count t x).2 ≤ 214816 := by
  have := guards_le h; have := rest_le h true; have := rest_le h false; have := lengths_le h; have := start_le h 11; have := tries_le h; have := cands_le h
  cases x <;> simp [count] at * <;> omega
theorem place_le (h : t.Ok) (x : Bool) (n : ℕ) : Packed.place t x n ≤ (if x then 396762 else 3448760) := by
  have := count_le h x; have := B_le h; have := start_le h (min n 11); have := roots_le h
  rw [place_eq]; cases x <;> simp at * <;> split_ifs <;> omega
theorem place_long (h : t.Ok) (x : Bool) (n : ℕ) : Packed.place t x n ≤ 3448760 := by have := place_le h x n; split_ifs at this <;> omega
theorem gives_le (h : t.Ok) (x : Bool) (n : ℕ) : gives t x n ≤ (if x then 284826 else 2006912) := by
  have := count_le h x; have := B_le h; have := zeroed_le h n; have := roots_le h
  unfold gives; cases x <;> simp at * <;> split_ifs <;> omega
theorem reply_le (h : t.Ok) (n : ℕ) : gives t false n + gives t true n + (count t true).2 ≤ long := by
  have := gives_le h false n; have := gives_le h true n; have := count_le h true; simp [long] at *; omega
end Pk
end MoulinHelped.Adaptive.Code
