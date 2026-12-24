import RobustTables.Witness.Signs.Still
import RobustTables.Witness.Rows.Silent

/-! # The chance of a refusal along a run

Fix an attempt, a kit and a challenge. The chance that the verdict on the true number is a refusal, over the items that are not yet made, does not grow in the mean
while all named pieces are zero. -/
noncomputable section
namespace RobustTables.Witness.Signs
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Counts
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α : Type} (key : Key) (a κ : Name) (c : Chal)

/-- The nonce if it is made, and else its law. -/
def nonceLaw (B : Book p) (V : Vault p) : PMF (Nonce p.seeds) :=
  if .attempt a ∈ B.made then .pure (V.nonces a) else (Vault.answer key (.nonce 0 0) ({} : Vault p)).map (·.2.nonces 0)
/-- The kit if it is made, and else its law. -/
def kitLaw (B : Book p) (V : Vault p) : PMF (Kit p.seeds) :=
  if .kit κ ∈ B.made then .pure (V.kits κ) else (Vault.answer key (.kit 0 0) ({} : Vault p)).map (·.2.kits 0)
/-- The chance of a refusal. -/
def refusal (B : Book p) (V : Vault p) : ℝ≥0∞ := mean (nonceLaw key a B V) fun n => mean (kitLaw key κ B V) fun k =>
  ind (¬ k.Passes .three (index p.seeds (statistic key.2 n c + k.mask)))
variable {key a κ c}
/-- The chance reads nonces, kits and the record of their making alone. -/
theorem Still.refusal {B B' : Book p} {V V' : Vault p} (h : Still B V B' V') : refusal key a κ c B' V' = refusal key a κ c B V := by
  simp only [Signs.refusal, nonceLaw, kitLaw, h.made _ (show Item.attempt a ∈ Drawn from nofun), h.made _ (show Item.kit κ ∈ Drawn from nofun), h.nonces, h.kits]
/-- Once both items are made, the chance is 0 or 1. -/
theorem refusal_made {B : Book p} {V : Vault p} (h : .attempt a ∈ B.made ∧ .kit κ ∈ B.made) (w) : refusal key a κ c B V = ind (¬ V.Passes key ⟨a, w, κ⟩ c) := by
  simp only [refusal, nonceLaw, kitLaw, if_pos h.1, if_pos h.2, mean_pure, Vault.Passes]
/-- At the start the chance is at most 0.44. -/
theorem refusal_start (hp : PassRate) (ok : p.Ok) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (hk : KeyTest key.2) (hc : Fit c) :
    refusal key a κ c ({} : Book p) {} ≤ .ofReal 0.44 := by
  have h := hp p key c 0 0 ok h1 h2 hk hc
  rw [← mean_ind] at h
  have e := mean_ind_add_not (do let V ← Vault.answer key (.nonce 0 0) ({} : Vault p); let V ← Vault.answer key (.kit 0 0) V.2; pure V.2 : PMF (Vault p))
    fun V => V.Passes key ⟨0, 0, 0⟩ c
  have f : refusal key a κ c ({} : Book p) {} = mean (do let V ← Vault.answer key (.nonce 0 0) ({} : Vault p); let V ← Vault.answer key (.kit 0 0) V.2; pure V.2 : PMF (Vault p))
      fun V => ind (¬ V.Passes key ⟨0, 0, 0⟩ c) := by
    simp only [refusal, nonceLaw, kitLaw, Set.mem_empty_iff_false, if_false, Vault.answer, mean_map, mean_bind', mean_pure', Vault.Passes, update_self]
  rw [f]
  refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := 0.56))).1 (((add_le_add_left h _).trans e.le).trans ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

variable (C F : Finset p.Party) (Q : ℕ)
/-- Making a nonce with zero pieces keeps the chance in the mean. -/
theorem most_nonce (b : Name) (D : Desk X.R) (V : Vault p) :
    most (booked C Q key F (.nonce b 0) (D, V)) (fun r => refusal key a κ c r.1.2 r.2) ≤ refusal key a κ c D.book V := by
  unfold booked Book.step
  cases e : D.book.key with
  | none => exact le_rfl
  | some k =>
    simp only [Book.act]
    split_ifs with h
    · exact le_rfl
    show mean (Vault.answer key (.nonce b 0) V) (fun r => refusal key a κ c { D.book with made := insert (.attempt b) D.book.made } r.2) ≤ _
    by_cases ab : a = b
    · subst ab
      simp only [refusal, nonceLaw, kitLaw, if_neg h, Set.mem_insert_iff, true_or, if_true, reduceCtorEq, false_or, Vault.answer, mean_map, mean_bind', mean_pure',
        mean_pure, update_self, le_refl]
    · simp only [refusal, nonceLaw, kitLaw, Set.mem_insert_iff, Item.attempt.injEq, ab, reduceCtorEq, false_or, Vault.answer, mean_bind', mean_pure',
        update_of_ne ab, mean_const, le_refl]
/-- So does making a kit with zero pieces. -/
theorem most_kit (b : Name) (D : Desk X.R) (V : Vault p) :
    most (booked C Q key F (.kit b 0) (D, V)) (fun r => refusal key a κ c r.1.2 r.2) ≤ refusal key a κ c D.book V := by
  unfold booked Book.step
  cases e : D.book.key with
  | none => exact le_rfl
  | some k =>
    simp only [Book.act]
    split_ifs with h
    · exact le_rfl
    show mean (Vault.answer key (.kit b 0) V) (fun r => refusal key a κ c { D.book with made := insert (.kit b) D.book.made } r.2) ≤ _
    by_cases ab : κ = b
    · subst ab
      simp only [refusal, mean_comm (nonceLaw ..)]
      simp only [nonceLaw, kitLaw, if_neg h, Set.mem_insert_iff, true_or, if_true, reduceCtorEq, false_or, Vault.answer, mean_map, mean_bind', mean_pure',
        mean_pure, update_self, le_refl]
    · simp only [refusal, nonceLaw, kitLaw, Set.mem_insert_iff, Item.kit.injEq, ab, reduceCtorEq, false_or, Vault.answer, mean_bind', mean_pure',
        update_of_ne ab, mean_const, le_refl]

/-- The weight 1 marks the calls that name a piece other than zero. -/
def odd : Bytes ⊕ X.Move → ℕ
  | .inr (.late (.call (.nonce _ z) _)) => if z = 0 then 0 else 1
  | .inr (.late (.call (.kit _ z) _)) => if z = 0 then 0 else 1
  | _ => 0
/-- No move of weight zero raises the chance in the mean. -/
theorem most_holders (x : Bytes ⊕ X.Move) (s : X.State) (hx : odd x = 0) :
    most (holders C F Q key x s) (fun r => refusal key a κ c r.2.2.1.desk.book r.2.2.2) ≤ refusal key a κ c s.2.1.desk.book s.2.2 := by
  by_cases h : ∃ y named, x = .inr (.late (.call y named)) ∧ Makes y
  · obtain ⟨y, named, rfl, hy⟩ := h
    obtain ⟨g, e, hg⟩ := host_makes C F Q key hy named s
    rw [e]
    refine most_step (u := fun r => refusal key a κ c r.1.2 r.2) ((most_via ..).trans ((most_via ..).trans ?_)) fun r =>
      most_le (holds_of_ends ((hg r).mono fun _ u => by rw [u.1, u.2]))
    cases y with
    | nonce b z => obtain rfl : z = 0 := by simpa [odd] using hx
                   exact most_nonce ..
    | kit b z => obtain rfl : z = 0 := by simpa [odd] using hx
                 exact most_kit ..
    | _ => exact hy.elim
  · exact most_le (holds_of_ends ((still_host C F Q key (fun y named e m => h ⟨y, named, e, m⟩) s).mono fun _ u => u.refusal.le))

/-! ## Beside cheaters that name zeros -/
/-- No call names a piece other than zero. -/
abbrev Even (A : X.Player α) : Prop := Takes odd A 0
/-- One move of weight zero. -/
theorem even_play (x : X.Move) (h : odd (.inr x) = 0 := by rfl) : Even (play x) := (Cost.call (w := odd) (Sum.inr x)).mono h.le
theorem even_judged (j c) : Even (judged (X := X) j c) := by cases c <;> exact even_play _
/-- Honest answers make no item. -/
theorem even_honest (j) (r : X.Round) : Even (r.honest j) := by
  cases r
  case opens b K =>
    exact .seq (even_play _) fun _ => .seq (.mapM (a := 0) (fun _ => .seq (even_play _) fun _ => .map (even_play _)) _) fun _ =>
      .seq (.mapM (a := 0) (fun _ => .map (even_play _)) _) fun _ => .pure (n := 0) trivial
  case sums K s => exact .map (Cost.mapM (a := 0) (fun _ => .map (even_play _)) _)
  case sign => exact .seq (even_judged ..) fun _ => .seq (even_play _) fun _ => .pure (n := 0) trivial
  all_goals exact even_play _
/-- Notices make no item. -/
theorem even_notice (j) (x : X.Notice) : Even (x.honest j) := by
  cases x
  case ready b =>
    refine Cost.seq (even_play _) fun _ => .forM (a := 0) (fun y => ?_) _
    cases y
    exacts [.pure trivial, even_play _, even_play _]
  all_goals exact .map (even_play _)
/-- Silent cheaters make no call. -/
theorem even_tell (w N) : Even (tell (mute X) w N) := Cost.pure trivial
/-- A call of weight zero that the cheaters hear. -/
theorem even_aloud (x N) (h : odd (X := X) (.inr (.late (.call x fun _ => {}))) = 0) : Even (aloud (mute X) x N) :=
  .seq (even_play _ h) fun _ => Cost.pure (n := 0) trivial
/-- Naming points makes no item. -/
theorem even_naming (y N) : Even (naming (mute X) y N) := .seq (even_tell ..) fun _ => .seq (even_play _) fun _ => .pure (n := 0) trivial
/-- Items are made with zero pieces. -/
theorem even_making (y N) : Even (making (mute X) y N) := by
  cases y
  exacts [.map (even_aloud (.nonce _ 0) _ (if_pos rfl)), .map (even_aloud (.kit _ 0) _ (if_pos rfl)), .map (even_aloud _ _ rfl)]
/-- Each order names zero pieces alone. -/
theorem even_network (x N) : Even (network C (mute X) x N) := by
  rcases x with z | (_ | _ | _ | _ | _ | b | _ | ⟨S, r⟩ | ⟨S, x⟩ | ⟨S, c⟩ | _ | _)
  · exact .map (Cost.call (w := odd) (Sum.inl z))
  · exact .seq (even_aloud _ _ rfl) fun _ => .seq (even_naming ..) fun _ => .pure (n := 0) trivial
  iterate 4 exact .map (even_play _)
  · exact .foldlM (a := 0) (fun _ _ => .seq (even_making ..) fun _ => .seq (even_naming ..) fun _ => .pure (n := 0) trivial) _ _
  · refine .seq (even_tell ..) (b := 0) fun _ => ?_
    dsimp only
    split
    exacts [.seq (even_play _) fun _ => .pure (n := 0) trivial, .pure trivial]
  · exact .seq (.each (a := 0) fun j => by split; exacts [even_honest .., .pure trivial]) fun _ => .seq (even_tell ..) fun _ => .pure (n := 0) trivial
  · exact .seq (Cost.forM (a := 0) (fun j => even_notice ..) _) fun _ => even_tell ..
  · refine .seq (.each (a := 0) fun j => by split; exacts [.map (even_judged ..), .pure trivial]) (b := 0) fun _ =>
      .seq (even_tell ..) (b := 0) fun y => .map (.each (a := 0) fun j => ?_)
    split
    · cases y.1 j
      · exact .pure trivial
      · rw [Option.elim_some]; split; exacts [.map (even_judged ..), .pure trivial]
    · exact .pure trivial
  · exact .seq (even_play _) fun _ => .seq (even_tell ..) fun _ => .pure (n := 0) trivial
  · exact .map (even_play _)

/-- A bound on the run under all answers is a bound on its ends. -/
theorem mean_ends (Z : X.Cheats) (H ν next n) (f : (Books p × X.Net Z.σ) × X.State → ℝ≥0∞) :
    mean (ends C Z F Q H ν key next n) (fun r => f (r.1, r.2.1)) ≤ most (played C F Q key (together C Z Q next n)) f :=
  (mean_fixed ..).trans ((most_aside ..).trans ((most_aside ..).trans ((most_aside ..).trans (most_step le_rfl fun _ => most_seq fun _ => le_rfl))))
/-- Beside cheaters that name zeros, a made attempt and a made kit give a refusal with a chance of at most 0.44. -/
theorem refused_le (hp : PassRate) (ok : p.Ok) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (hk : KeyTest key.2) (hc : Fit c) (H ν next n) :
    mean (ends C (mute X) F Q H ν key next n) (fun r => refusal key a κ c r.2.1.2.1.desk.book r.2.1.2.2) ≤ .ofReal 0.44 := by
  refine (mean_ends C F Q (mute X) H ν next n fun r => refusal key a κ c r.2.2.1.desk.book r.2.2.2).trans ?_
  rw [played_eq]
  exact (most_potential (φ := fun s : X.State => refusal key a κ c s.2.1.desk.book s.2.2) (most_holders C F Q)
    (Cost.serve (w := fun _ => 0) (even_network C) (takes_zero _) _) _).trans (refusal_start hp ok h1 h2 hk hc)

end RobustTables.Witness.Signs
