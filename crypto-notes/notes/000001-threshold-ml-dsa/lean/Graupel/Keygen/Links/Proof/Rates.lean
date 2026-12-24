import Graupel.Keygen.Links.Statement.Claim
import Graupel.Keygen.Whole.Proof.Costs
import Graupel.Proof.WholeCountCost
/-! # The calls in one step of a party

Each kind of call has a weight, and a step of a party costs no more than a bound on these weights. -/
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Finset Function Common Common.Threshold Whole
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_each costs_via costs_of_calls)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop}

abbrev Weighs {Q α : Type} {R : Q → Type} (w : Q → ℕ) (p : Prog Q R α) (n : ℕ) : Prop := Graupel.Proof.Whole.Costs w p n
/-- The calls that party i may make in the step that ends with its message of round ι. -/
def Near (T N : ℕ) (i : Party) (ι : ℕ) : Prim Λ → Prop
  | .link j .. | .masks j _ | .errors j _ | .coinKey j .. | .vow j .. | .reveal j => j = i
  | .pad j κ .. => j = i ∧ κ = ι ∧ ι ≠ 31
  | .tag j k .. | .test j k .. | .point j k .. | .encrypt j k .. | .decrypt j k .. | .stored j k _ => j = i ∧ k ≠ i ∧ (k.val < N ∨ k.val < T)
  | .G _ => True
structure Rates where (ora pad tag test flow coin errors vow reveal G : ℕ)
def Rates.of (W : Rates) : Prim Λ → ℕ
  | .link .. => 0 | .pad .. => W.pad | .tag .. => W.tag | .test .. => W.test
  | .point .. | .encrypt .. | .decrypt .. | .stored .. => W.flow | .masks .. | .coinKey .. => W.coin | .errors .. => W.errors
  | .vow .. => W.vow | .reveal _ => W.reveal | .G _ => W.G
/-- A message costs k at most, and a step costs n at most. -/
def Rates.Fits (W : Rates) (k n : ℕ) : Prop :=
  W.errors + 256 * W.flow ≤ k ∧ W.pad + 128 * W.tag ≤ k ∧ W.vow + 128 * W.tag ≤ k ∧ W.reveal + 128 * W.tag ≤ k ∧
  128 * W.flow + W.coin + 128 * W.tag ≤ k ∧ W.coin + W.pad ≤ n ∧ 128 * W.test + 128 * W.G + 3 * W.ora + k ≤ n ∧
  128 * W.test + 128 * W.G + 128 * W.flow + 3 * W.ora + W.pad ≤ n
structure Rated (W : Rates) (T N : ℕ) (i : Party) (ι : ℕ) (c : (Oracle ⊕ Stream) ⊕ Prim Λ → ℕ) : Prop where
  ora : ∀ z, c (.inl z) ≤ W.ora
  near : ∀ x, Near T N i ι x → c (.inr x) ≤ W.of x
theorem weighs_among {Q β : Type} {R : Q → Type} [Zero β] {c : Q → ℕ} {p : Party → Prop} {f : Party → Prog Q R β} {n : ℕ}
    (h : ∀ j, p j → Weighs c (f j) n) : Weighs c (among p f) (128 * n) := costs_each fun j => costs_ite (h j) trivial
theorem weighs_last {Q α β : Type} {R : Q → Type} {c : Q → ℕ} {p : Prog Q R α} {f : α → β} {n : ℕ} (h : Weighs c p n) :
    Weighs c (p >>= fun a => pure (f a)) n := costs_map h
/-- The rest of a step, once the party holds the points y and the reply has moved the view to v. -/
def finish (T N : ℕ) (loads : Table → Prop) (s : Seat Λ) (y : Point) (p : Part) (sealed : Party → Point) (v : View) :
    Steps Λ (Option Message × Option Secrets × Seat Λ) :=
  let b := Seat.after { s with points := y } p sealed v
  if ¬ Seat.Passes T N loads { s with points := y } v s.round then pure (none, none, { s with round := 0 }) else
  if s.round = 31 then (fun y => (some y.1, some y.2, { b with round := 32 })) <$> b.store T N
  else (fun y => (some y.1, none, y.2)) <$> b.speak T N (s.round + 1)
theorem step_none {s : Seat Λ} {p : Part} (sealed tags) (e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) = none) :
    s.step T N loads (.reply p sealed tags) = pure (none, none, s) := by simp only [Seat.step, e]
theorem step_some {s : Seat Λ} {p : Part} (sealed tags) {next} (e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) = some next) :
    s.step T N loads (.reply p sealed tags) = s.hear N tags (p.cut N) >>= fun ok =>
      if ¬ ok then pure (none, none, { s with round := 0 }) else (if s.round = 28 then s.gather T N else pure s.points) >>= fun y =>
        (next.via fun z => (.ask (.inl z) .ret : Steps Λ _)) >>= finish T N loads s y (p.cut N) sealed := by
  simp only [Seat.step, e]
  refine congrArg _ (funext fun ok => congrArg _ ?_)
  split_ifs <;> rfl
variable {W : Rates} {c : (Oracle ⊕ Stream) ⊕ Prim Λ → ℕ} {s : Seat Λ} {ι k n : ℕ} (h : Rated W T N s.me ι c)
include h
theorem Rated.prim (x : Prim Λ) (l : Near T N s.me ι x) : Weighs c (prim x) (W.of x) := ⟨h.near x l, fun _ => trivial⟩
theorem Rated.tagsTo (e : Echoed) : Weighs c (s.tagsTo N e) (128 * W.tag) :=
  weighs_among fun _ p => h.prim _ ⟨rfl, p.2, .inl p.1⟩
theorem Rated.tested (e t) : Weighs c (s.tested N e t) (128 * W.test) :=
  costs_map (costs_each fun _ => costs_ite (fun p => costs_map (h.prim _ ⟨rfl, p.2, .inl p.1⟩)) trivial)
theorem Rated.hear (t p) : Weighs c (s.hear N t p) (128 * W.test + 128 * W.G) := by
  cases p with
  | digits => exact (h.tested ..).mono (Nat.le_add_right ..)
  | vows => exact costs_then (h.tested ..) (Nat.le_add_right ..)
  | openings =>
    exact costs_add (h.tested ..) fun _ => weighs_last (costs_each fun _ => costs_ite (fun _ => costs_map (h.prim (.G _) trivial)) trivial)
  | _ => trivial
theorem Rated.gather : Weighs c (s.gather T N) (128 * W.flow) := costs_map <| weighs_among fun _ p => by
  split_ifs <;> exact h.prim _ ⟨rfl, p.2, .inr p.1⟩
theorem Rated.take {v : View} {κ x p} (e : v.take κ x = some p) :
    Weighs c (p.via fun z => (.ask (.inl z) .ret : Steps Λ _)) (W.ora * 3) :=
  costs_via (w := fun _ => W.ora) (fun z => ⟨h.ora z, fun _ => trivial⟩)
    (costs_of_calls (Counting.take_calls _ _ _ p e) fun _ => (mul_one _).ge)
theorem Rated.store (f : W.Fits k n) : Weighs c (s.store T N) k :=
  costs_le (n := 128 * W.flow) (m := W.coin + 128 * W.tag) (weighs_among fun _ p => h.prim (.stored ..) ⟨rfl, p.2, .inl p.1⟩)
    (fun _ => costs_add (h.prim (.coinKey ..) rfl) fun _ => weighs_last (h.tagsTo _)) (by have := f.2.2.2.2.1; omega)
theorem Rated.speak (f : W.Fits k n) : Weighs c (s.speak T N ι) (if ι = 23 ∨ ι = 29 then W.pad else k) := by
  obtain ⟨f1, f2, f3, f4, -⟩ := f
  have pad (l : ι ≠ 31) (x y) : Weighs c (used ι <$> Links.prim (.pad s.me ι x y)) W.pad := costs_map (h.prim _ ⟨rfl, rfl, l⟩)
  have tags (s' : Seat Λ) (e : s'.me = s.me) (x) : Weighs c (s'.tagsTo N x) (128 * W.tag) := Rated.tagsTo (e ▸ h) x
  unfold Seat.speak; dsimp only; split
  · refine costs_ite (fun _ => costs_le (h.prim (.errors ..) rfl) (m := 128 * W.flow + (128 * W.flow + 0)) (fun _ => costs_add
      (weighs_among fun j p => h.prim (.point ..) ⟨rfl, ?_⟩) fun _ => costs_add
      (weighs_among fun j p => h.prim (.encrypt ..) ⟨rfl, p.1.2, .inl p.1.1⟩) fun _ => trivial) ?_) trivial
    · have := (mem_filter.1 p).2; exact ⟨this.2.1, .inl this.1⟩
    · simp only [Rates.of]; norm_num; omega
  · exact costs_le (m := 0) (pad (by decide) ..) (fun _ => trivial) (by norm_num; omega)
  · exact costs_le (pad (by decide) ..) (fun _ => weighs_last (tags _ rfl _)) (by norm_num; omega)
  · exact costs_le (m := 0) (pad (by decide) ..) (fun _ => trivial) (by norm_num)
  · exact costs_le (h.prim (.vow ..) rfl) (fun _ => weighs_last (tags _ rfl _)) (by norm_num [Rates.of]; omega)
  · exact costs_le (h.prim (.reveal ..) rfl) (fun _ => weighs_last (tags _ rfl _)) (by norm_num [Rates.of]; omega)
  · exact costs_le (m := 0) (pad ‹_› ..) (fun _ => trivial) (by split_ifs <;> omega)
omit h in
theorem Rated.step (h : Rated W T N s.me (s.round + 1) c) (f : W.Fits k n) (o : Order Λ) : Weighs c (s.step T N loads o) n := by
  have ⟨_, _, _, _, _, f1, f2, f3⟩ := f
  have speak (s' : Seat Λ) (e : s'.me = s.me) := Rated.speak (s := s') (e ▸ h) f
  cases o with
  | begin name past names keys =>
    unfold Seat.step; dsimp only; split_ifs with r u
    · trivial
    all_goals
      rw [not_not] at r; rw [r] at speak
      refine costs_le (h.prim (.link ..) rfl) (m := W.coin + W.pad) (fun _ => ?_) (by simp only [Rates.of]; omega)
    · exact costs_add (costs_map (h.prim (.masks ..) rfl)) fun _ => costs_map (speak _ rfl)
    · exact costs_then (speak _ rfl) (Nat.le_add_left ..)
  | reply p sealed tags =>
    rcases e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
    · rw [step_none _ _ e]; trivial
    have rest (y v) : Weighs c (finish T N loads s y (p.cut N) sealed v) (if s.round = 28 then W.pad else k) := by
      unfold finish; dsimp only; split_ifs with _ a b b
      · omega
      · exact costs_map (Rated.store (s := Seat.after _ _ _ v) h f)
      · exact costs_then (speak (Seat.after _ _ _ v) rfl) (by rw [if_pos (by omega)])
      · exact costs_then (speak (Seat.after _ _ _ v) rfl) (by split_ifs <;> omega)
      all_goals trivial
    rw [step_some _ _ e]
    refine costs_le (h.hear ..) (m := (if s.round = 28 then 128 * W.flow else 0) + (W.ora * 3 + if s.round = 28 then W.pad else k))
      (fun _ => ?_) (by split_ifs <;> omega)
    by_cases ok : ¬ ‹Prop›
    · rw [if_pos ok]; trivial
    rw [if_neg ok]
    refine costs_add ?_ fun y => costs_add (h.take e) (rest y)
    split_ifs; exacts [h.gather, trivial]
end Graupel.Keygen.Links.Counts
