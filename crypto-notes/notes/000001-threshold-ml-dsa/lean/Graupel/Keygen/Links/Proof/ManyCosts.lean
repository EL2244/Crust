import Graupel.Keygen.Links.Proof.ManyNames
import Graupel.Keygen.Whole.Proof.Costs
import Graupel.Proof.Top.NumCostsPrf
/-! # The calls of the reduction from many key generations to one -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Graupel.Proof.Whole (sided costs_add costs_le costs_map costs_then costs_ite costs_elim costs_each costs_via costs_serve costs_drawn
  costs_call costs_of_calls)
namespace Many
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {a b c k : ℕ}

abbrev Costs {Q α : Type} {R : Q → Type} (w : Q → ℕ) (p : Prog Q R α) (n : ℕ) : Prop := Graupel.Proof.Whole.Costs w p n
theorem costs_plus {Q α : Type} {R : Q → Type} {w w' : Q → ℕ} {p : Prog Q R α} {n n' : ℕ} (h : Costs w p n) (h' : Costs w' p n') :
    Costs (fun x => w x + w' x) p (n + n') := by
  induction p generalizing n n' with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x f ih => exact ⟨add_le_add h.1 h'.1, fun r => (ih r (h.2 r) (h'.2 r)).mono (by have := h.1; have := h'.1; dsimp only; omega)⟩
theorem costs_among {Q β : Type} {R : Q → Type} [Zero β] {w : Q → ℕ} {p : Party → Prop} {f : Party → Prog Q R β}
    (h : ∀ j, Costs w (f j) 0) : Costs w (among p f) 0 := costs_each (n := 0) fun j => costs_ite (fun _ => h j) trivial
theorem costs_free {Q α β : Type} {R : Q → Type} {w : Q → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Costs w p 0)
    (h' : ∀ a, Costs w (f a) n) : Costs w (p >>= f) n := costs_le h h' (Nat.zero_add _).le

/-! ## One step of a party -/
variable (a b) in
/-- A call of an oracle or a stream weighs a, and a call of G weighs b. -/
def low : Public ⊕ Λ.Secret Λ.Name Λ.Hist → ℕ | .inl (.inl _) => a | .inl (.inr _) => b | .inr _ => 0
variable (a b) in
def mid : (Oracle ⊕ Stream) ⊕ Prim Λ → ℕ | .inl _ => a | .inr (.G _) | .inr (.vow ..) => b | _ => 0
theorem low_stream (w : Ring Λ) (i j x) : Costs (low a b) (w.stream C i j x) 0 :=
  costs_ite (fun _ => trivial) ⟨le_rfl, fun _ => trivial⟩
theorem low_share (w : Ring Λ) (i ι h) : Costs (low a b) (w.zeroShare N C i ι h) 0 :=
  costs_map (costs_among fun _ => costs_map (low_stream ..))
theorem low_below (x) (w : Ring Λ) : Costs (low a b) (below Λ N C x w) (mid a b x) := by
  rcases x with z | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | link | reveal => trivial
  | pad => exact costs_map (low_share ..)
  | masks | errors | coinKey | G => exact ⟨le_rfl, fun _ => trivial⟩
  | vow =>
    simp only [below, Ring.answer]; split
    · trivial
    · exact costs_free (low_share ..) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => exact costs_map (low_stream ..)
theorem mid_prim (x : Prim Λ) : Costs (mid a b) (prim x) (mid a b (.inr x)) := ⟨le_rfl, fun _ => trivial⟩
variable (s : Seat Λ)
theorem mid_tags (e) : Costs (mid a b) (s.tagsTo N e) 0 := costs_among fun _ => mid_prim _
theorem mid_tested (e t) : Costs (mid a b) (s.tested N e t) 0 :=
  costs_map (costs_each (n := 0) fun _ => costs_ite (fun _ => costs_map (mid_prim _)) trivial)
theorem mid_hear (t p) (h : ∀ r, p = .openings r → 128 * b ≤ k) : Costs (mid a b) (s.hear N t p) k := by
  cases p with
  | digits => exact (mid_tested ..).mono (Nat.zero_le _)
  | vows => exact costs_then (mid_tested ..) (Nat.zero_le _)
  | openings =>
    refine costs_free (mid_tested ..) fun _ => costs_le (m := 0) (costs_each fun _ => costs_ite (fun _ => ?_) trivial)
      (fun _ => trivial) (h _ rfl)
    exact costs_map (mid_prim (.G _))
  | _ => trivial
theorem mid_speak (ι) : Costs (mid a b) (s.speak T N ι) b := by
  unfold Seat.speak; dsimp only; split <;> (try split_ifs) <;>
    repeat first
      | trivial
      | refine costs_free (by first | exact mid_tags .. | exact costs_among fun _ => mid_prim _ | exact costs_map (mid_prim (.pad ..))
                                    | exact mid_prim (.errors ..) | exact mid_prim (.reveal _)) fun _ => ?_
      | refine costs_add (m := 0) (mid_prim (.vow ..)) fun _ => ?_
theorem mid_step (o) : Costs (mid a b) (s.step T N loads o) (a * 3 + 128 * b) := by
  cases o with
  | begin m past names keys =>
    unfold Seat.step; dsimp only
    refine costs_ite (fun _ => trivial) (costs_free (mid_prim (.link ..)) fun _ => costs_ite (fun _ => ?_) ?_)
    · exact costs_free (costs_map (mid_prim (.masks ..))) fun _ => costs_then (mid_speak ..) (by omega)
    · exact costs_then (mid_speak ..) (by omega)
  | reply p sealed tags =>
    rcases step_reply s p sealed tags with e | ⟨next, r, e⟩ <;> rw [e]
    · trivial
    refine costs_le (n := if s.round = 31 then 128 * b else 0) (m := a * 3 + if s.round = 31 then 0 else b)
      (mid_hear _ _ _ fun _ u => by rw [if_pos ((take_round r).2 _ u)])
      (fun ok => costs_ite (fun _ => trivial) (costs_free (costs_ite (fun _ => ?_) trivial) fun y => costs_add ?_ fun v => ?_))
      (by split_ifs <;> omega)
    · exact costs_map (costs_among fun _ => costs_ite (fun _ => mid_prim _) (mid_prim _))
    · exact costs_via (w := fun _ => a) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
        (costs_of_calls (Counting.take_calls _ _ _ next r) fun _ => (mul_one _).ge)
    · refine costs_ite (fun _ => trivial) ?_
      split_ifs
      · exact costs_map (costs_free (costs_among fun _ => mid_prim _) fun _ => costs_free (mid_prim (.coinKey ..)) fun _ =>
          costs_free (mid_tags ..) fun _ => trivial)
      · exact costs_map (mid_speak ..)

/-! ## One move -/
theorem move_costs (x : Move (scheme F T N)) (g) :
    Costs (fun _ => a) ((model F T N).answer x g) (if x.isOracle then a else 8960 * a + 14504 * 0) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine costs_ite (fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_serve (w := sided (fun _ => a) 0) ?_
      (costs_via (w := fun _ => a) (fun _ => costs_call _ le_rfl) ?_) _) fun ⟨⟨_, _⟩, _⟩ => trivial) trivial
    · rintro (z | z) u; exacts [⟨le_rfl, fun _ => trivial⟩, z.elim]
    · refine costs_elim trivial fun y => costs_map (costs_via (w := callRate a 0) ?_ (rated_step ..))
      rintro (z | x | ⟨j, x⟩); exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
  · trivial
  · exact x.elim
variable (a b c) in
/-- A message weighs c. -/
def rate (x : Call Λ T N F ⊕ Names) : ℕ := a * (isOracle x).toNat + b * (isHash x).toNat + c * (isMessage x).toNat
theorem low_answer (l : 8960 * a + 128 * b ≤ k) (x : Call Λ T N F) (y) :
    Costs (low a b) ((wire Λ T N C loads F).answer x y) (rate a b k (.inl x)) := by
  obtain ⟨⟨s, g, e⟩, w⟩ := y
  refine costs_map (costs_serve (w := mid a b) low_below ?_ w)
  rcases x with x | z | x | ⟨i, o⟩
  · refine costs_ite (fun _ => costs_then (costs_via (fun _ => ⟨le_rfl, fun _ => trivial⟩) (move_costs x g)) ?_) trivial
    cases x <;> simp [rate, isOracle, isHash, isMessage, Move.isOracle] <;> omega
  · exact ⟨by simp [mid, rate, isOracle, isHash], fun _ => trivial⟩
  · exact ⟨by simp [mid, rate, isOracle, isHash], fun _ => trivial⟩
  · exact costs_ite (fun _ => trivial) (costs_then (mid_step ..) (by simp [rate, isOracle, isHash, isMessage]; omega))
theorem rate_outside (z) : Costs (sided (rate a b c) 0) (outside Λ T N F z) (low a b z) := by
  rcases z with ((z | z) | z) | z <;> exact ⟨by simp [rate, low, isOracle, isHash, isMessage, Move.isOracle], fun _ => trivial⟩
variable {Q g : ℕ}
theorem rate_guessing (l : 8960 * a + 128 * b ≤ k) (l' : c ≤ k) (x u) : Costs (sided (rate a b c) 0) (guessing Λ T N C loads F Q g x u)
    (a * (among' isOracle x).toNat + b * (among' isHash x).toNat + k * (among' isMessage x).toNat) := by
  have pass (x : Call Λ T N F ⊕ Names) : rate a b c x ≤ rate a b k x := Nat.add_le_add_left (Nat.mul_le_mul_right _ l') _
  rcases x with (z | n | ⟨n, x⟩) | σ
  · refine costs_then (rate_outside _) ?_
    rcases z with (z | z) | z <;> simp [among', low, isOracle, isHash, isMessage, Move.isOracle]
  · trivial
  · refine costs_ite (fun _ => trivial) ?_
    split
    exacts [costs_map (costs_via rate_outside (low_answer l ..)), ⟨pass _, fun _ => trivial⟩, trivial]
  · exact costs_ite (fun _ => trivial) (costs_ite (fun _ => ⟨pass _, fun _ => trivial⟩) fun _ _ => trivial)
theorem rate_atRun (l : 8960 * a + 128 * b ≤ k) (l' : c ≤ k) {A : (many Λ T N C loads F Q).Adversary} {qH q M : ℕ}
    (h : Law.Calls (among' isOracle) (A ()) qH) (h' : Law.Calls (among' isHash) (A ()) q) (h'' : Law.Calls (among' isMessage) (A ()) M) :
    Costs (rate a b c) (atRun g A ()) (a * qH + b * q + k * M) := by
  refine costs_map (costs_serve (w := sided (rate a b c) 0) (fun x t => ?_) (costs_map (costs_serve (rate_guessing l l')
    (costs_plus (costs_plus (costs_of_calls h fun _ => le_rfl) (costs_of_calls h' fun _ => le_rfl)) (costs_of_calls h'' fun _ => le_rfl)) _)) _)
  rcases x with x | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold keeps; dsimp only; split; exacts [trivial, fun _ _ => trivial]
end Many
open Many in
theorem guessCosts : GuessCosts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h h' h'' =>
  ⟨by simpa using (rate_atRun (a := 1) (b := 0) (c := 0) (k := 8960) le_rfl (Nat.zero_le _) h h' h'').calls fun _ => by simp [rate],
    by simpa using (rate_atRun (a := 0) (b := 1) (c := 0) (k := 128) le_rfl (Nat.zero_le _) h h' h'').calls fun _ => by simp [rate],
    by simpa using (rate_atRun (a := 0) (b := 0) (c := 1) (k := 1) (Nat.zero_le _) le_rfl h h' h'').calls fun _ => by simp [rate]⟩
end Graupel.Keygen.Links
