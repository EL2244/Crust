import Graupel.Keygen.Links.Statement.Many
import Graupel.Keygen.Links.Proof.Tidy
import Graupel.Keygen.Links.Proof.JoinMoved
/-! # Each stream that the game reads names two parties of the committee -/
noncomputable section
namespace Graupel.Keygen.Links.Join
open Classical Finset Function Common Common.Threshold Whole
open Program (rest)
variable {Λ : Tools} {T N R Q : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

section
variable {Z α β : Type} {V : Z → Type} {o : Z → Bool}
theorem Safe.each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Safe o (fun _ => True) (f i)) : Safe o (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => trivial
theorem Safe.ite {P : α → Prop} {c : Prop} {_ : Decidable c} {p p' : Prog Z V α} (h : Safe o P p) (h' : Safe o P p') :
    Safe o P (if c then p else p') := by split <;> assumption
theorem Safe.mapM {f : α → Prog Z V β} (h : ∀ a, Safe o (fun _ => True) (f a)) (l : List α) : Safe o (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ _ => ih.bind fun _ _ => trivial
end
variable (N) in
def far : Public ⊕ Λ.Secret Λ.Name Λ.Hist → Bool | .inr (.inl y) => decide ¬ (y.2.1.val < N ∧ y.2.2.1.val < N) | _ => false
variable (N) in
def out : (Oracle ⊕ Stream) ⊕ Prim Λ → Bool
  | .inr (.pad i ..) | .inr (.vow i ..) => decide ¬ i.val < N
  | .inr (.tag i j ..) | .inr (.test i j ..) | .inr (.point i j ..) | .inr (.encrypt i j ..) | .inr (.decrypt i j ..)
  | .inr (.stored i j _) => decide ¬ (i.val < N ∧ j.val < N)
  | _ => false
theorem safe_stream (w : Ring Λ) (i j) {x : Input Λ.Name Λ.Hist} (h : x.1.val < N ∧ x.2.1.val < N) :
    Safe (far N) (fun _ => True) (w.stream C i j x) := by
  unfold Ring.stream; split_ifs
  exacts [trivial, ⟨decide_eq_false (not_not.2 h), fun _ => trivial⟩]
theorem ends_lt {i j : Party} (h : i.val < N ∧ j.val < N) : (min i j).val < N ∧ (max i j).val < N := by
  rcases le_total i j with c | c <;> simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, c, h, and_self]
theorem safe_share (w : Ring Λ) {i : Party} (h : i.val < N) (ι d) : Safe (far N) (fun _ => True) (w.zeroShare N C i ι d) := by
  refine (Safe.each fun j => ?_).map fun _ _ => trivial
  split_ifs with p
  exacts [(safe_stream w i j (ends_lt ⟨h, p.1⟩)).map fun _ _ => trivial, trivial]
theorem safe_below (x) (w : Ring Λ) (h : out N x = false) : Safe (far N) (fun _ => True) (below Λ N C x w) := by
  rcases x with z | x
  · exact ⟨rfl, fun _ => trivial⟩
  cases x <;> simp only [out, decide_eq_false_iff_not, not_not] at h
  case pad => exact (safe_share w h ..).map fun _ _ => trivial
  case vow =>
    simp only [below, Ring.answer]; split
    exacts [trivial, (safe_share w h ..).bind fun _ _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩]
  case tag | encrypt => exact (safe_stream w _ _ h).map fun _ _ => trivial
  case test | decrypt => exact (safe_stream w _ _ h.symm).map fun _ _ => trivial
  case point => exact (safe_stream w _ _ (by split_ifs; exacts [h, h.symm])).map fun _ _ => trivial
  case stored => exact (safe_stream w _ _ (ends_lt h)).map fun _ _ => trivial
  case link | reveal => trivial
  all_goals exact ⟨rfl, fun _ => trivial⟩
theorem safe_step (l : T ≤ N) (s : Seat Λ) (h : s.me.val < N) (o) : Safe (out N) (·.2.2.me = s.me) (s.step T N loads o) := by
  have r : Counts.Rated (Λ := Λ) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ T N s.me (s.round + 1) fun x => (out N x).toNat := by
    refine ⟨fun _ => le_rfl, fun x u => ?_⟩
    cases x <;> simp only [Counts.Near] at u <;> simp only [out, Counts.Rates.of, Nat.le_zero, Bool.toNat_eq_zero,
      decide_eq_false_iff_not, not_not] <;> obtain ⟨rfl, u⟩ := u <;> omega
  rcases Counts.step_moves (T := T) (N := N) (loads := loads) s o with v | ⟨-, v⟩
  · rw [v]; rfl
  · exact bind_pure (s.step T N loads o) ▸ (Safe.of ((r.step (k := 0) (n := 0) (by simp [Counts.Rates.Fits]) o).calls fun _ => le_rfl) v).bind
      fun _ u => u.1
theorem safe_answer (l : T ≤ N) (x) (u : (wire Λ T N C loads F).S) (h : ∀ i, (u.1.1 i).me = i) :
    Safe (far N) (fun r => ∀ i, (r.2.1.1 i).me = i) ((wire Λ T N C loads F).answer x u) := by
  obtain ⟨⟨s, g, e⟩, w⟩ := u
  refine (Safe.serve (o := out N) (I := fun _ => True) (P := fun r => ∀ i, (r.2.1 i).me = i) (fun y w c _ => safe_below y w c) ?_
    trivial).map fun _ u => u.1
  rcases x with x | z | x | ⟨i, o⟩
  · simp only [front]; split_ifs
    · exact ((Safe.free _).via fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).map fun _ _ => h
    · exact h
  · exact ⟨rfl, fun _ => h⟩
  · exact ⟨rfl, fun _ => h⟩
  · simp only [front]; split_ifs with c
    · refine (safe_step l (s i) (by rw [h i]; exact (mem_filter.1 c).2.1) o).map fun y v j => ?_
      rcases eq_or_ne j i with rfl | n
      · simpa using v.trans (h j)
      · simpa [n] using h j
    · exact h
def Seated (u : Λ.Name × List (Λ.Name × (wire Λ T N C loads F).S)) : Prop := ∀ y ∈ u.2, ∀ i, (y.2.1.1 i).me = i
theorem safe_many (l : T ≤ N) (x) (u : (many Λ T N C loads F Q).S) (h : Seated u) :
    Safe (far N) (Seated ·.2) ((many Λ T N C loads F Q).answer x u) := by
  rcases x with z | s | ⟨s, x⟩
  · exact ⟨rfl, fun _ => h⟩
  · exact h
  dsimp only; split
  · rename_i y e
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
    split_ifs
    · refine (safe_answer l x _ (h (s, y) (by simp [e]))).map fun r v y m => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
      split_ifs; exacts [v, h z hz]
    · exact h
  · exact h
theorem safe_enter (x) (u : (many Λ T N C loads F Q).S) (h : Seated u) : Safe (far N) Seated ((many Λ T N C loads F Q).enter x u) := by
  dsimp only; split_ifs
  · intro y m
    rcases List.mem_append.1 m with m | m
    · exact h y m
    · cases List.mem_singleton.1 m; exact fun _ => rfl
  · exact h
attribute [local irreducible] Cut.opened in
open MoulinUnaided.EngineWire in
theorem safe_opened (l : T ≤ N) {X : Type} {RX : X → Type} {Γ} (Φ : Wider Γ) (ρ L lay) (A : Named.Beside _ Γ RX _) :
    Safe (Sum.elim (far N) fun _ => false) (fun _ => True) (Cut.opened Φ ρ L ((rest (many Λ T N C loads F Q) T N C R).after lay) A) := by
  have hand (v e) (k) (h : Seated k.1) : Safe (far N) (Seated ·.2.1) ((rest (many Λ T N C loads F Q) T N C R).handOver v e k) := by
    unfold MoulinUnaided.Engine.Rest.handOver; split_ifs
    exacts [((safe_enter _ _ h).map (P' := (Seated ·.2)) fun _ u => u).map fun _ u => u, h]
  refine opened_safe Φ ρ L ((rest (many Λ T N C loads F Q) T N C R).after lay) (o := far N) (I := fun k => Seated k.1)
    (fun _ m => nomatch m) (fun x k h => ?_) (fun a k _ => ?_) A
  · rcases x with (x | ⟨_ | v, _ | _⟩) | _ | _
    · exact (safe_many (Q := Q) l x _ h).map fun _ u => u
    · exact Safe.ite (fun _ _ => h) h
    · exact h
    · exact h
    · exact Safe.ite (fun _ _ => hand _ _ _ h) h
    · exact fun _ _ => h
    · exact hand _ _ _ h
  · exact ((Safe.mapM (fun y => ((Safe.free _).via fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).map fun _ _ => trivial) _).map
      (P' := fun _ => True) fun _ _ => trivial).map fun _ _ => trivial
end Graupel.Keygen.Links.Join
