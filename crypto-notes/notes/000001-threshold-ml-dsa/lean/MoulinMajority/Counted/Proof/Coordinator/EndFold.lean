import Cost.Proof.EachMore
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.SafeBase
import MoulinMajority.Counted.Proof.Programs.SeatTask
import MoulinMajority.Proof.Packed.Base
open Cost Moulin.Engine
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Ending
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe (exLe exMap exAs)
variable {Q α γ : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v : Val} {c c' c'' : Code} {k m m' n : ℕ}
  {r : Cost.Rep α} {r' : Cost.Rep γ} {l : List α}

theorem exFoldBy {f : γ → α → Prog Q R γ} {b : γ} (g : α → ℕ) (I : ℕ → Cost.Rep γ) (h : Ev E v l (many r k) c m)
    (h' : Ev E v b (I l.length) c' m') (step : ∀ i < l.length, ∀ (y : Cost.Held (I (i + 1))) (z : Cost.Held r),
      Cost.Ex E δ J (pair (pair v y.w) z.w) (f y.a z.a) (I i) c'' (n + g z.a)) :
    Cost.Ex E δ J v (l.foldlM f b) (I 0) (foldCode c c' c'') (m + m' + k * (n + k.size + 23) + (l.map g).sum + 16) := by
  obtain ⟨x, y, j, e₁, h1, h4, h5⟩ := evTwice h h'
  refine ⟨?_⟩
  rw [foldlM_rounds, run, run, run, run, e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Cost.again _ x.rounds (pair v (pair x y))) _) _)
  rw [h1.2.1]
  refine ((Sim.again (r' := fun b w => I 0 b w.snd.snd) (left := fun i s => i * (n + k.size + 23) + (s.1.map g).sum + 1)
    (S := fun i s w => i ≤ l.length ∧ s.1.length = i ∧ w.fst = v ∧ many r k s.1 w.snd.fst ∧ I i s.2 w.snd.snd)
    (fun s w h => ⟨h.2.2.2.2, by omega⟩) ?_ _ _ _ ⟨le_rfl, rfl, rfl, h1, h4⟩).right' _).right _ ?_
  · rintro i ⟨_ | ⟨a, l'⟩, b⟩ w ⟨g1, g2, rfl, g4, g5⟩
    · cases g2
    obtain ⟨u, t, e, g6, g7⟩ := g4.split
    have := step i g1 ⟨b, _, g5⟩ ⟨a, w.snd.fst.fst, by rw [e]; exact g6⟩
    refine ((((this.out.maps (fun b => Sum.inl (l', b)) _).right' _).right' _).right' _).mono ?_
    rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨b', z, ⟨k1, k2⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have := Nat.size_le_size (g1.trans h1.1)
    exact ⟨by simp [Val.fst], ⟨by omega, by simpa using g2, rfl, by change many r k l' w.snd.fst.snd; rw [e]; exact g7, k1⟩,
      by simp only [Nat.size_one, Nat.succ_mul, List.map_cons, List.sum_cons] at *; omega⟩
  · rintro b _ g ⟨z, ⟨k1, k2⟩, rfl⟩
    have := Nat.mul_le_mul_right (n + k.size + 23) h1.1
    exact ⟨k1, by simp only at *; omega⟩
theorem exMapBy {f : α → Prog Q R γ} (g : α → ℕ) (h : Ev E v l (many r k) c m)
    (h' : ∀ z : Cost.Held r, Cost.Ex E δ J (pair v z.w) (f z.a) r' c' (n + g z.a)) : Cost.Ex E δ J v (l.mapM f) (many r' k)
      (.comp (walk .snd (.num 0) (.pair .snd (.comp .snd .fst))) (.pair .id (foldCode c (.num 0) (consIn c'))))
      (m + k * (n + 2 * k.size + 61) + (l.map g).sum + 40) := by
  rw [List.mapM_eq_reverse_foldlM_cons]
  refine exLe (exMap ((exFoldBy (n := n + 10) (m' := 1) g (fun i => many r' (l.length - i)) h ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩ fun i hi y z =>
    ⟨((h' z).out.maps _ _).right _ (by
      rintro _ _ g ⟨a, w, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨many_step h1 y.ok hi, by simp only; omega⟩)⟩).mono (fun _ _ u => u.le (u.1.trans h.long)) le_rfl)
    fun _ => inferInstance) (by ring_nf; omega)
theorem read_zero {s : Stream} (h : ∀ i, s i = 0) (a n : ℕ) : integer (s.read a n) = 0 := by
  unfold Stream.read; generalize List.range n = L
  induction L with
  | nil => rfl
  | cons x L ih =>
    have : nth s (a + x) = 0 := by unfold nth; split_ifs; exacts [h _, rfl]
    rw [List.map_cons, this, integer, List.foldr_cons, ← integer, ih]; rfl
theorem first_zero {L : List ℕ} {f : ℕ → ℕ} {p : ℕ × ℕ → Bool} (h : ∀ i, f i = 0) (n : ℕ) :
    (((L.map fun i => (f i, i)).filter p).getD n 0).1 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : ((L.map fun i => (f i, i)).filter p)[n]? with _ | y
  · rfl
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter (List.mem_of_getElem? e)); exact h x
theorem draw_zero {s : Stream} (h : ∀ i, s i = 0) (a n : ℕ) : s.draw a n = 0 := by
  rw [Byte.draw_fun]; beta_reduce; unfold Stream.kept; dsimp only
  generalize List.range (2 ^ 22 + 1024) = L
  exact first_zero (fun i => by rw [read_zero h, Nat.zero_mod]) n
theorem draws_zero (b : Bool) : draws 0 b = 0 := funext fun i => by
  rw [draws, draw_zero (s := 0) fun _ => rfl, Pi.zero_apply]
end MoulinMajority.Counted.Cheaters.Ending
