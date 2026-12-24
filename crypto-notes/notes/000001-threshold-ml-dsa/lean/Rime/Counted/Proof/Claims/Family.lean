import Rime.Counted.Proof.Claims.Form
import Rime.Counted.Proof.Claims.Near
import Rime.Counted.Proof.Laws.Counter
open Cost
noncomputable section
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 2000
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (Hash Signs marker forger lift)
open Cost.Data (code)
open scoped ENNReal
variable (x : Caps) (D : Val → PMF ℤ)

structure Mode where
  (o : Call x → Bool) (pre : Adversary x → ℕ → Prop) (T : Prices → ℕ → (ℕ → ℕ) → ℕ) (cap : Adversary x → Adversary x)
def ruled : Mode x := ⟨Sum.isLeft, fun A _ => Brief x A, fun y _ c => ownSteps x y c, id⟩
def printed : Mode x := ⟨fun _ => false, fun A Λ => Brief x A ∧ ∀ vk, Writes Sum.isLeft (A vk) Λ, countedSteps x,
  fun A vk => Shared.Games.Roster.Core.cut Sum.isLeft (blank x) (A vk) x.q⟩
variable {x} (m : Mode x)
section
variable (i : ℕ) (c : ℕ → ℕ) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)]
  [Cost.Data α'] [Nonempty α'] (below : Q' → Bool) (held : Adversary x → I' → Prog Q' R' α') (e : ℕ → ℝ≥0∞)
def Solves (M : Reduction) : Prop := ∀ y A Λ, m.pre A Λ → Fast x D y i c m.o (m.T y Λ c) A M I' R' α' below ∧
  ∀ z : I', (code z).size ≤ 2 ^ 18 → Close (2 ^ 23) (e (m.T y Λ c)) (held (m.cap A) z) ((layer x D y i m.o M I' R' α').run A z)
variable {D i c I' R' α' below held e}
theorem Solved.both (h : Solved x D i c I' R' α' below held e) :
    (∃ M, Solves D (ruled x) i c I' R' α' below held e M) ∧ ∃ M, Solves D (printed x) i c I' R' α' below held e M :=
  ⟨h.1.imp fun _ h y A _ p => h y A p, h.2.imp fun _ h y A Λ p => h y A Λ p.1 p.2⟩
end
variable (c : Row → ℕ → ℕ → ℕ)
def PartsBy : Prop := let L (A : Adversary x) := (lift x.C x.S).run A
  (∀ use (j : HonestParty x.G), ∃ M, Solves D m 0 (c x.ρ 0) (B 2592) (Signs x.L Bytes) (Option (Signed × Bytes)) Sum.isLeft
    (fun A => (forger x.C x.S use j).run ((marker x.C x.S).run A)) (fun _ => 0) M) ∧ ∀ r < x.W.qG,
  (∀ j < x.ρ.n ^ 2, ∀ k, ∃ M, Solves D m 1 (c x.ρ 1) (B 1568 × B 1568 × Key) Decaps Bool (fun _ => false) (fun A => heldKem x (L A) r j k)
    (fun _ => 1 / 2 ^ 1001) M) ∧
  (∀ j, ∃ M, Solves D m 2 (c x.ρ 2) Unit Use.Ans Bool (fun _ => false) (fun A => heldPrf x (L A) r j) (fun _ => 1 / 2 ^ 1001) M) ∧
  (∃ M, Solves D m 3 (c x.ρ 3) (Mat × Vec 6 Fq) Nothing Bool (fun _ => false) (fun A => heldKey x (L A) r) (fun T => 2 * x.ε * T) M) ∧
  ∃ M, Solves D m 4 (c x.ρ 4) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution (fun _ => true) (fun A => heldSis x (L A) r) (fun T => 2 * x.ε * T) M
variable {D m c}
theorem Parts.by (h : Parts c) (H : Hyps x D) : PartsBy D (ruled x) c ∧ PartsBy D (printed x) c :=
  have p := h x D H
  ⟨⟨fun use j => (p.1 use j).both.1, fun r hr => let q := p.2 r hr
      ⟨fun j hj k => (q.1 j hj k).both.1, fun j => (q.2.1 j).both.1, q.2.2.1.both.1, q.2.2.2.both.1⟩⟩,
    fun use j => (p.1 use j).both.2, fun r hr => let q := p.2 r hr
      ⟨fun j hj k => (q.1 j hj k).both.2, fun j => (q.2.1 j).both.2, q.2.2.1.both.2, q.2.2.2.both.2⟩⟩
theorem tiny : (1 / 2 ^ 1001 : ℝ≥0∞) ≤ .ofReal (1 / 2 ^ 1001) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
theorem slack (ε : NNReal) (T : ℕ) : (2 * ε * T : ℝ≥0∞) ≤ .ofReal (2 * ε * T) := by
  have := slack_le (2 * ε) (le_refl T)
  push_cast at this; exact this
theorem five (H : Hyps x D) (h : PartsBy D m c) : ∃ F : Family x Reduction, ∀ y A Λ, m.pre A Λ → let T (i) := m.T y Λ (c x.ρ i)
    AllFast x D y c m.o T A F ∧ (held x (m.cap A)).Le (advantages x D y m.o T A F) := by
  obtain ⟨u, h⟩ := h
  choose U hU using u
  have : Nonempty Reduction := ⟨U true ⟨_, H.fit.honest⟩⟩
  have k (r) (hr : r < x.W.qG) (j) (hj : j < x.ρ.n ^ 2) (n) (hn : n < x.W.qRun) := (h r hr).1 j hj ⟨n, hn⟩
  choose K hK using k
  have p (r) (hr : r < x.W.qG) := (h r hr).2.1
  have l (r) (hr : r < x.W.qG) := (h r hr).2.2.1
  have s (r) (hr : r < x.W.qG) := (h r hr).2.2.2
  choose! P hP using p
  choose! L hL using l
  choose! S hS using s
  refine ⟨⟨fun use j => U use (if g : Honest (G := x.G) j then ⟨j, g⟩ else ⟨_, H.fit.honest⟩),
    fun r j n => if g : r < x.W.qG ∧ j < x.ρ.n ^ 2 ∧ n < x.W.qRun then K r g.1 j g.2.1 n g.2.2 else this.some, P, L, S⟩,
    fun y A Λ pre => ⟨⟨fun use j => (hU use _ y A Λ pre).1, fun r hr => ⟨fun j hj n hn => ?_, fun j => (hP r hr j y A Λ pre).1,
      (hL r hr y A Λ pre).1, (hS r hr y A Λ pre).1⟩⟩, fun use j (g : Honest (G := x.G) j) => ?_, fun r hr j hj n hn => ?_,
      fun r hr j => ?_, fun r hr => ⟨abs_nonneg _, ?_⟩, fun r hr => ?_⟩⟩
  · simp only [dif_pos (show _ ∧ _ ∧ _ from ⟨hr, hj, hn⟩)]; exact (hK r hr j hj n hn y A Λ pre).1
  · simp only [held, advantages, dif_pos g]; exact plain_near H (hU use _ y A Λ pre).2
  · simp only [held, advantages, dif_pos (show _ ∧ _ ∧ _ from ⟨hr, hj, hn⟩), dif_pos hn]
    exact (cca_near H tiny (by positivity) (hK r hr j hj n hn y A Λ pre).2).trans_eq (by norm_num)
  · simp only [held, advantages]
    exact (held_near H tiny (by positivity) (Laws.held_counters (x := x) H.row _ r j) ((hP r hr j y A Λ pre).2 () (by decide))).trans_eq (by norm_num)
  · simp only [held, advantages]
    exact (mlwe_near (slack ..) (by positivity) (hL r hr y A Λ pre).2 _).trans_eq (by ring)
  · have := target_near (slack ..) (by positivity) (hS r hr y A Λ pre).2
    have p : (0 : ℝ) ≤ x.ε * m.T y Λ (c x.ρ 4) := by positivity
    simp only [held, advantages]
    linarith
end Rime.Counted
