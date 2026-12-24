import Refine.Glaze.Proof.Reasons.Tools
/-! # Values of programs on a table, and blocks of a shadow -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {g : Y.Tables} {α β : Type}

theorem Yields.pure (a : α) : Yields g (pure a) a := rfl
theorem Yields.of_eq {a b : α} (h : a = b) : Yields g (Pure.pure a) b := h
theorem Yields.next {p : Above₅ Y α} {f : α → Above₅ Y β} {v} (a : α) (h : Yields g p a) (k : Yields g (f a) v) : Yields g (p >>= f) v := h.bind k
theorem Yields.over {p : Above₅ Y α} {f : α → β} {v} (a : α) (h : Yields g p a) (e : f a = v) : Yields g (f <$> p) v := h.map e
theorem Yields.argued {p : Code₃ Y.G α} (h : Common.NoDraw p) {a} (e : fixed (argued g) p = .pure a) :
    Yields g (p.via fun z => Play.look (.inl (.inr (.inr z)))) a := by
  induction p with
  | ret b => exact ((PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff b b).2 rfl : b ∈ (PMF.pure a).support))
  | draw p c ih => exact h.elim
  | ask x c ih => exact ih _ (h _) e
/-- The first member whose value misses its commitment. -/
theorem Yields.missed {S : Finset (Party Y.ρ)} {p : Pool} {made commits} (v : Party Y.ρ → Dig) (h : ∀ j ∈ S, Yields g (made j) (v j)) :
    Yields g (missed S p made commits) (reasonOf (p.opens (across (G := Y.G) S fun j => str (v j)) commits)) :=
  .over _ (.members v h) (by rw [across_congr (g := fun j => str (v j)) fun j hj => by simp only [if_pos hj]])

theorem Shadows.names {a p : Pool} (h : Shadows a p) (x y) : a.names x y = p.names x y := by
  rw [Pool.names, Pool.names, h.named.1, h.named.2.2.2]
theorem SameBound.picks {a b : Bound} (h : SameBound a b) (n : ℕ) : a.picks[n]!.map (·.c) = b.picks[n]!.map (·.c) := by
  have := congrArg (·[n]?) h.2.2.2.2.1
  simp only [List.getElem?_map] at this
  simp only [List.getElem!_eq_getElem?_getD]
  revert this
  cases a.picks[n]? <;> cases b.picks[n]? <;> simp
theorem SameBound.nil {a b : Bound} (h : SameBound a b) : a.picks = [] ↔ b.picks = [] := by
  have := congrArg List.length h.2.2.2.2.1
  simp only [List.length_map] at this
  rw [← List.length_eq_zero_iff, this, List.length_eq_zero_iff]
/-- The pool of a signer is live in the game. -/
theorem Sim.living {pub dealt} {s : Hosted Y} {t c} (h : Sim g pub dealt s t c) {i S} (hi : HasSigner i S) {p} (hp : p ∈ (s.signers i S).pool) :
    ∃ id hd r m, Live g i S t (c.state i) id hd r m p ∧ r.set = S ∧ r.size = p.blocks * Y.ρ.K ∧ p.blocks * Y.ρ.K < 2 ^ 16 := by
  have P := (h.signers i S hi).2
  rw [Pooled] at P
  split at P
  · rw [P] at hp; cases hp
  · obtain ⟨hd, r, m, -, -, -, -, -, a6, a7, -, a9, -, a11, z⟩ := P
    rw [show (s.signers i S).pool = _ from hp] at z
    exact ⟨_, hd, r, m, z, a6, by rw [z.named.2.2.2, a7, a9], by rw [z.named.2.2.2, a7]; exact a11⟩

end Refine.Glaze.Play
