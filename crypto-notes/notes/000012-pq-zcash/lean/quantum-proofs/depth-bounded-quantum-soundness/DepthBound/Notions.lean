import DepthBound.Game
/-! Lemma 1: the usual notions of round-by-round soundness and knowledge give round errors. -/
open Finset Classical
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ} [Fintype Y] {F : Format Pos X Sym Dg Y h R}

/-- A state bit for partial transcripts: pre r before challenge r and post r after it. It is 0 on the empty transcript
of a statement outside live, is not raised by the prover's moves, and is 1 on accepted transcripts. -/
structure State (acc : (Pos → Sym) → (Fin (R + 1) → Y) → Last → Prop) (live : (F.stmt → Sym) → Prop) where
  pre : ∀ r, F.Pre r → Prop
  post : ∀ r, F.Pre r → Y → Prop
  first : ∀ f y, pre 0 (F.pre 0 f y) → live fun b => f b
  next : ∀ (r : Fin R) f y, pre r.succ (F.pre r.succ f y) → post r.castSucc (F.pre r.castSucc f y) (y r.castSucc)
  last : ∀ f y l, acc f y l → post (Fin.last R) (F.pre (Fin.last R) f y) (y (Fin.last R))

theorem State.flip {acc : (Pos → Sym) → (Fin (R + 1) → Y) → Last → Prop} {live} (σ : State (F := F) acc live) {f y l}
    (a : acc f y l) (d : ¬ live fun b => f b) : ∃ r, ¬ σ.pre r (F.pre r f y) ∧ σ.post r (F.pre r f y) (y r) := by
  by_contra k
  have k : ∀ r, σ.post r (F.pre r f y) (y r) → σ.pre r (F.pre r f y) := fun r b => by_contra fun c => k ⟨r, c, b⟩
  have : ∀ r, σ.pre r (F.pre r f y) := fun r =>
    Fin.reverseInduction (k _ (σ.last f y l a)) (fun r ih => k _ (σ.next r f y ih)) r
  exact d (σ.first f y (this 0))

/-- (a) Round-by-round soundness, with an extractor that outputs a witness of every true statement. -/
theorem of_soundness (P : Iop F Last Wit) {ε : ℝ} (ε0 : 0 ≤ ε) (σ : State (F := F) P.acc fun ξ => ∃ u, P.rel ξ u)
    (few : ∀ r τ, ¬ σ.pre r τ → ((univ.filter (σ.post r τ)).card : ℝ) ≤ ε * Fintype.card Y)
    (ext : ∀ f y l, (∃ u, P.rel (fun b => f b) u) → P.rel (fun b => f b) (P.ext f y l)) : P.RoundErrors ε := by
  refine ⟨fun r τ => if σ.pre r τ then ∅ else univ.filter (σ.post r τ), fun r τ => ?_, fun f y l a k => ext f y l ?_⟩
  · split_ifs with c
    exacts [by simp; positivity, few r τ c]
  · by_contra d
    obtain ⟨r, c, b⟩ := σ.flip a d
    exact k r (by simp [c, b])

/-- (b) Round-by-round knowledge with round extractors e r, and an extractor that tries every prefix. -/
theorem of_knowledge (P : Iop F Last Wit) {ε : ℝ} (ε0 : 0 ≤ ε) (σ : State (F := F) P.acc fun _ => False)
    (e : ∀ r, F.Pre r → Wit)
    (many : ∀ r f y, ¬ σ.pre r (F.pre r f y) → ε * Fintype.card Y < ((univ.filter (σ.post r (F.pre r f y))).card : ℝ) →
      P.rel (fun b => f b) (e r (F.pre r f y)))
    (ext : ∀ f y l r, P.rel (fun b => f b) (e r (F.pre r f y)) → P.rel (fun b => f b) (P.ext f y l)) :
    P.RoundErrors ε := by
  refine ⟨fun r τ => if ((univ.filter (σ.post r τ)).card : ℝ) ≤ ε * Fintype.card Y then univ.filter (σ.post r τ) else ∅,
    fun r τ => ?_, fun f y l a k => ?_⟩
  · split_ifs with c
    exacts [c, by simp; positivity]
  · obtain ⟨r, c, b⟩ := σ.flip a id
    refine ext f y l r (many r f y c (not_le.1 fun d => k r ?_))
    simp [d, b]

/-- The state of (c), which also takes a candidate witness, and the round extractor e. The last message is a
candidate. -/
structure WitState (P : Iop F Wit Wit) where
  pre : ∀ r, F.Pre r → Wit → Prop
  post : ∀ r, F.Pre r → Y → Wit → Prop
  e : ∀ r, F.Pre r → Y → Wit → Wit
  first : ∀ f y u, pre 0 (F.pre 0 f y) u → P.rel (fun b => f b) u
  next : ∀ (r : Fin R) f y u, pre r.succ (F.pre r.succ f y) u → post r.castSucc (F.pre r.castSucc f y) (y r.castSucc) u
  last : ∀ f y l, P.acc f y l → post (Fin.last R) (F.pre (Fin.last R) f y) (y (Fin.last R)) l

/-- The candidate before challenge r: the round extractors applied backward from the last message. -/
def WitState.back {P : Iop F Wit Wit} (σ : WitState P) (f : Pos → Sym) (y : Fin (R + 1) → Y) (l : Wit) :
    Fin (R + 1) → Wit :=
  Fin.reverseInduction (σ.e _ (F.pre (Fin.last R) f y) (y (Fin.last R)) l)
    fun r u => σ.e _ (F.pre r.castSucc f y) (y r.castSucc) u

/-- (c) Relaxed round-by-round knowledge at proximity 0. -/
theorem of_relaxed (P : Iop F Wit Wit) {ε : ℝ} (σ : WitState P)
    (few : ∀ r τ, ((univ.filter fun y => ∃ u, σ.post r τ y u ∧ ¬ σ.pre r τ (σ.e r τ y u)).card : ℝ) ≤ ε * Fintype.card Y)
    (ext : ∀ f y l, P.ext f y l = σ.back f y l 0) : P.RoundErrors ε := by
  refine ⟨fun r τ => univ.filter fun y => ∃ u, σ.post r τ y u ∧ ¬ σ.pre r τ (σ.e r τ y u), few, fun f y l a k => ?_⟩
  have k : ∀ r u, σ.post r (F.pre r f y) (y r) u → σ.pre r (F.pre r f y) (σ.e r (F.pre r f y) (y r) u) :=
    fun r u b => by_contra fun c => k r (by simpa using ⟨u, b, c⟩)
  have : ∀ r, σ.pre r (F.pre r f y) (σ.back f y l r) := fun r => by
    induction r using Fin.reverseInduction with
    | last => rw [WitState.back, Fin.reverseInduction_last]; exact k _ _ (σ.last f y l a)
    | cast r ih => rw [WitState.back, Fin.reverseInduction_castSucc]; exact k _ _ (σ.next r f y _ ih)
  rw [ext]
  exact σ.first f y _ (this 0)

end DepthBound
