import ExactSeeds.Robust.Proof.Runs
import ExactSeeds.Robust.Witness.IdealProfiles
import ExactSeeds.Witness.RunsTwice
/-! # Two online sets on one nonce, in the whole game

This is a control on the parties themselves, over the true values. With `3f + 2` holders two online sets may share corrupt parties only.
Both run one attempt to its end on two messages, and the two responses differ by `(c - c') s₁`. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Robust.Completes Robust.Proof.Runs
open Common hiding law
open Protocol (partsOf newOf)
open LowerBounds.Exact (law fixedHash)
open ExactSeeds.Proof.Loop ExactSeeds.Witness
namespace Twice

/-- A batch of all holders, with one attempt on new parts and one gate. -/
def stock (N : ℕ) : BatchReq N := ⟨univ, none, 1, 1, 1, [((0, 0), (0, 0))]⟩
/-- The request on this attempt and this gate. -/
def request {Γ : Profile} (O : Finset (Fin Γ.N)) (m : Bytes) : Request Γ := ⟨m, O, [(0, 0)], [(0, 0)], 0, 0⟩
variable (H : Bytes → Out) {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N)) (z : ρ.Z) (O O' : Finset (Fin Γ.N)) (m m' : Bytes)
/-- Two approvals, the batch, and two honest runs on its attempt and its gate. -/
def twoSets (pk : Online.Key) : Driver Γ ρ (Option Sig × Option Sig) := do
  let _ ← toAll Γ ρ C O (.approve · m)
  let _ ← toAll Γ ρ C O' (.approve · m')
  batch Γ ρ C 0 (stock Γ.N) z 0
  let o ← run H Γ ρ C pk (request O m) 0
  let o' ← run H Γ ρ C pk (request O' m') 0
  pure (o.1, o'.1)
/-- Two online sets of `2f + 1` or more share no honest party, at most `f` parties are corrupt, and both messages are admitted. -/
structure Apart : Prop where
  small : Γ.f ≤ 127
  corrupt : #C ≤ Γ.f
  sizes : 2 * Γ.f + 1 ≤ #O ∧ 2 * Γ.f + 1 ≤ #O'
  admits : Γ.admits m ∧ Γ.admits m'
  apart : ∀ j ∈ O, j ∈ O' → j ∈ C

theorem twoSets_same {E : Scene} {z O O' m m'} (h : Apart E.C O O' m m') (cap : 1 ≤ E.cap) (key : size E.s.2 ≤ 4) :
    (Prod.fst <$> (twoSets E.H E.C z O O' m m' E.pk).serve E.host (State.start (Held.empty E.ρ))).Same (do
      let k ← several 1 (nonce 3) 0; let f ← several 1 (nonce 2) 0; let g ← several 1 (unif Gate) 0
      let one (msg : Bytes) := honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu msg)
        (join (k 0) (f 0)) fun p => (g 0 p).val + (0 : ℕ → Vec 6 ℤ) 0 p
      pure (← one m, ← one m')) := by
  obtain ⟨_, _, e, rfl⟩ := ends_approve (E := E) O m (State.start (Held.empty E.ρ))
  obtain ⟨_, _, e', rfl⟩ := ends_approve O' m' (approvedBy O m (State.start (Held.empty E.ρ)))
  set s₀ : E.St := approvedBy O' m' (approvedBy O m (State.start (Held.empty E.ρ))) with hs
  have blank j : ∃ l, s₀.party j = ⟨l, fun _ _ => .gone, fun _ => false, fun _ => none, [], [], []⟩ ∧ (j ∈ O \ E.C → m ∈ l) ∧
      (j ∈ O' \ E.C → m' ∈ l) := by
    simp only [hs, approvedBy, Scene.putAll, State.start]
    split_ifs <;> exact ⟨_, rfl, by simp [*], by simp [*]⟩
  have all : 2 * E.Γ.f + 1 ≤ #(univ : Finset (Fin E.Γ.N)) := h.sizes.1.trans (card_le_univ _)
  have zero : ∀ g p, 0 ≤ (0 : ℕ → Vec 6 ℤ) g p ∧ (0 : ℕ → Vec 6 ℤ) g p ≤ E.Γ.f * 1023 := fun _ _ => ⟨le_rfl, by simp⟩
  have may : MayBatch s₀ (stock E.Γ.N) 0 := ⟨fun j _ => ⟨mem_univ _, all, by obtain ⟨l, e, -⟩ := blank j; simp [e],
    fun k => by cases k <;> simp [partsOf, newOf, stock, hs, approvedBy, Scene.putAll, State.start]⟩, all, cap, zero⟩
  rw [twoSets, serve_seq, e, pure_bind, serve_seq, e', pure_bind]
  refine law_batch may _ Prod.fst _ fun kp f g ω ζ p => ?_
  set w := laid E (stock E.Γ.N) s₀.batches.length 0 s₀.values kp f g ω ζ
  have ready {P msg} (c : 2 * E.Γ.f + 1 ≤ #P) (ad : E.Γ.admits msg) (ap : ∀ j ∈ P \ E.C, msg ∈ (s₀.party j).approves) :
      Ready (request P msg) 0 (batched s₀ (stock E.Γ.N) w p) := by
    have mem {j} (hj : j ∈ P \ E.C) : j ∈ (stock E.Γ.N).prep \ E.C := mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩
    refine ⟨⟨card_pos.1 (by have := le_card_sdiff E.C P; have := h.corrupt; dsimp only [request]; omega), c⟩, fun j hj => ?_,
      fun j hj => ?_, fun y hy => ⟨y, ?_⟩, fun _ _ => rfl⟩
    · unfold MayStart
      rw [batched_party, readyOn, if_pos (mem hj)]
      refine ⟨(mem_sdiff.1 hj).1, c, nofun, List.nodup_singleton _, List.nodup_singleton _, ⟨by simp [request], Subset.rfl⟩, ?_, ?_, fun y hy => ?_, ad, ap j hj⟩
      · simp [Local.verdict, request, stock, show s₀.batches.length = 0 from rfl]
      · simp [Local.verdict, request, stock, newOf, partsOf, show s₀.batches.length = 0 from rfl]
      · obtain rfl : y = (0, 0) := by simpa [request] using hy
        exact ⟨univ, rfl, subset_univ _⟩
    · obtain ⟨l, e, -⟩ := blank j
      rw [batched_party, readyOn, if_pos (mem hj), e]; rfl
    · obtain rfl : y = (0, 0) := by simpa [request] using hy
      rfl
  have r := ready h.sizes.1 h.admits.1 fun j hj => by obtain ⟨l, e, a, -⟩ := blank j; exact e ▸ a hj
  have r' := ready h.sizes.2 h.admits.2 fun j hj => by obtain ⟨l, e, -, a⟩ := blank j; exact e ▸ a hj
  have far j (hj : j ∈ O' \ E.C) : j ∉ O \ E.C := fun c => (mem_sdiff.1 c).2 (h.apart j (mem_sdiff.1 c).1 (mem_sdiff.1 hj).1)
  obtain ⟨o, s₁, e₁, R⟩ := ends_run r
  obtain ⟨o', s₂, e₂, R'⟩ := ends_run (r := request O' m') (n := 0) (st := s₁) ⟨r'.online,
    fun j hj => mayStart_congr (r'.may j hj) (R.others j (far j hj)) R.same.2.1,
    fun j hj => by rw [R.others j (far j hj)]; exact r'.length j hj, by rw [R.same.2.2.2]; exact r'.own, R.clean⟩
  obtain ⟨wired, nonce⟩ := wired_laid (q := stock E.Γ.N) (b := 0) (named := 0) (h := s₀.values) (k := kp) (f := f) (g := g) (ω := ω)
    (ζ := ζ) (y := (0, 0)) (j := 0) (i := 0) Nat.one_pos rfl keptLaid_new
  have out (P msg) := (Proof.Turns.inTurn_one rfl).symm.trans (output_eq (r := request P msg) (h := w) (y := fun i => join (kp i) (f i))
    (m := fun i p => (g i p).val + (0 : ℕ → Vec 6 ℤ) i p) ExactSeeds.Proof.marks key h.small
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact wired) (fun a ha => by rw [Nat.lt_one_iff.1 ha]; exact nonce.symm)
    (fun a ha => by rw [Nat.lt_one_iff.1 ha]; rfl) fun i => Proof.Turns.gate_range (zero i) (g i))
  have a := out O m
  have a' := out O' m'
  have o₂ := R'.out
  rw [R.same.1] at o₂
  erw [← R.out] at a
  erw [← o₂] at a'
  erw [serve_seq, e₁, pure_bind, serve_seq, e₂, pure_bind]
  dsimp only [request] at a a' ⊢
  rw [a, a']
  rfl
end Twice
open Twice

/-- With `3f + 2` holders or more, and `f ≤ 127`, two online sets lie apart on any two admitted messages. -/
theorem apart_exists {Γ : Profile} (N : 3 * Γ.f + 2 ≤ Γ.N) (f : Γ.f ≤ 127) {m m' : Bytes} (ad : Γ.admits m) (ad' : Γ.admits m') :
    ∃ C O O' : Finset (Fin Γ.N), Apart C O O' m m' :=
  let ⟨C, O, O', c, o, o', h⟩ := online_sets_apart N
  ⟨C, O, O', f, c, ⟨o.ge, o'.ge⟩, ⟨ad, ad'⟩, h⟩
/-- Contrast: under a valid profile no two online sets lie apart. -/
theorem never_apart {Γ : Profile} (V : Γ.Valid) (C O O' : Finset (Fin Γ.N)) (m m' : Bytes) : ¬ Apart C O O' m m' := fun h =>
  let ⟨j, a, b, c⟩ := (online_sets_meet V h.corrupt h.sizes.1 h.sizes.2).2
  c (h.apart j a b)
/-- Control: if two online sets share no honest party, they run one attempt on two messages against the parties themselves. At the
design's slots and under a short key both sign with positive chance, and whenever both sign, the responses differ by `(c - c') s₁`. -/
theorem two_sets_release (H : Bytes → Out) {Γ : Profile} {ρ : Rule} (z : ρ.Z) {C O O' : Finset (Fin Γ.N)} {m m' : Bytes}
    (h : Apart C O O' m m') (hσ : Γ.σ = design) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    let P := (play H C 1 a s (twoSets H C z O O' m m')).map Prod.fst
    0 < P.toOuterMeasure {o | o.1 ≠ none ∧ o.2 ≠ none} ∧ ∀ τ τ', (some τ, some τ') ∈ P.support →
      τ.z - τ'.z = scale (sampleInBall (H τ.ct) - sampleInBall (H τ'.ct)) (modq s.1) := by
  let E : Scene := ⟨H, Γ, ρ, C, 1, a, s⟩
  intro P
  have zero : ∀ p, 0 ≤ (0 : ℕ → Vec 6 ℤ) 0 p ∧ (0 : ℕ → Vec 6 ℤ) 0 p ≤ Γ.f * 1023 := fun _ => ⟨le_rfl, by simp⟩
  rw [show P = law _ from (law_map ..).symm.trans ((twoSets_same (E := E) h le_rfl h2).env_law _), law_draws]
  refine ⟨?_, fun τ τ' h => ?_⟩
  · rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    obtain ⟨k, hk⟩ := exists_many (zero_mem_nonce 3) 0 0
    obtain ⟨f, hf⟩ := exists_many (zero_mem_nonce 2) 0 0
    obtain ⟨g, hg⟩ := (many 1 (unif Gate) 0).support_nonempty
    obtain ⟨τ, e⟩ := ExactSeeds.Proof.zero_signs_honest H a.2 h1 h2 (E.mu m) (Proof.Turns.gate_range zero (g 0))
    obtain ⟨τ', e'⟩ := ExactSeeds.Proof.zero_signs_honest H a.2 h1 h2 (E.mu m') (Proof.Turns.gate_range zero (g 0))
    refine ⟨(some τ, some τ'), ?_, by simp⟩
    simp only [PMF.mem_support_bind_iff]
    refine ⟨_, hk, _, hf, g, hg, ?_⟩
    simp only [E] at e e' ⊢
    simp only [ExactSeeds.Proof.Loop.cons, join_zero, hσ, e, e', pure_bind, law_pure]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  · simp only [PMF.mem_support_bind_iff] at h
    obtain ⟨k, -, f, -, g, -, h⟩ := h
    obtain ⟨o, ho, h⟩ := mem_seq h
    obtain ⟨o', ho', h⟩ := mem_seq h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_pure h)
    rw [response_eq ho, response_eq ho', sub_scale]
    abel
end ExactSeeds.Robust.Witness
