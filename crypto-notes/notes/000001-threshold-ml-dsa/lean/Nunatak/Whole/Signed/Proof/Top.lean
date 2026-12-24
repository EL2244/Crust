import Nunatak.Whole.Signed.Proof.Layer
/-! # The claims of the whole with signed broadcasts from those of its layers -/
noncomputable section
namespace Nunatak.Whole.Signed
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (pairAt paired)
open Nunatak.Engine.Keygen.Bind (draws Paired Unbound)
open Nunatak.Engine.Keygen.Signed (Scheme Said Note bases level flat Forged)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)

/-! ## Events that read no value of a digest -/
theorem level_at {N : List (Keygen.Bind.Note κ)} {k : ℕ} {n} : (N.map level)[k]? = some n ↔ ∃ m, N[k]? = some m ∧ level m = n := by
  rw [List.getElem?_map, Option.map_eq_some_iff]
theorem paired_level (N : List (Keygen.Bind.Note κ)) (k i a) : Paired c (N.map level) k i a ↔ Paired c N k i a := by
  constructor
  · rintro ⟨_, _, e, e', d, d', r, h⟩
    obtain ⟨n, x, rfl⟩ := level_at.1 e
    obtain ⟨n', x', rfl⟩ := level_at.1 e'
    exact ⟨n, n', x, x', by simpa [level] using d, by simpa [level] using d', r, h⟩
  · rintro ⟨n, n', e, e', d, d', r, h⟩
    exact ⟨_, _, level_at.2 ⟨n, e, rfl⟩, level_at.2 ⟨n', e', rfl⟩, by simpa [level] using d, by simpa [level] using d', r, h⟩
theorem unbound_level {N : List (Keygen.Bind.Note κ)} (h : Unbound c (N.map level)) : Unbound c N := by
  obtain ⟨k, i, _, a, e, pa, h⟩ := h
  obtain ⟨n, x, rfl⟩ := level_at.1 e
  exact ⟨k, i, n, a, x, pa, by simpa only [paired_level] using h⟩
theorem wins_level {y : ℕ × Prop} {N : List (Note κ Γ)} (h : Wins c y N) (nf : ¬ Forged N) :
    Bound.Wins c y ((bases N).map level) := by
  obtain ⟨g, i, n, e, pa, no, op⟩ := h
  have at' {k : ℕ} {n : Note κ Γ} (e : N[k]? = some n) : (bases N)[k]? = some n.toNote := by
    rw [bases, List.getElem?_map, e]; rfl
  refine ⟨g, i, _, level_at.2 ⟨_, at' e, rfl⟩, pa.resolve_right fun f => nf ⟨n, List.mem_of_getElem? e, i, f⟩, no,
    fun a n' p e' => ?_⟩
  obtain ⟨m, x, rfl⟩ := level_at.1 e'
  rw [bases, List.getElem?_map, Option.map_eq_some_iff] at x
  obtain ⟨m, x, rfl⟩ := x
  exact op a m ((paired_level c ..).1 p) x

/-! ## One pair at a time -/
/-- In the game with the binding, a win with no instance unbound is a win on one of the pairs. -/
theorem clean_sum (one : Keygen.Bind.OnePair) [EarlyRule] (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ) (H : Bytes → Out)
    (C : Wire.Code F M L) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ) {n : ℕ}
    (hn : B.first.Calls Keygen.Bind.isStart n) :
    Keygen.Bind.chance c D nm Mac prf expandA dg (fun y N => (Bound.Wins c y N ∧ y.1 ∈ J) ∧ ¬ Unbound c N)
        (Bound.outside c e e' Fw expandA H C strong B) ≤
      ∑ k ∈ Bound.pairs J n, Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0}
        (Bound.onPair c D nm Mac prf expandA dg k B) := by
  have fp := Bound.first_pairs c D nm Mac prf expandA dg e e' Fw H C strong B hn
  let p := (Bound.outside c e e' Fw expandA H C strong B).serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []
  let A (k : ℕ) (y : (ℕ × Prop) × Keygen.Bind.Runs G κ (Raw L) L') : Prop :=
    (y.1.1 = k ∧ y.1.2) ∧ Keygen.Bind.Clean c (y.2.map (·.note)) (pairAt c k)
  have a := Env.pr_mono_map (Env.random Keygen.Call.law) p
    (A := fun y => (Bound.Wins c y.1 (y.2.map (·.note)) ∧ y.1.1 ∈ J) ∧ ¬ Unbound c (y.2.map (·.note)))
    (B := fun y => ∃ k ∈ Bound.pairs J n, A k y) fun y hy h => by
      obtain ⟨g, cl⟩ := Bound.wins_pair c (Keygen.Bind.law_leaves _ (Keygen.Bind.play_inv c D nm Mac prf expandA dg _ _) y hy)
        h.1.1 h.2
      exact ⟨_, mem_filter.2 ⟨mem_range.2 (Keygen.Bind.law_leaves _ fp y hy g cl), h.1.2⟩, ⟨rfl, g⟩, cl⟩
  have b := (Keygen.Bind.pr_exists_le (Env.random Keygen.Call.law) p (Bound.pairs J n) A).trans (sum_le_sum fun k _ =>
    le_of_eq_of_le (by rw [← one, Keygen.Bind.chance_eq, serve_map, Functor.map_map])
      (Bound.pair_le c D nm Mac prf expandA dg k e e' Fw H C strong B))
  rw [Keygen.Bind.chance_eq]
  exact a.trans b
theorem reduces_of (strips : Keygen.Signed.Strips) (binds : Keygen.Signed.Binds) (one : Keygen.Bind.OnePair) : Reduces := by
  intro _ H expandA G κ Γ _ F M e e' L L' C D nm Mac Fw prf c code dg strong B J n₁ n pl ⟨h₁, hn⟩
  have hn := outside_calls c e e' Fw expandA H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hn
  have bd := binds G κ Γ _ L' D nm Mac prf expandA c code dg _ _ n pl
    (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))
  have st := strips G κ Γ _ L' D nm Mac prf expandA c code dg _ (fun y N => (Bound.Wins c y N ∧ y.1 ∈ J) ∧ ¬ Unbound c N)
    (outside c e e' Fw expandA H C strong B) pl
  rw [strip_outside] at st
  have b := st.trans (clean_sum c one e e' Fw D nm Mac prf expandA flat H C strong _ J (stripped_starts c code dg B
    (h₁.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))))
  have a := Env.pr_le_add_of_imp (Env.random Keygen.Call.law)
    (Keygen.Signed.play c code D nm Mac prf expandA dg (outside c e e' Fw expandA H C strong B))
    (A := fun y => Wins c y.1 (y.2.map (·.note)) ∧ y.1.1 ∈ J)
    (B := fun y => ((Bound.Wins c y.1 ((bases (y.2.map (·.note))).map level) ∧ y.1.1 ∈ J) ∧
      ¬ Unbound c ((bases (y.2.map (·.note))).map level)) ∧ ¬ Forged (y.2.map (·.note)))
    (C := fun y => Forged (y.2.map (·.note)) ∨ Unbound c (bases (y.2.map (·.note))) ∨ Keygen.Signed.Split c (y.2.map (·.note))) fun y _ h =>
      (Classical.em _).elim .inr fun no => .inl
        ⟨⟨⟨wins_level c h.1 (not_or.1 no).1, h.2⟩, fun u => no (.inr (.inl (unbound_level c u)))⟩, (not_or.1 no).1⟩
  rw [add_assoc, add_assoc, ← add_assoc (forgeries ..)]
  exact a.trans (add_le_add b bd)
theorem counts : Counts := by
  intro W expandA G κ Γ F M L L' D nm Mac prf c code dg B k one A
  obtain ⟨n₁, n₂⟩ := Bound.counts W expandA G κ F M L L' D nm Mac prf c flat (stripped c code dg B) k fun _ _ => trivial
  refine ⟨fun d q h => ?_, fun o m h => n₂ o m (stripped_batch c code dg B h)⟩
  have := n₁ d (q + d) (stripped_generates c code dg B one h)
  rw [show q + d + 301 * d = q + 302 * d by omega] at this
  exact ⟨Bytes.recount this.1 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl), this.2⟩
theorem signs_of (cnt : Keygen.Signed.Counts) : Signs := by
  intro _ H expandA G κ Γ _ F M e e' L L' C D nm Mac Fw prf c code dg strong B m j pk h
  exact (cnt G κ Γ _ L' D nm Mac prf expandA c code dg _ _).2.2 m j pk
    ((outside_calls c e e' Fw expandA H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) h).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))
theorem rare_of (h : Keygen.Signed.Birthday) : Rare :=
  fun H expandA G κ Γ _ _ e e' _ L' C D nm Mac Fw prf c code pt strong B d q pl inj hB =>
  h G κ Γ _ L' D nm Mac prf expandA c code pt _ _ d q pl inj
    ((outside_calls c e e' Fw expandA H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hB.1).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))
    (outside_calls c e e' Fw expandA H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hB.2)

/-! ## The bounds -/
theorem binding_le (h : Rare) [Nonempty Γ.Sig] [EarlyRule] {code : Party → Said κ → Bytes} {e : B32 ≃ F.E} {e' : B32 ≃ M.F}
    {Fw : PairKey → Sid → Wire.Record F M L} {D : Keygen.Wire.Code G L'} {nm : Keygen.Str64 → Bytes → Keygen.Str64}
    {Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag} {prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G} {expandA : Rho → Mat}
    {dg : Keygen.Signed.Digest G κ Γ} {H : Bytes → Out} {C : Wire.Code F M L} {strong : Bool}
    {B : Forger (signed G κ Γ L c) F M (.plain H expandA)} {n d q : ℕ} (pl : Keygen.Signed.Plain Γ code) (hB : Generates c B d q)
    {x y : ℝ} (a : x ≤ y) : x + forgeries c code e e' Fw D nm Mac prf expandA dg H C strong B +
      collides c code e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255 ≤
      y + binding c code e e' Fw D nm Mac prf expandA dg H C strong B n d q := by
  unfold binding
  split
  · next x =>
    obtain ⟨pt, inj, rfl⟩ := x
    have := h H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code pt strong B d q pl inj hB
    linarith
  · linarith
theorem realizes_of (r : Reduces) (h : Rare) (kb : Bytes.Kmac.Realizes) : Realizes := by
  intro _ H expandA G κ Γ _ F M e e' L L' C D nm Mac K ι c code dg strong B J n₁ n d q m r' b pl one hn hB hc hw W Fw prf A S
  refine (r H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg strong B J n₁ n pl hn).trans
    (binding_le c h pl hB (sum_le_sum fun k _ => ?_))
  obtain ⟨n₁, n₂⟩ := counts W expandA G κ Γ F M L L' D nm Mac prf c code dg B k one
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀⟩ := hw
  have := kb H expandA G κ F M e e' L L' C D nm Mac K ι c strong (A k) {0} _ _ m r' b (Bound.card_field ι) (n₁ d q hB).2
    ⟨n₂ _ _ hc.1, n₂ _ _ hc.2⟩
    ⟨n₂ _ _ w₁, n₂ _ _ w₂, n₂ _ _ w₃, n₂ _ _ w₄, n₂ _ _ w₅, n₂ _ _ w₆, n₂ _ _ w₇, n₂ _ _ w₈, n₂ _ _ w₉, n₂ _ _ w₁₀⟩
  simp only [sum_singleton, coe_singleton] at this
  exact this
theorem unforgeable_of (r : Reduces) (hr : Rare) (kb : Bytes.Kmac.Unforgeable) : Unforgeable := by
  intro K _ H expandA G κ Γ _ F M e e' L L' C D nm Mac ι c code dg B J n₁ n d q m r' N P b pl one hn hB hc hw hN hP W Fw prf A B' w rare
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀⟩ := hw
  have h (k : ℕ) := by
    obtain ⟨n₁, n₂⟩ := counts W expandA G κ Γ F M L L' D nm Mac prf c code dg B k one
    have := kb K H expandA G κ F M e e' L L' C D nm Mac ι c (A k) {0} _ _ m r' N P b (Bound.card_field ι) (n₁ d q hB).2
      ⟨n₂ _ _ hc.1, n₂ _ _ hc.2⟩
      ⟨n₂ _ _ w₁, n₂ _ _ w₂, n₂ _ _ w₃, n₂ _ _ w₄, n₂ _ _ w₅, n₂ _ _ w₆, n₂ _ _ w₇, n₂ _ _ w₈, n₂ _ _ w₉, n₂ _ _ w₁₀⟩ (n₂ _ _ hN) hP
    simp only [sum_singleton, coe_singleton] at this
    exact this
  exact ⟨(r H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg false B J n₁ n pl hn).trans
      (binding_le c hr pl hB (sum_le_sum fun k _ => (h k).1)),
    (r H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg true B J n₁ n pl hn).trans
      (binding_le c hr pl hB (sum_le_sum fun k _ => (h k).2))⟩
end Nunatak.Whole.Signed
