import GyreHelped.Engine.Witness.RunKey
import GyreHelped.Witness.Play
/-! # The engine's game can be won

With no corrupt party, some adversary wins the engine's game with a positive chance (`winnable`): a fixed list of moves that runs one
key generation on one table (`keys_made`), and then a signature that the stock verifier accepts under the run's key. Such a signature
exists under every hash and ExpandA, since the run's key is `t = A s₁ + s₂` for a short `(s₁, s₂)`. So a run can count and the
event of the game can occur. The chance is that of guessing the table, far below the term for luck in the claims, so this witness
alone does not show that the claims have content; `GyreHelped.Engine.Witness.Relay.Wins` shows that, by a forger that relays the
parties' replies and wins with chance at least `99/100`. The premises hold for the design's lock field at 3 of 5 holders that are their own
helpers (`setupA`), and at 2 of 3 holders with five helpers apart and two lanes (`setupB`); no party is corrupt in either. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common
open Gyre.Circuit (KeyDraw)

variable {p : Setup} {L : Layer.LockField}

/-- One choice of answers of the private oracles: a coin off the nodes, and zero elsewhere. -/
def zeroFix (p : Setup) (L : Layer.LockField) : Fix p L
  | .coin _ => offNode
  | .g _ => 0
  | .stream .. => 0
  | .pad1 _ => 0
  | .pad2 _ => 0
  | .pad3 _ => 0

theorem zero_mem_fill {N : ℕ} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ] (P : Finset (Fin N)) :
    (0 : Fin N → Γ) ∈ (Layer.fill P (0 : Γ)).support :=
  (PMF.mem_support_map_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, by funext j; simp⟩

theorem zeroFix_ok : (zeroFix p L).Ok
  | .coin _ => PMF.mem_support_uniformOfFintype _
  | .g _ => PMF.mem_support_uniformOfFintype _
  | .stream .. => PMF.mem_support_uniformOfFintype _
  | .pad1 _ => zero_mem_fill _
  | .pad2 _ => zero_mem_fill _
  | .pad3 _ => zero_mem_fill _

theorem draw_short (k : KeyDraw) : Gyre.Online.Short k.key := by
  refine ⟨Finset.sup_le fun i _ => ?_, Finset.sup_le fun i _ => ?_⟩
  · have := (k.1 i).2; simp only [KeyDraw.key]; omega
  · have := (k.2.1 i).2; simp only [KeyDraw.key]; omega

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)

/-- **A key generation can end.** With no corrupt party, for each draw of a key and a seed, some adversary ends, with a positive
chance, in a state in which run `r` counts, every helper and every holder has kept a key, and the run's key is the draw's: its seed `ρ`, the matrix
`A = ExpandA(ρ)` and `t = A s₁ + s₂`. -/
theorem keygen_plays (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (r : Run p) (k : KeyDraw) :
    ∃ 𝒜 : Adversary p L, (0 : ℝ) < (Layer.W H E).Pr (do
      let (_, s, ω) ← play H E sl 𝒜
      pure (r ∈ s.born ∧ (∀ j, (helperKey E sl ω s j r).isSome) ∧ (∀ i, (holderKey E sl ω s i r).isSome) ∧
        keyOf E ω s r = ((k.2.2, E k.2.2), image (E k.2.2) k.key))) := by
  obtain ⟨τ, hτ⟩ := keys_made (O := zeroFix p L) (H := H) (E := E) hp hC hM hd (fun _ => rfl) k
  obtain ⟨st, hst⟩ := exists_keyTable (L := L) hp τ
  obtain ⟨s, hl, hs, hk, hk'⟩ := hτ _ r (hst (fun _ _ k => if k = 1 then st else 0) r fun _ => rfl)
  have hM' : 0 < p.M := by have := hp.1.2.2.1; omega
  have e := OneKey.helperKey_eq_keyOf hp ((reaches p L sl H E _ hp).2 s hl.reached) (hk ⟨0, hM'⟩)
  obtain ⟨l, hl⟩ := hl
  obtain ⟨σ, -⟩ := GyreHelped.Witness.exists_accepted H (k.2.2, E k.2.2) (draw_short k)
  exact ⟨_, pr_pos zeroFix_ok hl (fun _ => (r, [], σ)) (fun _ s ω => r ∈ s.born ∧ (∀ j, (helperKey E sl ω s j r).isSome) ∧
    (∀ i, (holderKey E sl ω s i r).isSome) ∧ keyOf E ω s r = ((k.2.2, E k.2.2), image (E k.2.2) k.key))
    ⟨by rw [hs]; simp, fun j => by rw [hk j]; rfl, fun i => by rw [hk' i]; rfl, e.symm⟩⟩

/-- **The game can be won.** With no corrupt party, some adversary wins with a positive chance, when one run may count. Its bounds
are the length of its list of moves. -/
theorem winnable (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (r : Run p) {R : ℕ} (hR : 1 ≤ R)
    (n : ℕ) : ∃ (𝒜 : Adversary p L) (Qc QG Qb Rk : ℕ), Bounded 𝒜 Qc QG Qb Rk ∧ 0 < (Layer.W H E).Pr (game H E sl R n 𝒜) := by
  let k : KeyDraw := (0, 0, fun _ => 0)
  obtain ⟨τ, hτ⟩ := keys_made (O := zeroFix p L) (H := H) (E := E) hp hC hM hd (fun _ => rfl) k
  obtain ⟨st, hst⟩ := exists_keyTable (L := L) hp τ
  obtain ⟨s, hl, hs, hk, hk'⟩ := hτ _ r (hst (fun _ _ k => if k = 1 then st else 0) r fun _ => rfl)
  have hM' : 0 < p.M := by have := hp.1.2.2.1; omega
  have e := OneKey.helperKey_eq_keyOf hp ((reaches p L sl H E _ hp).2 s hl.reached) (hk ⟨0, hM'⟩)
  obtain ⟨σ, hσ⟩ := GyreHelped.Witness.exists_accepted H (k.2.2, E k.2.2) (draw_short k)
  obtain ⟨l, hl⟩ := hl
  refine ⟨_, _, _, _, _, script_bounded (l.map (·.1)) fun _ => (r, [], σ), ?_⟩
  refine closed_pos (P := True ∧ r ∈ s.born ∧ ¬ s.Signed r [] ∧ s.born.length ≤ R ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n)
    (closed_bind (hl.play zeroFix_ok fun _ => (r, [], σ)) ?_) ⟨trivial, ?_, ?_, ?_, ?_⟩
  · show _ ∈ (Env.closed.law (accepts (LowerBounds.Exact.fixedHash H) 55 (PK.of (keyOf E _ s r).1 (keyOf E _ s r).2) [] σ >>=
      fun v => pure (v ∧ r ∈ s.born ∧ ¬ s.Signed r [] ∧ s.born.length ≤ R ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n))).support
    rw [← e]
    erw [hσ]
    exact closed_pure _
  · rw [hs]; simp
  · rw [hs]
    rintro ⟨a, -, ⟨j, hj⟩, h⟩
    cases h j hj
  · rw [hs]; exact hR
  · rw [hs]; simp [State.lanes, State.empty]

/-! ## Two setups -/

/-- Setting A at 3 of 5: the five holders are their own helpers, with one lane, and no party is corrupt. -/
def setupA : Setup :=
  { M := 5, h := 2, κ := 1, N := 5, T := 3, levels := [1], settingA := true, Ch := ∅, Cs := ∅,
    runs := 1, procs := 16, groups := 1, len := 2 ^ 60 }
/-- Setting B at 2 of 3 holders, with five helpers apart with `h = 1`, two lanes and one level of two lanes; no party is corrupt. -/
def setupB : Setup :=
  { M := 5, h := 1, κ := 2, N := 3, T := 2, levels := [2], settingA := false, Ch := ∅, Cs := ∅,
    runs := 1, procs := 16, groups := 1, len := 2 ^ 60 }
theorem setupA_ok : setupA.Ok := by
  refine ⟨by simp [Geometry.Ok, Geometry.D₀, setupA], by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun _ => ⟨rfl, rfl, fun j i _ => ⟨fun h => absurd h (Finset.notMem_empty j), fun h => absurd h (Finset.notMem_empty i)⟩⟩, le_rfl⟩
theorem setupB_ok : setupB.Ok := by simp [Setup.Ok, Geometry.Ok, Geometry.D₀, setupB]

/-- **The game can be won at 3 of 5**, with the design's lock field. -/
theorem winnable_A (n : ℕ) : ∃ (𝒜 : Adversary setupA GyreHelped.Witness.designLock) (Qc QG Qb Rk : ℕ),
    Bounded 𝒜 Qc QG Qb Rk ∧ 0 < (Layer.W H E).Pr (game H E Key.designSlots 1 n 𝒜) :=
  winnable H E Key.designSlots setupA_ok ⟨rfl, rfl⟩ (by decide) (by decide) ⟨0, by decide⟩ le_rfl n
/-- **The game can be won with helpers apart**, with the design's lock field. -/
theorem winnable_B (n : ℕ) : ∃ (𝒜 : Adversary setupB GyreHelped.Witness.designLock) (Qc QG Qb Rk : ℕ),
    Bounded 𝒜 Qc QG Qb Rk ∧ 0 < (Layer.W H E).Pr (game H E Key.designSlots 1 n 𝒜) :=
  winnable H E Key.designSlots setupB_ok ⟨rfl, rfl⟩ (by decide) (by decide) ⟨0, by decide⟩ le_rfl n
end GyreHelped.Engine.Witness
