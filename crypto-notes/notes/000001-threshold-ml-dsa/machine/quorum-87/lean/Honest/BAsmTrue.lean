import Honest.BAsm
/-! A reply of Assemble passes the verifier if no stream runs out. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical

set_option maxRecDepth 8000 in
/-- The verifier does not run out if the rows of the matrix are full and the challenge has 60 coefficients. -/
theorem verify_ends {O : Oracle} (k : Key) (M σ : Bytes) (hA : ∀ a ∈ Orc.rowsOf O (rhoBytes k.ρ), 256 ≤ a.length)
    (hc : Sig.IsChallenge 60 (Pf.sib O (Sig.Encode.sigC σ))) : ¬ Gives O (Fips.verify k.pk M σ) none := by
  intro h
  have g1 : Gives O (Fips.sampleInBall (Sig.Encode.sigC σ)) _ := (Lang.hash_gives O _ _ _).bind rfl
  have f := (Sig.sampleInBall_challenge (fun t => ((stream O .shake256 (Sig.Encode.sigC σ) 384).getD (t / 8) 0).testBit (t % 8))
    ((stream O .shake256 (Sig.Encode.sigC σ) 384).drop 8)).1.2
  have f' := f.symm.trans hc.2
  unfold Sig.sibFilled at f'
  rw [show 256 - Standards.Fips204.τ = 196 from rfl] at g1
  rw [Orc.verify_eq] at h
  split at h
  · cases h
  split at h
  · cases h
  rw [Orc.rhoOf_pk, Orc.gives_then (Orc.gives_expandA O _), Orc.gives_then (Orc.gives_64 O _), Orc.gives_then (Orc.gives_64 O _),
    Orc.gives_then g1, if_neg, Orc.gives_then (Orc.gives_48 O _)] at h
  · cases h
  · rintro (⟨a, ha, l⟩ | l)
    · have := hA a ha; omega
    · omega
/-- As asm_on; a reply that is not empty passes the verifier. -/
theorem asm_true {O : Oracle} {o : Ops} (hO : Tied O o) (k : Key) (M : Bytes) (hM : M ≠ []) (wt : Nat → Nat → Int)
    (hw : ∀ i j, 0 ≤ wt i j ∧ wt i j < 16384) {κ : Nat} (hκ : κ < 8192) {c : Sig.NP Int} (hc : chalAt o k M wt κ = c) (z : Nat → Fq)
    (hA : ∀ a ∈ Orc.rowsOf O (rhoBytes k.ρ), 256 ≤ a.length) (h49 : Sig.IsChallenge 60 c) :
    ∃ σ, marks O JCode.j_asm [[], [], k.pk ++ le 2 κ ++ (tab 2048 fun n => le 2 (wt (n / 256) (n % 256)).toNat).flatten ++ encQ (tab 1792 z), M, [], []] =
        [.reply σ []] ∧ (Tests (o.E.xa k.ρ) k wt κ c z → σ ≠ []) ∧ (σ ≠ [] → Gives O (Fips.verify k.pk M σ) (some true)) :=
  (asm_core hO k M hM wt hw hκ hc z).imp fun σ h => ⟨h.1, h.2.1, fun n => h.2.2.2.elim (absurd · n) fun v => v.elim id fun v =>
    absurd v (verify_ends k M σ hA (by rw [h.2.2.1 n]; exact h49))⟩
end Threshold.Moulin.Hon
