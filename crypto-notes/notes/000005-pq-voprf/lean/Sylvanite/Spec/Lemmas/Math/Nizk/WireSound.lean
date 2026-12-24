import Sylvanite.Spec.Lemmas.Math.Nizk.Wire
import Sylvanite.Spec.Math.Nizk.RomSound
import Sylvanite.Spec.Lemmas.Math.Nizk.RomComplete
/-!
The prover's output is well formed for the codec if messages that pass their round's check encode, as those of `TailA`
and `TailB` do.
-/
open ENNReal
namespace Sylvanite.Nizk
open Hash
variable {St Wit Coins Msg Part Leaf : Type} {B : ℕ}

namespace Codec
variable {X : Type} {c : Codec St Msg Leaf Part} {l : ℕ}

/-- The prover's output has an encoding, if messages that pass their round's test have one. -/
theorem wf_of_prove {P : Iop St Wit Coins Msg Part Leaf X} (hn : P.n = c.n)
    (hm : P.maxNonce ≤ 2 ^ 32) (hl : ∀ x S, P.pos x = some S → S.length = l)
    (hmsg : ∀ st w k (xs : List X) i, xs.length = i + 1 → i < P.n →
      P.ok st (P.transcript st w k xs) xs = true → (c.msg i (P.msg st w k xs)).isSome)
    (O : Oracle Id St Msg Leaf Digest X) {st w k π}
    (e : (P.prove O st w k).run = some π) : c.Wf l π := by
  simp only [Iop.prove, Id.run_bind] at e
  split at e
  · cases e
  rename_i h ms xs hr
  simp only [Id.run_bind] at e
  split at e
  · cases e
  rename_i nonce x hf
  split at e
  · cases e
  rename_i S hS
  obtain rfl := Option.some.inj e
  obtain ⟨rfl, h2, h3, -⟩ := P.rounds_some O (xs := []) (by simp) hr
  have h2 : xs.length = P.n := by simpa using h2
  refine ⟨by simp [h2, hn], fun i m hi => ?_, ?_, by simp [hl x S hS]⟩
  · have hi' : i < xs.length := by simpa using (List.getElem?_eq_some_iff.1 hi).1
    obtain rfl : P.msg st w k (xs.take (i + 1)) = m := by simpa [Iop.transcript, hi'] using hi
    refine hmsg _ _ _ _ i (by simp; omega) (h2 ▸ hi') ?_
    have := h3 i hi'
    have e : (P.transcript st w k xs).take (i + 1) = P.transcript st w k (xs.take (i + 1)) := by
      simp only [Iop.transcript, ← List.map_take, List.take_range, List.length_take]
      refine List.map_congr_left fun j hj => ?_
      rw [List.take_take, Nat.min_eq_left (by simp at hj; omega)]
    rwa [e] at this
  · have := (P.findNonce_some O hf).2.2; dsimp only; omega

end Codec

section
variable {q : ℕ} [Fact q.Prime] {m k J₀ c₀ J₁ c₁ : ℕ} {p₀ : Proj q St m k J₀ c₀}
  {p₁ : Proj q St m k J₁ c₁}

omit [Fact q.Prime] in
theorem encZ_isSome {st : St} {z : Fin (J₀ + J₁) → ZMod q}
    (h : (Front.ofProj (B := B) p₀ p₁).zok st z = true) : (encZ p₀.zb p₁.zb z).isSome := by
  simp only [Front.ofProj, Proj.zok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [encZ, if_pos ⟨h.1.1, h.2.1⟩]; rfl

theorem TailA.msg_isSome {K : Type} [Field K] [Algebra (ZMod q) K] [DecidableEq K] {l η e : ℕ}
    (T : TailA (ZMod q) K St (Raw B) m k l η e (J₀ + J₁)) (hT : T.front = Front.ofProj p₀ p₁)
    (bits : ℕ) (st W c) (xs : List (Raw B)) (i : ℕ) (hx : xs.length = i + 1) (hi : i < T.iop.n)
    (hok : T.iop.ok st (T.iop.transcript st W c xs) xs = true) :
    (TailA.encMsg T.basis bits T.μ p₀.zb p₁.zb i (T.iop.msg st W c xs)).isSome := by
  change i < T.μ + 3 at hi
  change (encMsg _ _ _ _ _ _ (T.msg st W c xs)).isSome
  simp only [msg, hx]
  split_ifs with h0 h1 h2
  · simp [encMsg, show i = 0 by omega]
  · obtain rfl : i = 1 := by omega
    obtain ⟨x₀, x₁, rfl⟩ := List.length_eq_two.1 hx
    simp only [encMsg, if_true]
    refine encZ_isSome (B := B) (st := st) ?_
    rw [← hT]; exact hok
  · simp only [encMsg]; rw [if_pos (by omega)]; rfl
  · simp only [encMsg]; rw [if_pos (by omega)]; rfl

theorem TailB.msg_isSome {Con Grp : Type} [Fintype Con] [Fintype Grp] {l η ρ nb dq : ℕ}
    (T : TailB (ZMod q) St (Raw B) Con Grp m k l η (J₀ + J₁) ρ nb dq)
    (hT : T.front = Front.ofProj p₀ p₁) (bits : ℕ) (st W c) (xs : List (Raw B)) (i : ℕ)
    (hx : xs.length = i + 1) (hi : i < T.iop.n)
    (hok : T.iop.ok st (T.iop.transcript st W c xs) xs = true) :
    (TailB.encMsg bits p₀.zb p₁.zb i (T.iop.msg st W c xs)).isSome := by
  change i < 3 at hi
  change (encMsg _ _ _ _ (T.msg st W c xs)).isSome
  simp only [msg, hx]
  split_ifs with h0 h1
  · simp [encMsg, show i = 0 by omega]
  · obtain rfl : i = 1 := by omega
    obtain ⟨x₀, x₁, rfl⟩ := List.length_eq_two.1 hx
    simp only [encMsg, if_true]
    refine encZ_isSome (B := B) (st := st) ?_
    rw [← hT]; exact hok
  · simp only [encMsg]; rw [if_pos (by omega)]; rfl
end

end Sylvanite.Nizk
