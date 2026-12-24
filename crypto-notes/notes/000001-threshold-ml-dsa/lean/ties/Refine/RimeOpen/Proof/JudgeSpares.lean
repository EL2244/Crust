import Refine.RimeOpen.Statement.Fair
import Rime.Proof.OpenForm.Judge
/-! # The judge passes an honest signer's values -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open Rime.OpenForm.Blame
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

theorem can_value {Z α δ : Type} {V : Z → Type} (g : (z : Z) → V z) (v : δ) : ∀ p : Prog Z V α, Can g p (value g v p)
  | .ret _ => rfl
  | .draw _ k => ⟨_, can_value g v (k _)⟩
  | .ask z k => can_value g v (k (g z))
variable (O : Oracles φ κ) (g : Group (G φ κ)) (t : Record φ κ)
section
variable (a : Held (G φ κ)) (k : Token ℓ (φ.world κ))
/-- What an honest signer with the share a sees of the oracles. -/
abbrev seenBy : Seen ℓ (φ.world κ) := seen (oracle O) a
/-- Signer j of the record is an honest signer with the share a whose Commit has the token k: the coordinator sent it the
handle of its offer, and kept after each step what that signer sent, and the group lists its session key. -/
structure Honest (j : Fin ℓ.n) : Prop where
  party : a.i = j
  mem : j ∈ t.S.1
  set : k.S = t.S
  handle : (t.batch j).u = k.u ∧ (t.batch j).salt = k.salt ∧ (t.batch j).S = k.S ∧ uOf (seenBy O a) g a.toShare k.f = k.u
  kept : 1 ≤ t.step → (t.batch j).kept = some (keptOf (seenBy O a) g a.toShare k)
  sd : 3 ≤ t.step → (t.batch j).sd = some (vals (seenBy O a) g a.toShare k).sd
  key : g.vs j = some (φ.pub a.ks)
/-- The coordinator's judge passes an honest signer's values: its Commit value at any next handle, its Reveal value with a
signature that verifies, where all nonces were drawn, and its Sign value, where the signer's own sum test passed. -/
def Spares : Prop := ∀ (j : Fin ℓ.n), Honest O g t a k j →
  (t.step = 0 → ∀ u', ¬ t.Fails O g (· matches .commit _) j (commitBytes (keptOf (seenBy O a) g a.toShare k |>.1,
      (keptOf (seenBy O a) g a.toShare k).2.1, (keptOf (seenBy O a) g a.toShare k).2.2, u'))) ∧
  (t.step = 2 → ∀ c ∈ (t.batch j).asked, (∀ i, ((vals (seenBy O a) g a.toShare k).nonce i).isSome) → ∀ sig,
    φ.verify (φ.pub a.ks) (ascii "rime/open-65/session")
      (signed g.gid (j.val + 1) (cont (seenBy O a) g t.S c).ct) sig →
    ¬ t.Fails O g (· matches .reveal _) j (revealBytes ((vals (seenBy O a) g a.toShare k).sd,
      nsOf (seenBy O a) g a.toShare k c.pick, sig))) ∧
  (t.step = 3 → ∀ c ∈ (t.batch j).asked, let sd := fun i => ((t.batch i).sd).getD 0
    sumTest (placeOf ℓ a.i t.S.1) (answersOf (seenBy O a) g a.toShare k (cont (seenBy O a) g t.S c) sd) →
    ¬ t.Fails O g (· matches .sign _) j (signBytes fun m => (outsOf (seenBy O a) g a.toShare k (cont (seenBy O a) g t.S c) sd m).1))
end
variable (a : Held (G φ κ)) (k : Token ℓ (φ.world κ))
/-- The model's judge holds where it can hold. -/
theorem judged_of {j r v} (h : ∀ ok, Can (oracle O) (judge none g j r (some (t.batch j)) v) ok → ok) : Judged O g t j r v :=
  h _ (can_value _ _ _)

theorem spares : Spares O g t a k := by
  intro j h
  obtain ⟨hp, hm, hS, ⟨hu, hsalt, hbS, hf⟩, hk, hsd, hv⟩ := h
  subst hp
  have batch (e : 1 ≤ t.step) : t.batch a.i = ⟨k.u, k.salt, k.S, some (keptOf (seenBy O a) g a.toShare k), (t.batch a.i).asked,
      (t.batch a.i).sd⟩ := by
    rw [← hu, ← hsalt, ← hbS, ← hk e]
  refine ⟨fun e u' hf' => hf' ⟨.commit ((keptOf (seenBy O a) g a.toShare k).1, (keptOf (seenBy O a) g a.toShare k).2.1,
      (keptOf (seenBy O a) g a.toShare k).2.2, u'), rfl, rfl, judged_of O g t fun ok hc => ?_⟩, fun e c hc hn sig hs hf' => hf' ⟨.reveal ((vals (seenBy O a) g a.toShare k).sd, nsOf (seenBy O a) g a.toShare k c.pick, sig), rfl, rfl, judged_of O g t fun ok hc' => ?_⟩,
    fun e c hc hsum hf' => hf' ⟨.sign fun m => (outsOf (seenBy O a) g a.toShare k (cont (seenBy O a) g t.S c)
      (fun i => ((t.batch i).sd).getD 0) m).1, rfl, rfl, judged_of O g t fun ok hc' => ?_⟩⟩
  · simp only [Record.request, e] at hc
    rw [hu] at hc
    exact judge_commit (τ := oracle O) (a := a) hf hc
  · have hb := batch (by omega)
    rw [hc] at hb
    simp only [Record.request, e, hc] at hc'
    rw [hb] at hc'
    have hi : a.i ∈ k.S.1 := hS ▸ hm
    exact judge_reveal (τ := oracle O) hi hn (by rw [hv]) (by rw [hS]; exact hs) hc'
  · have hb := batch (by omega)
    rw [hc] at hb
    have hd : ((t.batch a.i).sd).getD 0 = (vals (seenBy O a) g a.toShare k).sd := by rw [hsd (by omega)]; rfl
    simp only [Record.request, e, hc] at hc'
    rw [hb] at hc'
    have hi : a.i ∈ k.S.1 := hS ▸ hm
    rw [← hS] at hsum hc'
    exact judge_sign (τ := oracle O) hi hd hsum hc'
end Rime.Tie.OpenTie
