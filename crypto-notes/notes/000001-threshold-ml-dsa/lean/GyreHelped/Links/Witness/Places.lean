import GyreHelped.Links.Proof.Places.Counts
import GyreHelped.Links.Witness.Stored
/-! # A peek reads one place, and a party's read of a stream leaves the far places out

An adversary with one peek has one cell of a place read, on the KEM service and in the simulator, so the count of `Places.Cells` is
attained. A read of a stream on a fine table gives zero at each place that is not near, and such places exist, so the cut is no
empty step. The relay that plays honest parties to a signature is an adversary of this kind. -/
noncomputable section
namespace GyreHelped.Links.Places.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- **The count is attained.** One peek and no other move have one cell of a place read. -/
theorem one_peek (cap : Cap p) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (x : Peek p L κ) (out : Run p × Bytes × Sig) :
    let 𝒜 : Adversary p L κ := fun _ => (fun _ => out) <$> call (R := Ask.Reply) (.inr x)
    (∀ keys, (𝒜 keys).Calls Sum.isRight 1) ∧ (∀ keys, (𝒜 keys).Calls starts 0) ∧ (∀ keys, (𝒜 keys).Calls thirds 0) ∧
      (∀ φ pub, ¬ (seeded cap H E sl φ 𝒜 pub).Calls (fun | .inl (.inr (.inr _)) => true | _ => false) 0) ∧
      ∀ z, ¬ (run cap H E sl 𝒜 z).Calls (fun | .inr (.inr _) => true | _ => false) 0 :=
  ⟨fun _ => (Prog.Calls.call_one _).map, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun _ _ h => absurd h.1 (Nat.not_succ_le_zero 0),
    fun _ h => absurd h.1 (Nat.not_succ_le_zero 0)⟩
/-- **Far places are left out.** Whatever the cells hold, a read of a stream gives zero at a place that is not near. -/
theorem far_zero {G Z : Type} {RG : G → Type} {V : Z → Type} (st : Streams p V) (z : Z) {e} (h : st z = some e) (i : Fin p.len)
    (hi : ¬ Engine.Lazy.Near p i) : Leaves (fun v => e v i = 0) (thin (RG := RG) st (.inr z)) := by
  simp only [thin]
  split
  · rename_i h'; cases h.symm.trans h'
  · rename_i e' h'
    cases h.symm.trans h'
    exact leaves_map _ (leaves_all _ fun v => by simp [hi])
/-- Under the design's rules on sizes there is such a place: the first place of the level above `M`. -/
theorem far_exists (hp : p.Ok) : ∃ i : Fin p.len, ¬ Engine.Lazy.Near p i := by
  have hM : p.M ≤ 1024 := hp.1.2.2.2
  have hl : 2 ^ 60 ≤ p.len := hp.2.2.2.2.2.2.2.2.2
  refine ⟨⟨Nat.pair (p.M + 8) 0, ?_⟩, fun h => ?_⟩
  · have : Nat.pair (p.M + 8) 0 = (p.M + 8) * (p.M + 8) + (p.M + 8) + 0 := if_neg (by omega)
    nlinarith
  · have := h.1
    simp only [Nat.unpair_pair] at this
    omega
theorem onto {α : Type} : ∀ A : Prog (Links.Move p L κ) Links.Move.Reply α, A.Calls Links.Witness.odd 0 →
    ∃ B : Prog (Ask p L κ) Ask.Reply α, B.via lifted = A
  | .ret a, _ => ⟨.ret a, rfl⟩
  | .draw μ k, h => by
    choose B hB using fun b => onto (k b) (h b)
    exact ⟨.draw μ B, by simp only [Prog.via, hB]⟩
  | .ask x k, h => by
    have ho : Links.Witness.odd x = false := by
      have := h.1
      cases hw : Links.Witness.odd x <;> simp_all
    have hx : whole x = false := by cases x <;> first | rfl | simp [Links.Witness.odd] at ho
    choose B hB using fun r => onto (k r) (by simpa [ho] using h.2 r)
    refine ⟨.ask (.inl ⟨x, hx⟩) B, ?_⟩
    show Prog.ask x (fun r => (B r).via lifted) = _
    simp only [hB]
/-- **Honest play is covered.** The relay that plays honest parties to a signature is a lifted adversary, within its counts. -/
theorem relay_lifts (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (cap : Cap p) (r : Run p) (t : TaskNo p)
    (T : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg : Bytes) :
    let Q := (320 * p.M + 11 * p.N + 164) * (8 * (19 * (p.M + p.N) + 18))
    ∃ 𝒜 : Adversary p L κ, lift 𝒜 = Links.Witness.relaySigner (κ := κ) H E sl r t T level senders l msg ∧
      Counted cap H E sl (lift 𝒜) Q Q (31 * (p.M + 1)) (2 * #T) 1 1 := by
  have h := Links.Witness.signer_counts κ H E sl cap r t T level senders l msg
  choose B hB using fun keys => onto _ (h.1 keys).1
  have e : lift B = Links.Witness.relaySigner (κ := κ) H E sl r t T level senders l msg := funext hB
  exact ⟨B, e, e ▸ h.2⟩
end GyreHelped.Links.Places.Witness
