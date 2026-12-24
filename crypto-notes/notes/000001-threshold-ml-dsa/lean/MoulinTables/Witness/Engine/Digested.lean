import MoulinTables.Statement.Engine.Digested
import MoulinTables.Witness.Engine.Layered

/-! # One stream for all pads, and a chain with no link, in three rounds -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine Opened Opened.Witness Layer.Witness _root_.MoulinTables.Run.Frame

/-- A stream that is 300 bits longer than `n` values serves each smaller type. -/
theorem longer_near (T : Type) [Fintype T] [Nonempty T] {n : ℕ} (h : Fintype.card T ≤ n) :
    statDist ((unif (Fin (2 ^ (Nat.clog 2 n + 300)))).map (modulo T _)) (unif T) ≤ 1 / 2 ^ 300 :=
  modulo_near (by rw [Fintype.card_fin, pow_add]; exact Nat.mul_le_mul_right _ (h.trans (Nat.le_pow_clog one_lt_two _)))
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
/-- **The premises on layers and digests can be met together,** at the sizes of `layers_exist`, with one type of streams for all pads. A pad is read as one number modulo the number
of values, which is not the sampler of the specification. -/
theorem digests_exist (V : Build (F.setting C C')) (h : AsSpecified V) {d : Chains} (fit : ChainsFit d) : ∃ L : Layers V, Nonempty (Digests L) ∧
    Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512 ∧ L.Near (drawn 17 d) (1 / 2 ^ 300) := by
  obtain ⟨L, a, b, c, -, e⟩ := layers_exist V h fit
  let n := Fintype.card (Vec 5 Fq × Vec 6 Fq) + Fintype.card (F.R.K × F.R.K) + Fintype.card (Wire.Terms F.R)
  refine ⟨{ L with Raw := fun _ => Fin (2 ^ (Nat.clog 2 n + 300)), raw := fun _ => inferInstance, raw' := fun _ => inferInstance, pad := fun l => modulo (l.Msg F.R) _ },
    ⟨⟨Fin (2 ^ (Nat.clog 2 n + 300)), fun _ => .refl _⟩⟩, a, b, c, fun l => ?_, e.2⟩
  cases l
  exacts [longer_near (Vec 5 Fq × Vec 6 Fq) (by omega), longer_near (F.R.K × F.R.K) (by omega), longer_near (Wire.Terms F.R) (by omega)]

/-- **Control: keys with no link.** At a view with one step no position was masked before, and two chains that differ in a reject seed have one chain value. So the translator tests
`Linked`, which both fail. -/
theorem unlinked (l : Listing p) (h : l.positions.length ≤ 16) (j : p.Party) : let v : View p := ⟨l, 0, [([], 1)]⟩
    Small v ∧ ∃ k k' : Wire.Chain F.R, k ≠ k' ∧ ofChain v j k = ofChain v j k' ∧ ¬ Linked v k ∧ ¬ Linked v k' :=
  ⟨⟨by simp, h, by simp⟩, (0, [], [0]), (0, [], [1]), by simp, rfl, fun e => by simpa [Wire.done] using e.2.2.1, fun e => by simpa [Wire.done] using e.2.2.1⟩

end MoulinTables.Run.Witness
