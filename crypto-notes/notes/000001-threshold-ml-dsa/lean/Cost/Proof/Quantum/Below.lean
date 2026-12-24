import Cost.Proof.Quantum.Usual
import Cost.Proof.Quantum.Coded
import Cost.Proof.Forward
/-! # Routines that call only the oracles below, in the usual model -/
noncomputable section
namespace Cost.Superposed
open Classical Common Quantum
open Data (code)
variable {I Q α I' α' β : Type} {R : Q → Type} {O : Ladder.Oracles}
theorem along_left {E ρ} : ∀ {p : Low O.R β} {k m}, Law.Plain Sum.isLeft p k → Along E ρ (!Sum.isLeft ·) p m fun _ j => j = m
  | .ret _, _, _, _ => rfl
  | .ask (.inl _) _, _, _, h => fun r _ => along_left (h.2.2 r)
  | .ask (.inr _) _, _, _, h => nomatch h.1
variable [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data α'] [Nonempty α']
theorem unrolls_below {M : Reduction} {o : Q → Bool} {A : Attacker I Q R α} {i : I'} {j q d h b ι T ok} (hA : A.Caps o j q d h)
    (hk : Law.Pointwise o Sum.isLeft 1 (M.layer O.library o : Layer I R α I' O.R α').host)
    (hM : M.Costs I' α' O.R O.library o O.ρ b A.shadow ι T ok) (hi : (code i).size ≤ ι) (hg : 0 < O.g) :
    Unrolls α' O.R O.library O.ρ Sum.isLeft M o A i (2 * j * q) (2 * j * d) (T / O.g + h) := by
  have within (s : Val) : Within R O.R O.library O.ρ Sum.isLeft M o s := fun x hx => by
    obtain ⟨f, p, e⟩ := hk x s hx
    have e' : (·, s) <$> (keeps R O.R O.library M).ans s x = (·, s) <$> f := 
      Eq.trans (bind_bind (link O.library M.ans (.pair (code x) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s))
        ((if_pos hx).symm.trans e)
    exact along_left (k := 1) (plain_unmap (f := (·, s)) (e' ▸ plain_map _ p))
  have live := (lives (c := Sum.isLeft) hA (pointwise_wider hk) hM hi hg fun z _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).imp
    fun s _ => within s
  have := usual I Q α I' O.Q α' R O.R O.library M o _ 1 i A j q d h O.ρ _ _ hA (lifted hA (pointwise_wider hk)) live
  simpa only [Nat.mul_one, Nat.one_mul] using this
theorem ladders : Ladders := fun O I α I' α' _ _ _ _ _ _ M T j q d h i hi hg => by
  have toll (z : O.Q ⊕ ℕ × Val) (_ : true = true) : O.g ≤ O.library.toll (z.map code id) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨fun A hA H => ⟨lifted hA (pointwise_wider H.2), by have := lives hA (pointwise_wider H.2) H.1 hi hg toll; rwa [Nat.one_mul] at this⟩,
    fun A n hA H => ⟨lifted hA (pointwise_wider H.2), by have := lives hA (pointwise_wider H.2) H.1 hi hg toll; rwa [Nat.one_mul] at this⟩⟩
theorem laddersUnroll : LaddersUnroll := fun O => by
  refine ⟨?_, fun I α I' α' _ _ _ _ _ _ M T j q d h i hi hg =>
    ⟨fun A hA H => unrolls_below hA H.2 H.1 hi hg, fun A n hA H => unrolls_below hA H.2 H.1 hi hg⟩⟩
  have := coded O.Q O.R O.library O.ρ (fun _ => true) 0 fun x _ => Faithful.inj
  rw [Nat.max_zero] at this
  obtain ⟨enc, he⟩ := this
  exact ⟨enc, fun | .inl x, _ => he (.inl x) rfl⟩
end Cost.Superposed
