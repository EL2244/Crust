import NistP.Inversion.Inverse

/-!
# Division by blocks of divsteps

The block algorithm of `InverseDefs.lean` with the cofactor `e` started at a numerator.
-/
namespace NistP.Inversion

private theorem blocks_tracks_const (r : Rule) {M w x a : Int} (N : Nat) (hM : M % 2 = 1)
    (hw : (2 : Int) ^ N ∣ w * M + 1) (s : Long) (ho : s.f % 2 = 1) (b : Nat)
    (hd : Tracks M x a s.f s.d) (he : Tracks M x a s.g s.e) :
    Tracks M x a (blocks r M w N N s b).f (blocks r M w N N s b).d ∧
    Tracks M x a (blocks r M w N N s b).g (blocks r M w N N s b).e := by
  induction b with
  | zero => exact ⟨hd, he⟩
  | succ b ih =>
    obtain ⟨h1, h2⟩ := ih
    have ho' := blocks_odd r M w N N s ho b
    set t := blocks r M w N N s b
    obtain ⟨a1, a2⟩ := mat_spec (r.drop (N * b)) t.state ho' N
    obtain ⟨e1, e2⟩ := block_de (r.drop (N * b)) M w N N t ho'
    rw [← block_state _ M w N N t ho'] at a1 a2
    have hc : M ∣ 2 ^ N * a - 1 * 2 ^ N * a := by simp
    exact ⟨h1.update hM h2 a1 (by rw [one_mul]; exact e1 ▸ montDiv_dvd hw _) hc,
      h1.update hM h2 a2 (by rw [one_mul]; exact e2 ▸ montDiv_dvd hw _) hc⟩

/-- STATUS: For every rule, odd `M`, block length `N` and `w = -1/M` modulo `2^N`: if the cofactors start at `0` and at
any integer `a`, and `N b` steps from `(M, x)` end with `f = ±1`, then `f d` is the quotient `a / x`: its product with
`x` is `a` modulo `M`. -/
theorem blocks_divide (r : Rule) {M w x : Int} (a : Int) (N b : Nat) (hM : M % 2 = 1)
    (hw : (2 : Int) ^ N ∣ w * M + 1)
    (hf : (run r (start M x) (N * b)).f = 1 ∨ (run r (start M x) (N * b)).f = -1) :
    let s := blocks r M w N N ⟨0, M, x, 0, a⟩ b
    M ∣ s.f * s.d * x - a := by
  intro s
  have h1 : Tracks M x a s.f s.d := (blocks_tracks_const r (x := x) (a := a) N hM hw ⟨0, M, x, 0, a⟩ hM b
    (by simp [Tracks]) (by simp [Tracks])).1
  have h2 : s.f = (run r (start M x) (N * b)).f :=
    congrArg State.f (blocks_state r M w N N ⟨0, M, x, 0, a⟩ hM b)
  unfold Tracks at h1
  rw [← h2] at hf
  rcases hf with h | h <;> rw [h] at h1 ⊢
  · simpa using h1
  · convert h1.neg_right using 1; ring

-- 5 / 3 = 9 modulo 11.
example : let s := blocks halfDelta 11 13 4 4 ⟨0, 11, 3, 0, 5⟩ 3; s.f * s.d % 11 = 9 := by decide +kernel

end NistP.Inversion
