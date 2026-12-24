import Cost.Proof.Each
/-! # A fold whose rounds have prices of their own -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
open Cost Common Cost.Val
theorem ex_folds {α β Q : Type} {R : Q → Type} {E : Library} {δ : ENNReal} {J : Port Q R} {v : Val} {c c' c'' : Code} {m m' k : ℕ}
    {f : β → α → Prog Q R β} {x : β} {l : List α} {r : Rep α} (fee : α → ℕ) (I : List α → Rep β)
    (h : Ev E v l (many r k) c m) (h' : Ev E v x (I l) c' m') (step : ∀ (z : Cost.Held r) o, z.a :: o <:+ l → ∀ y : Cost.Held (I (z.a :: o)),
      Cost.Ex E δ J (pair (pair v y.w) z.w) (f y.a z.a) (I o) c'' (fee z.a)) :
    Cost.Ex E δ J v (l.foldlM f x) (I []) (foldCode c c' c'') (m + m' + (l.map fee).sum + l.length * (k.size + 23) + 16) := by
  obtain ⟨x, y, m, e₁, h1, h4, h5⟩ := evTwice h h'
  refine ⟨?_⟩
  rw [foldlM_rounds, run, run, run, run, e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Cost.again _ x.rounds (pair v (pair x y))) _) _)
  rw [h1.2.1]
  refine ((Sim.again (r' := fun b w => I [] b w.snd.snd) (left := fun i s => (s.1.map fee).sum + i * (k.size + 23) + 1)
    (S := fun i s w => s.1 <:+ l ∧ s.1.length = i ∧ w.fst = v ∧ many r k s.1 w.snd.fst ∧ I s.1 s.2 w.snd.snd)
    (fun s w h => ⟨List.length_eq_zero_iff.1 h.2.1 ▸ h.2.2.2.2, by omega⟩) ?_ _ _ _ ⟨List.suffix_rfl, rfl, rfl, h1, h4⟩).right' _).right _ ?_
  · rintro i ⟨_ | ⟨a, l'⟩, b⟩ w ⟨g1, g2, rfl, g4, g5⟩
    · cases g2
    obtain ⟨u, t, q, g6, g7⟩ := g4.split
    have := step ⟨a, w.snd.fst.fst, by rw [q]; exact g6⟩ l' g1 ⟨b, _, g5⟩
    refine ((((this.out.maps (fun b => Sum.inl (l', b)) _).right' _).right' _).right' _).mono ?_
    rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨b', z, ⟨k1, k2⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have := Nat.size_le_size (g2.ge.trans (g1.length_le.trans h1.1))
    refine ⟨by simp [Val.fst], ⟨(List.suffix_cons a l').trans g1, by simpa using g2, rfl,
      by change many r k l' w.snd.fst.snd; rw [q]; exact g7, k1⟩, ?_⟩
    simp only [Nat.size_one, Nat.succ_mul, List.map_cons, List.sum_cons] at *
    omega
  · rintro b _ g ⟨z, ⟨k1, k2⟩, rfl⟩
    exact ⟨k1, by simp only at *; omega⟩
end MoulinMajority.Adaptive.OnBytes.Code.Relay
