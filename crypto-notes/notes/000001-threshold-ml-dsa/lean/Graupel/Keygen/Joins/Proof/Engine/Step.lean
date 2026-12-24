import Graupel.Keygen.Joins.Proof.Engine.Plan
import Graupel.Keygen.Whole.Proof.Orders
/-! # Key generation before any later game: one answer, and the order of a run -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Whole.Order
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {D α : Type} {F : After D α}

/-- A move of the later game leaves the state of key generation alone. -/
theorem answer_move {m : F.Q} {u : Run × Rest F} {t : Answers} {r}
    (hr : r ∈ (lawWith (ro dist) ((host T N C loads F).answer (.inl m) u) t).support) : r.1.2.1 = u.1 ∧ Grows t r.2 := by
  refine ⟨?_, grows_law _ _ r hr⟩
  obtain ⟨s, f, o, g⟩ := u
  obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
/-- A call of an oracle or a stream leaves all states alone. -/
theorem answer_stream {z : Oracle ⊕ Stream} {u : Run × Rest F} {t : Answers} {r}
    (hr : r ∈ (lawWith (ro dist) ((host T N C loads F).answer (.inr (.inl z)) u) t).support) :
    r.1.2 = u ∧ Grows t r.2 ∧ r.2 z = some r.1.1 := by
  refine ⟨?_, grows_law _ _ r hr, ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hy; exact (grows_ro hy).2

variable {w : Held} {lift : Party → RQ}
theorem fixed_name (σ : Names) (n s g) : fixed T N C loads F w lift (.inr σ) (n, s, g) =
    pure ((), if n.isSome then (n, s, g) else (some σ, { s with round := fun _ => 22 }, g)) := rfl
theorem fixed_move (m : F.Q) (n u) : fixed T N C loads F w lift (.inl (.inl m)) (n, u) =
    (fun r => (r.1, n, r.2)) <$> (host T N C loads F).answer (.inl m) u := rfl
theorem fixed_stream (z : Oracle ⊕ Stream) (n u) : fixed T N C loads F w lift (.inl (.inr (.inl z))) (n, u) =
    (fun r => (r.1, n, r.2)) <$> (host T N C loads F).answer (.inr (.inl z)) u := rfl
theorem fixed_step (i : Party) (x : Reply) (d : D) (n s g) : fixed T N C loads F w lift (.inl (.inr (.inr (i, x, d)))) (n, s, g) =
    if i ∉ honest N C then pure (none, n, s, g) else
      (fun y => (y.1.bind Sum.getLeft?, n, { y.2 with held := 0 }, raisedNote T N C F (lift i) i (s.round i) d y g)) <$>
        (s.holding N C n w).step T N C loads i x := rfl
theorem moved {x : Call F ⊕ Names} {u : Stage F} {t : Answers} {r}
    (hr : r ∈ (lawWith (ro dist) (fixed T N C loads F w lift x u) t).support) :
    Moved T N C loads w u.1 u.2.1 r.2 r.1.2.1 r.1.2.2.1 ∧ Grows t r.2 := by
  refine ⟨?_, grows_law _ _ r hr⟩
  obtain ⟨n, s, g⟩ := u
  rcases x with (m | z | ⟨i, x, d⟩) | σ
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (fixed_move m n _ ▸ hr)
    dsimp only; rw [(answer_move hy).1]; exact .still
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (fixed_stream z n _ ▸ hr)
    dsimp only; rw [(answer_stream hy).1]; exact .still
  · rw [fixed_step] at hr
    split_ifs at hr with hi
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact .step i x y.1 hi (stepped hy).1
    · rw [mem_lawWith_pure.1 hr]; exact .still
  · rw [fixed_name] at hr
    rw [mem_lawWith_pure.1 hr]
    cases n with
    | none => exact .named σ rfl
    | some _ => exact .still

/-- The order holds at the start, after each answer and at the end, and it gives the state at the store. -/
theorem orders : Orders := by
  intro T N C loads D α F _
  refine ⟨fun L R w t => orderly_start L R, fun w lift x u h h₀ r hr => ?_, fun A L ω R lift t r hr => ?_, fun s t => settled⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨m, g⟩ := moved hy
    exact ⟨(m.orderly (orderly_mono g h) h₀).1, (m.orderly (orderly_mono g h) h₀).2, g⟩
  · obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z, hz, hr'⟩ := mem_lawWith_seq.1 hr'
    obtain ⟨h, -, hd, hs⟩ := lawWith_serve_inv (Inv := fun (u : Stage F) t' =>
        Orderly T N C loads (u.2.1.holding N C u.1 (L.whole ω R)) t' ∧ (u.1 = none → ∀ j, u.2.1.round j = 21) ∧
        u.2.1.draws = (L.start N C R).draws ∧ u.2.1.streams = (L.start N C R).streams)
      (fun x u t' hu r hr => by
        obtain ⟨m, g⟩ := moved hr
        have := m.orderly (orderly_mono g hu.1) hu.2.1
        exact ⟨this.1, this.2, m.fixed.1.trans hu.2.2.1, m.fixed.2.1.trans hu.2.2.2⟩)
      _ ⟨orderly_start L R, fun _ _ => rfl, rfl, rfl⟩ y hy
    refine ⟨?_, ?_, grows_law _ t r hr, ?_⟩ <;> rw [mem_lawWith_pure.1 hr']
    · exact orderly_mono (grows_law _ _ z hz) h
    · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hz; exact fun e => e.1
    · exact ⟨hd, hs, _, rfl⟩
end Graupel.Keygen.Whole.Joins
