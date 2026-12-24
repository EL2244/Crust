import Common.Hops.Proof.SolverShape
import Common.Hops.Proof.PassOwn
import Common.Hops.Proof.Basic
/-! # The calls of a layer's run around a classical adversary -/
noncomputable section
namespace Common.Hop
variable {I Q α I' Q' α' Z T β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem Weigh.calls {f : Prog (Q' ⊕ Z) (Two R' V) β} {m : ℕ} (h : Weigh o' 1 f m) : Law.Calls (Sum.elim o' fun _ => true) f m := by
  induction f generalizing m with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih =>
    rcases x with x | z
    · obtain ⟨a, b, c⟩ := h
      refine ⟨(Bool.toNat_le _).trans b, fun r => Law.calls_mono (ih r (c r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_private (ν : (z : Z) → PMF (V z)) {p : Prog (Q' ⊕ Z) (Two R' V) β} {n : ℕ}
    (h : Law.Calls (Sum.elim o' fun _ => true) p n) (t) : Law.Calls o' (p.serve (keeps ν) t) n := by
  induction p generalizing n t with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) t
  | ask c k ih =>
    cases c with
    | inl x => exact ⟨h.1, fun v => ih v (h.2 v) t⟩
    | inr z =>
      rw [Prog.serve, keeps]
      cases t z with
      | some v => exact Law.calls_mono (ih v (h.2 v) t) (Nat.sub_le ..)
      | none => exact fun v _ => Law.calls_mono (ih v (h.2 v) _) (Nat.sub_le ..)
theorem calls_served {L : Layer I R α I' R' α'} {c : Q' ⊕ L.Z → Bool} {k : ℕ}
    (one : ∀ x s, o x → ∃ f, L.host x s = (·, s) <$> f ∧ Law.Calls c f k) {p : Prog Q R α} {s n m}
    (h : Law.Calls o p n) (own : L.Mine o c p s m) : Law.Calls c (p.serve L.host s >>= fun r => L.last r.1 r.2) (m + k * n) := by
  induction p generalizing s n m with
  | ret a => exact Law.calls_mono own (Nat.le_add_right ..)
  | draw p f ih => exact fun b hb => ih b (h b hb) (own b hb)
  | ask x f ih =>
    show Law.Calls c ((L.host x s >>= fun r => (f r.1).serve L.host r.2) >>= _) _
    rw [LawfulMonad.bind_assoc]
    unfold Layer.Mine at own
    by_cases hx : o x
    · obtain ⟨g, e, cg⟩ := one x s hx
      rw [if_pos hx] at own
      obtain ⟨l, h⟩ := h
      rw [hx] at l h
      rw [e, bind_map_left]
      refine calls_le cg (fun r => ih r (h r) (own r)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, (Nat.sub_add_cancel l).symm⟩
      simp only [Bool.toNat_true, Nat.add_sub_cancel, Nat.mul_succ]; omega
    · rw [if_neg hx] at own
      refine Law.calls_bind.2 ((own.add (k * n)).imp ?_)
      rintro r _ ⟨j, u, rfl⟩
      exact Law.calls_mono (ih r.1 (h.2 r.1) u) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _)
/-- Around an adversary with n oracle calls and N messages, the run makes at most `c 1 · n + w (N + 2)` calls. -/
theorem Shaped.calls {L : Layer I R α I' R' α'} {data : L.σ → T} {fits c w j adds} (h : Shaped L o o' data fits c w j adds)
    {A : I → Prog Q R α} {n N : ℕ} (hn : ∀ i, Law.Calls o (A i) n) (hN : Sends o A N) (i : I') :
    Law.Calls o' (L.run A i) (c 1 * n + w * (N + 2)) := by
  obtain ⟨ans, Inv, reads, steps, -⟩ := h
  have own := (Pass.owns _ _ _ _ _ _ _ _ L o _ A N hN).1 Inv w steps i
  refine Law.calls_map.2 (calls_private L.ν (Law.calls_bind.2 ((own.add (c 1 * n)).imp ?_)) _ |> (Law.calls_mono · (Nat.add_comm ..).le))
  rintro y _ ⟨m, u, rfl⟩
  exact calls_served (fun x s hx => ⟨_, reads.host s x hx, (reads.weigh _ x 1 hx).calls⟩) (hn _) u
end Common.Hop
