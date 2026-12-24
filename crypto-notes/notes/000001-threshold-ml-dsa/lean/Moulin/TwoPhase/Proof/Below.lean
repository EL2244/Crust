import Moulin.TwoPhase.Statement
import Common.Hops.Proof.Growing
import Common.Hops.Proof.LawComp
/-! # A classical layer below a circuit -/
noncomputable section
namespace Moulin.TwoPhase
open Classical Function Common Common.Hop Quantum Quantum.Lifting
variable {I Q α I' Q' β I'' Q'' γ δ ε Z₀ T : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}

abbrev side (Q Z : Type) : Q ⊕ Z → Bool := Sum.elim (fun _ => false) fun _ => true
theorem free {Z : Type} {V : Z → Type} [IsEmpty Z] (p : Prog (Q'' ⊕ Z) (Two R'' V) δ) {n : ℕ} {P : δ → ℕ → Prop} (h : ∀ a, P a n) :
    Law.Spends (side Q'' (Z₀ ⊕ Z)) (right (V₀ := V₀) p) n P := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨Nat.zero_le _, ih⟩
    · exact (IsEmpty.false z).elim
variable {L' : Layer I' R' β I'' R'' γ} [IsEmpty L'.Z]
theorem served {p : Prog (Q' ⊕ Z₀) (Two R' V₀) δ} {n : ℕ} {P : δ → ℕ → Prop} (h : Law.Spends (side Q' Z₀) p n P) (t : L'.σ) :
    Law.Spends (side Q'' (Z₀ ⊕ L'.Z)) (p.serve (L'.inner V₀) t) n fun r m => P r.1 m := by
  induction p generalizing n t with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) t
  | ask x k ih =>
    rcases x with x | z
    · exact Law.spends_bind.2 (free _ fun r => ih r.1 (h.2 r.1) r.2)
    · exact ⟨h.1, fun v => ih v (h.2 v) t⟩
variable {L : Layer I R α I' R' β} {o : Q → Bool}
theorem mine_below {p : Prog Q R α} {s n} (h : L.Mine o (side Q' L.Z) p s n) (t : L'.σ) :
    (L.comp L').Mine o (side Q'' (L.Z ⊕ L'.Z)) p (s, t) n := by
  induction p generalizing s n t with
  | ret a => exact Law.calls_bind.2 ((served (Law.calls_iff.1 h) t).imp fun r m _ => Law.calls_iff.2 (free _ fun _ => trivial))
  | draw q k ih => exact fun b hb => ih b (h b hb) t
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r ((if_pos hx).mp h r) t
    · exact (if_neg hx).mpr (Law.spends_map.2 ((served ((if_neg hx).mp h) t).imp fun r m u => ih _ u _))
theorem own_below {A n} (h : L.Own o (side Q' L.Z) A n) : (L.comp L').Own o (side Q'' (L.Z ⊕ L'.Z)) A n := fun _ =>
  Law.spends_bind.2 (free _ fun y => Law.spends_map.2 ((served (h y.1) y.2).imp fun _ _ u => mine_below u _))
theorem weigh_of_plain {p : Prog (Q' ⊕ Z₀) (Two R' V₀) δ} {n : ℕ} (h : Law.Plain (side Q' Z₀) p n) (j : ℕ) : Weigh (fun _ => false) j p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h
  | ask x k ih =>
    rcases x with x | z
    · exact nomatch h.1
    · exact ⟨h.2.1, fun v => ih v (h.2.2 v)⟩

theorem below : Below := by
  intro I Q α I' Q' β T R R' L o o' F data fits ans kinds k own c g A q d h N hA hN
  obtain ⟨run, host, plain, u, -, -, rest⟩ := g
  obtain ⟨cnt, V, fV, gV, code, sd, alg⟩ := (rest A q d h N hN).1 hA
  refine ⟨fun b => ?_, fun I'' Q'' γ R'' L' e hz b => ?_⟩
  · obtain ⟨c1, c2, e1, u1, t1⟩ := alg b
    exact ⟨_, ⟨V, fV, gV, code, sd, rfl, c1, c2, e1, u1, fun _ _ _ _ _ => rfl⟩, t1⟩
  subst e
  have r : L.Reads o (fun _ => false) data ans fun _ => k := ⟨host, fun t x j hx => weigh_of_plain (plain t x hx) j⟩
  have r' : L'.Reads (fun _ => false) (fun _ => false) id (fun s y => Prod.fst <$> L'.host y s) id := ⟨fun _ _ e => (Bool.false_ne_true e).elim, fun _ _ _ e => (Bool.false_ne_true e).elim⟩
  have rr := Made.reads_comp r r'
  have hp : Law.Pointwise o (side Q'' (L.comp L').Z) k (L.comp L').host := fun x t hx => ⟨_, Made.weigh_plain (rr.weigh _ x 1 hx), rr.host t x hx⟩
  have mine : (L.comp L').Own o (side Q'' (L.comp L').Z) A.shadow (own N) :=
    own_below fun i => Law.Spends.imp (cnt i).2.2.1 fun _ _ => mine_of_own
  have uu : Uniform (L.comp L').ν kinds := ⟨fun | .inl z => u.1 z | .inr z => (IsEmpty.false z).elim, fun | .inl z => u.2 z | .inr z => (IsEmpty.false z).elim⟩
  obtain ⟨M, hM⟩ := Widen.small_of_uniform uu
  have cells (z) : Injective (Widen.tiny M ((L.comp L').V z)) := Widen.tiny_injective (hM z rfl) le_rfl
  obtain ⟨caps, law⟩ := core_meets (L.comp L') A (ok' := (Law.Plain (side Q'' (L.comp L').Z) · k)) b hp hA (fun _ u => u)
    (fun g t u => (Quantum.plain_served hp u t).mono (one_mul _).le) mine
  have v := unrolls _ _ (Fin (M + 1)) _ _ _ (side Q'' (L.comp L').Z) _
    (codes (fun y => Widen.tiny M (R'' y)) fun z => Widen.tiny M ((L.comp L').V z)) _ q d _
    (fun | .inl _, hy => (Bool.false_ne_true hy).elim | .inr z, _ => cells z) caps
  refine ⟨_, ⟨Fin (M + 1), inferInstance, inferInstance, Widen.tiny M, _, rfl, fun _ hy => (Bool.false_ne_true hy).elim, cells, .refl _, v.1, fun _ _ _ _ _ => rfl⟩,
    fun i σ g s => ?_⟩
  rw [run, ← composes]
  exact law i _ (v.2 i) σ g s fun _ _ u => nomatch u
end Moulin.TwoPhase
