import Quantum.Lift.Statement.Recipe
import Quantum.Lift.Proof.Gains
import Quantum.Lift.Proof.Ladder
import Common.KeyOnly.Main
/-! # The recipe against quantum adversaries -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Common.KeyOnly Function
variable {Q G α σ : Type} {R : Q → Type} {RG : G → Type}

/-- The host's own calls, where the state holds a debt Φ of calls. -/
theorem own_of_spends {o : Q → Bool} {a : G → Bool} {host : (x : Q) → σ → Prog G RG (R x × σ)} {j : ℕ} {Φ : σ → ℕ}
    (hw : ∀ x s n, ¬ o x → Law.Spends a (host x s) (j + Φ s + n) fun r m => Φ r.2 + n ≤ m) {p : Prog Q R α} {N : ℕ}
    (hp : Law.Calls (!o ·) p N) (s : σ) : Law.Own o a host p s (j * N + Φ s) := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (Law.calls_mono (hp.2 r) (Nat.sub_le ..)) s
    · have h1 : 1 ≤ N := by simpa [hx] using hp.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [show j * (N + 1) + Φ s = j + Φ s + j * N by ring]
      exact (if_neg hx).mpr ((hw x s _ hx).imp fun r n hn => (ih r.1 (by simpa [hx] using hp.2 r.1) r.2).mono (by omega))
/-- A simulator that reads the hash through a table of written values. -/
theorem solvers {F : Signer} {A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)} {enc q d h N j}
    (host : Public → (x : Bytes ⊕ F.Call) → σ → P (Two (fun _ => Out) F.Reply x × σ)) (s₀ : σ) (T : σ → Table) (Φ : σ → ℕ)
    (h₀ : Φ s₀ = 0) (reads : ∀ k x s, host k (.inl x) s = (·, s) <$> read (T s) x)
    (hw : ∀ k x s n, Law.Spends (fun _ => true) (host k (.inr x) s) (j + Φ s + n) fun r m => Φ r.2 + n ≤ m)
    (sends : Sends Sum.isLeft A.shadow N) (c : A.Usual Sum.isLeft enc q d h) :
    SolversQuantum A (fun x => enc (.inl x)) q d (j * N + h) fun p k => Prod.fst <$> p.serve (host k) s₀ := by
  have all {β : Type} (last : Bytes × Sig → Public × σ → P β) (n) (hl : ∀ r s, Law.Calls (fun _ => true) (last r s) n) {G}
      (e : ∀ p k, G p k = (p ()).serve (host k) s₀ >>= fun r => last r.1 (k, r.2)) :
      Lifts G A (fun _ => true) (Known (fun _ => true) fun x => enc (.inl x)) q d (j * N + h + n) :=
    lifts_served ⟨c.1, fun i => (c.2 i).mono (fun _ => .inl) le_rfl le_rfl le_rfl⟩ pure (fun _ => ()) host s₀ last
      (fun _ => trivial) (by
        rintro k (x | x) s hx
        · cases e : T s x with
          | none => exact .inr ⟨x, id, rfl, by simp only [reads, KeyOnly.read, e]; rfl, fun _ => rfl⟩
          | some y => exact .inl ⟨y, by simp only [reads, KeyOnly.read, e]; rfl⟩
        · simp at hx) (fun k => by
      have := own_of_spends (a := fun _ => true) (Φ := fun s : Public × σ => Φ s.2) (j := j)
        (host := fun x s => (fun r : _ × σ => (r.1, s.1, r.2)) <$> host s.1 x s.2) (by
          rintro (x | x) s n hx
          · simp at hx
          · exact Law.spends_map.2 (hw ..)) (sends ()) (k, s₀)
      rwa [h₀] at this) hl e
  have hk (y) : (World.rom.hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  exact ⟨all (fun a _ => pure a) 0 (fun _ _ => trivial) fun _ _ => rfl,
    all (fun r s => accepts World.rom.hash 55 (.of s.1.1 s.1.2) r.1 r.2) 4
      (fun _ _ => law_calls (calls_accepts (c := 1) _ _ _ hk _)) fun p k => Law.map_bind Prod.fst ((p ()).serve (host k) s₀) _,
    all (fun r s => (fun x : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) => (x.1, x.2.1, r.2.z)) <$> recompute World.rom.hash (.of s.1.1 s.1.2) r.1 r.2) 3
      (fun _ _ => Law.calls_map.2 (law_calls (calls_recompute (c := 1) _ _ _ hk)))
      fun p k => Law.map_bind Prod.fst ((p ()).serve (host k) s₀) _⟩
theorem nma_le (χ : PMF Pair) (B : KeyOnly .rom) : World.rom.nma true χ 55 B ≤ lattice χ B :=
  (keyOnlyForgery _ true χ 55 B).1 worlds.1.1
theorem recipeQuantum : RecipeQuantum := by
  intro F C χ good stages κ y A enc q d h N w light sends c B
  refine ⟨solvers (simHost F) _ (·.2.2) (·.2.1.length) rfl (fun _ _ _ => rfl) (spends_simHost light.sim) sends c,
    fun ok close hκ ratio hε hy le => ?_⟩
  have := forgery_to_key_only F C χ good stages κ y (A.shadow ()) (sharp q d h) N w ok close hκ ratio hε light sends
    (sharp_bounds (usualCaps _ _ _ _ A _ enc q d h c)) hy (le_trans (by gcongr; exact nma_le χ B) le)
  simpa only [Near, sharp, Gains.quantum, Nat.cast_one, one_mul] using this
theorem releasedQuantum : ReleasedQuantum := by
  intro F C X excused χ good fine stages κ y A enc q d h N w step step' fix sends c B
  refine ⟨solvers (sparseHost C X) _ (·.2.2.2) (·.2.1.length) rfl (fun _ _ _ => rfl) (spends_freeHost C X step' fix) sends c,
    fun ok close hκ ratio hε fit hy => ?_⟩
  intro e le
  have := released_to_key_only F C X excused χ good fine stages κ y (A.shadow ()) (sharp q d h) N w ok close hκ ratio hε step step'
    fix fit sends (sharp_bounds (usualCaps _ _ _ _ A _ enc q d h c)) hy (le_trans (by
      simp only [e, sharp, Gains.quantum, Nat.cast_one, one_mul]
      gcongr
      exact nma_le χ B) le)
  simpa only [Near, sharp, Gains.quantum, Nat.cast_one, one_mul] using this
set_option exponentiation.threshold 600 in
theorem recipeSizes : RecipeSizes := by
  have root {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : √x ≤ b := Real.sqrt_le_iff.2 ⟨hb, h⟩
  have bound {c δ n γ b : ℝ} (hb : 0 ≤ b) (h : 2 * δ * c ≤ b ^ 2) (hn : 0 ≤ n) (hγ : 0 ≤ (c + n) * γ) :
      collisionBound c δ n γ ≤ (2 * b + n) ^ 2 * ((c + n) * γ) := by
    unfold collisionBound; gcongr; exact root hb h
  refine ⟨((min_le_left ..).trans (min_le_left ..)).trans ((bound (b := 3 * 2 ^ 127) ?_ ?_ ?_ ?_).trans ?_),
    ((min_le_left ..).trans (min_le_right ..)).trans ((bound (b := 2 ^ 97) ?_ ?_ ?_ ?_).trans ?_), root (by positivity) ?_⟩ <;> norm_num
end Quantum.Lifting
