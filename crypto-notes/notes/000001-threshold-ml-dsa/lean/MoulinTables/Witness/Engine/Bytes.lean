import MoulinTables.Statement.Sampled
import Common.Tools.Mean

/-! # The noise is a function of bytes -/
noncomputable section
namespace MoulinTables.Layer.Witness
open Common Finset Function Classical Moulin.Sampler
variable {U U' α β : Type}

/-- Some function of `n` uniform bytes has the distribution `μ u` at each `u`. -/
def FromBytes (μ : U → PMF α) (n : ℕ) : Prop := ∃ f : (Fin n → Fin 256) → U → α, ∀ u, (unif _).map (f · u) = μ u
namespace FromBytes
variable {μ : U → PMF α} {m n : ℕ}
theorem pure (g : U → α) (n : ℕ) : FromBytes (fun u => .pure (g u)) n := ⟨fun _ => g, fun _ => PMF.map_const ..⟩
theorem comp (h : FromBytes μ n) (g : U' → U) : FromBytes (fun u => μ (g u)) n := let ⟨f, e⟩ := h; ⟨fun x u => f x (g u), fun u => e (g u)⟩
theorem bind {μ' : U × α → PMF β} (h : FromBytes μ m) (h' : FromBytes μ' n) : FromBytes (fun u => (μ u).bind fun a => μ' (u, a)) (m + n) := by
  obtain ⟨f, e⟩ := h; obtain ⟨f', e'⟩ := h'
  refine ⟨fun x u => f' ((Fin.appendEquiv m n).symm x).2 (u, f ((Fin.appendEquiv m n).symm x).1 u), fun u => ext_mean fun g => ?_⟩
  rw [mean_map, mean_unif_congr (Fin.appendEquiv m n).symm fun y => g (f' y.2 (u, f y.1 u)), mean_unif_prod, mean_bind, ← e u, mean_map]
  exact congrArg _ (funext fun y => by rw [← e', mean_map])
theorem map (h : FromBytes μ n) (g : U → α → β) : FromBytes (fun u => (μ u).map (g u)) n :=
  h.bind (pure (fun y : U × α => g y.1 y.2) 0)
theorem mono (h : FromBytes μ m) (e : m ≤ n) : FromBytes μ n := by
  have := h.bind (pure (fun y : U × α => y.2) (n - m))
  rw [Nat.add_sub_cancel' e] at this
  simpa only [PMF.bind_pure] using this
theorem option {μ : U' → PMF α} (h : FromBytes μ n) (a : U → Option U') (z : α) : FromBytes (fun u => (a u).elim (.pure z) μ) n := by
  obtain ⟨f, e⟩ := h
  refine ⟨fun x u => (a u).elim z (f x), fun u => ?_⟩
  show (unif _).map (fun x => (a u).elim z (f x)) = (a u).elim (.pure z) μ
  cases a u with
  | none => exact PMF.map_const ..
  | some s => exact e s
theorem each {k : ℕ} {μ : Fin k → U → PMF α} (h : ∀ i, FromBytes (μ i) n) : FromBytes (fun u => Common.each k fun i => μ i u) (k * n) := by
  induction k with
  | zero => exact pure (fun _ => Fin.elim0) _
  | succ k ih =>
    rw [Nat.succ_mul, add_comm (k * n)]
    exact (h 0).bind (μ' := fun y : U × α => (Common.each k fun i => μ i.succ y.1).map fun v => (Fin.cons y.2 v : Fin (k + 1) → α))
      (((ih fun i => h i.succ).comp Prod.fst).map fun (y : U × α) v => (Fin.cons y.2 v : Fin (k + 1) → α))
theorem sum {p : PMF ℤ} (h : FromBytes (fun _ : Unit => p) n) (ws : List ℕ) {acc : PMF ℤ} (a : FromBytes (fun _ : Unit => acc) m) :
    FromBytes (fun _ : Unit => ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; Pure.pure (v + k * x)) acc) (m + ws.length * n) := by
  induction ws generalizing acc m with
  | nil => simpa using a
  | cons k ws ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm _ n, ← add_assoc]
    exact ih (a.bind (μ' := fun y : Unit × ℤ => p.map fun x => y.2 + k * x) ((h.comp fun _ => ()).map fun (y : Unit × ℤ) x => y.2 + k * x))
theorem chain (n : ℕ) (d : ℕ × ℕ) : FromBytes (rounded n d) ((d.1 + 1) * 16) := by
  have w : FromBytes (fun _ : Unit => wide d) (0 + (weights d.1 d.2).length * 16) := sum ⟨_, fun _ => rfl⟩ _ (pure (fun _ => 0) 0)
  have l : (weights d.1 d.2).length ≤ d.1 + 1 := by rw [weights, List.length_append, List.length_map, List.length_range']; split <;> simp
  exact ((w.comp fun _ : ℕ => ()).map fun a e => (q * a + e + 2 ^ (n - 1)) / 2 ^ n).mono (by omega)
end FromBytes

/-- **Chains that fit read their noise from 516,096 bytes,** with no error. -/
theorem drawn_bytes (n : ℕ) {d : Chains} (fit : ChainsFit d) : FromBytes (drawn n d) 516096 := by
  have a := FromBytes.each (k := 5 * 256) fun i => (FromBytes.chain n d.first).option (fun a : Shares => a.1 i) 0
  have b := FromBytes.each (k := 6 * 256) fun i => (FromBytes.chain (n - 1) d.second).option (fun a : Shares => a.2 i) 0
  have h₁ := fit.1.2.1; have h₂ := fit.2.2.1
  exact (a.bind (μ' := fun y : Shares × Vec 5 ℤ => (Common.each _ fun i => (y.1.2 i).elim (.pure 0) (rounded (n - 1) d.second)).map (y.2, ·))
    ((b.comp Prod.fst).map fun y v => (y.2, v))).mono (by omega)

end MoulinTables.Layer.Witness
