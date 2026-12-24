import Ml87.Glaze.Moulin.Proof.Engine.HintLaw
-- A copy of `Moulin.Proof.Engine.HintPaid`, cut to what is used here, with no constant changed.
open Common Common.Coin Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β σ ι : Type}

abbrev Answers (ι : Type) := ℕ → Dist → (m : ℕ) → (Fin m → ℕ) → ((ι → O) → Fin m → O) → PMF (Fin m → O)
def paid (h : Network G σ) (g : α → σ → ℝ≥0∞) (A : Answers ι) : Coin.Prog (Asked G ι) Asked.Reply (Option α) → σ → ℝ≥0∞
  | .ret a, s => a.elim 0 (g · s)
  | .coin n k, s => mean (PMF.uniformOfFintype (Fin (n + 1))) fun i => paid h g A (k i) s
  | .ask (.port (.draw l)) k, s => mean (l.pmf true) fun z => paid h g A (k z) s
  | .ask (.port (.send m)) k, s => mean (h m s) fun r => paid h g A (k r.1) r.2
  | .ask (.hint j l m d' f) k, s => mean (A j l m d' f) fun y => paid h g A (k y) s
variable (h : Network G σ) (g : α → σ → ℝ≥0∞)

theorem worth_served (A : Answers ι) (S : (x : Asked G ι) → Unit → PartyProg G (x.Reply × Unit))
    (hport : ∀ y, S (.port y) () = (·, ()) <$> Coin.call y)
    (hhint : ∀ j l m d' f, Gives (S (.hint j l m d' f) ()) ((A j l m d' f).map (·, ())))
    (p : Coin.Prog (Asked G ι) Asked.Reply (Option α)) (s : σ) :
    worth true h (OptionT.mk (Prod.fst <$> p.serve S ())) s g = paid h g A p s := by
  change mean (flows true h (Prod.fst <$> p.serve S ()) s) _ = _
  induction p generalizing s with
  | ret a => exact Base.mean_pure _ _
  | coin n k ih =>
    change mean (PMF.bind _ _) _ = _
    rw [Base.mean_bind, paid]
    exact congrArg _ (funext fun i => ih i s)
  | ask x k ih =>
    rw [Shared.Circuit.serve_ask, map_bind, flows_bind, Base.mean_bind]
    rcases x with (l | m) | ⟨j, l, m, d', f⟩
    · rw [hport, paid]
      change mean (PMF.bind _ _) _ = _
      rw [Base.mean_bind]
      exact congrArg _ (funext fun z => (Base.mean_pure _ _).trans (ih z s))
    · rw [hport, paid]
      change mean (PMF.bind _ _) _ = _
      rw [Base.mean_bind]
      exact congrArg _ (funext fun r => (Base.mean_pure _ _).trans (ih r.1 r.2))
    · rw [hhint, paid, Base.mean_map, Base.mean_map]
      exact congrArg _ (funext fun y => ih y s)
variable [Fintype ι] {d : ι → ℕ} {a : ℕ} {μ : List ℝ} {p : Coin.Prog (Asked G ι) Asked.Reply (Option α)} {used : List ℕ} {n : ℕ}
theorem paid_congr {A A' : Answers ι} (hp : Proper d a μ p used n) (hA : ∀ j < μ.length, j ∉ used → A j = A' j) (s : σ) :
    paid h g A p s = paid h g A' p s := by
  induction p generalizing s used n with
  | ret a => rfl
  | coin n k ih => exact congrArg _ (funext fun i => ih i (hp i) hA s)
  | ask x k ih =>
    rcases x with (l | m) | ⟨j, l, m, d', f⟩
    · exact congrArg _ (funext fun z => ih z (hp z) hA s)
    · exact congrArg _ (funext fun r : Got G × σ => ih r.1 (hp r.1) hA r.2)
    · obtain ⟨hj, hu, -, -, -, -, -, -, -, -, hk⟩ := hp
      rw [paid, paid, hA j hj hu]
      exact congrArg _ (funext fun y => ih y (hk y) (fun i hi hi' => hA i hi fun h => hi' (List.mem_cons_of_mem _ h)) s)
theorem paid_late [Zero β] (Y : Fin μ.length → PMF β) (A : β → Answers ι) (A' : Answers ι)
    (hA : ∀ (j : Fin μ.length) l m d' f, A' j l m d' f = (Y j).bind fun b => A b j l m d' f)
    (hp : Proper d a μ p used n) (s : σ) :
    paid h g A' p s = mean (Subgaussian.pi Y) fun y => paid h g (fun j => A (nth y j) j) p s := by
  induction p generalizing s used n with
  | ret a => exact (Base.mean_const _ _).symm
  | coin n k ih =>
    simp only [paid]
    rw [Base.mean_comm]
    exact congrArg _ (funext fun i => ih i (hp i) s)
  | ask x k ih =>
    rcases x with (l | m) | ⟨j, l, m, d', f⟩
    · simp only [paid]
      rw [Base.mean_comm]
      exact congrArg _ (funext fun z => ih z (hp z) s)
    · simp only [paid]
      rw [Base.mean_comm]
      exact congrArg _ (funext fun r => ih r.1 (hp r.1) r.2)
    · obtain ⟨hj, hu, -, -, -, -, -, -, -, -, hk⟩ := hp
      have key (r : Fin m → O) : mean (Subgaussian.pi Y) (fun y => A (y ⟨j, hj⟩) j l m d' f r *
          paid h g (fun j => A (nth y j) j) (k r) s) = A' j l m d' f r * paid h g A' (k r) s := by
        rw [mean_pi_apart Y ⟨j, hj⟩ (fun b => A b j l m d' f r) fun y => paid h g (fun j => A (nth y j) j) (k r) s,
          ← ih r (hk r) s, hA ⟨j, hj⟩, PMF.bind_apply]
        · rfl
        · intro y b
          refine paid_congr h g (hk r) (fun i hi hi' => ?_) s
          have : (⟨i, hi⟩ : Fin μ.length) ≠ ⟨j, hj⟩ := fun e => hi' (by simp [Fin.mk.inj e])
          simp only [nth, dif_pos hi]
          congr 1
          convert Function.update_of_ne this b y
      simp only [paid, nth, dif_pos hj] at key ⊢
      rw [mean, ← tsum_congr key]
      simp only [mean, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_comm
def Fair (d : ι → ℕ) (a : ℕ) (μ : List ℝ) (j : ℕ) (l : Dist) {m : ℕ} (d' : Fin m → ℕ) (f : (ι → O) → Fin m → O) : Prop :=
  j < μ.length ∧ l.aim.2 = 0 ∧ 3 ≤ l.aim.1 ∧ l.aim.1 ≤ 2 ^ 150 ∧ (∀ r, d' r ∣ 16384) ∧
    (∀ x y : Coord d → ℤ, f (build (x + y)) = f (build x) + f (build y)) ∧
    (∀ x : Coord d → ℤ, ∀ r, In (d' r) (f (build x) r)) ∧
    ∀ x : Coord d → ℤ, a ^ 2 * (len2 (f (build x)) : ℝ) ≤ μ.getD j 0 * (l.aim.1 ^ 2 - 6.25) * ∑ k, (x k : ℝ) ^ 2
theorem paid_le {A A' : Answers ι} {c c' : ℝ≥0∞} (hc : 1 ≤ c) (hc' : 1 ≤ c')
    (hA : ∀ j l m d' f, Fair d a μ j l d' f → Under (c ^ (∑ r, 16384 / d' r) * c') (A j l m d' f) (A' j l m d' f))
    (hp : Proper d a μ p used n) (s : σ) :
    paid h g A p s ≤ c ^ n * c' ^ #(range μ.length \ used.toFinset) * paid h g A' p s := by
  induction p generalizing s used n with
  | ret a => exact le_mul_of_one_le_left' (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc'))
  | coin n k ih =>
    rw [paid, paid, ← Base.mean_mul]
    exact Base.mean_mono _ fun i _ => ih i (hp i) s
  | ask x k ih =>
    rcases x with (l | m) | ⟨j, l, m, d', f⟩
    · rw [paid, paid, ← Base.mean_mul]
      exact Base.mean_mono _ fun z _ => ih z (hp z) s
    · rw [paid, paid, ← Base.mean_mul]
      exact Base.mean_mono _ fun r _ => ih r.1 (hp r.1) r.2
    · obtain ⟨hj, hu, h1, h2, h3, h4, hn, h5, h6, h7, hk⟩ := hp
      have hs : range μ.length \ used.toFinset = insert j (range μ.length \ (j :: used).toFinset) := by
        ext i
        by_cases hi : i = j <;> simp [hi, hj, hu]
      rw [paid, paid]
      refine (Base.mean_mono _ fun y _ => ih y (hk y) s).trans ?_
      rw [Base.mean_mul]
      refine (mul_le_mul_right ((hA j l m d' f ⟨hj, h1, h2, h3, h4, h5, h6, h7⟩).mean _) _).trans_eq ?_
      rw [hs, card_insert_of_notMem (by simp), ← mul_assoc]
      congr 1
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_sub_cancel_left]
      ring
end Moulin.Engine.Hint
