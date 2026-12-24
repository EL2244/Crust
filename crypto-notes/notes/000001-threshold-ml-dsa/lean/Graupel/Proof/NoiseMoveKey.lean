import Graupel.Proof.NoiseMoveBase
import Graupel.Proof.NoiseRuleSpec
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Finset Graupel.Proof.Rows

def Shaped (n : Name) : Prop := n.shape.2.1 ≤ 29 ∧ n.shape.2.2.1 ≤ 5 ∧
  (∀ g g' : Fin n.rows.length, ∀ p ∈ n.rows[g].digit, p ∈ n.rows[g'].digit → g = g') ∧
  (∀ m ∈ n.shape.1.move, Odd m.1 ∧ Even m.2.1) ∧ (∀ p ∈ chainPrimes.take n.shape.2.1, ∃ g : Fin n.rows.length, p ∈ n.rows[g].digit) ∧
  ∀ g : Fin n.rows.length, n.rows[g].digit.Nodup ∧ ∀ p ∈ n.rows[g].digit, p ∈ chainPrimes.take n.shape.2.1
instance (n : Name) : Decidable (Shaped n) := by unfold Shaped; infer_instance
theorem shaped : ∀ n, Shaped n
  | .dealt i => (by decide +kernel : ∀ i, Shaped (.dealt i)) i
  | .made i => (by decide +kernel : ∀ i, Shaped (.made i)) i
theorem row_shape {n : Name} (g : Fin n.rows.length) :
    n.rows[g].level = n.shape.2.1 ∧ n.rows[g].special = n.shape.2.2.1 := by
  obtain ⟨d, -, e⟩ := List.mem_map.1 (show n.rows[g] ∈ n.rows from List.getElem_mem _)
  rw [← e]; exact ⟨rfl, rfl⟩
theorem row_primes {n : Name} (g : Fin n.rows.length) : n.rows[g].primes = primes n.shape.2.1 n.shape.2.2.1 := by
  rw [Row.primes, Row.specials, (row_shape g).1, (row_shape g).2]; rfl
theorem row_gadget {n : Name} (g : Fin n.rows.length) (p : ℕ) :
    n.rows[g].gadget p = if p ∈ n.rows[g].digit then (specials n.shape.2.2.1).prod else 0 := by
  rw [Row.gadget, Row.specials, (row_shape g).2]; rfl
theorem err_pos (n : Name) : 0 ≤ one * n.err := by cases n <;> norm_num [one, Name.err]
theorem map_tp (autos : Autos) (n : Name) : n.map Rows.tp = Rows.tp := by
  have := (shaped n).2.2.2.1
  unfold Name.map
  split
  · rename_i m e
    have := this m (by rw [e]; rfl)
    exact (autos m this.1).2.2.2.2.2 this.2
  · rfl
theorem map_switch {n : Name} (s : n.sub = true) (y : RingSk) : n.map y = y := by
  rw [Name.map, of_decide_eq_true s]; rfl
theorem holds {G : Ground} {h : Hidden} (B : Bounded G h) : ∀ n, Holds G h n | .dealt i => B.keys i | .made i => B.made i

theorem digits_sum {n : Name} {l s d : ℕ} {f : RingSk} {D : Fin d → RingSk} (cuts : Cuts n l s f D) (hd : d ≤ n.rows.length) :
    ∀ p ∈ primes l s, (p : RingSk) ∣ ∑ g, D g * n.rows[g.castLE hd].gadget p - (specials s).prod * f := fun p hp => by
  obtain ⟨-, hs, _, cover, digit⟩ := cuts
  rcases List.mem_append.1 hp with low | top
  · obtain ⟨g, hg⟩ := cover p low
    rw [sum_eq_single g (fun g' _ ne => ?_) (by simp), row_gadget, if_pos hg, specials_split hs]
    · convert (digit g p hg low).mul_left ((specials s).prod : ℕ) using 1
      push_cast; ring
    · rw [row_gadget, if_neg fun m => ne (Fin.castLE_injective hd ((shaped n).2.2.1 _ _ p m hg)), Nat.cast_zero, mul_zero]
  · refine dvd_sub (dvd_sum fun g _ => Dvd.dvd.mul_left ?_ _) ((special_dvd top).mul_right _)
    rw [row_gadget]
    split_ifs
    · exact special_dvd (take_mono hs top)
    · simp
theorem gathered_rows {G : Ground} {h : Hidden} {n : Name} {l s d : ℕ} {f : RingSk} {D : Fin d → RingSk} (cuts : Cuts n l s f D)
    (hd : d ≤ n.rows.length) {E : Fin n.rows.length → RingSk} (near : ∀ g : Fin n.rows.length, ∀ p ∈ n.rows[g].primes,
      (p : RingSk) ∣ h.phase n.sub (G.key n g) - (n.payload h.S * n.rows[g].gadget p + E g)) (kept : RingSk × RingSk) :
    Cong (primes l s) (h.phase n.sub (gathered G n s kept D))
      ((specials s).prod * (h.phase n.sub kept + f * n.payload h.S) + ∑ g, D g * E (g.castLE hd)) := fun p hp => by
  have a := dvd_sum fun (g : Fin d) (_ : g ∈ univ) =>
    (near (g.castLE hd) p (row_primes _ ▸ primes_mono cuts.1 cuts.2.1 hp)).mul_left (D g)
  convert dvd_add a ((digits_sum cuts hd p hp).mul_left (n.payload h.S)) using 1
  simp only [gathered, phase_add, phase_nsmul, phase_sum, phase_smul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    mul_sum, Fin.val_castLE, mul_left_comm (n.payload h.S)]
  ring
theorem gathered_phase (keyed : Keyed) {G : Ground} {h : Hidden} {n : Name} (rows : Holds G h n) {l s d : ℕ} {f : RingSk}
    {D : Fin d → RingSk} (cuts : Cuts n l s f D) (kept : RingSk × RingSk) : ∃ K, (∀ σ : Emb, ‖σ K‖ ≤ keyTerm n D σ) ∧
      Cong (primes l s) (h.phase n.sub (gathered G n s kept D))
        ((specials s).prod * (h.phase n.sub kept + f * n.payload h.S) + K) := by
  choose E small near using rows
  refine ⟨_, fun σ => ?_, gathered_rows cuts cuts.2.2.1 near kept⟩
  simp only [map_sum, map_mul]
  exact keyed d (fun g => σ (D g)) _ _ (err_pos n) fun g => small _ σ
end Graupel.Proof.Noise.Moves
