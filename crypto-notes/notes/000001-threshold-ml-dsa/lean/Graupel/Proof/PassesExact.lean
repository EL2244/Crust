import Graupel.LockHides.Proof.Lead
import Graupel.Proof.NoiseMoveRuns
open Graupel.Proof.Noise Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Passes
open Classical Graupel.Proof.Rows Graupel.Proof.Noise Graupel.Proof.Noise.Moves

structure Sharp (k : Claim) (v : RingSk) : Prop where
  (a : k.a = fun σ => σ v) (b : k.b = 0) (g : k.g = 0) (e : k.e = 0) (f2 : k.f2 = 0)
def Exact (x : Wire) : Prop := x.level ≤ 29 ∧ x.c.2 = 0 ∧ x.key = 0 ∧
  ∃ v, Sharp x.claim v ∧ Cong (Noise.primes x.level x.special) (Rows.tp ^ x.e * x.c.1) ((specials x.special).prod * v)
def Low (n : ℕ) (x : Wire) : Prop := Exact x ∧ ∀ σ : Emb, ‖x.claim.a σ‖ ≤ 760 * ‖σ Rows.tp‖ ^ n
def Extra (ws : ℕ → Wire) (o : Wire) : Step → Prop
  | .seed _ | .sbar _ => True
  | .sum t _ => (∀ j ∈ t, j.2 = 0 ∨ Exact (ws j.1)) → Exact o
  | .product t _ => ((∀ j ∈ t, (ws j.1).c.2 = 0) → o.key = 0) ∧ ((∀ j ∈ t, Exact (ws j.1) ∧ Exact (ws j.2)) → Exact o)
  | .down x e l d => (∀ σ : Emb, ‖o.claim.a σ‖ ≤ ‖(ws x).claim.a σ‖ / (dropped l d).prod + 760 * ‖σ Rows.tp‖ ^ e ∧
      ‖o.claim.b σ‖ ≤ ‖(ws x).claim.b σ‖ / (dropped l d).prod + 760 * ‖σ Rows.tp‖ ^ e) ∧ (Exact (ws x) → Low e o)
  | .absorb x a => a = 0 → Exact (ws x) → Exact o
  | .cover x => o = ws x
  | .image x _ | .extend x | .raise x _ | .widen x _ | .fold x => Exact (ws x) → Exact o
def Alike (x o : Wire) : Prop := o.level = x.level ∧ o.special = x.special ∧ o.e = x.e ∧ o.sub = x.sub ∧
  (x.key = 0 → o.key = 0) ∧ o.claim.ms = x.claim.ms ∧ o.claim.seeds = x.claim.seeds
theorem Alike.rfl {x : Wire} : Alike x x := ⟨.refl _, .refl _, .refl _, .refl _, id, .refl _, .refl _⟩
def Twin (t : Step) : Prop := ∀ G ws x, t.Runs G ws x → ∃ o, t.Runs G ws o ∧ Extra ws o t ∧ Alike x o

variable {k k' : Claim} {v v' : RingSk} {x : Wire}
theorem sharp_known (v : RingSk) : Sharp (.known (fun σ => σ v) 0) v := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Sharp.add (h : Sharp k v) (h' : Sharp k' v') : Sharp (k.add k') (v + v') := by
  constructor <;> funext σ <;> simp [Claim.add, h.a, h.b, h.g, h.e, h.f2, h'.a, h'.b, h'.g, h'.e, h'.f2]
theorem Sharp.scale (h : Sharp k v) (c : RingSk) : Sharp (k.scale fun σ => σ c) (c * v) := by
  constructor <;> funext σ <;> simp [Claim.scale, h.a, h.b, h.g, h.e, h.f2]
theorem sharp_none (k : Claim) : Sharp (k.scale fun σ => σ 0) 0 := by
  constructor <;> funext σ <;> simp [Claim.scale]
theorem Sharp.mul (h : Sharp k v) (h' : Sharp k' v') : Sharp (k.mul k') (v * v') := by
  constructor <;> funext σ <;> simp [Claim.mul, Claim.own, h.a, h.b, h.g, h.e, h'.a, h'.b, h'.g, h'.e]
theorem Sharp.image (h : Sharp k v) (m : Auto) : Sharp (k.image m) (m v) := by
  constructor <;> funext σ <;> simp [Claim.image, Claim.own, after, h.a, h.b, h.g, h.e, h.f2]
theorem Exact.low (h : Exact x) (s : x.Settled) : ∃ v, Sharp x.claim v ∧ Cong (chainPrimes.take x.level) (Rows.tp ^ x.e * x.c.1) v := by
  obtain ⟨-, -, -, v, sharp, c⟩ := h
  rw [s.1, primes_zero, specials_zero, Nat.cast_one, one_mul] at c
  exact ⟨v, sharp, c⟩
theorem raised {l s : ℕ} {a y : RingSk} (h : Cong (chainPrimes.take l) (a * y) v) :
    Cong (Noise.primes l s) (a * ((specials s).prod * y)) ((specials s).prod * v) := by
  rw [mul_left_comm]; exact cong_append.2 ⟨cong_left _ h, cong_special _ _ _⟩

theorem sum_exact {ws : ℕ → Wire} {l s e : ℕ} (k0 : RingSk) : ∀ t : List (ℕ × RingSk),
    (∀ j ∈ t, l ≤ (ws j.1).level ∧ (ws j.1).special = s ∧ (ws j.1).e = e ∧ (j.2 = 0 ∨ Exact (ws j.1))) →
    ∃ V, (t.map fun j => j.2 • (ws j.1).c).sum.2 = 0 ∧ (∀ σ : Emb, (t.map fun j => ‖σ j.2‖ * (ws j.1).key σ).sum = 0) ∧
      Sharp (t.foldr (fun j k => ((ws j.1).claim.scale fun σ => σ j.2).add k) (.known (fun σ => σ k0) 0)) (V + k0) ∧
      Cong (Noise.primes l s) (Rows.tp ^ e * (t.map fun j => j.2 • (ws j.1).c).sum.1) ((specials s).prod * V)
  | [], _ => ⟨0, rfl, fun _ => rfl, (zero_add k0).symm ▸ sharp_known k0, cong_of_eq (by simp)⟩
  | j :: t, fit => by
    obtain ⟨V, a, b, c, d⟩ := sum_exact k0 t fun i hi => fit i (List.mem_cons_of_mem _ hi)
    obtain ⟨low, e1, e2, zero | ⟨-, flat, idle, v, sharp, near⟩⟩ := fit j List.mem_cons_self
    · exact ⟨V, by simp [zero, a], by simp [zero, b], by simpa only [List.foldr_cons, zero, zero_add] using (sharp_none _).add c,
        by simpa [zero] using d⟩
    · rw [e1, e2] at near
      refine ⟨j.2 * v + V, by simp [flat, a], by simp [idle, b], (add_assoc (j.2 * v) V k0).symm ▸ (sharp.scale j.2).add c, ?_⟩
      convert cong_add (cong_left j.2 (cong_mono near fun p => primes_mono low le_rfl)) d using 1
      · simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · ring
theorem twin_sum (t k0) : Twin (.sum t k0) := fun G ws x ⟨l, s, fit, ⟨y, hy, _⟩, claim, key⟩ => by
  refine ⟨{ x with c := (t.map fun j => j.2 • (ws j.1).c).sum + (y, 0) }, ⟨l, s, fit, ⟨y, hy, congs_of_eq rfl⟩, claim, key⟩,
    fun exact => ?_, .rfl⟩
  obtain ⟨V, a, b, c, d⟩ := sum_exact k0 t fun j hj => ⟨(fit j hj).1, (fit j hj).2.1, (fit j hj).2.2.1, exact j hj⟩
  refine ⟨l, by simp [a], key.trans (funext b), V + k0, claim ▸ c, ?_⟩
  convert cong_add d hy using 1 <;> simp [mul_add]
theorem twin_extend (j) : Twin (.extend j) := fun G ws x ⟨s, top, e, _⟩ => by
  refine ⟨{ ws j with special := x.special, c := (specials x.special).prod • (ws j).c }, ⟨s, top, rfl, congs_of_eq rfl⟩,
    fun h => ?_, by rw [e]; exact .rfl⟩
  obtain ⟨v, sharp, c⟩ := h.low s
  exact ⟨h.1, by simp [h.2.1], h.2.2.1, v, sharp, by simpa only [← nsmul_eq_mul, Prod.smul_fst] using raised c⟩
theorem twin_raise (j n) : Twin (.raise j n) := fun G ws x r => ⟨x, r, fun h => by
  obtain ⟨-, rfl⟩ := r
  obtain ⟨l, flat, idle, v, sharp, c⟩ := h
  refine ⟨l, flat, idle, Rows.tp ^ n * v, by simpa only [map_pow] using sharp.scale (Rows.tp ^ n), ?_⟩
  convert cong_left (Rows.tp ^ n) c using 1 <;> simp only [pow_add] <;> ring, .rfl⟩
theorem twin_widen (j n) : Twin (.widen j n) := fun G ws x r => by
  by_cases h : Exact (ws j)
  · obtain ⟨s, e, c⟩ := r
    refine ⟨{ ws j with e := (ws j).e + n, c := (x.c.1, 0) }, ⟨s, rfl, c.1, cong_of_eq (by simp [h.2.1])⟩, fun _ => ?_,
      by rw [e]; exact .rfl⟩
    obtain ⟨l, -, idle, v, sharp, near⟩ := h
    refine ⟨l, rfl, idle, v, sharp, cong_trans ?_ near⟩
    simpa only [s.1, pow_add, mul_assoc, Prod.smul_fst, smul_eq_mul] using cong_left (Rows.tp ^ (ws j).e) c.1
  · exact ⟨x, r, fun k => absurd k h, .rfl⟩
theorem twin_fold (j) : Twin (.fold j) := fun G ws x r => ⟨x, r, fun ⟨l, flat, idle, v, sharp, c⟩ => by
  obtain rfl : x = _ := r
  exact ⟨l, flat, idle, v, ⟨sharp.a, sharp.b, sharp.g, funext fun σ => by simp [Claim.fold, sharp.e, sharp.f2], rfl⟩, c⟩, .rfl⟩
theorem extra_absorb {ws : ℕ → Wire} (j a B) :
    Extra ws { ws j with claim := (ws j).claim.absorb a B } (.absorb j a) :=
  fun zero ⟨l, flat, idle, v, sharp, c⟩ =>
    ⟨l, flat, idle, v, ⟨sharp.a, sharp.b, sharp.g, funext fun σ => by simp [Claim.absorb, sharp.e, zero], sharp.f2⟩, c⟩
end Graupel.Proof.Passes
