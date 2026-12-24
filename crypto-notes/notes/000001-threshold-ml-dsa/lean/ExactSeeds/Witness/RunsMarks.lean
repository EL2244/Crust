import ExactSeeds.Witness.RunsForms
/-! # Controls on false marks

The schedule of a party reads the replies alone. So marks that are falsely given as 0 lead to Low and to Release, and only the
check stops them. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common ExactSeeds.Proof Protocol
open LowerBounds.Exact (fixedHash)

variable {Γ : Profile} {r : RunReq Γ.N}
/-- A view up to the last Mark, in which all marks are 0. -/
def unmarkedView (w1 : ℕ → Tops) (v v' : ℕ → PerSlot Fp) : List Reply := [.tops w1, .shifts v, .marks 0, .shifts v', .marks 0]
/-- In the long schedule, replies with marks 0 and a pass lead to Low on the first attempt. If the count is decided, a second pass
leads to Release. No true value enters these steps. -/
theorem step_unmarked (long : Γ.short r = false) (ha : r.attempts ≠ []) (hg : r.gates ≠ []) (e' : ℕ → Vec 6 ℤ) (w1 v v') :
    (step Γ r e' (unmarkedView w1 v v' ++ [.tick]) = .verdict .first 0 0) ∧
    (step Γ r e' (unmarkedView w1 v v' ++ [.tick, .pass]) = .low 0 0) ∧
    ∀ V, ¬ Shut Γ.setting.B (w1 0) (e' 0) (lift V) → Decided Γ.setting.B (w1 0) (e' 0) (lift V) →
      step Γ r e' (unmarkedView w1 v v' ++ [.tick, .pass, .low V, .pass]) = .release 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 ha)
  have u : unmarked r [0, 0] = 0 :: (List.range n).map Nat.succ := by
    rw [unmarked, hn, ← List.range_succ_eq_map, List.filter_eq_self]; simp
  have g : ¬ r.gates.length ≤ 0 := fun h => hg (List.length_eq_zero_iff.1 (Nat.le_zero.1 h))
  have t (x : List Reply) : step Γ r e' (unmarkedView w1 v v' ++ x) =
      tail Γ r.gates.length false w1 e' (0 :: (List.range n).map Nat.succ) 0 x := by rw [← u, ← long]; rfl
  refine ⟨(t _).trans (if_neg g), (t _).trans (if_neg g), fun V a b => (t _).trans ((if_neg g).trans ?_)⟩
  exact (if_neg a).trans ((if_pos b).trans (if_pos rfl))

/-- With `w = 0` and a gate of at most 60,000, the true value of Low decides the count with no hint, for every short key. -/
theorem zero_decides {B : ℤ} (hB : B ≤ 60000) (w1 : Tops) {e e' m : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) (he' : ∀ k, |e' k| ≤ 200704)
    (hm : ∀ k, 0 ≤ m k ∧ m k ≤ B) :
    let V := lift fun k => lowAt 0 (top 0) (e k) (m k)
    ¬ Shut B w1 e' V ∧ Decided B w1 e' V := by
  intro V
  have hV (k) : V k = 261888 + e k + m k := by
    have := abs_le.1 (he k); have := hm k
    exact val_of_int ((lowAt_top ..).trans (by rw [kappa_at_zero])) (by omega) (by omega)
  have no (k) : ¬ Hints (w1 k) (e' k) (lowEnd B (V k)) ∧ ¬ Hints (w1 k) (e' k) (highEnd (V k)) := by
    have := abs_le.1 (he k); have := abs_le.1 (he' k); have := hm k
    simp only [Hints, lowEnd, highEnd, G, hV]
    split_ifs <;> omega
  have s : sure B w1 e' V = ∅ := eq_empty_of_forall_notMem fun k hk => (no k).1 (mem_sure.1 hk).1
  have d : doubt B w1 e' V = ∅ := eq_empty_of_forall_notMem fun k hk =>
    (mem_doubt.1 hk).elim (fun h => (no k).1 h.1) fun h => (no k).2 h.1
  refine ⟨?_, by simp [Decided, s, d]⟩
  rw [Shut, s, card_empty]
  rintro (⟨k, hk⟩ | h)
  · have := abs_le.1 (he k); have := hm k
    exact hk (by simp only [hV, G]; omega)
  · omega

/-- The true reply at Low is not shut, and decides the count. -/
def Passes (Γ : Profile) (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (y : Vec 5 ℤ) (m : Vec 6 ℤ) : Prop :=
  let w := A.app (modq y)
  let c := sampleInBall (H (take 48 (H (mu ++ w1Encode (tops w)))))
  let V : Vec 6 Fq := fun k => lowAt (w k) (tops w k) (scale c s.2 k) (m k)
  ¬ Shut Γ.setting.B (tops w) (scale c (low (image A s))) (lift V) ∧ Decided Γ.setting.B (tops w) (scale c (low (image A s))) (lift V)
/-- Control: a false mark with no check releases a response that the standard refuses. Take any matrix and a nonce with one coefficient at the cut, at
which the true reply at Low decides the count. Its true marks are not all 0, and the standard's pass refuses it. On true replies but for marks given as 0, with
passes in place of the checks, the schedule reaches Release, and the response fails the test of its size. -/
theorem false_mark_releases (long : Γ.short r = false) (ha : r.attempts ≠ []) (hg : r.gates ≠ [])
    (H : Bytes → Out) (mu : Bytes) (A : Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) {y : Vec 5 ℤ}
    (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) {i} (cut : y i = 524288) {m : Vec 6 ℤ} (d : Passes Γ H mu A s y m) (v v' : ℕ → PerSlot Fp) :
    let w := A.app (modq y)
    let c := sampleInBall (H (take 48 (H (mu ++ w1Encode (tops w)))))
    let V : Vec 6 Fq := fun k => lowAt (w k) (tops w k) (scale c s.2 k) (m k)
    ¬ Γ.σ.ClearY (leakY y (scale c s.1)) ∧ pass (fixedHash H) A s mu y = pure none ∧
      step Γ r (fun _ => scale c (low (image A s))) (unmarkedView (fun _ => tops w) v v' ++ [.tick, .pass, .low V, .pass]) =
        .release 0 ∧ ¬ size (centred (modq y + scale c (modq s.1))) < 524288 - 196 := by
  intro w c V
  have b := abs_le.1 (abs_shift (H (take 48 (H (mu ++ w1Encode (tops w))))) h1 i)
  have ref : ¬ ∀ i, ¬ Refused (leakY y (scale c s.1) i) := fun h => by
    have := (passY_iff (hy i).1 (hy i).2 (abs_shift _ h1 i)).1 (h i)
    omega
  refine ⟨fun h => ref ((forall_parts _ fun x => ¬ Refused x).2 ⟨h.1.2, h.2.2⟩), ?_,
    (step_unmarked long ha hg _ _ v v').2.2 V d.1 d.2, ?_⟩
  · rw [pass_fixed H A mu h1 h2 hy rfl rfl rfl, if_neg fun h => ref h.2.1]
  · rw [← modq_scale, ← nonceTest_vec hy (abs_shift _ h1)]; exact ref
/-- The premises on the nonce can be met: at the zero matrix a nonce at the cut passes Low, for each hash, short key and gate in range. The script
code/calc/variants/exact_seeds_false_mark.py counts such nonces at matrices from ExpandA. -/
theorem false_mark_met (hf : Γ.f ≤ 57) (H : Bytes → Out) (mu : Bytes) {s : Pair} (h2 : size s.2 ≤ 4) {m : Vec 6 ℤ}
    (hm : ∀ k, 0 ≤ m k ∧ m k ≤ Γ.setting.B) : ∃ (y : Vec 5 ℤ) (i : Fin (5 * 256)), (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) ∧
    y i = 524288 ∧ Passes Γ H mu 0 s y m := by
  have hA (y) : Mat.app 0 y = 0 := funext fun k => by simp [Mat.app, ringMul]
  have hB : (Γ.setting.B : ℤ) ≤ 60000 := by simp only [Online.Setting.B, Profile.setting]; push_cast; omega
  refine ⟨fun _ => 524288, 0, fun _ => by simp only; omega, rfl, ?_⟩
  simpa only [Passes, hA, tops, Pi.zero_apply] using zero_decides hB (tops 0) (abs_shift (H (take 48 (H (mu ++ w1Encode (tops 0))))) h2)
    (abs_hint_shift (H (take 48 (H (mu ++ w1Encode (tops 0))))) (image 0 s)) hm

variable {τ : Type} {C : Finset (Fin Γ.N)} {st : State Γ.N τ}
/-- The check catches a false mark on the nonce: if Mark has shown other values only, the check that covers it cannot pass. -/
theorem false_mark_caught {w1 v φ v' φ' rest a top}
    (h : ∀ y, (r, [.tops w1, .shifts v, .marks φ, .shifts v'], a, .marks y) ∈ st.seen → y ≠ φ' a) :
    let view := .tops w1 :: .shifts v :: .marks φ :: .shifts v' :: .marks φ' :: rest
    ¬ MayPass Γ C st r view .first a top ∧ (Γ.short r = true → ¬ MayPass Γ C st r view .second a top) :=
  ⟨fun p => h _ p.2.2.2.2 rfl, fun s p => h _ (p.2.2 s).2.2 rfl⟩
/-- The check before Low catches a false mark on the low part, in both schedules. -/
theorem false_low_mark_caught {w1 v φ v' φ' rest a top}
    (h : ∀ y, (r, [.tops w1, .shifts v], a, .marks y) ∈ st.seen → y ≠ φ a) :
    let view := .tops w1 :: .shifts v :: .marks φ :: .shifts v' :: .marks φ' :: rest
    ¬ MayPass Γ C st r view .first a top ∧ ¬ MayPass Γ C st r view .early a top :=
  ⟨fun p => h _ p.2.1.2.2.2 rfl, fun p => h _ p.2.1.2.2.2 rfl⟩
/-- In the protocol the pass after false marks of 0 on the nonce is refused, and the state does not change. -/
theorem false_mark_refused {ρ : Rule} (long : Γ.short r = false) (ha : r.attempts ≠ []) (hg : r.gates ≠ []) (H : Bytes → Out) (cap : ℕ)
    (pk : Online.Key) (val : Values Empty (fun _ => Unit) Γ.N ρ τ) {i : Fin Γ.N} {n : ℕ} {w1 v v'}
    (run : (st.party i).runs[n]? = some ⟨r, true, unmarkedView w1 v v' ++ [.tick], true⟩)
    (h : ∀ y, (r, [.tops w1, .shifts v, .marks 0, .shifts v'], 0, .marks y) ∈ st.seen → y ≠ 0) :
    host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) pk val (.inr (.reply i n .pass)) st =
      pure (.refused, st) := by
  obtain ⟨c, hc⟩ : ∃ c, challenges Γ (fixedHash H) pk r (unmarkedView w1 v v' ++ [.tick] ++ [.pass]) = pure c :=
    ⟨_, by simp only [unmarkedView, List.cons_append, challenges, challengeOf_fixed, each_pure]; rfl⟩
  simp only [host, run, hc, pure_bind, (step_unmarked long ha hg _ w1 v v').1]
  by_cases a : i ∈ C
  · exact if_pos a
  · exact (if_neg a).trans (if_neg fun b => (false_mark_caught (φ' := 0) (rest := [.tick]) h).1 (b trivial))
end ExactSeeds.Witness
