import Graupel.Seeded.Proof.Transcript
/-! # A scheme at the real moduli and lengths, and honest runs in each form of opening -/
noncomputable section
namespace Graupel.Seeded.Witness
open Common Classical Finset Matrix Polynomial Scheme
variable {N M e f n : ℕ}

theorem large_prime {p : ℕ} (hp : p.Prime) (h : N < p) : Large N p := fun _ hr h' =>
  (Nat.prime_dvd_prime_iff_eq hr hp).1 h' ▸ h
theorem large_mul {a b : ℕ} (ha : Large N a) (hb : Large N b) : Large N (a * b) := fun r hr h =>
  ((Nat.Prime.dvd_mul hr).1 h).elim (ha r hr) (hb r hr)
theorem large_pow {a : ℕ} (ha : Large N a) (k : ℕ) : Large N (a ^ k) := fun r hr h => ha r hr (hr.dvd_of_dvd_pow h)

/-- The moduli of the five openings: coin, commitment, statistic, verdict and response. -/
def moduli (P' : ℕ) : Fin 5 → ℕ := ![q, 16381, P' * 769 ^ 4, P' * 769, q]

/-- For up to 128 parties and a prime guard above the number of parties, all primes of the five moduli are large enough. -/
theorem moduli_large {P' : ℕ} (hN : N ≤ 128) (hP : P'.Prime) (h : N < P') (s : Fin 5) : Large N (moduli P' s) := by
  have hq : Large N q := large_prime (by norm_num [q]) (by simp only [q]; omega)
  have h7 : Large N 769 := large_prime (by norm_num) (by omega)
  fin_cases s
  · exact hq
  · exact large_prime (p := 16381) (by norm_num) (by omega)
  · exact large_mul (large_prime hP h) (large_pow h7 4)
  · exact large_mul (large_prime hP h) h7
  · exact hq

/-- From three pieces on, the guard exceeds 128. -/
theorem guard_large {K P' : ℕ} (hK : 3 ≤ K) (h : 62 * K + 2 < P') : 128 < P' := by omega

/-- Control: with two pieces the least prime above `62 K + 2` is 127, which is too small for 127 or 128 parties. -/
theorem guard_two : Nat.Prime 127 ∧ 62 * 2 + 2 + 1 = 127 ∧ ¬ Large 127 (moduli 127 3) := by
  refine ⟨by norm_num, rfl, fun h => ?_⟩
  exact absurd (h 127 (by norm_num) (Dvd.intro 769 rfl)) (by norm_num)

/-- A Reed-Solomon code with `k` parts. Part `r` holds the coordinates that are `r` modulo `k`, and slice `j` evaluates at party `j`. -/
def reedSolomon (k d : ℕ) (j : Fin N) : Matrix (Fin d) (Fin d) (ZMod M) :=
  of fun a b => if (b : ℕ) / k = a then place j ^ ((b : ℕ) % k) else 0

/-- Any `k` slices fix the vector. -/
theorem reedSolomon_fixes (hM : Large N M) {k d : ℕ} (hk : 0 < k) (v : Fin d → ZMod M) (D : Finset (Fin N)) (hD : k ≤ #D)
    (h : ∀ i ∈ D, reedSolomon k d i *ᵥ v = 0) : v = 0 := by
  funext b
  let a : Fin d := ⟨b / k, (Nat.div_le_self _ _).trans_lt b.2⟩
  let p : (ZMod M)[X] := ∑ b' : Fin d, if (b' : ℕ) / k = a then monomial ((b' : ℕ) % k) (v b') else 0
  have hp : p = 0 := by
    refine hM.eq_of_places (e := k - 1) ?_ (by simp) D (by omega) fun i hi => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun b' _ => ?_
      split_ifs
      · have := Nat.mod_lt b' hk
        exact (natDegree_monomial_le _).trans (by omega)
      · simp
    · have := congrFun (h i hi) a
      simp only [reedSolomon, mulVec, dotProduct, of_apply, Pi.zero_apply] at this
      rw [eval_zero, ← this, eval_finsetSum]
      refine sum_congr rfl fun b' _ => ?_
      split_ifs <;> simp [mul_comm]
  have := congrArg (coeff · ((b : ℕ) % k)) hp
  simp only [p, finsetSum_coeff, coeff_zero] at this
  rw [sum_eq_single b] at this
  · simpa [a] using this
  · intro b' _ hb
    split_ifs with h1
    · rw [coeff_monomial, if_neg]
      intro h2
      refine hb (Fin.ext ?_)
      rw [← Nat.div_add_mod b' k, ← Nat.div_add_mod b k, h1, h2]
    · simp
  · simp

/-- The verdict `1 - b` decodes to 0. -/
def Accepted (P' : ℕ) {M : ℕ} (verdict : ZMod M) : Prop := (verdict.val + P' / 2) / P' % 769 = 0

/-- One attempt at the real moduli and lengths. The family holds all sets of `e` parties. A party acts at a step once it took
the values of all earlier steps, and it acts on the response only if the verdict accepts. -/
def attempt (N e f P' : ℕ) (hN : N ≤ 128) (hf : 2 * f < N) (hP : P'.Prime) (h : N < P') : Scheme N e f where
  sets := insert ∅ (powersetCard e univ)
  small B hB := by
    rcases mem_insert.1 hB with rfl | hB
    · simp
    · exact (mem_powersetCard.1 hB).2.le
  Step := Fin 5
  modulus s := ⟨moduli P' s, by have := hP.pos; fin_cases s <;> simp [moduli, q, this]⟩
  length := ![17, 1536, 1, 1, 1280]
  large := moduli_large hN hP h
  ready s D t := (∀ k < s, k ∈ D) ∧ (s = 4 → Accepted P' (t 3 (0 : Fin 1)))
  reads s D t t' h ht := ⟨h.1, fun hs => by rw [ht 3 (h.1 3 (by rw [hs]; decide))]; exact h.2 hs⟩
  slice _ := reedSolomon (N - 2 * f) _
  code s v D hD := reedSolomon_fixes (moduli_large hN hP h s) (by omega) v D (by omega)

/-- Messages that read only earlier steps meet `Reads`, and they have true values. -/
theorem attempt_reads {P' hN hf hP h} (m : (attempt N e f P' hN hf hP h).Messages)
    (hm : ∀ (s : Fin 5) B t t', (∀ k : Fin 5, k < s → t' k = t k) → m s B t' = m s B t) : Reads m ∧ ∃ t, IsTrue m t :=
  ⟨fun s _ t t' hr ht B => hm s B t t' fun k hk => ht k (hr.1 k hk),
    (trueValues _ _ _ _ m (fun s : Fin 5 => s) fun s B t t' ht => hm s B t t' fun k hk => ht k hk).exists⟩

/-- The family of all sets of `e` parties covers every set of at most `f` parties. -/
theorem attempt_covers {P' hN hf hP h} (h1 : f ≤ e) (h2 : e ≤ N) (C : Finset (Fin N)) (hC : #C ≤ f) :
    ∃ B ∈ (attempt N e f P' hN hf hP h).sets, #B = e ∧ C ⊆ B := by
  obtain ⟨B, h3, h4⟩ := exists_superset_card_eq (hC.trans h1) (by simpa using h2)
  exact ⟨B, mem_insert_of_mem (mem_powersetCard.2 ⟨subset_univ _, h4⟩), h4, h3⟩

/-- The gate has force: in a run with true events and a true verdict that rejects, no point of the response leaves, nor a point
of a check on it, nor a slice. -/
theorem no_response {P' hN hf hP h} {m : (attempt N e f P' hN hf hP h).Messages} {G t run} (hr : Run m G named run)
    (ht : ∀ x ∈ run, x.True m t) (hv : ¬ Accepted P' (t (3 : Fin 5) (0 : Fin 1))) (i n F y) :
    Event.act i (.send (4 : Fin 5) (n := n) F y) ∉ run := fun hx =>
  let ⟨_, hD⟩ := gateIsTrue _ _ _ _ m G t run hr ht i _ n F y hx
  hv (hD.2 rfl)

/-! ## Honest runs -/
section Runs
variable {S : Scheme N e f} (m : S.Messages) (t : S.Values) {G : (z : S.Claim) → Option (S.Forms z)} {past : List S.Event}
  {covers : Fin N → Fin N → S.Act → Fin N × Fin N × S.Act}
/-- The parties of the list send the images of their true points. -/
def sends (H : List (Fin N)) (s : S.Step) (F : S.Map s n) : List S.Event := H.map fun i => .act i (.send s F (F *ᵥ point m s i t))
/-- All parties take the image of the true value. -/
def takes (s : S.Step) (F : S.Map s n) : List S.Event := (List.finRange N).map fun j => .act j (.take s F (F *ᵥ t s))
variable {m t}

theorem extend (L : List S.Event) (hp : Run m G covers past)
    (h : ∀ x ∈ L, ∀ more, Run m G covers more → (∀ y ∈ past, y ∈ more) → Run m G covers (x :: more)) :
    Run m G covers (L ++ past) := by
  induction L with
  | nil => exact hp
  | cons x L ih =>
    exact h x List.mem_cons_self _ (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) fun y hy => List.mem_append_right _ hy

theorem mem_takes (j : Fin N) (s : S.Step) (F : S.Map s n) : Event.act j (.take s F (F *ᵥ t s)) ∈ takes t s F :=
  List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩
theorem mem_takes_one (j : Fin N) (s : S.Step) : Event.act j (.take s 1 (t s)) ∈ takes t s (n := S.length s) 1 := by
  simpa using mem_takes (t := t) (n := S.length s) j s 1

theorem run_sends (hp : Run m G covers past) {s D} (hr : S.ready s D t)
    (hD : ∀ i, ∀ k ∈ D, Event.act i (.take k 1 (t k)) ∈ past) (H : List (Fin N)) (F : S.Map s n) :
    Run m G covers (sends m t H s F ++ past) := extend _ hp fun x hx more hm hsub => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact hm.send ⟨D, t, hr, fun k hk => hsub _ (hD i k hk), rfl⟩

theorem run_decode (ht : IsTrue m t) (hp : Run m G covers past) {s D} (hr : S.ready s D t)
    (hD : ∀ i, ∀ k ∈ D, Event.act i (.take k 1 (t k)) ∈ past) {H : List (Fin N)} (hH : #H.toFinset = e + f + 1)
    {F : S.Map s n} (hs : ∀ x ∈ sends m t H s F, x ∈ past) (j : Fin N) :
    Run m G covers (.act j (.take s F (F *ᵥ t s)) :: past) := by
  have := hp.decode (j := j) (F := F) (curve m s F t) H.toFinset (curve_natDegree m s F t) hH fun i hi => by
    split_ifs
    · exact ⟨D, t, hr, hD j, curve_place m s F t j⟩
    · exact .inr ⟨i, j, _, rfl, rfl, hs _ (List.mem_map.2 ⟨i, List.mem_toFinset.1 hi, by rw [curve_place]⟩)⟩
  rwa [curve_zero, ← ht s] at this

/-- One opening: `T` parties send, and all parties take. -/
theorem run_open (ht : IsTrue m t) (hp : Run m G covers past) {s D} (hr : S.ready s D t)
    (hD : ∀ i, ∀ k ∈ D, Event.act i (.take k 1 (t k)) ∈ past) {H : List (Fin N)} (hH : #H.toFinset = e + f + 1)
    (F : S.Map s n) : Run m G covers (takes t s F ++ (sends m t H s F ++ past)) :=
  extend _ (run_sends hp hr hD H F) fun x hx more hm hsub => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact run_decode ht hm hr (fun i k hk => hsub _ (List.mem_append_right _ (hD i k hk))) hH
      (fun x hx => hsub _ (List.mem_append_left _ hx)) j

/-- The checked form: only the forms open, and all parties take a claim on which the forms agree. -/
theorem run_check (ht : IsTrue m t) (hp : Run m G covers past) (z : S.Claim) {D} (hr : S.ready z.s D t)
    (hD : ∀ i, ∀ k ∈ D, Event.act i (.take k 1 (t k)) ∈ past) {H : List (Fin N)} (hH : #H.toFinset = e + f + 1)
    {F} (hF : G z = some F) (hz : F *ᵥ z.value = F *ᵥ t z.s) :
    Run m G covers (((List.finRange N).map fun j => .act j (.take z.s 1 z.value)) ++
      (takes t z.s F ++ (sends m t H z.s F ++ past))) :=
  extend _ (run_open ht hp hr hD hH F) fun x hx more hm hsub => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact hm.check z hF (hsub _ (List.mem_append_left _ (hz ▸ mem_takes j z.s F)))

/-- No coordinator: slices of points go out, party `j` takes slice `j`, and all parties take the vector. -/
theorem run_gather (ht : IsTrue m t) (hp : Run m G covers past) {s D} (hr : S.ready s D t)
    (hD : ∀ i, ∀ k ∈ D, Event.act i (.take k 1 (t k)) ∈ past) {H : List (Fin N)} (hH : #H.toFinset = e + f + 1)
    {R : List (Fin N)} (hR : #R.toFinset + f = N) :
    Run m G covers (takes t s (n := S.length s) 1 ++ ((R.map fun j => .act j (.take s (S.slice s j) (S.slice s j *ᵥ t s))) ++
      ((R.flatMap fun j => sends m t H s (S.slice s j)) ++ past))) := by
  refine extend _ (extend _ (extend _ hp fun x hx more hm hsub => ?_) fun x hx more hm hsub => ?_) fun x hx more hm hsub => ?_
  · obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hm.send ⟨D, t, hr, fun k hk => hsub _ (hD i k hk), rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact run_decode ht hm hr (fun i k hk => hsub _ (List.mem_append_right _ (hD i k hk))) hH
      (fun x hx => hsub _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, hj, hx⟩))) j
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    rw [one_mulVec]
    exact hm.gather (t s) R.toFinset hR fun i hi =>
      .inr ⟨i, j, _, rfl, rfl, hsub _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_toFinset.1 hi, rfl⟩))⟩

variable (m t G) in
/-- Some run corrupts the parties in `C`, and all parties take the true values of the steps in `K`. -/
def Reached (C : Finset (Fin N)) (K : Set S.Step) : Prop :=
  ∃ run, Run m G named run ∧ corrupted run = C ∧ ∀ i, ∀ k ∈ K, Event.act i (.take k 1 (t k)) ∈ run
variable {C : Finset (Fin N)} {K K' : Set S.Step} {H R : List (Fin N)}

theorem Reached.start (C : List (Fin N)) : Reached m t G C.toFinset ∅ := by
  refine ⟨C.map .corrupt, ?_, by ext i; simp [mem_corrupted], fun _ _ h => h.elim⟩
  induction C with
  | nil => exact .start
  | cons i C ih => exact ih.corrupt i
theorem Reached.mono (h : Reached m t G C K) (hK : K' ⊆ K) : Reached m t G C K' :=
  let ⟨run, h1, h2, h3⟩ := h; ⟨run, h1, h2, fun i k hk => h3 i k (hK hk)⟩
theorem Reached.plain (h : Reached m t G C K) (ht : IsTrue m t) (hH : #H.toFinset = e + f + 1) {s} (hr : S.ready s K t) :
    Reached m t G C (insert s K) := by
  obtain ⟨run, h1, rfl, h3⟩ := h
  refine ⟨_, run_open ht h1 hr h3 hH (n := S.length s) 1, by ext i; simp [mem_corrupted, takes, sends], fun i k hk => ?_⟩
  rcases hk with rfl | hk
  · simp [mem_takes_one]
  · simp [h3 i k hk]
theorem Reached.checked (h : Reached m t G C K) (ht : IsTrue m t) (hH : #H.toFinset = e + f + 1) {s hs F}
    (hr : S.ready s K t) (hF : G ⟨s, t s, hs⟩ = some F) : Reached m t G C (insert s K) := by
  obtain ⟨run, h1, rfl, h3⟩ := h
  refine ⟨_, run_check ht h1 ⟨s, t s, hs⟩ hr h3 hH hF rfl, by ext i; simp [mem_corrupted, takes, sends], fun i k hk => ?_⟩
  rcases hk with rfl | hk
  · simp
  · simp [h3 i k hk]
theorem Reached.sliced (h : Reached m t G C K) (ht : IsTrue m t) (hH : #H.toFinset = e + f + 1) (hR : #R.toFinset + f = N)
    {s} (hr : S.ready s K t) : Reached m t G C (insert s K) := by
  obtain ⟨run, h1, rfl, h3⟩ := h
  refine ⟨_, run_gather ht h1 hr h3 hH hR, by ext i; simp [mem_corrupted, takes, sends], fun i k hk => ?_⟩
  rcases hk with rfl | hk
  · simp [mem_takes_one]
  · simp [h3 i k hk]
end Runs
end Graupel.Seeded.Witness
