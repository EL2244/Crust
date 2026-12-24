import Frm.LssDealer
namespace Frm.Lss
open Classical Lean.Grind
variable {Pt K ι : Type} [CommRing K]

theorem ksum_cons (i : ι) (l : List ι) (f : ι → K) : ksum (i :: l) f = f i + ksum l f := rfl
theorem ksum_congr {l : List ι} {f g : ι → K} (h : ∀ i ∈ l, f i = g i) : ksum l f = ksum l g := msum_congr (K := K) h
theorem ksum_snoc (l : List ι) (i : ι) (f : ι → K) : ksum (l ++ [i]) f = ksum l f + f i := by
  induction l with
  | nil => show f i + 0 = 0 + f i; grind
  | cons j l ih => rw [List.cons_append, ksum_cons, ksum_cons, ih]; grind
theorem ksum_succ (n : Nat) (f : Nat → K) : ksum (List.range (n + 1)) f = ksum (List.range n) f + f n := by
  rw [List.range_succ, ksum_snoc]
theorem ksum_lin (l : List ι) (f g : ι → K) (a b : K) : ksum l (fun i => a * f i + b * g i) = a * ksum l f + b * ksum l g := by
  induction l with
  | nil => show 0 = a * 0 + b * 0; grind
  | cons j l ih => simp only [ksum_cons, ih]; grind
theorem ksum_map {κ : Type} (l : List ι) (φ : ι → κ) (f : κ → K) : ksum (l.map φ) f = ksum l fun i => f (φ i) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.map_cons, ksum_cons, ih]
theorem ksum_single (n s : Nat) (v : K) : ksum (List.range n) (fun t => if t = s then v else 0) = if s < n then v else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ksum_succ, ih]; by_cases h : s < n <;> by_cases h' : n = s <;> by_cases h'' : s < n + 1 <;> simp [h, h', h''] <;> first | omega | grind

/-- The coefficients of X, X², … in the product of 1 − inv c · X over c in the list, with one pass over them for each factor. -/
def coefs (inv : Pt → K) : List Pt → List K
  | [] => []
  | c :: l => let a := coefs inv l; List.zipWith (fun x y => x - inv c * y) (a ++ [0]) (1 :: a)
def coef (inv : Pt → K) (l : List Pt) (j : Nat) : K := (coefs inv l).getD j 0
theorem coef_nil (inv : Pt → K) (j : Nat) : coef inv [] j = 0 := rfl
theorem getD_step (t : K) : ∀ (a : List K) (h : K) (j : Nat), (List.zipWith (fun x y => x - t * y) (a ++ [0]) (h :: a)).getD j 0 =
    a.getD j 0 - t * (h :: a).getD j 0
  | [], _, 0 => rfl
  | [], _, j + 1 => by show (0 : K) = 0 - t * 0; grind
  | _ :: _, _, 0 => rfl
  | x :: a, _, j + 1 => getD_step t a x j
theorem coef_cons (inv : Pt → K) (c : Pt) (l : List Pt) (j : Nat) :
    coef inv (c :: l) j = coef inv l j - inv c * (match j with | 0 => 1 | j + 1 => coef inv l j) :=
  (getD_step _ _ 1 j).trans (by cases j <;> rfl)
def vanish (inv : Pt → K) (l : List Pt) (x : K) : K := l.foldr (fun c a => (1 - inv c * x) * a) 1
theorem coef_step (inv : Pt → K) (c : Pt) (l : List Pt) (x : K) (d : Nat) :
    ksum (List.range (d + 1)) (fun j => x ^ (j + 1) * coef inv (c :: l) j) = ksum (List.range (d + 1)) (fun j => x ^ (j + 1) * coef inv l j)
      - inv c * x * (1 + ksum (List.range d) fun j => x ^ (j + 1) * coef inv l j) := by
  induction d with
  | zero => simp only [ksum_succ, coef_cons, List.range_zero, ksum, List.foldr_nil]; grind
  | succ d ih => rw [ksum_succ, ih, ksum_succ (d + 1), ksum_succ d]; simp only [coef_cons, Semiring.pow_succ]; grind
theorem coef_spec (inv : Pt → K) (l : List Pt) (x : K) : ∀ d, l.length ≤ d →
    coef inv l d = 0 ∧ 1 + ksum (List.range d) (fun j => x ^ (j + 1) * coef inv l j) = vanish inv l x := by
  induction l with
  | nil => intro d _; exact ⟨rfl, by rw [ksum_congr (g := fun _ => 0 * 0 + 0 * 0) fun _ _ => by simp only [coef_nil]; grind, ksum_lin]; simp only [vanish, List.foldr_nil]; grind⟩
  | cons c l ih =>
    intro d hd
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by simp at hd; omega⟩
    have a := ih d (by simp at hd; omega)
    have b := ih (d + 1) (by simp at hd; omega)
    refine ⟨by simp only [coef_cons, a.1, b.1]; grind, ?_⟩
    rw [coef_step, a.2]; have := b.2
    show _ = (1 - inv c * x) * vanish inv l x
    grind
theorem vanish_mem {inv pt : Pt → K} {l : List Pt} {c : Pt} (hc : c ∈ l) (hu : inv c * pt c = 1) : vanish inv l (pt c) = 0 := by
  induction l with
  | nil => cases hc
  | cons a l ih =>
    show (1 - inv a * pt c) * vanish inv l (pt c) = 0
    rcases List.mem_cons.1 hc with rfl | h
    · rw [hu]; grind
    · rw [ih h]; grind
theorem weights (pt : ι → K) (z : K) (l : List ι) (hn : l.Nodup) (hu : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∃ u, u * (pt i - pt j) = 1) :
    ∃ a : ι → K, ∀ n, n < l.length → ksum l (fun b => a b * pt b ^ n) = z ^ n := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ h => by cases h⟩
  | cons b0 l ih =>
    have hb := List.nodup_cons.1 hn
    obtain ⟨a, ha⟩ := ih hb.2 fun i hi j hj => hu i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
    have ex : ∀ b, ∃ u, b ∈ l → u * (pt b - pt b0) = 1 := fun b => by
      by_cases h : b ∈ l
      · obtain ⟨u, h'⟩ := hu b (List.mem_cons_of_mem _ h) b0 (List.mem_cons_self ..) fun e => hb.1 (e ▸ h)
        exact ⟨u, fun _ => h'⟩
      · exact ⟨0, fun x => absurd x h⟩
    let w := fun b => a b * (z - pt b0) * choose (ex b)
    have key : ∀ n, n < l.length + 1 → (1 - ksum l w) * pt b0 ^ n + ksum l (fun b => w b * pt b ^ n) = z ^ n := fun n hn' => by
      induction n with
      | zero =>
        have e : ksum l (fun b => w b * pt b ^ 0) = ksum l w := ksum_congr fun b _ => by rw [Semiring.pow_zero, Semiring.mul_one]
        rw [e, Semiring.pow_zero, Semiring.pow_zero]; generalize ksum l w = y; grind
      | succ n ihn =>
        have h1 := ihn (by omega)
        have h2 := ha n (by omega)
        have e : ksum l (fun b => w b * pt b ^ (n + 1)) =
            ksum l fun b => pt b0 * (w b * pt b ^ n) + (z - pt b0) * (a b * pt b ^ n) := ksum_congr fun b h => by
          have hb' := choose_spec (ex b) h
          show a b * (z - pt b0) * choose (ex b) * pt b ^ (n + 1) = pt b0 * (a b * (z - pt b0) * choose (ex b) * pt b ^ n) + _
          rw [Semiring.pow_succ]
          generalize choose (ex b) = u at hb'
          generalize pt b ^ n = p
          clear h1 h2 ha ih hu ihn
          grind
        rw [e, ksum_lin, h2, Semiring.pow_succ, Semiring.pow_succ]
        generalize ksum l (fun b => w b * pt b ^ n) = y at h1
        generalize ksum l w = y' at h1
        generalize pt b0 ^ n = p at h1
        generalize z ^ n = p' at h1
        clear e h2 ha ih hu ihn
        grind
    refine ⟨fun b => if b = b0 then 1 - ksum l w else w b, fun n hn' => Eq.trans ?_ (key n hn')⟩
    have e : ksum l (fun b => (if b = b0 then 1 - ksum l w else w b) * pt b ^ n) = ksum l fun b => w b * pt b ^ n :=
      ksum_congr fun b h => by rw [if_neg fun e : b = b0 => hb.1 (e ▸ h)]
    show (if b0 = b0 then 1 - ksum l w else w b0) * pt b0 ^ n + ksum l (fun b => (if b = b0 then 1 - ksum l w else w b) * pt b ^ n) = _
    rw [if_pos rfl, e]
/-- Committee c has degree deg c, and bad c lists its corrupt members. -/
def shamir (com : Pt → Nat) (deg : Nat → Nat) (pt inv : Pt → K) (bad : Nat → List Pt) : Par Pt Pt K :=
  ⟨com, fun i => [i], fun _ _ => 1, fun _ k j => pt k ^ (j + 1), deg, fun c => coef inv (bad c)⟩
section
variable {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K} {bad : Nat → List Pt} {cor : Pt → Bool}
theorem shamir_hides (hu : ∀ i, inv i * pt i = 1) (few : ∀ c, (bad c).length ≤ deg c) (hc : ∀ j, cor j = true → j ∈ bad (com j)) :
    (shamir com deg pt inv bad).Hides cor := fun j hj k hk => by
  obtain rfl := List.mem_singleton.1 hk
  exact (coef_spec inv _ _ _ (few _)).2.trans (vanish_mem (hc k hj) (hu k))
theorem shamir_recovers (c : Nat) {l : List Pt} (hn : l.Nodup) (hu : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∃ u, u * (pt i - pt j) = 1)
    (hl : deg c + 1 ≤ l.length) : ∃ a, (shamir com deg pt inv bad).Recovers c (l.map fun i => (i, i)) a := by
  obtain ⟨a, ha⟩ := weights pt 0 l hn hu
  refine ⟨fun b => a b.1, ?_, fun j hj => ?_⟩
  · rw [ksum_map]; have := ha 0 (by omega); simp only [Semiring.pow_zero] at this; exact this
  · rw [ksum_map]; have := ha (j + 1) (by simp only [shamir] at hj; omega)
    rw [Semiring.pow_succ (0 : K), show (0 : K) ^ j * 0 = 0 by grind] at this; exact this
/-- It suffices that each set has deg c + 1 honest members, without repeats, in one committee c. -/
theorem shamir_quorum (hu : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {Q : List Pt → Prop}
    (h : ∀ W, Q W → W.Nodup ∧ ∃ c, (∀ j ∈ W, com j = c) ∧ deg c + 1 ≤ (W.filter fun j => !cor j).length) :
    (shamir com deg pt inv bad).Quorum cor Q := fun W hW => by
  obtain ⟨hn, c, h1, h2⟩ := h W hW
  obtain ⟨a, ha⟩ := shamir_recovers (com := com) (inv := inv) (bad := bad) c (hn.filter _) (fun i hi j hj e =>
    hu i j e ((h1 i (List.mem_filter.1 hi).1).trans (h1 j (List.mem_filter.1 hj).1).symm)) h2
  refine ⟨c, h1, _, a, fun b hb => ?_, ha⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  exact ⟨(List.mem_filter.1 hi).1, by simpa using (List.mem_filter.1 hi).2, List.mem_singleton.2 rfl⟩
end

/-- The secret is the sum of n c summands. Summand t goes to all members of committee c outside sets c t, and the set number
bad c holds the corrupt members. -/
noncomputable def replicated (K : Type) [CommRing K] (com : Pt → Nat) (n : Nat → Nat) (sets : Nat → Nat → List Pt) (bad : Nat → Nat) :
    Par Pt Nat K :=
  ⟨com, fun i => (List.range (n (com i))).filter (i ∉ sets (com i) ·), fun _ k => if k = 0 then 1 else 0,
    fun _ k j => if k = 0 then -1 else if k = j + 1 then 1 else 0, fun c => n c - 1, fun c j => if j + 1 = bad c then 1 else 0⟩
section
variable {com : Pt → Nat} {n : Nat → Nat} {sets : Nat → Nat → List Pt} {bad : Nat → Nat} {cor : Pt → Bool}
theorem replicated_hides (hb : ∀ c, bad c < n c) (hc : ∀ j, cor j = true → j ∈ sets (com j) (bad (com j))) :
    (replicated K com n sets bad).Hides cor := fun j hj k hk => by
  have hk' := List.mem_filter.1 hk
  have ne : k ≠ bad (com j) := fun e => by have := hk'.2; rw [e] at this; simp [hc j hj] at this
  have hb' := hb (com j)
  show (if k = 0 then 1 else 0) + ksum (List.range (n (com j) - 1)) (fun t => (if k = 0 then -1 else if k = t + 1 then 1 else 0) *
    if t + 1 = bad (com j) then 1 else 0) = (0 : K)
  by_cases k0 : k = 0
  · rw [ksum_congr (g := fun t => if t = bad (com j) - 1 then -1 else 0) fun t _ => by
      by_cases e : t + 1 = bad (com j)
      · rw [if_pos k0, if_pos e, if_pos (by omega)]; grind
      · rw [if_pos k0, if_neg e, if_neg (by omega)]; grind, ksum_single, if_pos k0, if_pos (by omega)]; grind
  · rw [ksum_congr (g := fun _ => 0 * 0 + 0 * 0) fun t _ => by
      by_cases e : t + 1 = bad (com j)
      · rw [if_neg k0, if_neg (by omega)]; grind
      · rw [if_neg e]; grind, ksum_lin, if_neg k0]; grind
theorem replicated_recovers (c : Nat) (h0 : 0 < n c) (h : Nat → Pt) :
    (replicated K com n sets bad).Recovers c ((List.range (n c)).map fun t => (h t, t)) fun _ => 1 := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [ksum_map, ksum_congr (g := fun t => if t = 0 then 1 else 0) fun t _ => by simp only [replicated]; grind, ksum_single, if_pos h0]
  · rw [ksum_map, ksum_congr (g := fun t => (-1) * (if t = 0 then 1 else 0) + 1 * (if t = j + 1 then 1 else 0)) fun t _ => by
      simp only [replicated]; by_cases a : t = 0 <;> by_cases b : t = j + 1 <;> simp [a, b] <;> first | omega | grind,
      ksum_lin, ksum_single, ksum_single, if_pos h0, if_pos (by simp only [replicated] at hj; omega)]; grind
/-- It suffices that W lies in one committee c and each summand has an honest holder in W. -/
theorem replicated_quorum (h0 : ∀ c, 0 < n c) {Q : List Pt → Prop}
    (h : ∀ W, Q W → ∃ c, (∀ j ∈ W, com j = c) ∧ ∀ t, t < n c → ∃ j ∈ W, cor j = false ∧ j ∉ sets c t) :
    (replicated K com n sets bad).Quorum cor Q := fun W hW => by
  obtain ⟨c, h1, h2⟩ := h W hW
  have pick : ∀ t, ∃ j, t < n c → j ∈ W ∧ cor j = false ∧ j ∉ sets c t := fun t => by
    obtain ⟨j0, _⟩ := h2 0 (h0 c)
    by_cases ht : t < n c
    · obtain ⟨j, a, b⟩ := h2 t ht; exact ⟨j, fun _ => ⟨a, b⟩⟩
    · exact ⟨j0, fun x => absurd x ht⟩
  refine ⟨c, h1, _, _, fun b hb => ?_, replicated_recovers c (h0 c) fun t => choose (pick t)⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
  obtain ⟨a1, a2, a3⟩ := choose_spec (pick t) (List.mem_range.1 ht)
  exact ⟨a1, a2, List.mem_filter.2 ⟨by rw [h1 _ a1]; exact ht, by rw [h1 _ a1]; simpa using a3⟩⟩
end

end Frm.Lss
