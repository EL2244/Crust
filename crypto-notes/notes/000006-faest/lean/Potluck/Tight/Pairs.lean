import Faest.Proof.Padm
import Potluck.Tight.Defs
/-! The pair of challenges. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Pairs

/-- The expected number of draws in a search that succeeds with probability `γ` and stops after `n`. -/
def geo (γ : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => 1 + (1 - γ) * geo γ n

theorem geo_mul (γ n) : γ * geo γ n = 1 - (1 - γ) ^ n := by
  induction n with
  | zero => simp only [geo, Rat.pow_zero]; grind
  | succ n ih => rw [geo, Rat.pow_succ]; generalize (1 - γ) ^ n = x at *; grind

theorem geo_nonneg {γ : Rat} (h : γ ≤ 1) (n) : 0 ≤ geo γ n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg (by decide) (Rat.mul_nonneg (by grind) ih)

noncomputable def rate (p : C.Key → Bool) : Rat := avg fun y => ind (p y = true)

theorem rate_le (p : C.Key → Bool) : rate p ≤ 1 := avg_le fun _ => ind_le_one _

theorem rest_nonneg (p : C.Key → Bool) (n : Nat) : 0 ≤ (1 - rate p) ^ n := Rat.pow_nonneg (by have := rate_le p; grind)

/-- The value of a search for `p` that pays `g` on success and `c` on failure. -/
noncomputable def search (p : C.Key → Bool) (n : Nat) (g : C.Key → Rat) (c : Rat) : Rat :=
  geo (rate p) n * avg (fun y => ind (p y = true) * g y) + (1 - rate p) ^ n * c

theorem search_zero (p : C.Key → Bool) (g c) : search p 0 g c = c := by
  simp only [search, geo, Rat.pow_zero, Rat.zero_mul, Rat.zero_add, Rat.one_mul]

theorem search_succ (p : C.Key → Bool) (n g c) : search p (n + 1) g c = avg fun y => if p y then g y else search p n g c := by
  have e : ∀ z : Rat, (avg fun y => if p y then g y else z) = avg (fun y => ind (p y = true) * g y) + (z + -z * rate p) := fun z => by
    rw [avg_congr (g := fun y => ind (p y = true) * g y + (z + -z * ind (p y = true))) fun y => by rw [← ind_bool]; grind,
      avg_add, avg_add, avg_mul_left, avg_const]; rfl
  rw [e]; clear e
  simp only [search, geo, Rat.pow_succ]
  generalize (1 - rate p) ^ n = x; grind

theorem ev_sample' (H : Fn C.P.M) (g : C.Key → Rat) (c : Rat) (n) (z : C.Ans) (h : n = 0 → ¬ C.admissible (z.setWidth _) = true) :
    ((C.sampleUntil n).ev H fun l => if C.admissible ((l.getLastD z).setWidth _) then g ((l.getLastD z).setWidth _) else c) =
      search C.admissible n g c := by
  induction n generalizing z with
  | zero => rw [search_zero]; exact ite_eq_right (h rfl)
  | succ n ih =>
    rw [search_succ, Ctx.sampleUntil, ev_bind, ev_bits, ← Reg.setWidth (m := C.P.M) (n := C.P.lam) (by unfold Params.M; omega)]
    refine avg_congr fun y => ?_
    by_cases a : C.admissible (y.setWidth _) = true
    · simp only [ite_eq_left a, ev_pure, List.getLastD_cons, List.getLastD_nil]
    · simp only [ite_eq_right a, ev_bind, ev_pure, List.getLastD_cons]; exact ih y fun _ => a

def fits (δ : C.Chal) (y : C.Key) : Bool := C.admissible y && far C (δ ^^^ y.setWidth _)

theorem ev_second (H : Fn C.P.M) (δ : C.Chal) (g : C.Chal → Rat) (n) :
    (second C δ n).ev H g = search (fits δ) n (fun y => g (y.setWidth _)) (g δ) := by
  induction n with
  | zero => rw [search_zero]; rfl
  | succ n ih =>
    rw [search_succ, second, ev_bind, ev_bits, ← ih]
    exact avg_congr fun y => by unfold fits; split <;> rfl

noncomputable def law (n : Nat) (f : C.Chal → C.Chal → Rat) : Rat :=
  search C.admissible n (fun x => search (fits (C := C) (x.setWidth _)) n (fun y => f (x.setWidth _) (y.setWidth _))
    (f (x.setWidth _) (x.setWidth _))) (f 0 0)

theorem ev_pair (H : Fn C.P.M) (f : C.Chal → C.Chal → Rat) :
    ((C.sampleUntil (2 ^ 32)).ev H fun ans => (partner C ans).ev H fun δ' => f (openingOf C ans) δ') = law (2 ^ 32) f := by
  unfold partner
  have : 2 ^ 32 ≠ 0 := by decide
  generalize 2 ^ 32 = n at this
  rw [law, ← ev_sample' H _ _ n 0 fun e => (this e).elim]
  refine Sim.ev_congr' fun l => ?_
  unfold openingOf lastOf
  split
  · exact ev_second ..
  · rfl

/-- Few strings have all their non-zero blocks within `B` bits. -/
theorem near (P : Params) (n B : Nat) : ∃ l : List (Nat → Nat), l.length ≤ 2 ^ (n + B) ∧ ∀ s : Nat → Nat, (∀ i, s i < 2 ^ P.d i) →
    ((List.range n).map fun i => if s i = 0 then 0 else P.d i).sum ≤ B → ∃ t ∈ l, ∀ i < n, t i = s i := by
  induction n generalizing B with
  | zero => exact ⟨[id], Nat.two_pow_pos _, fun _ _ _ => ⟨id, by simp, by simp⟩⟩
  | succ n ih =>
    obtain ⟨l, hl, h⟩ := ih B
    obtain ⟨l', hl', h'⟩ := ih (B - P.d n)
    let put (v : Nat) (t : Nat → Nat) (i : Nat) := if i = n then v else t i
    have hput : ∀ s t : Nat → Nat, (∀ i < n, t i = s i) → ∀ i < n + 1, put (s n) t i = s i := fun s t e i hi => by
      show (if _ then _ else _) = _
      split
      · subst i; rfl
      · exact e i (by omega)
    refine ⟨l.map (put 0) ++ if P.d n ≤ B then (List.range (2 ^ P.d n)).flatMap fun v => l'.map (put v) else [], ?_, fun s hs hB => ?_⟩
    · rw [List.length_append, List.length_map, Nat.add_right_comm n, Nat.pow_succ, Nat.mul_two]
      refine Nat.add_le_add hl ?_
      split
      · simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat, List.length_range]
        rw [show n + B = P.d n + (n + (B - P.d n)) by omega, Nat.pow_add]
        exact Nat.mul_le_mul_left _ hl'
      · exact Nat.zero_le _
    · simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hB
      by_cases z : s n = 0
      · obtain ⟨t, m, e⟩ := h s hs (by omega)
        exact ⟨_, List.mem_append_left _ (by rw [z]; exact List.mem_map_of_mem m), hput s t e⟩
      · rw [ite_eq_right z] at hB
        obtain ⟨t, m, e⟩ := h' s hs (by omega)
        refine ⟨_, List.mem_append_right _ ?_, hput s t e⟩
        rw [ite_eq_left (by omega)]
        exact List.mem_flatMap.2 ⟨s n, List.mem_range.2 (hs n), List.mem_map_of_mem m⟩

theorem near_rare (G : Good C) (δ : C.Chal) :
    (avg fun y : C.Key => ind (C.admissible y = true ∧ far C (δ ^^^ y.setWidth _) = false)) ≤ 1 / 2 ^ 34 := by
  have hP := G.ok.params
  obtain ⟨l, hl, h⟩ := near C.P C.P.tau (3 * C.P.lam / 5)
  refine Rat.le_trans (avg_ind_le_length (l.map fun t => (δ ^^^ C.concatBlocks t).setWidth _) fun y hy => ?_) ?_
  · obtain ⟨t, m, e⟩ := h (C.idx (δ ^^^ y.setWidth _)) (fun i => Ctx.idx_lt _ i) (by have := of_decide_eq_false hy.2; omega)
    refine List.mem_map.2 ⟨t, m, ?_⟩
    rw [Ctx.concatBlocks_congr hP e, Ctx.concatBlocks_idx hP, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    exact (Ctx.eq_setWidth_of_grindOk hP (Bool.and_eq_true_iff.1 hy.1).1).symm
  · have b : l.length * 2 ^ 34 ≤ Faest.card C.Key := by
      rw [card_bitVec]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hl) (Nat.pow_add .. ▸ Nat.pow_le_pow_right (by decide) G.groups)
    have b := Rat.natCast_le_natCast.2 b
    rw [Rat.natCast_mul, show ((2 ^ 34 : Nat) : Rat) = 2 ^ 34 by decide +kernel] at b
    rw [List.length_map]
    have : ∀ x y : Rat, 0 < y → x * 2 ^ 34 ≤ y → x / y ≤ 1 / 2 ^ 34 := fun x y p b => by
      have := div_le_div_right' (Rat.le_of_lt p) (show x ≤ 1 / 2 ^ 34 * y by clear h hl; grind)
      rwa [Rat.mul_div_cancel (Rat.ne_of_gt p)] at this
    exact this _ _ card_pos' b

theorem fits_rate (G : Good C) (δ : C.Chal) : rate (fits δ) ≤ rate C.admissible ∧ 16383 / 16384 * rate C.admissible ≤ rate (fits δ) := by
  refine ⟨avg_mono fun _ => ind_mono fun h => (Bool.and_eq_true_iff.1 h).1, ?_⟩
  have a : rate C.admissible ≤ rate (fits δ) + 1 / 2 ^ 34 :=
    Rat.le_trans (Rat.le_trans (avg_mono fun y => ind_mono fun h => by simp [fits, h]) (avg_ind_or_le _ _)) (Rat.add_le_add_left.2 (near_rare G δ))
  have b : 1 / 2 ^ 20 ≤ rate C.admissible := G.padm
  grind

theorem fail_rare {p : Rat} (h0 : 1 / 2 ^ 21 ≤ p) (h1 : p ≤ 1) : (1 - p) ^ 2 ^ 32 ≤ (1 / 2) ^ 2048 := by
  have hp : 0 ≤ p := by grind
  have hc : ((2 ^ 21 : Nat) : Rat) = 2097152 := by decide +kernel
  have h4 : 0 ≤ 2097152 * p - 1 := by grind
  have h3 : 0 ≤ 1 - p := by grind
  have hx : 0 ≤ (1 - p) ^ 2 ^ 21 := Rat.pow_nonneg h3
  have h2 := one_sub_pow_le hp h1 (2 ^ 21)
  rw [show 2 ^ 32 = 2 ^ 21 * 2048 by decide, rat_pow_mul]
  refine pow_le_pow_of_le hx ?_ _
  rw [hc] at h2
  generalize (1 - p) ^ 2 ^ 21 = x at *
  have := Rat.mul_nonneg hx h4
  grind

theorem fits_fail (G : Good C) (δ : C.Chal) : (1 - rate (fits δ)) ^ 2 ^ 32 ≤ (1 / 2) ^ 2048 :=
  fail_rare (by have := (fits_rate G δ).2; have : 1 / 2 ^ 20 ≤ rate C.admissible := G.padm; grind) (rate_le _)

theorem geo_close (G : Good C) {n : Nat} (hn : ∀ δ : C.Chal, (1 - rate (fits δ)) ^ n ≤ 1 / 16384) (δ δ' : C.Chal) :
    geo (rate (fits δ)) n ≤ 1001 / 1000 * geo (rate (fits δ')) n := by
  have a := Rat.mul_le_mul_of_nonneg_right (fits_rate G δ).2 (geo_nonneg (rate_le (fits δ)) n)
  have b := Rat.mul_le_mul_of_nonneg_right (fits_rate G δ').1 (geo_nonneg (rate_le (fits δ')) n)
  rw [geo_mul] at a b
  have : ∀ {p x y e e' : Rat}, 1 / 2 ^ 20 ≤ p → 16383 / 16384 * p * x ≤ 1 - e → 1 - e' ≤ p * y → 0 ≤ e → e' ≤ 1 / 16384 →
      x ≤ 1001 / 1000 * y := by
    clear a b hn
    intro p x y e e' _ _ _ _ _
    exact Rat.le_of_mul_le_mul_left (c := p) (by grind) (by grind)
  exact this G.padm a b (rest_nonneg ..) (hn δ')

theorem law_swap (G : Good C) {n : Nat} (hn : ∀ δ : C.Chal, (1 - rate (fits δ)) ^ n ≤ 1 / 16384) {f : C.Chal → C.Chal → Rat}
    (hf : ∀ x y, 0 ≤ f x y) : law n f ≤ 1001 / 1000 * law n fun x y => f y x := by
  have sum : ∀ {g a a' b c : Rat}, 0 ≤ g → 0 ≤ b → 0 ≤ c → a ≤ 1001 / 1000 * a' → g * (a + b) + c ≤ 1001 / 1000 * (g * (a' + b) + c) := by
    clear hn hf
    intro g a a' b c hg hb _ h
    have := Rat.mul_le_mul_of_nonneg_left h hg; have := Rat.mul_nonneg hg hb; grind
  simp only [law, search, Rat.mul_add (ind _), avg_add]
  refine sum (geo_nonneg (rate_le _) _) (avg_nonneg fun _ => Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (rest_nonneg ..) (hf ..)))
    (Rat.mul_nonneg (rest_nonneg ..) (hf ..)) ?_
  simp only [← avg_mul_left]
  rw [avg_comm]
  refine avg_mono fun y => avg_mono fun x => ?_
  have := Rat.mul_le_mul_of_nonneg_right (geo_close G hn (x.setWidth _) (y.setWidth _)) (hf (x.setWidth _) (y.setWidth _))
  generalize geo (rate (fits (C := C) (x.setWidth _))) n = a at *
  generalize geo (rate (fits (C := C) (y.setWidth _))) n = b at *
  simp only [fits, BitVec.xor_comm (y.setWidth _), ← ind_bool]
  generalize f _ _ = z at this ⊢
  clear sum hn hf
  cases C.admissible x <;> cases C.admissible y <;> cases far C _ <;> simp <;> grind

theorem search_le {p : C.Key → Bool} {n : Nat} {g : C.Key → Rat} {c b e : Rat} (hb : 0 ≤ b) (hg : ∀ y, p y = true → g y ≤ b) (hc : c ≤ 1)
    (he : (1 - rate p) ^ n ≤ e) : search p n g c ≤ b + e := by
  have a : avg (fun y => ind (p y = true) * g y) ≤ rate p * b := by
    rw [rate, ← avg_mul_right]
    exact avg_mono fun y => by rw [← ind_bool]; cases h : p y <;> simp [hg, h]
  have a := Rat.mul_le_mul_of_nonneg_left a (geo_nonneg (rate_le p) n)
  rw [← Rat.mul_assoc, Rat.mul_comm _ (rate p), geo_mul] at a
  have := Rat.mul_le_mul_of_nonneg_left hc (rest_nonneg p n)
  have := Rat.mul_nonneg hb (rest_nonneg p n)
  unfold search
  generalize (1 - rate p) ^ n = x at *
  clear hg; grind

theorem tiny : ∀ l ≤ 256, (0 + (1 / 2) ^ 2048 + (1 / 2) ^ 2048 : Rat) ≤ 1 / 2 ^ (3 * l) := by decide +kernel

end Pairs
open Pairs

theorem pair_swap (G : Good C) (H : Fn C.P.M) {f : C.Chal → C.Chal → Rat} (hf : ∀ x y, 0 ≤ f x y) :
    ((C.sampleUntil (2 ^ 32)).ev H fun ans => (partner C ans).ev H fun δ' => f (openingOf C ans) δ') ≤
      1001 / 1000 * (C.sampleUntil (2 ^ 32)).ev H fun ans => (partner C ans).ev H fun δ' => f δ' (openingOf C ans) := by
  rw [ev_pair H f, ev_pair H fun x y => f y x]
  exact law_swap G (fun δ => Rat.le_trans (fits_fail G δ) (by decide +kernel)) hf

theorem pair_far (G : Good C) (H : Fn C.P.M) :
    ((C.sampleUntil (2 ^ 32)).ev H fun ans => (partner C ans).ev H fun δ' => ind (far C (openingOf C ans ^^^ δ') = false))
      ≤ 1 / 2 ^ (3 * C.P.lam) := by
  rw [ev_pair H fun x y => ind (far C (x ^^^ y) = false), law]
  refine Rat.le_trans (search_le (by decide +kernel) (fun x _ => search_le Rat.le_refl (fun y h => ?_) (ind_le_one _) (fits_fail G _)) (ind_le_one _)
    (fail_rare (Rat.le_trans (by decide +kernel) G.padm) (rate_le _))) (tiny _ G.ok.params.lam_le)
  exact ind_le_of Rat.le_refl fun e => by simp [fits, e] at h

end Faest.Tight
