import Fips204.Proof.Pack
/-! # The samplers of Fips204 in other forms, and larger bounds -/
namespace Fips204
open Function Common Pack
variable {p : Params} {X : Xof} {b b' : Bound} {α : Type}

/-- One byte j of SampleInBall's stream x, on c as a function and the turn i. -/
def ballStep (tau : ℕ) (x : ℕ → Fin 256) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j
    (if (x ((s.2 - (256 - tau)) / 8)).val.testBit ((s.2 - (256 - tau)) % 8) then -1 else 1), s.2 + 1) else s
/-- The state after the bytes 8 to n - 1. -/
def ballAfter (tau : ℕ) (x : ℕ → Fin 256) (n : ℕ) : (ℕ → ℤ) × ℕ :=
  ((List.range' 8 (n - 8)).map x).foldl (ballStep tau x) (fun _ => 0, 256 - tau)
/-- The same step on c as a vector. -/
def vstep (p : Params) (h : Bits) (s : R × ℕ) (j : Fin 256) : R × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then
    ((s.1.setIfInBounds s.2 (s.1.get j)).set j (if h.getD (s.2 + p.tau - 256) false then -1 else 1), s.2 + 1) else s
theorem sampleInBall_fold (rho : Bytes) : sampleInBall p X b rho =
    let r := ((X.h rho b.ball).drop 8).foldl (vstep p (bytesToBits (X.h rho 8))) (.replicate _ 0, 256 - p.tau)
    if r.2 = 256 then some r.1 else none := by
  unfold sampleInBall
  simp only [bind_pure_comp, map_pure, ← apply_ite (pure (f := Id)), ← apply_ite ForInStep.yield, List.forIn_pure_yield_eq_foldl]
  rfl
theorem h_drop (x : Bytes) (n : ℕ) : (X.h x n).drop 8 = (List.range' 8 (n - 8)).map (X.H x) := by
  apply List.ext_getElem <;> simp [Xof.h]
theorem vstep_ballStep (h : p.tau ≤ 64) (rho : Bytes) (l : List (Fin 256)) (s : R × ℕ) (t : (ℕ → ℤ) × ℕ) (e : s.2 = t.2)
    (lo : 256 - p.tau ≤ s.2) (v : ∀ k : Fin 256, s.1[k] = t.1 k) :
    (l.foldl (vstep p (bytesToBits (X.h rho 8))) s).2 = (l.foldl (ballStep p.tau (X.H rho)) t).2 ∧
    ∀ k : Fin 256, (l.foldl (vstep p (bytesToBits (X.h rho 8))) s).1[k] = (l.foldl (ballStep p.tau (X.H rho)) t).1 k := by
  induction l generalizing s t with
  | nil => exact ⟨e, v⟩
  | cons j l ih =>
    obtain ⟨a, i⟩ := s; obtain ⟨f, i'⟩ := t
    obtain rfl : i = i' := e
    simp only [List.foldl_cons, vstep, ballStep]
    split_ifs with c h1 h2 h2
    all_goals first | exact ih _ _ rfl lo v | skip
    all_goals
      have i1 : i + p.tau - 256 = i - (256 - p.tau) := by dsimp only at lo; omega
      have i2 : (i - (256 - p.tau)) / 8 < 8 := by omega
      rw [i1, bytesToBits_getD, h_getD _ i2] at h1
    all_goals first | exact absurd h1 h2 | exact absurd h2 h1 | skip
    all_goals
      refine ih _ _ rfl (by dsimp only at lo ⊢; omega) fun k => ?_
      have vj := v j; have vk := v k
      simp only [Fin.getElem_fin] at vj vk
      simp only [Fin.getElem_fin, Vector.getElem_set, Vector.getElem_setIfInBounds, update_apply, Vector.get_eq_getElem, vj, vk, eq_comm]
theorem sampleInBall_eq_some (h : p.tau ≤ 64) (rho : Bytes) (a : R) : sampleInBall p X b rho = some a ↔
    (ballAfter p.tau (X.H rho) b.ball).2 = 256 ∧ ∀ k : Fin 256, a[k] = (ballAfter p.tau (X.H rho) b.ball).1 k := by
  obtain ⟨e, v⟩ := vstep_ballStep (X := X) h rho ((List.range' 8 (b.ball - 8)).map (X.H rho)) (.replicate _ 0, 256 - p.tau)
    (fun _ => 0, 256 - p.tau) rfl le_rfl (by simp)
  rw [sampleInBall_fold, h_drop, ballAfter, ← e]
  dsimp only
  split_ifs with c
  · simp only [c, true_and, Option.some.injEq, ← v]
    exact ⟨fun x k => by rw [x], fun x => Vector.ext fun i hi => (x ⟨i, hi⟩).symm⟩
  · simp [c]
theorem sum_update (f : ℕ → ℤ) {i : ℕ} (h : i < 256) (v : ℤ) :
    ∑ k ∈ Finset.range 256, (update f i v k).natAbs + (f i).natAbs = ∑ k ∈ Finset.range 256, (f k).natAbs + v.natAbs := by
  have m : i ∈ Finset.range 256 := Finset.mem_range.2 h
  rw [← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ (fun k => (f k).natAbs) m, update_self,
    Finset.sum_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]]
  omega
theorem ballStep_weight (tau : ℕ) (x : ℕ → Fin 256) (l : List (Fin 256)) (t : (ℕ → ℤ) × ℕ) (h1 : ∀ k, (t.1 k).natAbs ≤ 1)
    (h0 : ∀ k, t.2 ≤ k → t.1 k = 0) (hs : ∑ k ∈ Finset.range 256, (t.1 k).natAbs + (256 - tau) = t.2) :
    let r := l.foldl (ballStep tau x) t
    (∀ k, (r.1 k).natAbs ≤ 1) ∧ ∑ k ∈ Finset.range 256, (r.1 k).natAbs + (256 - tau) = r.2 := by
  induction l generalizing t with
  | nil => exact ⟨h1, hs⟩
  | cons j l ih =>
    obtain ⟨f, i⟩ := t
    rw [List.foldl_cons, ballStep]
    by_cases c : i < 256 ∧ j.val ≤ i
    · rw [if_pos c]
      generalize hv : (if (x ((i - (256 - tau)) / 8)).val.testBit ((i - (256 - tau)) % 8) then (-1 : ℤ) else 1) = v
      have av : v.natAbs = 1 := by rw [← hv]; split_ifs <;> rfl
      dsimp only at h1 h0 hs
      refine ih _ (fun k => ?_) (fun k hk => ?_) ?_
      · simp only [update_apply]; split_ifs <;> simp [av, h1]
      · dsimp only at hk ⊢
        rw [update_of_ne (by omega), update_of_ne (by omega), h0 k (by omega)]
      · have s1 := sum_update f c.1 (f j)
        have s2 := sum_update (update f i (f j)) j.isLt v
        have s3 : update f i (f j) j = f j := by rw [update_apply]; split_ifs <;> rfl
        rw [s3] at s2; rw [h0 i le_rfl] at s1
        dsimp only
        simp only [Int.natAbs_zero] at s1
        omega
    · rw [if_neg c]; exact ih _ h1 h0 hs
/-- c has values in {-1, 0, 1}, tau of them not 0. -/
theorem sampleInBall_weight (h : p.tau ≤ 64) {rho : Bytes} {a : R} (e : sampleInBall p X b rho = some a) :
    (∀ k : Fin 256, a[k].natAbs ≤ 1) ∧ (∑ k : Fin 256, a[k].natAbs) = p.tau := by
  obtain ⟨e2, v⟩ := (sampleInBall_eq_some h rho a).1 e
  obtain ⟨w1, ws⟩ := ballStep_weight p.tau (X.H rho) ((List.range' 8 (b.ball - 8)).map (X.H rho)) (fun _ => 0, 256 - p.tau)
    (by simp) (by simp) (by simp)
  refine ⟨fun k => by rw [v]; exact w1 k, ?_⟩
  rw [Finset.sum_congr rfl fun k _ => by rw [v], Fin.sum_univ_eq_sum_range fun k => ((ballAfter p.tau (X.H rho) b.ball).1 k).natAbs]
  unfold ballAfter at e2 ⊢
  omega
/-- The number z of CoeffFromThreeBytes (Algorithm 14) on the bytes 3 j to 3 j + 2 of the output. -/
def candidate (x : ℕ → Fin 256) (j : ℕ) : ℕ := x (3 * j) + 2 ^ 8 * x (3 * j + 1) + 2 ^ 16 * (x (3 * j + 2) % 128)
/-- The values below q among the first n. -/
def kept (x : ℕ → Fin 256) (n : ℕ) : List ℕ := ((List.range n).map (candidate x)).filter (· < q)
def Ends (x : ℕ → Fin 256) : Prop := ∃ n, 256 ≤ (kept x n).length
open Classical in
/-- RejNTTPoly (Algorithm 30): the first 256 values below q. -/
noncomputable def rejNtt (x : ℕ → Fin 256) (k : Fin 256) : Fq := if h : Ends x then (kept x h.choose).getD k 0 else 0
theorem getD_prefix {l l' : List α} (h : l <+: l') {i : ℕ} (hi : i < l.length) (d d' : α) : l'.getD i d = l.getD i d' := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
theorem range_prefix {m n : ℕ} (h : m ≤ n) : List.range m <+: List.range n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add]; exact List.prefix_append ..
theorem kept_prefix (x : ℕ → Fin 256) {m n : ℕ} (h : m ≤ n) : kept x m <+: kept x n :=
  ((range_prefix h).map _).filter _
theorem coeffFromThreeBytes_eq (x : ℕ → Fin 256) (t : ℕ) : coeffFromThreeBytes (x (3 * t)) (x (3 * t + 1)) (x (3 * t + 2)) =
    if candidate x t < q then some (candidate x t : Fq) else none := by
  have := (x (3 * t + 2)).isLt
  have e : 2 ^ 16 * (if (x (3 * t + 2)).val > 127 then (x (3 * t + 2)).val - 128 else (x (3 * t + 2)).val) + 2 ^ 8 * (x (3 * t + 1)).val +
      (x (3 * t)).val = candidate x t := by
    unfold candidate; split_ifs <;> omega
  simp only [coeffFromThreeBytes, e]
theorem kept_eq (x : ℕ → Fin 256) (n : ℕ) : ((List.range n).filterMap fun t =>
    coeffFromThreeBytes (x (3 * t)) (x (3 * t + 1)) (x (3 * t + 2))) = (kept x n).map Nat.cast := by
  simp only [coeffFromThreeBytes_eq, kept]
  induction List.range n with
  | nil => rfl
  | cons t l ih => by_cases c : candidate x t < q <;> simp [c, ih]
theorem rejNTTPoly_eq_some (rho : Bytes) (a : Rq) : rejNTTPoly X b rho = some a ↔
    256 ≤ (kept (X.G rho) b.ntt).length ∧ a.get = rejNtt (X.G rho) := by
  rw [rejNTTPoly, kept_eq, first256_eq_some, List.length_map]
  refine and_congr_right fun hl => ?_
  have en : Ends (X.G rho) := ⟨_, hl⟩
  have key (j : Fin 256) : ((kept (X.G rho) b.ntt).map (Nat.cast : ℕ → Fq)).getD j default = rejNtt (X.G rho) j := by
    have hj : j.val < (kept (X.G rho) b.ntt).length := j.isLt.trans_le hl
    have e : (kept (X.G rho) en.choose).getD j 0 = (kept (X.G rho) b.ntt).getD j 0 := by
      rcases le_total en.choose b.ntt with c | c
      · exact (getD_prefix (kept_prefix _ c) (j.isLt.trans_le en.choose_spec) 0 0).symm
      · exact getD_prefix (kept_prefix _ c) hj 0 0
    rw [rejNtt, dif_pos en, e]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp only [key]
  exact ⟨fun x => funext x, fun x j => congrFun x j⟩
theorem rejBoundedPoly_small {rho : Bytes} {a : R} (e : rejBoundedPoly p X b rho = some a) (k : Fin 256) : a[k].natAbs ≤ p.eta := by
  obtain ⟨hl, v⟩ := (first256_eq_some _ _).1 e
  have hk := k.isLt.trans_le hl
  rw [v k, List.getD_eq_getElem _ _ hk]
  obtain ⟨z, -, m⟩ := List.mem_flatMap.1 (List.getElem_mem hk)
  obtain ⟨y, -, m⟩ := List.mem_filterMap.1 m
  rw [coeffFromHalfByte] at m
  split_ifs at m with c1 c2
  all_goals rw [← Option.some.inj m]; omega
theorem expandMask_range (h : Stock p) (rho : Bytes) (mu : ℕ) (i : Fin p.l) (k : Fin 256) :
    -(p.gamma1 : ℤ) < (expandMask p X rho mu)[i][k] ∧ (expandMask p X rho mu)[i][k] ≤ p.gamma1 := by
  have e : 2 ^ bitlen (p.gamma1 - 1 + p.gamma1) = 2 * p.gamma1 := by
    rcases h with rfl | rfl | rfl
    · show 2 ^ bitlen (2 ^ 17 - 1 + 2 ^ 17) = 2 * 2 ^ 17; rw [bitlens.2.2.2.2.1]; norm_num
    all_goals show 2 ^ bitlen (2 ^ 19 - 1 + 2 ^ 19) = 2 * 2 ^ 19; rw [bitlens.2.2.2.2.2.1]; norm_num
  have g : (expandMask p X rho mu)[i] = bitUnpack (X.h (rho ++ integerToBytes (mu + i) 2) (32 * (1 + bitlen (p.gamma1 - 1))))
      (p.gamma1 - 1) p.gamma1 := by simp [expandMask]
  rw [g, bitUnpack_get]
  generalize number _ / _ = y
  have := Nat.mod_lt y (show 0 < 2 ^ bitlen (p.gamma1 - 1 + p.gamma1) by positivity)
  omega
/-- The loop gives the first turn that does not give ⊥. -/
theorem attempts_eq_some (f : ℕ → Option (Option α)) (n kappa : ℕ) (a : α) : attempts p f n kappa = some a ↔
    ∃ t < n, f (kappa + p.l * t) = some (some a) ∧ ∀ u < t, f (kappa + p.l * u) = some none := by
  induction n generalizing kappa with
  | zero => simp [attempts]
  | succ n ih =>
    have st (t : ℕ) : kappa + p.l * (t + 1) = kappa + p.l + p.l * t := by ring
    rw [attempts, Nat.exists_lt_succ_left]
    simp only [Nat.forall_lt_succ_left, st, Nat.mul_zero, Nat.add_zero, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]
    rcases f kappa with _ | _ | a' <;> simp [ih]

/-! ## A larger bound keeps a result -/
theorem Keeps.const (a : Option α) : Keeps fun _ => a := fun _ _ _ _ e => e
theorem Keeps.bind {β : Type} {f : Bound → Option α} {g : Bound → α → Option β} (hf : Keeps f) (hg : ∀ a, Keeps (g · a)) :
    Keeps fun b => f b >>= g b := fun b b' h y e => by
  obtain ⟨a, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  exact Option.bind_eq_some_iff.2 ⟨a, hf b b' h a e1, hg a b b' h y e2⟩
theorem Keeps.map {β : Type} {f : Bound → Option α} (hf : Keeps f) (g : α → β) : Keeps fun b => g <$> f b := fun b b' h y e => by
  obtain ⟨a, e1, e2⟩ := Option.map_eq_some_iff.1 e
  exact Option.map_eq_some_iff.2 ⟨a, hf b b' h a e1, e2⟩
theorem Keeps.every [Inhabited α] {n : ℕ} {f : Bound → Fin n → Option α} (hf : ∀ i, Keeps (f · i)) : Keeps fun b => every (f b) :=
  fun b b' h _ e => (every_eq_some _ _).2 fun i => hf i b b' h _ ((every_eq_some _ _).1 e i)
theorem Keeps.ite {c : Prop} [Decidable c] {f g : Bound → Option α} (hf : Keeps f) (hg : Keeps g) :
    Keeps fun b => if c then f b else g b := by split_ifs <;> assumption
theorem Keeps.attempts {f : Bound → ℕ → Option (Option α)} (hf : ∀ k, Keeps (f · k)) : Keeps fun b => attempts p (f b) b.tries 0 :=
  fun b b' h y e => by
    obtain ⟨t, ht, e1, e2⟩ := (attempts_eq_some _ _ _ _).1 e
    exact (attempts_eq_some _ _ _ _).2 ⟨t, ht.trans_le h.2.2.2, hf _ b b' h _ e1, fun u hu => hf _ b b' h _ (e2 u hu)⟩
theorem first256_prefix [Inhabited α] {l l' : List α} (h : l <+: l') {v : Vector α 256} (e : first256 l = some v) : first256 l' = some v := by
  obtain ⟨hl, g⟩ := (first256_eq_some _ _).1 e
  exact (first256_eq_some _ _).2 ⟨hl.trans h.length_le, fun j => (g j).trans (getD_prefix h (j.isLt.trans_le hl) _ _).symm⟩
theorem h_prefix (x : Bytes) {m n : ℕ} (h : m ≤ n) : X.h x m <+: X.h x n := h_take (X := X) x h ▸ List.take_prefix ..
theorem vstep_done (h : Bits) (l : List (Fin 256)) (s : R × ℕ) (e : s.2 = 256) : l.foldl (vstep p h) s = s := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, vstep, if_neg (by omega), ih]
theorem sampleInBall_keeps (rho : Bytes) : Keeps (sampleInBall p X · rho) := fun b b' h a e => by
  have pre : (X.h rho b.ball).drop 8 <+: (X.h rho b'.ball).drop 8 := by
    rw [← h_take (X := X) rho h.1, List.drop_take]; exact List.take_prefix ..
  obtain ⟨t, ht⟩ := pre
  simp only [sampleInBall_fold] at e ⊢
  split_ifs at e with c
  rw [← ht, List.foldl_append, vstep_done _ _ _ c, if_pos c, e]
theorem rejNTTPoly_keeps (rho : Bytes) : Keeps (rejNTTPoly X · rho) :=
  fun _ _ h _ e => first256_prefix ((range_prefix h.2.2.1).filterMap _) e
theorem rejBoundedPoly_keeps (rho : Bytes) : Keeps (rejBoundedPoly p X · rho) := fun _ _ h _ e => by
  obtain ⟨t, ht⟩ := h_prefix (X := X) rho h.2.1
  refine first256_prefix ?_ e
  rw [← ht, List.flatMap_append]; exact List.prefix_append ..
theorem expandA_keeps (rho : Bytes) : Keeps (expandA p X · rho) :=
  Keeps.every fun _ => Keeps.every fun _ => rejNTTPoly_keeps _
theorem expandS_keeps (rho : Bytes) : Keeps (expandS p X · rho) :=
  (Keeps.every fun _ => rejBoundedPoly_keeps _).bind fun _ => (Keeps.every fun _ => rejBoundedPoly_keeps _).bind fun _ => .const _
theorem attempt_keeps (A s1 s2 t0 mu rho kappa) : Keeps (attempt p X · A s1 s2 t0 mu rho kappa) :=
  (sampleInBall_keeps _).bind fun _ => .const _
theorem keyGenInternal_keeps (xi : Bytes) : Keeps (keyGenInternal p X · xi) :=
  (expandA_keeps _).bind fun _ => (expandS_keeps _).bind fun _ => .const _
theorem signMu_keeps (sk M rnd : Bytes) : Keeps (signMu p X · sk M rnd) :=
  (expandA_keeps _).bind fun A => (Keeps.attempts (f := fun b => attempt p X b A _ _ _ _ _)
    fun _ => attempt_keeps _ _ _ _ _ _ _).bind fun _ => .const _
theorem signInternal_keeps (sk M rnd : Bytes) : Keeps (signInternal p X · sk M rnd) := signMu_keeps _ _ _
theorem verifyMu_keeps (pk M sig : Bytes) : Keeps (verifyMu p X · pk M sig) := by
  unfold verifyMu
  refine Keeps.ite (.const _) ?_
  rcases pkDecode p pk with ⟨rho, t1⟩
  rcases sigDecode p sig with ⟨ct, z, _ | h⟩
  · exact .const _
  · exact (expandA_keeps _).bind fun _ => (sampleInBall_keeps _).bind fun _ => .const _
theorem verifyInternal_keeps (pk M sig : Bytes) : Keeps (verifyInternal p X · pk M sig) := verifyMu_keeps _ _ _
theorem external_keeps (k M s ctx oid : Bytes) : Keeps (sign p X · k M ctx s) ∧ Keeps (verify p X · k M s ctx) ∧
    Keeps (hashSign p X · k ctx oid M s) ∧ Keeps (hashVerify p X · k s ctx oid M) :=
  ⟨.ite (.const _) ((signInternal_keeps _ _ _).map _), .ite (.const _) ((verifyInternal_keeps _ _ _).map _),
    .ite (.const _) ((signInternal_keeps _ _ _).map _), .ite (.const _) ((verifyInternal_keeps _ _ _).map _)⟩
/-- So two bounds never give two values. -/
theorem Keeps.unique {f : Bound → Option α} (h : Keeps f) {a a' : α} (e : f b = some a) (e' : f b' = some a') : a = a' := by
  let m : Bound := ⟨max b.ball b'.ball, max b.bounded b'.bounded, max b.ntt b'.ntt, max b.tries b'.tries⟩
  have h1 := h b m ⟨le_max_left .., le_max_left .., le_max_left .., le_max_left ..⟩ a e
  have h2 := h b' m ⟨le_max_right .., le_max_right .., le_max_right .., le_max_right ..⟩ a' e'
  exact Option.some.inj (h1.symm.trans h2)
end Fips204
