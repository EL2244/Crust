import Bridge.Proof.Base
/-! ExpandA and SampleInBall, with the cases in which a stream runs out. -/
namespace Bridge
open Threshold Fips204
variable {O : XQ → E2E.Y} {b : Bound}

theorem coeffs_eq (x : ℕ → Fin 256) (n s : ℕ) : Fips.coeffs (nat ((List.range' (3 * s) (3 * n)).map x)) =
    ((List.range' s n).map (candidate x)).filter (· < q) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have e : 65536 * ((x (3 * s + 1 + 1)).val % 128) + 256 * (x (3 * s + 1)).val + (x (3 * s)).val = candidate x s := by
      rw [candidate, show 3 * s + 1 + 1 = 3 * s + 2 from rfl]; omega
    have := ih (s + 1)
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 from rfl, List.range'_succ, List.range'_succ, List.range'_succ, List.range'_succ]
    simp only [nat, Octets.nat, List.map_cons, OnLists.coeffs_cons (Fin.isLt _) (Fin.isLt _), e, List.filter_cons, decide_eq_true_eq] at this ⊢
    rw [← this]; rfl

/-- The values that the bounded stream gives for the entry (r, s). -/
def entry (O : XQ → E2E.Y) (ρ : Octets) (r s : ℕ) : List ℕ := (kept ((xof O).G (ρ ++ integerToBytes s 1 ++ integerToBytes r 1)) 336).take 256

attribute [local irreducible] List.mapM in
theorem gives_expandA (ρ : Octets) : Gives O (OnLists.expandA (hash .shake128) (nat ρ)) ((List.range (P.k * P.l)).map fun n => entry O ρ (n / P.l) (n % P.l)) := by
  refine gives_mapM (List.range (P.k * P.l)) fun n hn => ?_
  have : n / P.l < 256 ∧ n % P.l < 256 := by revert n; decide +kernel
  have e : nat ρ ++ [n % P.l, n / P.l] = nat (ρ ++ integerToBytes (n % P.l) 1 ++ integerToBytes (n / P.l) 1) := by
    simp only [integerToBytes_one, nat, Octets.nat, List.map_append, List.map_cons, List.map_nil, Fin.val_ofNat, Nat.mod_eq_of_lt this.1,
      Nat.mod_eq_of_lt this.2, List.append_assoc]; rfl
  show Gives O (Fips.rejNTTPoly (nat ρ ++ [n % P.l, n / P.l])) _
  rw [e, Fips.rejNTTPoly_eq]
  refine gives_bind.2 ⟨_, gives_hash _ _ _, ?_⟩
  rw [gives_pure, entry, kept, List.range_eq_range', ← coeffs_eq]
  have (f : ℕ → Fin 256) (n : ℕ) : (List.ofFn fun i : Fin n => f i) = (List.range' 0 n).map f :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  exact congrArg (fun l => (Fips.coeffs (nat l)).take 256) (this ((xof O).G _) 1008).symm

theorem rejNTT_eq (hb : Bounded b) (ρ : Octets) (r s : ℕ) : rejNTTPoly (xof O) b (ρ ++ integerToBytes s 1 ++ integerToBytes r 1) =
    if (entry O ρ r s).length < 256 then none else some (Vector.ofFn fun j => (((entry O ρ r s)[j.val]! : ℕ) : Fq)) := by
  rw [rejNTTPoly, kept_eq, hb.1, entry, first256]
  generalize kept _ 336 = l
  simp only [List.length_map, List.length_take]
  split
  · next h =>
    rw [if_neg (by omega)]
    exact congrArg _ (congrArg _ (funext fun j => by have := j.isLt; simp [show j.val < l.length by omega]))
  · rw [if_pos (by omega)]

theorem expandA_eq (hb : Bounded b) (ρ : Octets) : expandA P (xof O) b ρ =
    if ∃ a ∈ (List.range (P.k * P.l)).map fun n => entry O ρ (n / P.l) (n % P.l), a.length < 256 then none
    else some (Vector.ofFn fun r => Vector.ofFn fun s => Vector.ofFn fun j => (((entry O ρ r s)[j.val]! : ℕ) : Fq)) := by
  have pos : 0 < P.l := by decide
  split
  · next h =>
    obtain ⟨_, h, l⟩ := h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    refine Option.eq_none_iff_forall_ne_some.2 fun A e => ?_
    have := (every_eq_some _ _).1 ((every_eq_some _ _).1 e ⟨n / P.l, Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ List.mem_range.1 hn)⟩)
      ⟨n % P.l, Nat.mod_lt _ pos⟩
    rw [rejNTT_eq hb, if_pos l] at this; cases this
  · next h =>
    refine (every_eq_some _ _).2 fun r => (every_eq_some _ _).2 fun s => ?_
    rw [rejNTT_eq hb, if_neg fun l => h ⟨_, List.mem_map.2 ⟨P.l * r + s, List.mem_range.2 ?_, ?_⟩, l⟩]
    · simp
    · exact (Nat.add_lt_add_left s.isLt _).trans_le (Nat.mul_comm P.k _ ▸ Nat.mul_le_mul_left P.l (Nat.succ_le_of_lt r.isLt))
    · rw [Nat.mul_add_mod, Nat.mul_add_div pos, Nat.mod_eq_of_lt s.isLt, Nat.div_eq_of_lt s.isLt, Nat.add_zero]

theorem matrix_eq (ρ : Octets) : (Vector.ofFn fun r : Fin P.k => Vector.ofFn fun s : Fin P.l => Vector.ofFn fun j : Fin 256 =>
    (((entry O ρ r s)[j.val]! : ℕ) : Fq)) = Vector.ofFn fun r : Fin P.k => Vector.ofFn fun s : Fin P.l => Vector.ofFn fun j : Fin 256 =>
      Standards.mod ((((List.range (P.k * P.l)).map fun n => entry O ρ (n / P.l) (n % P.l))[P.l * r + s]!)[j.val]! : ℕ) q := by
  refine congrArg _ (funext fun r => congrArg _ (funext fun s => congrArg _ (funext fun j => ?_)))
  have : P.l * r + s < P.k * P.l :=
    (Nat.add_lt_add_left s.isLt _).trans_le (Nat.mul_comm P.k _ ▸ Nat.mul_le_mul_left P.l (Nat.succ_le_of_lt r.isLt))
  rw [getElem!_pos (List.map ..) _ (by simpa using this), List.getElem_map, List.getElem_range, Nat.mul_add_mod, Nat.mul_add_div (by decide),
    Nat.mod_eq_of_lt s.isLt, Nat.div_eq_of_lt s.isLt, Nat.add_zero, ← cast_std, Int.cast_natCast]

theorem sib_loop (x : ℕ → Fin 256) {sign : ℕ → Bool} (hs : ∀ t < 64, sign t = (x (t / 8)).val.testBit (t % 8)) (l : Octets) (i : ℕ)
    (c : ℕ → ℤ) (hi : 256 - P.tau ≤ i) : Sig.sibLoop sign (nat l) i c = l.foldl (ballStep P.tau x) (c, i) := by
  have : P.tau ≤ 64 := by decide
  induction l generalizing i c with
  | nil => rfl
  | cons j l ih =>
    rw [show nat (j :: l) = j.val :: nat l from rfl, Sig.sibLoop_cons, List.foldl_cons, ballStep]
    by_cases a : 256 ≤ i
    · rw [if_pos a, if_neg (by omega), ← ih _ _ hi]; cases l <;> simp [nat, Octets.nat, Sig.sibLoop, a]
    by_cases d : i < j
    · rw [if_neg a, if_pos d, if_neg (by omega), ih _ _ hi]
    rw [if_neg a, if_neg d, if_pos (by omega), ih _ _ (by omega)]
    refine congrArg (fun c => l.foldl _ (c, i + 1)) (funext fun k => ?_)
    show Sig.sibStep c i j (sign (i + P.tau - 256)) k = _
    rw [show i + P.tau - 256 = i - (256 - P.tau) by omega, hs _ (by omega)]
    simp only [Sig.sibStep, Function.update_apply]

theorem gives_sampleInBall (hb : Bounded b) (ct : Octets) : Gives O (OnLists.sampleInBall (hash .shake256) b.ball (nat ct)) (ballAfter P.tau ((xof O).H ct) b.ball) := by
  have l : 8 ≤ b.ball := by rw [hb.2]; decide
  have : Gives O (OnLists.sampleInBall (hash .shake256) b.ball (nat ct)) (Sig.sibLoop (fun t => ((nat ((xof O).h ct b.ball)).getD (t / 8) 0).testBit (t % 8))
      ((nat ((xof O).h ct b.ball)).drop 8) (256 - P.tau) fun _ => 0) :=
    gives_bind.2 ⟨_, (hash256 _ _ _).2 rfl, rfl⟩
  rwa [drop_nat, sib_loop ((xof O).H ct) (fun t ht => by rw [getD_nat, h_getD _ (by omega)]) _ _ _ le_rfl, h_drop] at this

theorem sampleInBall_eq (ct : Octets) : sampleInBall P (xof O) b ct = if (ballAfter P.tau ((xof O).H ct) b.ball).2 < 256 then none
    else some (Vector.ofFn fun j => (ballAfter P.tau ((xof O).H ct) b.ball).1 j) := by
  have le (l : Octets) (s) (h : s.2 ≤ 256) : (l.foldl (ballStep P.tau ((xof O).H ct)) s).2 ≤ 256 := by
    induction l generalizing s with
    | nil => exact h
    | cons j l ih => exact ih _ (by rw [ballStep]; split; exacts [by dsimp only; omega, h])
  split
  · exact Option.eq_none_iff_forall_ne_some.2 fun a e => by have := ((sampleInBall_eq_some (by decide) _ _).1 e).1; omega
  · next h => exact (sampleInBall_eq_some (by decide) _ _).2 ⟨le_antisymm (le _ _ (Nat.sub_le ..)) (not_lt.1 h), fun k => by simp⟩

end Bridge
