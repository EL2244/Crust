import Cost.Proof.Circuit.Shape
/-! # The rules for operations in superposition are sound in both passes -/
namespace Cost.Circuit
open Common Val Shape
variable {t u x y : Shape} {v v' w w' : Val} {a m n k : ℕ} {z : Laid} {d : Need} {o : Op}

theorem laid_eq {f : Need → ℕ × Need} (h : laid u m f = some z) : z.out = u ∧ z.pre = m + 1 ∧
    ∀ d, z.back d = (0, .none) ∧ (d = .none ∨ ∃ v, u.value = some v) ∨ z.back d = f d := by
  cases h
  refine ⟨rfl, rfl, fun d => ?_⟩
  dsimp only; split
  exacts [.inl ⟨rfl, .inr ⟨_, ‹_›⟩⟩, .inl ⟨rfl, .inl rfl⟩, .inr rfl]
/-- What is not built is not read, or is known. -/
theorem laid_back {f : Need → ℕ × Need} {P : ℕ × Need → Prop} (h : laid u m f = some z) (s : u.Holds v) (s' : u.Holds v')
    (hP : P (z.back d)) (live : P (f d) → d.Same v v') : d.Same v v' := by
  rcases (laid_eq h).2.2 d with ⟨-, rfl | ⟨w, e⟩⟩ | e
  exacts [trivial, .of_eq ((value_eq e s).trans (value_eq e s').symm), live (e ▸ hP)]
/-- The results on (v, w) and (v', w') are held, and agree on what is read. -/
def Good (z : Laid) (v w v' w' r r' : Val) : Prop :=
  z.out.Holds r ∧ z.out.Holds r' ∧ ∀ d (s s' : Val), s.fst = v → s.snd = w → s'.fst = v' → s'.snd = w' → (z.back d).2.Same s s' → d.Same r r'
/-- The form that all rules for numbers share. -/
theorem rule_good {j r r' : ℕ} {c : Need → ℕ} (f f' : ℕ → Need) (h : laid (bits j) m (fun d => if d.cut (j + 1) ≤ 1 then (0, .none)
      else (c d, .part 0 (f (d.cut (j + 1))) (f' (d.cut (j + 1))))) = some z) (b : r.size ≤ j) (b' : r'.size ≤ j)
    (e : ∀ n, (f n).Same v v' → (f' n).Same w w' → r % 2 ^ (n - 1) = r' % 2 ^ (n - 1)) :
    Good z v w v' w' (num r) (num r') := by
  have o := (laid_eq h).1
  refine ⟨o ▸ bits_holds b, o ▸ bits_holds b', fun d s s' e1 e2 e3 e4 q => ?_⟩
  refine laid_back (P := fun r => r.2.Same s s') h (bits_holds b) (bits_holds b') q fun q => .num b b' ?_
  split_ifs at q with c
  · rw [show d.cut (j + 1) - 1 = 0 by omega, pow_zero, Nat.mod_one, Nat.mod_one]
  · exact e _ (e1 ▸ e3 ▸ q.2.1) (e2 ▸ e4 ▸ q.2.2)
theorem shl_mod {r r' : ℕ} (h : r % 2 ^ (n - k - 1) = r' % 2 ^ (n - k - 1)) : r * 2 ^ k % 2 ^ (n - 1) = r' * 2 ^ k % 2 ^ (n - 1) := by
  have : r * 2 ^ k ≡ r' * 2 ^ k [MOD 2 ^ (n - k - 1) * 2 ^ k] := Nat.ModEq.mul_right' _ h
  rw [← pow_add] at this
  by_cases c : k + 1 ≤ n
  · rwa [show n - k - 1 + k = n - 1 by omega] at this
  · have z (r : ℕ) : r * 2 ^ k % 2 ^ (n - 1) = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) r)
    rw [z, z]
theorem shr_mod {r r' : ℕ} (h : r % 2 ^ (n + k - 1) = r' % 2 ^ (n + k - 1)) : r / 2 ^ k % 2 ^ (n - 1) = r' / 2 ^ k % 2 ^ (n - 1) := by
  rcases n with _ | n
  · simp only [Nat.zero_sub, pow_zero, Nat.mod_one]
  rw [show n + 1 + k - 1 = k + n by omega, pow_add] at h
  rw [Nat.add_sub_cancel, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
theorem low_mod {r r' : ℕ} (h : r % 2 ^ n = r' % 2 ^ n) : r % 2 ^ k % 2 ^ n = r' % 2 ^ k % 2 ^ n := by
  rcases le_total k n with c | c
  · rw [Need.mod_less h c]
  · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 c), Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 c), h]
theorem lt_width (s : x.Holds v) : v.nat < 2 ^ x.width := Nat.size_le.1 (width_le s)
theorem size_of_le {r : ℕ} (s : x.Holds v) (h : r ≤ v.nat) : r.size ≤ x.width := (Nat.size_le_size h).trans (width_le s)
theorem size_shl {i j : ℕ} (s : x.Holds v) (h : i ≤ j) : (v.nat * 2 ^ i).size ≤ x.width + j := Nat.size_le.2 (by
  rw [pow_add]
  exact (Nat.mul_lt_mul_of_pos_right (lt_width s) (Nat.two_pow_pos _)).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)))
theorem size_add (s : x.Holds v) (s' : y.Holds w) : (v.nat + w.nat).size ≤ max x.width y.width + 1 := Nat.size_le.2 (by
  have := (lt_width s).trans_le (Nat.pow_le_pow_right two_pos (le_max_left x.width y.width))
  have := (lt_width s').trans_le (Nat.pow_le_pow_right two_pos (le_max_right x.width y.width))
  rw [pow_succ]; omega)
theorem size_mul (s : x.Holds v) (s' : y.Holds w) : (v.nat * w.nat).size ≤ x.width + y.width := Nat.size_le.2 (by
  rw [pow_add]; exact Nat.mul_lt_mul'' (lt_width s) (lt_width s'))
theorem size_shr (s : x.Holds v) : (v.nat / 2 ^ k).size ≤ x.width - k := Nat.size_le.2 (by
  refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ((lt_width s).trans_le ?_)
  rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
theorem wired_good (h : wired a o x y = some z) (s : x.Holds v) (r : y.Holds w) (s' : x.Holds v') (r' : y.Holds w') :
    Good z v w v' w' (o.run v w).1 (o.run v' w').1 := by
  have eager {j c m : ℕ} (F : ℕ → ℕ → ℕ) (h : laid (bits j) m (fun d => if d.cut (j + 1) ≤ 1 then (0, .none)
        else (c, .part 0 (.low (x.width + 1)) (.low (y.width + 1)))) = some z)
      (b : ∀ v w, x.Holds v → y.Holds w → (F v.nat w.nat).size ≤ j) : Good z v w v' w' (num (F v.nat w.nat)) (num (F v'.nat w'.nat)) :=
    rule_good (fun _ => .low (x.width + 1)) (fun _ => .low (y.width + 1)) h (b _ _ s r) (b _ _ s' r') fun _ e e' => by rw [e.whole s s', e'.whole r r']
  unfold wired at h
  dsimp only at h
  split at h
  · exact rule_good .low .low h (size_add s r) (size_add s' r') fun n e e' => Nat.ModEq.add e.low e'.low
  · exact eager (· - ·) h fun _ _ s _ => size_of_le s (Nat.sub_le ..)
  · exact eager (fun i _ => i.size) h fun _ _ s _ => Nat.size_le_size (width_le s)
  · exact eager (· * ·) h fun _ _ => size_mul
  · exact eager (· / ·) h fun _ _ s _ => size_of_le s (Nat.div_le_self ..)
  · exact eager (· % ·) h fun _ _ s _ => size_of_le s (Nat.mod_le ..)
  · refine rule_good (fun _ => .all) (fun _ => .all) h (by split <;> decide) (by split <;> decide) fun n e e' => ?_
    rw [show v = v' from e, show w = w' from e']
  · rename_i i e
    have e1 := value_eq e r; have e2 := value_eq e r'; subst e1 e2
    exact rule_good (fun n => .low (n - w'.nat)) (fun _ => .none) h (size_shl s le_rfl) (size_shl s' le_rfl) fun n e _ => shl_mod e.low
  · rename_i i e
    have e1 := value_eq e r; have e2 := value_eq e r'; subst e1 e2
    exact rule_good (fun n => .low (n + w'.nat)) (fun _ => .none) h (size_shr s) (size_shr s') fun n e _ => shr_mod e.low
  · rename_i i e
    have e1 := value_eq e r; have e2 := value_eq e r'; subst e1 e2
    have b {v : Val} (s : x.Holds v) : (v.nat % 2 ^ w'.nat).size ≤ min x.width w'.nat :=
      le_min (size_of_le s (Nat.mod_le ..)) (Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _)))
    exact rule_good .low (fun _ => .none) h (b s) (b s') fun n e _ => low_mod e.low
  · refine rule_good .low (fun _ => .low (y.width + 1)) h (size_shl s (lt_width r).le) (size_shl s' (lt_width r').le) fun n e e' => ?_
    rw [e'.whole r r']; exact Nat.ModEq.mul_right _ e.low
  · exact eager (fun i j => i / 2 ^ j) h fun _ _ s _ => size_of_le s (Nat.div_le_self ..)
  · exact eager (fun i j => i % 2 ^ j) h fun _ _ s _ => size_of_le s (Nat.mod_le ..)
  · split at h
    · split_ifs at h
      have o := (laid_eq h).1
      have e1 : v = _ := s.1
      have e2 : v' = _ := s'.1
      subst e1 e2
      refine ⟨o ▸ s.2 w, o ▸ s.2 w', fun d q q' e1 e2 e3 e4 p => ?_⟩
      refine laid_back (P := fun r => r.2.Same q q') h (s.2 w) (s.2 w') p fun p => .of_eq ?_
      rw [show w = w' from e2 ▸ e4 ▸ p.2.2]
    · cases h
  · cases h
end Cost.Circuit
