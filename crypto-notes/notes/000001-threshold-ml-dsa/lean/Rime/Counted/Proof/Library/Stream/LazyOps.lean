import Rime.Counted.Proof.Library.Stream.Lazy
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit.Lazy
open Cost.Val Cost.Circuit.Shape Cost.Circuit.Ab
variable {L : Lent} {a g ρ σ : ℕ} {X Y U B : Ab} {T : Val} {F : Need → ℕ} {N : Need → Need} {i k p q s s' r z n : ℕ} {o : Op}

def sumS (s s' : ℕ) : ℕ := if s = 0 then s' else if s' = 0 then s else max s s' + 1
def upS (s k : ℕ) : ℕ := if s = 0 then 0 else s + k
theorem two_le {m m' : ℕ} {x y x' y' : Need} (h : m ≤ m') (hm : ¬ m ≤ 1) (hx : x.Le x') (hy : y.Le y') :
    (Need.part 0 x y).Le (Need.two m' x' y') := by
  rw [Need.two, if_neg (by omega)]; exact ⟨le_rfl, hx, hy⟩
theorem value_width {t : Shape} {v : Val} (e : t.value = some v) : t.width = v.nat.size := by cases t <;> cases e <;> rfl
theorem value_known {t : Shape} {v : Val} (e : t.value = some v) (h : Y.Has t) (tab : ∀ T u, ¬ Y.Has (.table T u)) : Y.Has (.known v) := by
  cases t <;> cases e
  exacts [h, (tab _ _ h).elim]
theorem lz_op (known : ∀ x y : Val, x.nat.size ≤ X.wid ∧ x.nat.size ≤ X.lit → y.nat.size ≤ Y.wid ∧ y.nat.size ≤ Y.lit → Y.Has (.known y) →
      B.Has (.known (o.run x y).1) ∧ ∀ D, (o.run x y).2 + 1 ≤ F D)
    (tabled : ∀ T u, ¬ Y.Has (.table T u))
    (wire : ∀ x y, X.Has x → Y.Has y → Good (wired a o x y) B F N) : Lz L a g (.op o) (Ab.node X Y) B F N := ⟨fun t p => by
  have hx := has_width p.2.1; have hy := has_width p.2.2
  unfold lay
  split
  · exact p.1.elim
  · rename_i x y _ ex ey
    have k := known x y ⟨value_width ex ▸ hx.1, hx.2 _ ex⟩ ⟨value_width ey ▸ hy.1, hy.2 _ ey⟩ (value_known ey p.2.2 tabled)
    exact good_laid k.1 k.2 fun _ _ _ _ v => nomatch v
  · exact wire _ _ p.2.1 p.2.2⟩
theorem good_rule {w w' m : ℕ} {f : ℕ → ℕ × Need × Need} {A₁ A₂ : ℕ → Need} {C : ℕ → ℕ} {pre : ℕ} (hw : w ≤ w') (hm : m + 1 ≤ pre)
    (hf : ∀ n n', n ≤ n' → (f n).1 ≤ C n' ∧ (f n).2.1.Le (A₁ n') ∧ (f n).2.2.Le (A₂ n')) :
    Good (laid (bits w) m fun d => let n := d.cut (w + 1); if n ≤ 1 then (0, .none) else ((f n).1, .part 0 (f n).2.1 (f n).2.2)) (Ab.nat w' s)
      (fun D => C (D.cut (w' + 1)) + pre) fun D => .two (D.cut (w' + 1)) (A₁ (D.cut (w' + 1))) (A₂ (D.cut (w' + 1))) :=
  good_laid (has_bits hw) (fun _ => by omega) fun d D e _ _ => by
    have c := cut_le e (show w + 1 ≤ w' + 1 by omega)
    dsimp only
    split_ifs with h
    · exact ⟨by omega, none_le _⟩
    · have := hf _ _ c; exact ⟨by omega, two_le c h this.2.1 this.2.2⟩
def addF (p q s s' : ℕ) (D : Need) : ℕ :=
  min (D.cut (max p q + 1 + 1)) p + min (D.cut (max p q + 1 + 1)) q + (s + s' + 2 + (p + q + (max p q + 1)) / 2 ^ 64)
def addN (p q : ℕ) (D : Need) : Need := .two (D.cut (max p q + 1 + 1)) (.low (D.cut (max p q + 1 + 1))) (.low (D.cut (max p q + 1 + 1)))
theorem not_table_kn {v : Val} : ∀ T u, ¬ (kn v).Has (.table T u) := fun _ _ e => nomatch e
section
variable [hx : Wid X p s]
theorem lz_add' (hy : Wid Y q s') (tab : ∀ T u, ¬ Y.Has (.table T u)) : Lz L a g (.op .add) (Ab.node X Y) (Ab.nat (max p q + 1) (sumS s s'))
    (addF p q s s') (addN p q) := by
  unfold addF addN
  have h1 := hx.out; have h2 := hy.out
  refine lz_op (fun x y u v _ => ⟨?_, fun D => by simp only [Op.run]; omega⟩) tab fun x y u v => ?_
  · have b : (x.nat + y.nat).size ≤ max x.nat.size y.nat.size + 1 := Nat.size_le.2 (by
      have := (Nat.lt_size_self x.nat).trans_le (Nat.pow_le_pow_right two_pos (le_max_left _ y.nat.size))
      have := (Nat.lt_size_self y.nat).trans_le (Nat.pow_le_pow_right two_pos (le_max_right x.nat.size _))
      rw [pow_succ]; omega)
    refine ⟨?_, by omega⟩
    show (x.nat + y.nat).size ≤ sumS s s'
    unfold sumS; split_ifs
    · rw [Nat.size_eq_zero.1 (show x.nat.size = 0 by omega), Nat.zero_add]; omega
    · rw [Nat.size_eq_zero.1 (show y.nat.size = 0 by omega), Nat.add_zero]; omega
    · omega
  · have := (has_width u).1; have := (has_width v).1
    have : (x.width + y.width + (max x.width y.width + 1)) / 2 ^ 64 ≤ (p + q + (max p q + 1)) / 2 ^ 64 := Nat.div_le_div_right (by omega)
    exact good_rule (C := fun n => min n p + min n q) (A₁ := .low) (A₂ := .low) (w := max x.width y.width + 1)
      (m := 0 + (x.width + y.width + (max x.width y.width + 1)) / 2 ^ 64) (f := fun n => (min n x.width + min n y.width, .low n, .low n))
      (by omega) (by omega) fun n n' e => ⟨by dsimp only; omega, low_le e, low_le e⟩
instance lz_addKn : Lz L a g (.op .add) (Ab.node X (kn (num i))) (Ab.nat (max p i.size + 1) (sumS s i.size)) (addF p i.size s i.size) (addN p i.size) :=
  lz_add' ⟨le_rfl, le_rfl⟩ not_table_kn
instance lz_addNat : Lz L a g (.op .add) (Ab.node X (Ab.nat q s')) (Ab.nat (max p q + 1) (sumS s s')) (addF p q s s') (addN p q) :=
  lz_add' ⟨le_rfl, le_rfl⟩ fun _ _ => id
instance lz_shr : Lz L a g (.op .shr) (Ab.node X (kn (num k))) (Ab.nat (p - k) (s - k))
    (fun D => 0 + (s + k.size + 2 + (p + k.size + (p - k)) / 2 ^ 64)) fun D => .two (D.cut (p - k + 1)) (.low (D.cut (p - k + 1) + k)) .none := by
  have h1 := hx.out
  refine lz_op (fun x y u _ v => ?_) not_table_kn fun x y u v => ?_
  · cases v
    have b (m : ℕ) (e : x.nat.size ≤ m) : (x.nat / 2 ^ k).size ≤ m - k := Nat.size_le.2 (Nat.div_lt_of_lt_mul
      ((Nat.size_le.1 e).trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))))
    exact ⟨⟨b _ (by omega), b _ (by omega)⟩, fun D => by change x.nat.size + k.size + 1 + 1 ≤ _; omega⟩
  · cases v
    have := (has_width u).1
    have : (x.width + k.size + (x.width - k)) / 2 ^ 64 ≤ (p + k.size + (p - k)) / 2 ^ 64 := Nat.div_le_div_right (by omega)
    exact good_rule (C := fun _ => 0) (A₁ := fun n => .low (n + k)) (A₂ := fun _ => .none) (w := x.width - k)
      (m := k.size + (x.width + k.size + (x.width - k)) / 2 ^ 64) (f := fun n => (0, .low (n + k), .none)) (by omega) (by omega)
      fun n n' e => ⟨le_rfl, low_le (Nat.add_le_add_right e k), trivial⟩
instance lz_low : Lz L a g (.op .low) (Ab.node X (kn (num k))) (Ab.nat (min p k) (min s k))
    (fun D => 0 + (s + k.size + 2 + (p + k.size + min p k) / 2 ^ 64)) fun D => .two (D.cut (min p k + 1)) (.low (D.cut (min p k + 1))) .none := by
  have h1 := hx.out
  refine lz_op (fun x y u _ v => ?_) not_table_kn fun x y u v => ?_
  · cases v
    have b := Nat.size_le.2 (Nat.mod_lt x.nat (show 0 < 2 ^ k by positivity)); have c := Nat.size_le_size (Nat.mod_le x.nat (2 ^ k))
    exact ⟨⟨by change (x.nat % 2 ^ k).size ≤ _; omega, by change (x.nat % 2 ^ k).size ≤ _; omega⟩, fun D => by change x.nat.size + k.size + 1 + 1 ≤ _; omega⟩
  · cases v
    have := (has_width u).1
    have : (x.width + k.size + min x.width k) / 2 ^ 64 ≤ (p + k.size + min p k) / 2 ^ 64 := Nat.div_le_div_right (by omega)
    exact good_rule (C := fun _ => 0) (A₁ := .low) (A₂ := fun _ => .none) (w := min x.width k)
      (m := k.size + (x.width + k.size + min x.width k) / 2 ^ 64) (f := fun n => (0, .low n, .none)) (by omega) (by omega)
      fun n n' e => ⟨le_rfl, low_le e, trivial⟩
instance lz_shl : Lz L a g (.op .shl) (Ab.node X (kn (num k))) (Ab.nat (p + k) (upS s k))
    (fun D => 0 + (s + k.size + k + 2 + (p + k.size + (p + k)) / 2 ^ 64)) fun D => .two (D.cut (p + k + 1)) (.low (D.cut (p + k + 1) - k)) .none := by
  have h1 := hx.out
  refine lz_op (fun x y u _ v => ?_) not_table_kn fun x y u v => ?_
  · cases v
    have b (m : ℕ) (e : x.nat.size ≤ m) : (x.nat * 2 ^ k).size ≤ m + k := Nat.size_le.2 (by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.size_le.1 e) (by positivity))
    refine ⟨⟨?_, b _ (by omega)⟩, fun D => by change x.nat.size + k.size + 1 + k + 1 ≤ _; omega⟩
    change (x.nat * 2 ^ k).size ≤ upS s k
    unfold upS; split_ifs
    · rw [Nat.size_eq_zero.1 (show x.nat.size = 0 by omega), Nat.zero_mul, Nat.size_zero]
    · exact b _ (by omega)
  · cases v
    have := (has_width u).1
    have : (x.width + k.size + (x.width + k)) / 2 ^ 64 ≤ (p + k.size + (p + k)) / 2 ^ 64 := Nat.div_le_div_right (by omega)
    exact good_rule (C := fun _ => 0) (A₁ := fun n => .low (n - k)) (A₂ := fun _ => .none) (w := x.width + k)
      (m := k.size + (x.width + k.size + (x.width + k)) / 2 ^ 64) (f := fun n => (0, .low (n - k), .none)) (by omega) (by omega)
      fun n n' e => ⟨le_rfl, low_le (Nat.sub_le_sub_right e k), trivial⟩
end
end Cost.Circuit.Lazy
